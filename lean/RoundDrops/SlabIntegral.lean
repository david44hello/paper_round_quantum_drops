-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Layer

/-!
# Slicing the trial through a single supporting plane
-/

@[expose] public section
open MeasureTheory Filter Topology Set QuantumVDW RoundDrops.Published
open scoped ENNReal Pointwise
noncomputable section
namespace RoundDrops
variable {d : ℕ} {M : Model d}

private theorem B_measurable (δ : ℝ) (x e : Pt d) :
    Measurable (fun z : Pt d => (snap δ x - snap δ (x - z)) ⬝ᵥ e) := by
  have h0 : Continuous (fun z : Pt d => x - z) := continuous_const.sub continuous_id
  have h1 : Measurable (fun z : Pt d => snap δ (x - z)) :=
    (snap_measurable (d := d) δ).comp h0.measurable
  have h2 : Continuous (fun y : Pt d => (snap δ x - y) ⬝ᵥ e) :=
    (continuous_const.sub continuous_id).dotProduct continuous_const
  exact h2.measurable.comp h1

private theorem abs_dot_le_eucl (u e : Pt d) (he : eucl e = 1) : |u ⬝ᵥ e| ≤ eucl u := by
  refine abs_le'.mpr ⟨Model.dot_le_length u e he, ?_⟩
  rw [← neg_dotProduct u e, ← eucl_neg u]
  exact Model.dot_le_length (-u) e he

private theorem B_deviation {δ : ℝ} (hδ : 0 < δ) (x z e : Pt d) (he : eucl e = 1) :
    |(snap δ x - snap δ (x - z)) ⬝ᵥ e - z ⬝ᵥ e| ≤ 2 * (d : ℝ) * δ := by
  have hu : (snap δ x - snap δ (x - z)) - z = (snap δ x - x) - (snap δ (x - z) - (x - z)) := by
    abel
  rw [← sub_dotProduct (snap δ x - snap δ (x - z)) z e, hu]
  let u : Pt d := (snap δ x - x) - (snap δ (x - z) - (x - z))
  calc
    |u ⬝ᵥ e| ≤ eucl u := abs_dot_le_eucl u e he
    _ ≤ (d : ℝ) * ‖u‖ := Packing.eucl_le u
    _ ≤ (d : ℝ) * (‖snap δ x - x‖ + ‖snap δ (x - z) - (x - z)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le (snap δ x - x) (snap δ (x - z) - (x - z)))
          (Nat.cast_nonneg d)
    _ ≤ (d : ℝ) * (δ + δ) :=
        mul_le_mul_of_nonneg_left (add_le_add (snap_close hδ x) (snap_close hδ (x - z)))
          (Nat.cast_nonneg d)
    _ = 2 * (d : ℝ) * δ := by ring

private theorem real_scale_lintegral {h : ℝ} (hh : 0 < h) (F : ℝ → ℝ≥0∞) :
    (∫⁻ r : ℝ, F (h • r)) = ENNReal.ofReal h⁻¹ * ∫⁻ s : ℝ, F s := by
  have h1 : (∫⁻ r : ℝ, F (h • r)) = ∫⁻ s : ℝ, F s ∂Measure.map (h • ·) (volume : Measure ℝ) :=
    (lintegral_map_equiv (μ := (volume : Measure ℝ)) F (MeasurableEquiv.smul₀ h hh.ne')).symm
  rw [h1, Measure.map_addHaar_smul (volume : Measure ℝ) hh.ne', lintegral_smul_measure,
    Module.finrank_self ℝ, pow_one, abs_of_pos (inv_pos.mpr hh), smul_eq_mul]

private theorem affine_lintegral (a : ℝ) {h : ℝ} (hh : 0 < h) (F : ℝ → ℝ≥0∞) :
    (∫⁻ r : ℝ, F (a - r * h)) = ENNReal.ofReal h⁻¹ * ∫⁻ s : ℝ, F s := by
  have hstep : (∫⁻ r : ℝ, F (a - r * h)) = ∫⁻ r : ℝ, F (-(h • r) + a) :=
    congrArg (lintegral (volume : Measure ℝ))
      (funext fun r => congrArg F (by rw [smul_eq_mul]; ring))
  have hneg : (∫⁻ t : ℝ, F (-t + a)) = ∫⁻ u : ℝ, F (u + a) :=
    lintegral_neg_eq_self (μ := (volume : Measure ℝ)) (fun u : ℝ => F (u + a))
  have hadd : (∫⁻ u : ℝ, F (u + a)) = ∫⁻ s : ℝ, F s :=
    lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) F a
  calc
    (∫⁻ r : ℝ, F (a - r * h))
      = ∫⁻ r : ℝ, F (-(h • r) + a) := hstep
    _ = ENNReal.ofReal h⁻¹ * ∫⁻ t : ℝ, F (-t + a) :=
        real_scale_lintegral hh (fun t : ℝ => F (-t + a))
    _ = ENNReal.ofReal h⁻¹ * ∫⁻ u : ℝ, F (u + a) := by rw [hneg]
    _ = ENNReal.ofReal h⁻¹ * ∫⁻ s : ℝ, F s := by rw [hadd]

theorem slab_integral (hM : M.Conditions) {P : Faces d} {b η : ℝ}
    (hb : 0 < b) (he : 0 < η) (U : M.ProfileFamily P b η)
    (offset : ∀ i : P.I, ∀ a : ℝ, 0 ≤ a → ∀ B : Pt d → ℝ, Measurable B →
      (∀ z, |B z - z ⬝ᵥ P.e i| ≤ a) →
      (∫⁻ s, (M.W (U.g i s)).toENNReal +
        (∫⁻ z, ENNReal.ofReal (M.J z * (U.g i s - U.g i (s-B z))^2)) / 4) ≤
        M.profileEnergy (P.e i) (U.g i) + ENNReal.ofReal (M.α*M.ρ^2*a)) :
    ∃ C > 0, ∀ δ : ℝ, 0 < δ → ∀ i : P.I, ∀ x : Pt d,
      (∫⁻ r : ℝ, localEnergy M (U.face i δ r) x) ≤ ENNReal.ofReal (b+η+C*δ) := by
  have hU : (Finset.univ : Finset P.I).Nonempty := Finset.univ_nonempty
  let hmin : ℝ := (Finset.univ : Finset P.I).inf' hU P.h
  have hhmin : 0 < hmin := (Finset.lt_inf'_iff hU).mpr fun i _ => P.pos i
  have hd : (0 : ℝ) < d :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.zero_lt_succ 1) M.gas.dim)
  let C : ℝ := 2 * (d : ℝ) * M.α * M.ρ ^ 2 / hmin
  have hC : 0 < C :=
    div_pos (mul_pos (mul_pos (mul_pos zero_lt_two hd) hM.strength) (pow_pos hM.positive 2)) hhmin
  refine ⟨C, hC, ?_⟩
  intro δ hδ i x
  let B : Pt d → ℝ := fun z => (snap δ x - snap δ (x - z)) ⬝ᵥ P.e i
  let F : ℝ → ℝ≥0∞ := fun s =>
    (M.W (U.g i s)).toENNReal +
      (∫⁻ z, ENNReal.ofReal (M.J z * (U.g i s - U.g i (s - B z)) ^ 2)) / 4
  have hface : (∫⁻ r : ℝ, localEnergy M (U.face i δ r) x) =
      ∫⁻ r : ℝ, F (snap δ x ⬝ᵥ P.e i - r * P.h i) := by
    refine congrArg (lintegral (volume : Measure ℝ)) (funext fun r => ?_)
    have h1 : U.face i δ r x = U.g i (snap δ x ⬝ᵥ P.e i - r * P.h i) := rfl
    have h2 : ∀ z : Pt d, U.face i δ r (x - z) =
        U.g i ((snap δ x ⬝ᵥ P.e i - r * P.h i) - B z) := fun z =>
      congrArg (U.g i) (show snap δ (x - z) ⬝ᵥ P.e i - r * P.h i =
        (snap δ x ⬝ᵥ P.e i - r * P.h i) - (snap δ x - snap δ (x - z)) ⬝ᵥ P.e i by
        rw [sub_dotProduct]; ring)
    have hint : (∫⁻ z, ENNReal.ofReal (M.J z * (U.face i δ r x - U.face i δ r (x - z)) ^ 2)) =
        ∫⁻ z, ENNReal.ofReal (M.J z * (U.g i (snap δ x ⬝ᵥ P.e i - r * P.h i) -
          U.g i ((snap δ x ⬝ᵥ P.e i - r * P.h i) - B z)) ^ 2) :=
      congrArg (lintegral (volume : Measure (Pt d))) (funext fun z => by rw [h1, h2 z])
    show (M.W (U.face i δ r x)).toENNReal +
        (∫⁻ z, ENNReal.ofReal (M.J z * (U.face i δ r x - U.face i δ r (x - z)) ^ 2)) / 4 =
      (M.W (U.g i (snap δ x ⬝ᵥ P.e i - r * P.h i))).toENNReal +
        (∫⁻ z, ENNReal.ofReal (M.J z * (U.g i (snap δ x ⬝ᵥ P.e i - r * P.h i) -
          U.g i ((snap δ x ⬝ᵥ P.e i - r * P.h i) - B z)) ^ 2)) / 4
    rw [hint, h1]
  have ha : 0 ≤ 2 * (d : ℝ) * δ :=
    mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg d)) hδ.le
  have hBm : Measurable B := B_measurable δ x (P.e i)
  have hBdev : ∀ z : Pt d, |B z - z ⬝ᵥ P.e i| ≤ 2 * (d : ℝ) * δ :=
    fun z => B_deviation hδ x z (P.e i) (P.unit i)
  have hoff : (∫⁻ s : ℝ, F s) ≤
      M.profileEnergy (P.e i) (U.g i) + ENNReal.ofReal (M.α * M.ρ ^ 2 * (2 * (d : ℝ) * δ)) :=
    offset i (2 * (d : ℝ) * δ) ha B hBm hBdev
  have hp1 : 0 ≤ (b + η) * P.h i := mul_nonneg (add_pos hb he).le (P.pos i).le
  have hp2 : 0 ≤ M.α * M.ρ ^ 2 * (2 * (d : ℝ) * δ) :=
    mul_nonneg (mul_nonneg hM.strength.le (sq_nonneg M.ρ)) ha
  have hF : (∫⁻ s : ℝ, F s) ≤
      ENNReal.ofReal ((b + η) * P.h i + M.α * M.ρ ^ 2 * (2 * (d : ℝ) * δ)) := by
    calc
      (∫⁻ s : ℝ, F s)
        ≤ M.profileEnergy (P.e i) (U.g i) +
            ENNReal.ofReal (M.α * M.ρ ^ 2 * (2 * (d : ℝ) * δ)) := hoff
      _ ≤ ENNReal.ofReal ((b + η) * P.h i) +
            ENNReal.ofReal (M.α * M.ρ ^ 2 * (2 * (d : ℝ) * δ)) :=
          add_le_add (U.energy i) le_rfl
      _ = ENNReal.ofReal ((b + η) * P.h i + M.α * M.ρ ^ 2 * (2 * (d : ℝ) * δ)) :=
          (ENNReal.ofReal_add hp1 hp2).symm
  have hreal : (P.h i)⁻¹ * ((b + η) * P.h i + M.α * M.ρ ^ 2 * (2 * (d : ℝ) * δ)) ≤
      b + η + C * δ := by
    have hhi : hmin ≤ P.h i := Finset.inf'_le P.h (Finset.mem_univ i)
    have hinv : (P.h i)⁻¹ ≤ hmin⁻¹ := inv_anti₀ hhmin hhi
    have hnum : 0 ≤ 2 * (d : ℝ) * M.α * M.ρ ^ 2 * δ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg d))
        hM.strength.le) (sq_nonneg M.ρ)) hδ.le
    calc
      (P.h i)⁻¹ * ((b + η) * P.h i + M.α * M.ρ ^ 2 * (2 * (d : ℝ) * δ))
        = (b + η) * (P.h i * (P.h i)⁻¹) + (2 * (d : ℝ) * M.α * M.ρ ^ 2 * δ) * (P.h i)⁻¹ := by
            ring
      _ = b + η + (2 * (d : ℝ) * M.α * M.ρ ^ 2 * δ) * (P.h i)⁻¹ := by
            rw [mul_inv_cancel₀ (P.pos i).ne', mul_one]
      _ ≤ b + η + (2 * (d : ℝ) * M.α * M.ρ ^ 2 * δ) * hmin⁻¹ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hinv hnum)
      _ = b + η + C * δ := by
            show b + η + (2 * (d : ℝ) * M.α * M.ρ ^ 2 * δ) * hmin⁻¹ =
              b + η + (2 * (d : ℝ) * M.α * M.ρ ^ 2 / hmin) * δ
            rw [div_eq_mul_inv]
            ring
  calc
    (∫⁻ r : ℝ, localEnergy M (U.face i δ r) x)
      = ∫⁻ r : ℝ, F (snap δ x ⬝ᵥ P.e i - r * P.h i) := hface
    _ = ENNReal.ofReal (P.h i)⁻¹ * ∫⁻ s : ℝ, F s :=
        affine_lintegral (snap δ x ⬝ᵥ P.e i) (P.pos i) F
    _ ≤ ENNReal.ofReal (P.h i)⁻¹ *
          ENNReal.ofReal ((b + η) * P.h i + M.α * M.ρ ^ 2 * (2 * (d : ℝ) * δ)) :=
        mul_le_mul' le_rfl hF
    _ = ENNReal.ofReal ((P.h i)⁻¹ * ((b + η) * P.h i + M.α * M.ρ ^ 2 * (2 * (d : ℝ) * δ))) :=
        (ENNReal.ofReal_mul (inv_nonneg.mpr (P.pos i).le)).symm
    _ ≤ ENNReal.ofReal (b + η + C * δ) := ENNReal.ofReal_le_ofReal hreal

end RoundDrops
