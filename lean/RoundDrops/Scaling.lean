-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Concentration

/-!
# Normalization of the mass

Changing the space variable by λ converts the original density functional
into the rescaled functional divided by the surface scale. All claims about
the latter will use densities with integral ρ.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

def rescale (s : ℝ) (v : Pt d → ℝ) (x : Pt d) := v (s • x)

def rescaledEnergy (M : Model d) (s : ℝ) (u : Pt d → ℝ) : ℝ≥0∞ :=
  M.functional (rescale s⁻¹ u) / ENNReal.ofReal ((s^d) ^ exponent d)

def fraction (M : Model d) (u : Pt d → ℝ) := (∫ x, u x) / M.ρ

def Normalized (M : Model d) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → ∃ ε > 0, ∃ s₀ > 0, ∀ s : ℝ, s₀ ≤ s →
    ∀ u : Pt d → ℝ, M.admissible u → (∫ x, u x) = M.ρ →
      ENNReal.ofReal ((1-η) * M.κ) ≤ M.rescaledEnergy s u ∧
      (M.rescaledEnergy s u ≤ ENNReal.ofReal ((1+ε) * M.κ) → M.close u M.ρ η)

theorem admissible_scale {s : ℝ} (hs : 0 < s) {v : Pt d → ℝ} (hv : M.admissible v) :
    M.admissible (rescale s v) :=
  ⟨hv.1.comp (continuous_const_smul s).measurable, fun _ => hv.2.1 _, hv.2.2.comp_smul hs.ne'⟩

theorem scale_integral {s : ℝ} (hs : 0 < s) (v : Pt d → ℝ) :
    (∫ x, rescale s v x) = (s^d)⁻¹ * ∫ x, v x := by
  simpa [rescale, Pt, smul_eq_mul] using volume.integral_comp_smul_of_nonneg v s (hR := hs.le)

theorem scale_energy {s : ℝ} (hs : 0 < s) (v : Pt d → ℝ) :
    M.rescaledEnergy s (rescale s v) = M.functional v / ENNReal.ofReal ((s^d) ^ exponent d) := by
  have hi : rescale s⁻¹ (rescale s v) = v := by
    funext x
    exact congrArg v (smul_inv_smul₀ hs.ne' x)
  rw [rescaledEnergy, hi]

theorem scale_lintegral {s : ℝ} (hs : 0 < s) (f : Pt d → ℝ≥0∞) :
    (∫⁻ x, f (s • x)) = ENNReal.ofReal (s^d)⁻¹ * ∫⁻ x, f x := by
  let e : Pt d ≃ᵐ Pt d :=
    (Homeomorph.smul (isUnit_iff_ne_zero.mpr hs.ne').unit).toMeasurableEquiv
  change (∫⁻ x, f (e x)) = _
  rw [← lintegral_map_equiv]
  change (∫⁻ x, f x ∂Measure.map (fun x => s • x) volume) = _
  rw [Measure.map_addHaar_smul _ hs.ne', show Module.finrank ℝ (Pt d) = d by simp [Pt],
    abs_of_pos (by positivity : 0 < (s^d)⁻¹), lintegral_smul_measure, smul_eq_mul]

theorem scale_error (hM : M.Conditions) {s : ℝ} (hs : 0 < s) (v : Pt d → ℝ) (z : Pt d) :
    M.error v (s^d * M.ρ) (s • z) = ENNReal.ofReal (s^d) * M.error (rescale s v) M.ρ z := by
  have hd : d ≠ 0 := by have := M.gas.dim; omega
  have he : M.dilation (s^d * M.ρ) = s * M.dilation M.ρ := by
    have hpow : (s^d) ^ ((d:ℝ)⁻¹) = s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le, mul_inv_cancel₀ (by positivity), Real.rpow_one]
    rw [dilation, dilation, mul_div_cancel_right₀ _ hM.positive.ne', hpow,
      div_self hM.positive.ne', Real.one_rpow, one_mul]
  have hset (x : Pt d) : s • x ∈ M.drop (s^d * M.ρ) (s • z) ↔ x ∈ M.drop M.ρ z := by
    change s • x ∈ (fun y => s • z + M.dilation (s^d * M.ρ) • y) '' M.wulff ↔
      x ∈ (fun y => z + M.dilation M.ρ • y) '' M.wulff
    simp only [he, mul_smul, ← smul_add, mem_image, smul_right_inj hs.ne']
  have eq : M.error (rescale s v) M.ρ z = ENNReal.ofReal (s^d)⁻¹ *
      M.error v (s^d * M.ρ) (s • z) := by
    unfold error
    rw [← scale_lintegral hs]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ M.drop M.ρ z
    · rw [indicator_of_mem hx, indicator_of_mem ((hset x).mpr hx)]; rfl
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt (hset x).mp hx)]; rfl
  rw [eq, ← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hs d).le,
    mul_inv_cancel₀ (pow_pos hs d).ne', ENNReal.ofReal_one, one_mul]

theorem coefficient_identity (hM : M.Conditions) {V : ℝ} (hv : 0 < V) (b : ℝ) :
    b * M.coefficient * V ^ exponent d = b * M.κ * (V/M.ρ) ^ exponent d := by
  rw [coefficient, Real.rpow_neg hM.positive.le, Real.div_rpow hv.le hM.positive.le]
  ring

theorem density_of_normalized (hM : M.Conditions) (norm : M.Normalized) :
    M.DensityLower ∧ M.DensityShape := by
  have both (η : ℝ) (hη : 0 < η) :
      ∃ ε > 0, ∃ V₀ > 0, ∀ v : Pt d → ℝ, M.admissible v → V₀ ≤ (∫ x, v x) →
        ENNReal.ofReal ((1-η)*M.coefficient*(∫ x, v x)^exponent d) ≤ M.functional v ∧
        (M.functional v ≤ ENNReal.ofReal ((1+ε)*M.coefficient*(∫ x, v x)^exponent d) →
          M.close v (∫ x, v x) η) := by
    let t := min η (1/2)
    have ht : 0 < t := lt_min hη (by norm_num)
    obtain ⟨ε, he, s₀, hs₀, det⟩ := norm t ht ((min_le_right _ _).trans_lt (by norm_num))
    have hd : 0 < d := by have := M.gas.dim; omega
    have hlim := (tendsto_rpow_atTop (by positivity : 0 < (d:ℝ)⁻¹)).comp
      (tendsto_id.atTop_div_const hM.positive)
    obtain ⟨L, hL⟩ := eventually_atTop.1 (hlim.eventually (eventually_ge_atTop s₀))
    refine ⟨ε, he, max 1 L, one_pos.trans_le (le_max_left _ _), ?_⟩
    intro v hval hv
    let V := ∫ x, v x
    have hvp : 0 < V := one_pos.trans_le ((le_max_left _ _).trans hv)
    let s := (V/M.ρ)^((d:ℝ)⁻¹)
    have hss : s₀ ≤ s := hL V ((le_max_right _ _).trans hv)
    have hs := hs₀.trans_le hss
    have hsV : s ^ d = V/M.ρ :=
      Real.rpow_inv_natCast_pow (div_pos hvp hM.positive).le hd.ne'
    have heq : s^d * M.ρ = V := by rw [hsV, div_mul_cancel₀ _ hM.positive.ne']
    have hm : (∫ x, rescale s v x) = M.ρ := by
      rw [scale_integral hs]
      change (s^d)⁻¹ * V = M.ρ
      rw [← heq, inv_mul_cancel_left₀ (pow_pos hs d).ne']
    have hpow := Real.rpow_pos_of_pos (pow_pos hs d) (exponent d)
    have hne := (ENNReal.ofReal_pos.mpr hpow).ne'
    have hh := det s hss _ (admissible_scale hs hval) hm
    rw [scale_energy hs] at hh
    constructor
    · rw [coefficient_identity hM hvp, ← hsV, ENNReal.ofReal_mul' hpow.le]
      have hlo := (ENNReal.le_div_iff_mul_le (Or.inl hne)
        (Or.inl ENNReal.ofReal_ne_top)).mp hh.1
      have hk : 0 ≤ M.κ := by unfold κ; positivity
      exact le_trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl (min_le_left _ _)) hk)) (by positivity)) hlo
    · intro h
      rw [coefficient_identity hM hvp, ← hsV, ENNReal.ofReal_mul' hpow.le] at h
      obtain ⟨z, hz⟩ := hh.2 ((ENNReal.div_le_iff hne ENNReal.ofReal_ne_top).mpr h)
      refine ⟨s • z, ?_⟩
      change M.error v V (s • z) ≤ ENNReal.ofReal (η*V)
      rw [← heq, scale_error hM hs]
      refine (mul_le_mul_of_nonneg_left hz (by positivity)).trans ?_
      rw [← ENNReal.ofReal_mul (pow_pos hs d).le, mul_left_comm]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) (by
        exact (mul_pos (pow_pos hs d) hM.positive).le))
  constructor
  · intro η hη
    obtain ⟨_, _, V, hv, h⟩ := both η hη
    exact ⟨V, hv, fun v h1 h2 => (h v h1 h2).1⟩
  · intro η hη
    obtain ⟨ε, he, V, hv, h⟩ := both η hη
    exact ⟨ε, he, V, hv, fun v h1 h2 => (h v h1 h2).2⟩

end RoundDrops.Model
