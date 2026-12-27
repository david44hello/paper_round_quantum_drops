-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Faces
public import RoundDrops.Jump

/-!
# Step densities obtained from finitely many planar profiles
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops

variable {d : ℕ} {M : Model d} {P : Faces d} {b η : ℝ}

def snap (δ : ℝ) (x : Pt d) : Pt d :=
  fun j => δ * (⌊x j / δ⌋ : ℤ)

theorem snap_measurable (δ : ℝ) : Measurable (snap (d := d) δ) := by
  unfold snap
  fun_prop

theorem snap_close {δ : ℝ} (hδ : 0 < δ) (x : Pt d) : ‖snap δ x - x‖ ≤ δ := by
  refine (pi_norm_le_iff_of_nonneg hδ.le).mpr fun i => ?_
  simp only [Pi.sub_apply, snap, Real.norm_eq_abs, abs_le]
  have hl := (le_div_iff₀ hδ).mp (Int.floor_le (x i / δ))
  have hu := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (x i / δ))
  constructor <;> linarith

theorem snap_cell {δ : ℝ} (hδ : 0 < δ) (k : Fin d → ℤ) (x : Pt d)
    (hx : ∀ j, x j ∈ Ico (δ*k j) (δ*((k j : ℝ)+1))) :
    snap δ x = fun j => δ*k j := by
  funext j
  have h : ⌊x j/δ⌋ = k j := Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀ hδ).mpr (by linarith [(hx j).1]),
      (div_lt_iff₀ hδ).mpr (by linarith [(hx j).2])⟩
  simp [snap, h]

def localEnergy (M : Model d) (v : Pt d → ℝ) (x : Pt d) : ℝ≥0∞ :=
  (M.W (v x)).toENNReal +
    (∫⁻ z, ENNReal.ofReal (M.J z * (v x - v (x-z))^2)) / 4

namespace Model.ProfileFamily

variable (U : M.ProfileFamily P b η)

def face (i : P.I) (δ r : ℝ) (x : Pt d) := U.g i (P.plane i r (snap δ x))

def trial (δ r : ℝ) (x : Pt d) := P.layerProfile U.g r (snap δ x)

theorem minimizes (δ r : ℝ) (x : Pt d) :
    ∃ i : P.I, U.trial δ r x = U.face i δ r x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => U.face i δ r x)
  exact ⟨i, hi⟩

theorem trial_le (i : P.I) (δ r : ℝ) (x : Pt d) :
    U.trial δ r x ≤ U.face i δ r x :=
  Finset.inf'_le (fun j => U.face j δ r x) (Finset.mem_univ i)

theorem trial_values (δ r : ℝ) (x : Pt d) : U.trial δ r x ∈ Icc 0 M.ρ := by
  obtain ⟨i, hi⟩ := U.minimizes δ r x
  rw [hi]
  exact (U.values i).2.1 _

theorem trial_gap (δ r : ℝ) (x : Pt d) :
    U.trial δ r x = M.ρ ∨ U.trial δ r x ≤ M.ρ - U.gap := by
  obtain ⟨i, hi⟩ := U.minimizes δ r x
  rw [hi, face]
  rcases le_or_gt (P.plane i r (snap δ x)) (-U.width) with h | h
  · exact Or.inl (U.left i _ h)
  · exact Or.inr (U.jump i _ h)

theorem face_meas (i : P.I) (δ : ℝ) :
    Measurable (fun p : ℝ × Pt d => U.face i δ p.1 p.2) := by
  apply (U.values i).1.comp
  have hc : Continuous (fun z : Pt d => z ⬝ᵥ P.e i) :=
    continuous_id.dotProduct continuous_const
  exact (hc.measurable.comp ((snap_measurable δ).comp measurable_snd)).sub
    (measurable_fst.mul_const (P.h i))

theorem trial_meas (δ : ℝ) :
    Measurable (fun p : ℝ × Pt d => U.trial δ p.1 p.2) := by
  have hm (i : P.I) := U.face_meas i δ
  have hc : Continuous (fun z : P.I → ℝ => Finset.univ.inf' Finset.univ_nonempty z) :=
    Continuous.finset_inf'_apply Finset.univ_nonempty
      (f := fun i (z : P.I → ℝ) => z i) (fun i _ => continuous_apply i)
  have h : Measurable (fun p : ℝ × Pt d => fun i : P.I => U.face i δ p.1 p.2) :=
    Measurable.of_eval hm
  exact hc.measurable.comp h

private theorem first_section (v : ℝ → Pt d → ℝ)
    (hm : Measurable (fun p : ℝ × Pt d => v p.1 p.2)) (r : ℝ) :
    Measurable (v r) := by
  have h := hm.comp (show Measurable (fun x : Pt d => (r,x)) from
    measurable_const.prodMk measurable_id)
  simpa only [Function.comp_def] using h

theorem measurable_at (δ r : ℝ) : Measurable (U.trial δ r) :=
  first_section (U.trial δ) (U.trial_meas δ) r

theorem face_measurable (i : P.I) (δ : ℝ) : Measurable (Function.uncurry (U.face i δ)) := by
  exact U.face_meas i δ

end Model.ProfileFamily

namespace Faces

theorem gauge_bound (P : Faces d) :
    ∃ C > 0, ∀ i : P.I, ∀ x y : Pt d, |P.level i x - P.level i y| ≤ C*‖x-y‖ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ P.h Finset.univ_nonempty
  refine ⟨(d+1:ℝ)/P.h i, div_pos (by positivity) (P.pos i), ?_⟩
  intro j x y
  have hd : |(x-y) ⬝ᵥ P.e j| ≤ eucl (x-y) := by
    rw [abs_le]
    have h₁ := Model.dot_le_length (x-y) (P.e j) (P.unit j)
    have h₂ := Model.dot_le_length (-(x-y)) (P.e j) (P.unit j)
    rw [neg_dotProduct, eucl_neg] at h₂
    exact ⟨by linarith, h₁⟩
  rw [level, level, ← sub_div, ← sub_dotProduct, abs_div, abs_of_pos (P.pos j),
    div_mul_eq_mul_div]
  apply le_trans (div_le_div_of_nonneg_right hd (P.pos j).le)
  have h : eucl (x-y) ≤ (d+1:ℝ)*‖x-y‖ :=
    (Packing.eucl_le _).trans (by linarith [norm_nonneg (x-y)])
  exact (div_le_div_of_nonneg_right h (P.pos j).le).trans
    (div_le_div_of_nonneg_left (by positivity) (P.pos i) (hi j (Finset.mem_univ _)))

end Faces
end RoundDrops
