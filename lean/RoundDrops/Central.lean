-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.Visible
public import RoundDrops.PositionLaw
public import RoundDrops.Observed

/-!
# Support of the periodic block counts and labels

In the chart centered at the block containing the translating vector,
the translation remaining after relabeling is at most one block wide.
The smoothing function vanishes beyond distance two from every particle.
-/

@[expose] public section
open MeasureTheory Set QuantumVDW
noncomputable section
namespace RoundDrops.Chart
variable {d n : ℕ} {B : Type*} {C : Chart d B} {δ : ℝ}

theorem nearby.inner_of_bound {r t : ℝ} (hδ : 0 < δ) {i : B} {x : Pt d}
    (h : C.nearby δ r i x) (hx : ‖x‖ ≤ t) (hw : t+r ≤ δ*(3*C.w)) : C.inner i := by
  intro a
  obtain ⟨z,hz⟩ := h a
  have hj := (norm_le_pi_norm x a).trans hx
  rw [Real.norm_eq_abs, abs_le] at hj
  have ht : |(C.loc i a : ℝ)| ≤ 8*(C.w:ℝ) := by exact_mod_cast C.valid i a
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  obtain ⟨h₃,h₄⟩ := abs_le.mp hz
  have hpos : 0 < δ*(16*C.w+1) := by positivity
  have hzero : z = 0 := by
    rcases lt_trichotomy z 0 with hneg|h0|hpos'
    · have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      exfalso
      linarith [mul_le_mul_of_nonneg_left hz' hpos.le, mul_le_mul_of_nonneg_left h₂ hδ.le,
        mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) C.w)]
    · exact h0
    · have hz' : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
      exfalso
      linarith [mul_le_mul_of_nonneg_left hz' hpos.le, mul_le_mul_of_nonneg_left h₁ hδ.le,
        mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) C.w)]
  subst z
  simp only [Int.cast_zero, mul_zero, add_zero] at h₃ h₄
  have hlocal : |(C.loc i a : ℝ)| ≤ 3*(C.w:ℝ) := by
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_left _ hδ <;> linarith
  exact_mod_cast hlocal

theorem near_of_mem (hδ : 0 < δ) {i : B} {x : Pt d} (hx : x ∈ tile δ (C.loc i)) :
    C.nearby δ (2+δ) i x := by
  have h := tile_distance hδ (tile_corner hδ (C.loc i)) hx
  intro a
  refine ⟨0, ?_⟩
  have h' := (norm_le_pi_norm _ a).trans h
  rw [Pi.sub_apply, Real.norm_eq_abs] at h'
  simpa [corner] using (h'.trans (show δ ≤ 2+δ by linarith))

theorem shifted_bound {R γ : ℝ} {M : Model d} {ψ : Sector M.gas n}
    (hp : M.gas.normalized {x | ∀ j, |x j| < R} ψ) (hR : 0 < R) (hg : 0 < γ)
    (x : Position d n) {v : Pt d} (hv : ‖γ • v‖ ≤ δ) (i : Fin n) :
    ‖γ • Model.shifted (Model.draw hp x) v i‖ ≤ γ*R+δ := by
  rw [Model.shifted, smul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ hv)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hg]
  exact mul_le_mul_of_nonneg_left (Model.draw_bound hp hR x i) hg.le

end RoundDrops.Chart
