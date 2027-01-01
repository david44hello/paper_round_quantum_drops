-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Layer

/-!
# Volume and boundary control for trial densities
-/

@[expose] public section
open MeasureTheory Set QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops

variable {d : ℕ} {M : Model d} {P : Faces d} {b η : ℝ}

theorem Faces.mono (P : Faces d) {a z : ℝ} (haz : a ≤ z) :
    P.body a ⊆ P.body z := fun _ h => le_trans h haz

theorem volume_sandwich (_hM : M.Conditions) {v : Pt d → ℝ} (hv : Measurable v)
    (bounds : ∀ x, v x ∈ Icc 0 M.ρ) {a z : ℝ} (ha : 0 < a) (hz : 0 < z)
    (inside : ∀ x ∈ P.body a, v x = M.ρ) (outside : ∀ x ∉ P.body z, v x = 0) :
    M.admissible v ∧ M.ρ * a^d ≤ (∫ x, v x) ∧ (∫ x, v x) ≤ M.ρ * z^d := by
  let f (s : ℝ) := (P.body s).indicator (fun _ => M.ρ)
  have hi (s : ℝ) (hs : 0 < s) : Integrable (f s) := by
    apply (integrable_indicator_iff (P.closed_body s).measurableSet).mpr
    exact integrableOn_const (by rw [P.body_volume hs]; finiteness) (hC := by finiteness)
  have hint (s) (hs : 0 < s) : (∫ x, f s x) = M.ρ * s^d := by
    rw [show f s = (P.body s).indicator (fun _ => M.ρ) from rfl,
      integral_indicator_const _ (P.closed_body s).measurableSet, smul_eq_mul,
      measureReal_def, P.body_volume hs, ENNReal.toReal_ofReal (pow_pos hs d).le, mul_comm]
  have hle (x) : v x ≤ f z x := by
    by_cases hx : x ∈ P.body z
    · rw [show f z x = M.ρ from indicator_of_mem hx _]
      exact (bounds x).2
    rw [outside x hx, show f z x = 0 from indicator_of_notMem hx _]
  have hlo (x) : f a x ≤ v x := by
    by_cases hx : x ∈ P.body a
    · rw [inside x hx, show f a x = M.ρ from indicator_of_mem hx _]
    rw [show f a x = 0 from indicator_of_notMem hx _]
    exact (bounds x).1
  have iv : Integrable v := (hi z hz).mono' hv.aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_of_nonneg (bounds x).1]; exact hle x)
  rw [← hint a ha, ← hint z hz]
  exact ⟨⟨hv, bounds, iv⟩, integral_mono (hi a ha) iv hlo, integral_mono iv (hi z hz) hle⟩

namespace Model.ProfileFamily

variable (U : M.ProfileFamily P b η)

theorem mass_close (hM : M.Conditions) {δ r H R a z ε : ℝ} (hR : 0 < R)
    (ha : 0 < a) (hz : 0 < z) (hlo : a*R ≤ r-H) (hhi : r+H ≤ z*R)
    (h₁ : 1-ε/M.ρ ≤ a^d) (h₂ : z^d ≤ 1+ε/M.ρ)
    (inside : ∀ x : Pt d, P.gauge x ≤ r-H → U.trial δ r x = M.ρ)
    (outside : ∀ x : Pt d, r+H < P.gauge x → U.trial δ r x = 0) :
    M.admissible (U.trial δ r) ∧
      |(∫ x, U.trial δ r x) - M.ρ*R^d| ≤ ε*R^d := by
  have hv : Measurable (U.trial δ r) :=
    U.measurable_at δ r
  obtain ⟨hu, hlow, hhigh⟩ := volume_sandwich (P := P) hM hv (U.trial_values δ r)
    (mul_pos ha hR) (mul_pos hz hR)
    (fun x hx => inside x (le_trans hx hlo)) (fun x hx => outside x
      (lt_of_not_ge fun h => hx (h.trans hhi)))
  rw [mul_pow] at hlow hhigh
  have h₃ := mul_le_mul_of_nonneg_left h₁ hM.positive.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ hM.positive.le
  rw [mul_sub, mul_div_cancel₀ _ hM.positive.ne'] at h₃
  rw [mul_add, mul_div_cancel₀ _ hM.positive.ne'] at h₄
  refine ⟨hu, abs_le.mpr ?_⟩
  constructor <;> linarith [mul_le_mul_of_nonneg_right h₃ (pow_pos hR d).le,
    mul_le_mul_of_nonneg_right h₄ (pow_pos hR d).le]

end Model.ProfileFamily
end RoundDrops
