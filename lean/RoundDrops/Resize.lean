-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Body

/-!
# Error of replacing the volume of a drop
-/

@[expose] public section

open MeasureTheory Set QuantumVDW RoundDrops.Published
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

theorem strip (hM : M.Conditions) (ab : Profiles M) {V U : ℝ}
    (hv : 0 < V) (hvu : V ≤ U) (z : Pt d) :
    ENNReal.ofReal M.ρ * volume (M.drop U z \ M.drop V z) = ENNReal.ofReal (U-V) := by
  have htop : volume (M.drop V z) ≠ ∞ := by rw [drop_volume hM ab hv]; finiteness
  rw [measure_sdiff (drop_nested hM ab hv hvu z)
      (drop_open hM ab hv z).measurableSet.nullMeasurableSet htop,
    drop_volume hM ab hv, drop_volume hM ab (hv.trans_le hvu),
    ← ENNReal.ofReal_sub _ (div_pos hv hM.positive).le, ← ENNReal.ofReal_mul hM.positive.le,
    ← sub_div, mul_div_cancel₀ _ hM.positive.ne']

theorem resize (hM : M.Conditions) (ab : Profiles M) (v : Pt d → ℝ)
    {m V : ℝ} (hm : 0 < m) (hv : 0 < V) (z : Pt d) :
    M.error v V z ≤ M.error v m z + ENNReal.ofReal |m-V| := by
  let S := M.drop (max m V) z \ M.drop (min m V) z
  have hs : MeasurableSet S := (drop_open hM ab (hm.trans_le (le_max_left m V)) z).measurableSet.diff
    (drop_open hM ab (lt_min hm hv) z).measurableSet
  let f : Pt d → ℝ≥0∞ := S.indicator (fun _ => ENNReal.ofReal M.ρ)
  have hf : Measurable f := measurable_const.indicator hs
  have hint : (∫⁻ x, f x) = ENNReal.ofReal |m-V| := by
    unfold f
    rw [lintegral_indicator hs, setLIntegral_const]
    rcases le_total m V with h | h
    · simpa only [S, min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h),
        neg_sub] using strip hM ab hm h z
    · simpa only [S, min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)] using
        strip hM ab hv h z
  unfold error
  rw [← hint, ← lintegral_add_right _ hf]
  apply lintegral_mono
  intro x
  have hdiff : ENNReal.ofReal |(M.drop m z).indicator (fun _ => M.ρ) x -
      (M.drop V z).indicator (fun _ => M.ρ) x| ≤ f x := by
    by_cases hx : x ∈ M.drop m z <;> by_cases hy : x ∈ M.drop V z
    · simp [hx, hy]
    · have hsx : x ∈ S := ⟨drop_nested hM ab hm (le_max_left m V) z hx,
        fun h => hy (drop_nested hM ab (lt_min hm hv) (min_le_right _ _) z h)⟩
      simp [f, hx, hy, hsx, abs_of_pos hM.positive]
    · have hsx : x ∈ S := ⟨drop_nested hM ab hv (le_max_right m V) z hy,
        fun h => hx (drop_nested hM ab (lt_min hm hv) (min_le_left _ _) z h)⟩
      simp [f, hx, hy, hsx, abs_of_pos hM.positive]
    · simp [hx, hy]
  exact (ENNReal.ofReal_le_ofReal (abs_sub_le (v x)
    ((M.drop m z).indicator (fun _ => M.ρ) x) ((M.drop V z).indicator (fun _ => M.ρ) x))).trans
      (ENNReal.ofReal_add_le.trans (add_le_add le_rfl hdiff))

end RoundDrops.Model
