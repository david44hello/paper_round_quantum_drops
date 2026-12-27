-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Binding

/-!
# Estimates for random densities

The two errors in the mean estimates need not occur on the same event.
We use the mean absolute deviation in mass to control the energy deficit.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace RoundDrops

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A lower bound outside a small exceptional event yields a bound on
the upper tail as well, given a corresponding bound on the mean. -/
theorem upper_tail {Y : Ω → ℝ} (iY : Integrable Y P)
    (hn : ∀ ω, 0 ≤ Y ω) {S : Set Ω} {q t A b : ℝ}
    (hq : 0 ≤ q) (ha : 0 ≤ A) (ht : 0 < t)
    (lo : ∀ ω ∉ S, (1-q) * A ≤ Y ω)
    (hi : (∫ ω, Y ω ∂P) ≤ (1+b) * A) :
    t * P.real {ω | (1+t) * A < Y ω} * A ≤ (b+q+P.real S) * A := by
  let T := toMeasurable P S
  have hm : MeasurableSet T := measurableSet_toMeasurable P S
  let F := fun x => Y x - (1-q) * A + T.indicator (fun _ => A) x
  have ih : Integrable (T.indicator (fun _ => A)) P := (integrable_const A).indicator hm
  have ih' : Integrable (fun x => Y x - (1-q)*A) P := iY.sub (integrable_const _)
  have iF : Integrable F P := ih'.add ih
  have hF (x) : 0 ≤ F x := by
    unfold F
    by_cases h : x ∈ T
    · rw [indicator_of_mem h]
      nlinarith [hn x]
    · rw [indicator_of_notMem h]
      have h' : x ∉ S := fun hx => h (subset_toMeasurable P S hx)
      linarith [lo x h']
  have hsub : {ω | (1+t) * A < Y ω} ⊆ {x | t * A ≤ F x} := by
    intro x hx
    change (1+t)*A < Y x at hx
    change t*A ≤ F x
    have hn' : 0 ≤ T.indicator (fun _ => A) x := indicator_nonneg (fun _ _ => ha) _
    unfold F
    nlinarith
  have mark := mul_meas_ge_le_integral_of_nonneg (ae_of_all P hF) iF (t*A)
  calc
    _ = t*A * P.real {ω | (1+t)*A < Y ω} := by ring
    _ ≤ t*A * P.real {x | t*A ≤ F x} :=
      mul_le_mul_of_nonneg_left (measureReal_mono hsub) (mul_nonneg ht.le ha)
    _ ≤ _ := mark
    _ ≤ _ := by
      unfold F
      rw [integral_add ih' ih, integral_sub iY (integrable_const _),
        integral_const, probReal_univ, one_smul, integral_indicator_const A hm, smul_eq_mul]
      have htS : P.real T = P.real S := by simp [measureReal_def, T]
      rw [htS]
      linarith

/-- Uniform comparison of a power with the target when the mass loss is small. -/
theorem power_lower {p t V m : ℝ} (hp : 0 < p) (hp' : p < 1)
    (ht : 0 ≤ t) (ht' : t < 1) (hv : 0 < V) (hm : (1-t)*V ≤ m) :
    (1-t)*V^p ≤ m^p := by
  have h : 0 < 1-t := sub_pos.mpr ht'
  have h' : 1-t ≤ (1-t)^p := by
    simpa using Real.rpow_le_rpow_of_exponent_ge h (by linarith) hp'.le
  calc
    _ ≤ (1-t)^p * V^p := mul_le_mul_of_nonneg_right h' (by positivity)
    _ = ((1-t)*V)^p := (Real.mul_rpow h.le hv.le).symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hm hp.le

/-- An affine penalty for a large mass error gives a direct expectation bound. -/
theorem mean_lower {Y m : Ω → ℝ} {A t V : ℝ}
    (ht : 0 < t) (ht' : t < 1) (hv : 0 < V) (ha : 0 ≤ A)
    (iY : Integrable Y P) (hn : ∀ x, 0 ≤ Y x)
    (im : Integrable (fun x => |m x - V|) P)
    (dev : (∫ x, |m x - V| ∂P) ≤ t^2 * V)
    (lo : ∀ x, (1-t)*V ≤ m x → (1-t)^2 * A ≤ Y x) :
    ((1-t)^2-t)*A ≤ ∫ x, Y x ∂P := by
  let k := A / (t*V)
  have hk : 0 ≤ k := div_nonneg ha (by positivity)
  have he : k * (t*V) = A := div_mul_cancel₀ _ (by positivity)
  have point (x) : (1-t)^2 * A ≤ Y x + k * |m x - V| := by
    by_cases h : (1-t)*V ≤ m x
    · exact (lo x h).trans (le_add_of_nonneg_right (mul_nonneg hk (abs_nonneg _)))
    have hd : t*V ≤ |m x - V| := by linarith [neg_le_abs (m x - V)]
    have ht1 : (1-t)^2 ≤ 1 := by nlinarith
    exact (mul_le_of_le_one_left ha ht1).trans
      (le_add_of_nonneg_of_le (hn x) (he ▸ mul_le_mul_of_nonneg_left hd hk))
  have ic := im.const_mul k
  have cmp := integral_mono (integrable_const ((1-t)^2 * A)) (iY.add ic) point
  simp only [Pi.add_apply] at cmp
  rw [integral_const, probReal_univ, one_smul, integral_add iY ic,
    integral_const_mul] at cmp
  have kc : k * (t^2 * V) = t * A := by rw [← he]; ring
  linarith [mul_le_mul_of_nonneg_left dev hk]

end RoundDrops
