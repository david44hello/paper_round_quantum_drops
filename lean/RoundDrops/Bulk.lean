-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Absorb

/-!
# Concentration in the bulk at positive pressure

The estimates are uniform in the block count once the pressure is
fixed. The point at which the pressure becomes positive can depend
on the strength and the inverse range.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace RoundDrops

theorem complement_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Set Ω} (ha : MeasurableSet A)
    {f : Ω → ℝ} (hf : Integrable f P) {q C : ℝ} (hq : 0 ≤ q)
    (inside : (∫ x in A, f x ∂P) ≤ q * P.real A)
    (outside : ∀ᵐ x ∂P, f x ≤ C) :
    (∫ x, f x ∂P) ≤ q + C*(1-P.real A) := by
  have h₁ : P.real A ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have h₂ := integral_mono_ae (hf.restrict (s := Aᶜ)) (integrable_const C)
    (ae_restrict_of_ae outside)
  rw [setIntegral_const, smul_eq_mul, measureReal_compl ha, probReal_univ] at h₂
  rw [← integral_add_compl ha hf]
  linarith [mul_le_of_le_one_right hq h₁]

theorem bulk_dense {p r u θ F : ℕ → ℝ} {P ε : ℝ}
    (hP : 0 < P) (he : ε ≤ 1/2)
    (hp : Tendsto p atTop (𝓝 P)) (hr : Tendsto r atTop (𝓝 0))
    (ht : ∀ᶠ n in atTop, θ n ≤ 1)
    (hU : ∀ᶠ n in atTop, u n ≤ 1) (hr' : ∀ᶠ n in atTop, 0 ≤ r n)
    (hf : ∀ᶠ n in atTop, 0 ≤ F n)
    (cost : ∀ᶠ n in atTop, (1-2*ε)*F n - r n*u n ≤ -p n + θ n*p n) :
    Tendsto θ atTop (𝓝 1) := by
  refine Cut.dense_limit hP hp hr ht ?_
  filter_upwards [hU, hr', hf, cost] with n hu hnn hfn hc
  linarith [mul_le_of_le_one_right hnn hu,
    mul_nonneg (show 0 ≤ 1-2*ε by linarith) hfn]

theorem bulk_second_moment {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (A : ∀ n, Set (Ω n)) (hA : ∀ n, MeasurableSet (A n))
    (f : ∀ n, Ω n → ℝ) {ρ C q : ℝ} (hq : 0 < q)
    (hi : ∀ n, Integrable (fun x => (f n x-ρ)^2) (P n))
    (ht : Tendsto (fun n => (P n).real (A n)) atTop (𝓝 1))
    (h₁ : ∀ᶠ n in atTop, (∫ x in A n, (f n x-ρ)^2 ∂P n) ≤ q/2 * (P n).real (A n))
    (h₂ : ∀ n, ∀ᵐ x ∂P n, (f n x-ρ)^2 ≤ C) :
    ∀ᶠ n in atTop, (∫ x, (f n x-ρ)^2 ∂P n) ≤ q := by
  apply Cut.bulk_variance (C := C) hq ht
  filter_upwards [h₁] with n hn
  exact complement_variance (hA n) (hi n) (half_pos hq).le hn (h₂ n)

theorem mean_deviation_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {ρ t : ℝ}
    (ht : 0 < t) (hi : Integrable f P) (hi' : Integrable (fun x => (f x-ρ)^2) P)
    (small : (∫ x, (f x-ρ)^2 ∂P) ≤ t^2) :
    (∫ x, |f x-ρ| ∂P) ≤ t := by
  have habs : Integrable (fun x => |f x-ρ|) P := (hi.sub (integrable_const _)).abs
  have h (x) : (2*t)*|f x-ρ| ≤ (f x-ρ)^2 + t^2 := by
    nlinarith [sq_nonneg (|f x-ρ|-t), sq_abs (f x-ρ)]
  have cmp := integral_mono (habs.const_mul (2*t)) (hi'.add (integrable_const (t^2))) h
  simp only [Pi.add_apply] at cmp
  rw [integral_const_mul, integral_add hi' (integrable_const _), integral_const,
    probReal_univ, one_smul] at cmp
  exact le_of_mul_le_mul_left (by nlinarith) (by positivity : 0 < 2*t)

end RoundDrops
