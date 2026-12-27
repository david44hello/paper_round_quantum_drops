-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Localization

/-!
# Normalized pieces of a localized wave

The piece `w z * ψ` has the mass `P z`. These masses are the probabilities of the outcomes `z`. If every `w z` is
symmetric in the particles, then the normalized piece is again a normalized wave of the gas in the same domain. The
mean energy of the normalized pieces is the energy of `ψ` plus `K` times the localization cost. A piece of the mass
zero has the kinetic energy zero, so no piece has to be excluded.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section

namespace QuantumVDW.Localization

open Truncate

variable {d n m : ℕ} {Z : Type*} [Fintype Z]

/-! ## Waves of mass zero -/

lemma mass_nonneg (ψ : Wave d n m) : 0 ≤ ψ.mass :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

lemma val_ae_zero {ψ : Wave d n m} (h : ψ.mass = 0) (σ : Fin m) : ∀ᵐ x ∂volume, ψ.val σ x = 0 := by
  have h1 : ∫ x, ‖ψ.val σ x‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => integral_nonneg fun _ => by positivity).1 h σ (Finset.mem_univ σ)
  have h2 := (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) (Packing.integrable_norm_sq ψ σ)).1 h1
  filter_upwards [h2] with x hx
  simpa using hx

/-! ## Normalization -/

/-- The wave divided by the square root of its mass. -/
def normalize (ψ : Wave d n m) : Wave d n m := scale (Real.sqrt ψ.mass)⁻¹ ψ

lemma mass_normalize {ψ : Wave d n m} (h : 0 < ψ.mass) : (normalize ψ).mass = 1 := by
  rw [normalize, mass_scale, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

variable {w : Z → Position d n → ℝ} {C D : ℝ}

/-! ## Integrability of the potential energy -/

lemma measurable_interaction {v : Pt d → ℝ} (hv : Measurable v) :
    Measurable (interaction v : Position d n → ℝ) := by
  unfold interaction
  refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
  by_cases hij : i < j
  · simp only [hij, ite_true]
    exact hv.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
  · simp only [hij, ite_false]
    exact measurable_const

/-- The hypothesis of `sum_energy` holds for every measurable force of finite range on hard core configurations. -/
theorem pairIntegrable_of_finiteRange {v : Pt d → ℝ} {B R : ℝ} (hv : Packing.FiniteRange v B R) (hm : Measurable v)
    (ψ : Wave d n m) (hψ : ∀ σ, ∀ᵐ x ∂volume, ψ.val σ x ≠ 0 → separated x) : PairIntegrable ψ v := by
  intro σ
  refine ((Packing.integrable_norm_sq ψ σ).const_mul (Packing.siteBound d B R * n)).mono'
    ((measurable_interaction hm).aestronglyMeasurable.mul (Packing.integrable_norm_sq ψ σ).1) ?_
  filter_upwards [hψ σ] with x hx
  by_cases h0 : ψ.val σ x = 0
  · simp [h0]
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖ψ.val σ x‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right (Packing.abs_interaction_le hv (hx h0)) (by positivity)

end QuantumVDW.Localization
