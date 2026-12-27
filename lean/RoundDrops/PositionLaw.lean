-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.Localization

/-!
# Drawing a bounded configuration with independent auxiliary randomness

A configuration off the full-measure set of separated points in the
box is replaced by one fixed good configuration. The resulting law
agrees on arbitrary sets, including possibly nonmeasurable events.
-/

@[expose] public section
open MeasureTheory Set Filter QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d n : ℕ} {M : Model d} {R : ℝ} {ψ : Sector M.gas n}

theorem good_ae (hp : M.gas.normalized {x | ∀ j, |x j| < R} ψ) :
    ∀ᵐ x ∂waveLaw ψ, good R x := by
  unfold waveLaw
  apply (ae_withDensity_iff' (Finset.aemeasurable_fun_sum _ fun σ _ =>
    (Packing.integrable_norm_sq ψ σ).aestronglyMeasurable.aemeasurable.ennreal_ofReal)).mpr
  filter_upwards [ae_all_iff.mpr hp.2.1] with x hx hn
  by_contra h
  apply hn
  refine Finset.sum_eq_zero ?_
  intro σ _
  have h₀ : ψ.val σ x = 0 := by_contra fun hh => h (hx σ hh)
  simp [h₀]

theorem draw_good (hp : M.gas.normalized {x | ∀ j, |x j| < R} ψ) (x : Position d n) :
    good R (draw hp x) := by
  let _ := wave_probability hp.1
  unfold draw
  split
  · assumption
  · exact Classical.epsilon_spec (good_ae hp).exists

theorem draw_law (hp : M.gas.normalized {x | ∀ j, |x j| < R} ψ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Set (Position d n)) :
    waveLaw ψ A = ((waveLaw ψ).prod P) ((fun p => draw hp p.1) ⁻¹' A) := by
  have h : draw hp ⁻¹' A =ᵐ[waveLaw ψ] A := by
    filter_upwards [good_ae hp] with x hx
    simp [draw, hx]
  rw [show (fun p : Position d n × Ω => draw hp p.1) ⁻¹' A = (draw hp ⁻¹' A) ×ˢ univ by
    ext p; simp, Measure.prod_prod, measure_univ, mul_one, measure_congr h]

theorem draw_bound (hp : M.gas.normalized {x | ∀ j, |x j| < R} ψ)
    (hR : 0 < R) (x : Position d n) (i : Fin n) : ‖draw hp x i‖ ≤ R :=
  (pi_norm_le_iff_of_nonneg hR.le).mpr fun j => by
    rw [Real.norm_eq_abs]
    exact ((draw_good hp x).2 i j).le

end RoundDrops.Model
