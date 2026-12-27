-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.InternalForm
public import RoundDrops.Support.QuantumVDW.Results

/-!
# The absolute lower bound from the internal form
Integrating over mean positions produces normalized internal trials approaching the absolute infimum.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Center

variable {d n : ℕ} {g : Gas d} {v : Pt d → ℝ} {R : ℝ}

lemma slice_integral {f : Position d (n+1) → ℝ} (hf : Integrable f) :
    Integrable (fun q => ∫ y, f (assemble y q)) ∧
    (∀ᵐ q, Integrable fun y => f (assemble y q)) ∧
    (∫ x, f x) = ∫ q, ∫ y, f (assemble y q) := by
  have hp := inv_preserves d n
  have hi := hp.integrable_comp_of_integrable hf
  have h := hp.integral_comp (coords d n).symm.toHomeomorph.measurableEmbedding f
  rw [Measure.volume_eq_prod] at hi h
  refine ⟨hi.integral_prod_right, hi.prod_left_ae, ?_⟩
  exact h.symm.trans (integral_prod_symm _ hi)

theorem lower_by_slicing (hv : IsShortForce v R) {e : ℝ}
    (h : ∀ χ : Internal g n, g.internalUnit χ → e ≤ g.internalEnergy v χ)
    {ψ : Sector g (n+1)} (hp : Slice.Physical g ψ) :
    e * ψ.mass ≤ g.energy v ψ := by
  let E := g.bottom v (n+1)
  let a := fun (σ : Fin (g.spin ^ (n+1))) x =>
    Slice.charge g v ψ id σ x + (E-e) * ‖ψ.val σ x‖ ^ 2
  have hi (σ) := Slice.charge_integrable hv ψ hp.1 (Function.injective_id) σ
  have hj (σ) := (Packing.integrable_norm_sq ψ σ).const_mul (E-e)
  have ha (σ) : Integrable (a σ) := (hi σ).add (hj σ)
  have heq : (∑ σ, ∫ x, a σ x) = g.energy v ψ - e * ψ.mass := by
    simp only [a, integral_add (hi _) (hj _), integral_const_mul, Finset.sum_add_distrib,
      Slice.charge_total hv ψ hp, ← Finset.mul_sum]
    unfold Wave.mass E
    ring
  rw [← sub_nonneg, ← heq]
  simp_rw [fun σ => (slice_integral (ha σ)).2.2]
  rw [← integral_finsetSum _ (fun σ _ => (slice_integral (ha σ)).1)]
  refine integral_nonneg_of_ae ?_
  filter_upwards [exists_slice hp, ae_all_iff.mpr fun σ => (slice_integral (ha σ)).2.1]
    with q hq hint
  obtain ⟨χ,hχ,hf,hk⟩ := hq
  have h0 := sub_nonneg.mpr (homogeneous v e h χ hχ)
  rw [← defect_total hv hχ] at h0
  refine h0.trans (Finset.sum_le_sum fun σ _ =>
    integral_mono (defect_int hv hχ σ e) (hint σ) fun y => ?_)
  have he := mul_le_mul_of_nonneg_left (gradCost_le ψ σ (assemble y q)) g.kinetic_pos.le
  have he' : interaction v (anchored y) = interaction v (assemble y q) := by
    simpa only [relative_assemble] using pair_relative v (assemble y q)
  simp only [a, Slice.charge, defect, cost, E, hf, hk, he', Function.comp_id, id_eq]
  linarith

/-- An arbitrarily good internal trial, without assuming a bound state. -/
theorem internal_trial (g : Gas d) (hv : IsShortForce v R) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : Internal g n, g.internalUnit χ ∧ g.internalEnergy v χ < g.bottom v (n+1) + ε := by
  obtain ⟨ζ,hζ⟩ := line_trial (strict_trials g) (n+1)
  have hn : {e | ∃ ψ : Sector g (n+1), g.normalized univ ψ ∧ e = g.energy v ψ}.Nonempty :=
    ⟨_,ζ,hζ,rfl⟩
  obtain ⟨_,⟨ψ,hψ,rfl⟩,he⟩ := exists_lt_of_csInf_lt hn
    (lt_add_of_pos_right (g.bottom v (n+1)) hε)
  by_contra! h
  have hp : Slice.Physical g ψ :=
    ⟨fun σ => by filter_upwards [hψ.2.1 σ] with x hx hne; exact (hx hne).1, hψ.2.2⟩
  have hh := lower_by_slicing hv h hp
  rw [hψ.1,mul_one] at hh
  exact he.not_ge hh

end QuantumVDW.Center
