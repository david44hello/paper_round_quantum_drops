-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Charge

/-! # The energy bound for a group of particles in an arbitrary wave -/

@[expose] public section

open Set Filter MeasureTheory Topology
noncomputable section
namespace QuantumVDW.Slice

variable {d n m N : ℕ} {g : Gas d} {v : Pt d → ℝ} {R : ℝ}

theorem left_injective (e : Frame n m N) : Function.Injective (left e) :=
  e.injective.comp Sum.inl_injective

def splitSpins (g : Gas d) (e : Frame n m N) :
    Spins g.spin m × Fin (g.spin ^ n) ≃ Fin (g.spin ^ N) where
  toFun q := spin g e q.1 q.2
  invFun k := (((spinIndex g N).symm k) ∘ right e,
    spinIndex g n (((spinIndex g N).symm k) ∘ left e))
  left_inv := by
    rintro ⟨τ, k⟩
    simp only [spin, Equiv.symm_apply_apply]
    refine Prod.ext ?_ ?_
    · funext i
      simp
    · rw [show combine e ((spinIndex g n).symm k) τ ∘ left e =
        (spinIndex g n).symm k by funext i; simp]
      simp
  right_inv := by
    intro k
    simp [spin, combine_eta]

theorem frame_integral (e : Frame n m N) {f : Position d N → ℝ} (hf : Integrable f) :
    (∫ z, f z) = ∫ y : Position d m, ∫ x : Position d n, f (combine e x y) := by
  have hp := combine_preserves d e
  have hi := hp.integrable_comp_of_integrable hf
  have h := hp.integral_comp (split d e).symm.toHomeomorph.measurableEmbedding f
  rw [Measure.volume_eq_prod] at hi h
  change Integrable (fun p => f ((split d e).symm p)) (volume.prod volume) at hi
  rw [← h, integral_prod_symm _ hi]
  simp only [combine_split]

lemma frame_integrable (e : Frame n m N) {f : Position d N → ℝ} (hf : Integrable f) :
    Integrable (fun y : Position d m => ∫ x : Position d n, f (combine e x y)) := by
  have hi := (combine_preserves d e).integrable_comp_of_integrable hf
  rw [Measure.volume_eq_prod] at hi
  simpa only [Function.comp_apply,combine_split] using hi.integral_prod_right

lemma slice_charge_nonneg (hv : IsShortForce v R) (e : Frame n m N) (ψ : Sector g N)
    (hr : Restricts e g ψ) (τ : Spins g.spin m) :
    ∀ᵐ y : Position d m, 0 ≤ ∑ k, ∫ x : Position d n,
      charge g v ψ (left e) (spin g e τ k) (combine e x y) := by
  filter_upwards [exists_subsystem e ψ hr τ] with y hy
  obtain ⟨χ,hχ,hval,hgrad⟩ := hy
  have eqn (k : Fin (g.spin ^ n)) (x : Position d n) :
      charge g v ψ (left e) (spin g e τ k) (combine e x y) = charge g v χ id k x := by
    have hc : combine e x y ∘ left e = x := by funext i; simp
    simp only [charge, hval, hgrad, hc, val, grad, Function.comp_id, id_eq]
  simp_rw [eqn]
  exact charge_positive hv χ hχ

/-- The integral of the subsystem kinetic and internal interaction energies
is bounded below by the ground energy times the mass. No symmetry is needed
for the particles outside this subsystem. -/
theorem subsystem_energy (hv : IsShortForce v R) (e : Frame n m N)
    (ψ : Sector g N) (hr : Restricts e g ψ) :
    0 ≤ ∑ σ, ∫ z, charge g v ψ (left e) σ z := by
  have hi := charge_integrable hv ψ hr.1 (left_injective e)
  rw [← Equiv.sum_comp (splitSpins g e)
    (fun σ => ∫ z, charge g v ψ (left e) σ z), Fintype.sum_prod_type]
  refine Finset.sum_nonneg fun τ _ => ?_
  change 0 ≤ ∑ k, ∫ z, charge g v ψ (left e) (spin g e τ k) z
  simp_rw [fun σ => frame_integral e (hi σ)]
  rw [← integral_finsetSum _ (fun k _ => frame_integrable e (hi (spin g e τ k)))]
  exact integral_nonneg_of_ae (slice_charge_nonneg hv e ψ hr τ)

end QuantumVDW.Slice
