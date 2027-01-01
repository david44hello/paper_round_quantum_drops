-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.Definitions
public import RoundDrops.Support.QuantumVDW.Results

/-!
# Position probabilities of normalized states

A pure wave function is a mixture with one nonzero weight. The law is
normalized by the square integral summed over every spin configuration.
-/

@[expose] public section
open MeasureTheory Set QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d n m : ℕ} {M : Model d}

theorem waveLaw_univ (ψ : Wave d n m) : waveLaw ψ univ = ENNReal.ofReal ψ.mass := by
  rw [waveLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  unfold Wave.mass
  rw [ENNReal.ofReal_sum_of_nonneg (fun σ _ => integral_nonneg (fun x => sq_nonneg _))]
  rw [lintegral_finsetSum' _ (fun σ _ => (Packing.integrable_norm_sq ψ σ).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
  exact Finset.sum_congr rfl fun σ _ =>
    (ofReal_integral_eq_lintegral_ofReal (Packing.integrable_norm_sq ψ σ)
      (Filter.Eventually.of_forall (fun x => sq_nonneg _))).symm

theorem State.prob (S : M.State n) : IsProbabilityMeasure S.law := by
  constructor
  change Measure.sum (fun i => ENNReal.ofReal (S.weight i) • waveLaw (S.ψ i)) univ = 1
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, waveLaw_univ, (S.unit _).1,
    ENNReal.ofReal_one, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg S.nonneg S.trace.summable, S.trace.tsum_eq, ENNReal.ofReal_one]

def pure (ψ : Sector M.gas n) (hψ : M.gas.normalized univ ψ) : M.State n where
  ψ := fun _ => ψ
  weight := fun i => if i = 0 then 1 else 0
  nonneg := by intro i; split <;> norm_num
  trace := by simpa using (hasSum_ite_eq (0 : ℕ) (1:ℝ))
  unit := fun _ => hψ

theorem pure_law (ψ : Sector M.gas n) (hψ : M.gas.normalized univ ψ) :
    (pure (M := M) ψ hψ).law = waveLaw ψ := by
  ext s hs
  unfold State.law
  rw [Measure.sum_apply _ hs, tsum_eq_single (0:ℕ)]
  · simp [pure, waveLaw]
  · intro i hi
    simp [pure, hi]

theorem pure_energy (ψ : Sector M.gas n) (hψ : M.gas.normalized univ ψ) (γ : ℝ) :
    (pure (M := M) ψ hψ).hasEnergy γ (M.gas.energy (M.gas.potential M.α γ) ψ) := by
  simpa [State.hasEnergy, pure, ite_mul] using
    (hasSum_ite_eq (0 : ℕ) (M.gas.energy (M.gas.potential M.α γ) ψ))

/-- For any allowed particle number and positive inverse range the
quantification over states near the infimum has a normalized witness. -/
theorem near_ground_exists (M : Model d) (n : ℕ) {γ δ : ℝ} (hg : 0 < γ) (hd : 0 < δ) :
    ∃ S : M.State n, IsProbabilityMeasure S.law ∧
      ∃ t : ℝ, S.hasEnergy γ t ∧ M.E γ n ≤ t ∧ t < M.E γ n + δ := by
  obtain ⟨_, hf⟩ := M.gas.finite_potential M.α hg
  obtain ⟨_, hv⟩ := hf.finiteRange
  obtain ⟨L, _, ψ, hψ, he⟩ :=
    cube_core (strict_trials M.gas) (bounded_approximation M.gas hf) n δ hd
  have hunit := normalized_mono hψ (subset_univ _)
  exact ⟨pure (M := M) ψ hunit, State.prob _, _, pure_energy ψ hunit γ, bottom_le_energy hv hψ, he⟩

end RoundDrops.Model
