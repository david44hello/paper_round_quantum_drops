-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Upper
public import RoundDrops.Compact
public import RoundDrops.WulffEstimate

/-!
# Surface asymptotics, shape, and bound clusters

Theorem numbers follow version 1. The hypotheses on the gas are in
`Model.Conditions`. The named inputs describe the continuum theorems,
the companion paper's thermodynamic and block estimates, and local
compactness for the internal Hamiltonian.
-/

@[expose] public section
open QuantumVDW RoundDrops.Published
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

theorem all_results (model : M.Conditions)
    (profiles : ProfileTheorems d) (compact : CubeLimit d) (wulff : QuantitativeWulff d)
    (coarse : Coarse M) (dilute : Dilute M) (partition : TranslatedPartition M)
    (canonical : CanonicalLimit M) (ground : GroundProjections M)
    (rellich : QuantumVDW.Published.Rellich) :
    M.Surface ∧ M.Shape ∧ M.Cluster :=
  let ab := normalized_profiles model profiles
  from_continuum model ab coarse dilute partition canonical ground rellich
    (compact_piece model ab compact) (quantitative model ab wulff)

/-- Theorem 1.1 given the model conditions, profile, cube limit, quantitative Wulff,
coarse, dilute, translated partition, canonical and ground projection inputs. For
each ε > 0 there are γ₀,V₀ > 0 giving both bounds for 0 < γ ≤ γ₀ and γᵈN ≥ V₀. -/
theorem theorem_1_1 (model : M.Conditions)
    (profiles : ProfileTheorems d) (compact : CubeLimit d) (wulff : QuantitativeWulff d)
    (coarse : Coarse M) (dilute : Dilute M) (partition : TranslatedPartition M)
    (canonical : CanonicalLimit M) (ground : GroundProjections M) : M.Surface :=
  let ab := normalized_profiles model profiles
  surface_of_bounds (surface_lower model ab coarse dilute partition
    (compact_piece model ab compact) (quantitative model ab wulff))
    (surface_upper model ab coarse canonical ground)

/-- Theorem 1.2 given the inputs of Theorem 1.1. For each h,η > 0 choose ε,γ₀,V₀ > 0.
For 0 < γ ≤ γ₀ and γᵈN ≥ V₀ the shape estimate applies to states with convergent
mean energy at most E(N) + ε N^((d−1)/d)/γ. For radial attraction every drop
with V > 0 is a Euclidean ball. -/
theorem theorem_1_2 (model : M.Conditions)
    (profiles : ProfileTheorems d) (compact : CubeLimit d) (wulff : QuantitativeWulff d)
    (coarse : Coarse M) (dilute : Dilute M) (partition : TranslatedPartition M)
    (canonical : CanonicalLimit M) (ground : GroundProjections M) : M.Shape := by
  have ab := normalized_profiles model profiles
  obtain ⟨lo,sh⟩ := density_proposition model ab (compact_piece model ab compact)
    (quantitative model ab wulff)
  exact shape_of_comparison model ab (comparison_from_partition model coarse dilute partition)
    (average_stability model ab) (random_shape model ab lo sh)
    (surface_upper model ab coarse canonical ground)

/-- Corollary 1.3 given the inputs of Theorem 1.1 and local Rellich compactness.
For 0 < η < 1/2, sufficiently small γ > 0 and sufficiently large γᵈN, every split
with both parts at least ηN has positive surface-scale cost. Some k in [(1−η)N,N]
has strict binding against all nontrivial splits and attained internal ground energy. -/
theorem corollary_1_3 (model : M.Conditions)
    (profiles : ProfileTheorems d) (compact : CubeLimit d) (wulff : QuantitativeWulff d)
    (coarse : Coarse M) (dilute : Dilute M) (partition : TranslatedPartition M)
    (canonical : CanonicalLimit M) (ground : GroundProjections M)
    (rellich : QuantumVDW.Published.Rellich) : M.Cluster :=
  cluster_of_surface coarse rellich
    (theorem_1_1 model profiles compact wulff coarse dilute partition canonical ground)

end RoundDrops.Model
