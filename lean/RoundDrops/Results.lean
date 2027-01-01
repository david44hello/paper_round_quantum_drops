-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Shape
public import RoundDrops.Boundary
public import RoundDrops.Cut
public import RoundDrops.Collect
public import RoundDrops.Partition
public import RoundDrops.BoxReduction
public import RoundDrops.Filling

/-!
# Implications for the three main results

The deterministic density estimates, the bounded quantum comparison
and the trial estimates are intermediate assertions from this paper.
They remain explicit inputs here.
-/

@[expose] public section

open RoundDrops.Published
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

theorem surface_reduction (model : M.Conditions) (profiles : Profiles M)
    (coarse : Coarse M) (lower : M.DensityLower)
    (comparison : M.ClusterComparison) (trials : M.TrialEstimates) :
    M.Surface :=
  let hp := coefficient_of_bounds model (tension_bounds profiles)
  surface_of_bounds (lower_of_comparison hp lower (comparison_of_cluster comparison))
    (upper_of_trials model coarse hp trials)

theorem shape_reduction (model : M.Conditions) (profiles : Profiles M)
    (coarse : Coarse M) (lower : M.DensityLower) (shape : M.DensityShape)
    (comparison : M.ClusterComparison) (trials : M.TrialEstimates) :
    M.Shape :=
  shape_of_comparison model profiles comparison (average_stability model profiles)
    (random_shape model profiles lower shape)
    (upper_of_trials model coarse (coefficient_of_bounds model (tension_bounds profiles)) trials)

theorem cluster_reduction (model : M.Conditions) (profiles : Profiles M)
    (coarse : Coarse M) (rellich : QuantumVDW.Published.Rellich)
    (lower : M.DensityLower) (comparison : M.ClusterComparison) (trials : M.TrialEstimates) :
    M.Cluster :=
  cluster_of_surface coarse rellich (surface_reduction model profiles coarse lower comparison trials)

/-- The deterministic large-mass proposition, including stability,
from one-piece compactness and quantitative isoperimetry. -/
theorem density_proposition (model : M.Conditions) (profiles : Profiles M)
    {P : Set (QuantumVDW.Pt d) → ENNReal} (compact : M.PieceLimit P) (fmp : M.WulffEstimate P) :
    M.DensityLower ∧ M.DensityShape :=
  density_of_normalized model (normalized_density model profiles compact fmp
    (small_pieces model) (partition_estimate model))

/-- The three conclusions with the supporting estimates stated separately. -/
theorem from_piece_estimates (model : M.Conditions) (profiles : Profiles M)
    (coarse : Coarse M) (rellich : QuantumVDW.Published.Rellich)
    {P : Set (QuantumVDW.Pt d) → ENNReal} (compact : M.PieceLimit P) (fmp : M.WulffEstimate P)
    (comparison : M.ClusterComparison) (trials : M.TrialEstimates) :
    M.Surface ∧ M.Shape ∧ M.Cluster := by
  have norm := normalized_density model profiles compact fmp (small_pieces model) (partition_estimate model)
  obtain ⟨lo, sh⟩ := density_of_normalized model norm
  have energy := surface_reduction model profiles coarse lo comparison trials
  exact ⟨energy, shape_reduction model profiles coarse lo sh comparison trials,
    cluster_of_surface coarse rellich energy⟩

/-- Combined reduction with the finite-volume construction shown separately.
In particular, the continuum energy of the unwrapped configuration and
the error due to the observation window are consequences. -/
theorem from_boxes (model : M.Conditions) (profiles : Profiles M)
    (coarse : Coarse M) (rellich : QuantumVDW.Published.Rellich)
    {P : Set (QuantumVDW.Pt d) → ENNReal} (compact : M.PieceLimit P) (fmp : M.WulffEstimate P)
    (boxes : M.BoxConstruction) (trials : M.TrialEstimates) :
    M.Surface ∧ M.Shape ∧ M.Cluster :=
  from_piece_estimates model profiles coarse rellich compact fmp
    (cluster_of_grid model (grid_of_boxes model coarse boxes)) trials

/-- The two quantum constructions suffice once the trials have the
stated layer geometry, energy and mass. -/
theorem from_constructions (model : M.Conditions) (profiles : Profiles M)
    (coarse : Coarse M) (rellich : QuantumVDW.Published.Rellich)
    {P : Set (QuantumVDW.Pt d) → ENNReal} (compact : M.PieceLimit P) (fmp : M.WulffEstimate P)
    (boxes : M.BoxConstruction) (layer : M.TrialDensities) (fill : M.FillConstruction) :
    M.Surface ∧ M.Shape ∧ M.Cluster :=
  from_boxes model profiles coarse rellich compact fmp boxes
    (trials_of_filling model (kappa_pos profiles) layer fill)

end RoundDrops.Model
