-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Results
public import RoundDrops.Translated

/-!
# The lower surface bound and the role of the upper bound
-/

@[expose] public section
open QuantumVDW RoundDrops.Published
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

theorem comparison_from_partition (model : M.Conditions)
    (coarse : Coarse M) (dilute : Dilute M) (partition : TranslatedPartition M) :
    M.ClusterComparison :=
  cluster_of_grid model (grid_of_boxes model coarse (boxes_from_partition model dilute partition))

theorem surface_lower (model : M.Conditions) (profiles : Profiles M)
    (coarse : Coarse M) (dilute : Dilute M) (partition : TranslatedPartition M)
    {P : Set (Pt d) → ENNReal} (compact : M.PieceLimit P) (fmp : M.WulffEstimate P) :
    M.Lower :=
  lower_of_comparison (coefficient_of_bounds model (tension_bounds profiles))
    (density_proposition model profiles compact fmp).1
    (comparison_of_cluster (comparison_from_partition model coarse dilute partition))

theorem from_upper (model : M.Conditions) (profiles : Profiles M)
    (coarse : Coarse M) (dilute : Dilute M) (partition : TranslatedPartition M)
    (rellich : QuantumVDW.Published.Rellich)
    {P : Set (Pt d) → ENNReal} (compact : M.PieceLimit P) (fmp : M.WulffEstimate P)
    (upper : M.Upper) :
    M.Surface ∧ M.Shape ∧ M.Cluster := by
  have surface := surface_of_bounds (surface_lower model profiles coarse dilute partition compact fmp) upper
  obtain ⟨lo,sh⟩ := density_proposition model profiles compact fmp
  exact ⟨surface,
    shape_of_comparison model profiles (comparison_from_partition model coarse dilute partition)
      (average_stability model profiles) (random_shape model profiles lo sh) upper,
    cluster_of_surface coarse rellich surface⟩

end RoundDrops.Model
