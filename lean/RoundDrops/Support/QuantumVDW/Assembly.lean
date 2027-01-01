-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Potentials
public import RoundDrops.Support.QuantumVDW.Tensor
public import RoundDrops.Support.QuantumVDW.Truncate
public import RoundDrops.Support.QuantumVDW.Scalar
public import RoundDrops.RegistryDefinitions
public import RoundDrops.Support.QuantumVDW.Relative

/-! # Application to the actual gas -/

@[expose] public section

open Set Filter Topology
namespace QuantumVDW

variable {d : ℕ} {g : Gas d} {v : Pt d → ℝ} {R : ℝ}

/-- Tensor products on separated regions, with the chosen spin and statistics. -/
theorem join_waves (g : Gas d) (hv : IsShortForce v R) : SeparatedProduct g v R :=
  fun _ _ _ _ _ _ hsep _ _ hψ hχ => Tensor.exists_product hv hsep hψ hχ

theorem bounded_approximation (g : Gas d) (hv : IsShortForce v R) : BoundedApproximation g v := by
  obtain ⟨B, hB⟩ := hv.finiteRange
  exact fun _ => Truncate.exists_bounded_wave g hB

theorem gas_subadditive (ht : StrictTrials g) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Subadditive (g.E α γ) := by
  obtain ⟨R, hv⟩ := g.finite_potential α hγ
  obtain ⟨B, hB⟩ := hv.finiteRange
  exact subadditive_bottom hB (join_waves g hv) (cube_core ht (bounded_approximation g hv))

theorem vacuum_edge (ht : StrictTrials g) (hT : g.T = 0) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    g.p α γ x = 0 ↔ ∀ n : ℕ, x * n ≤ g.E α γ n := by
  obtain ⟨R, hv⟩ := g.finite_potential α hγ
  obtain ⟨B, hB⟩ := hv.finiteRange
  exact (edge_law hB hv.one_le hT ht (join_waves g hv) (bounded_approximation g hv)).2 x

theorem reference_domain (ht : StrictTrials g) (th : Published.ThermalReference g) :
    Admissible g.reference (closePacking d) :=
  admissible_of_join th (join_waves g g.short) ht

end QuantumVDW
