-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.Support.QuantumVDW.Scalar

/-!
# The gas and its quadratic form

Wave functions have one component for each spin configuration. Each partial
derivative is represented by an L² function satisfying integration by parts
against compactly supported smooth test functions. All boundary conditions
below are imposed on the zero extension to the full Euclidean space.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal ComplexConjugate ContDiff

noncomputable section

namespace QuantumVDW

variable {d n m : ℕ}

def Gas.p (g : Gas d) (α γ : ℝ) := g.pressure (g.potential α γ)

end QuantumVDW
