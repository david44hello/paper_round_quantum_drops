-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.Support.QuantumVDW.Relative

/-!
# Surface energy, shape, and binding
Version 1. The interaction is evaluated in displacement coordinates. Integrating
over the displacement before projecting onto the normal gives the profile
energy without choosing a version of the planar marginal. Nonnegative integrals
may be infinite. The gas includes both spin statistics and the hard core.
-/

@[expose] public section

open MeasureTheory Filter Topology Set QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops

variable {d n : ℕ}

namespace Model

variable (M : Model d)

def admissible (v : Pt d → ℝ) : Prop :=
  Measurable v ∧ (∀ x, v x ∈ Icc 0 M.ρ) ∧ Integrable v

def functional (v : Pt d → ℝ) : ℝ≥0∞ :=
  (∫⁻ x, (M.W (v x)).toENNReal) +
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (M.J (x-y) * (v x - v y) ^ 2)) / 4

end Model
end RoundDrops
