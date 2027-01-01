-- Copyright (C) Dave Goel 2026--now. See LICENSE and NOTICE for earlier material.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.Support.QuantumVDW.Box
public import RoundDrops.Support.QuantumVDW.Translate

/-!
# Published inputs

The paper cites Ruelle, *Statistical Mechanics: Rigorous Results* (1969),
for the thermodynamic theory and uses the Gibbs variational principle
in finite volume. `ThermalReference` below states the assumption on the thermal
reference energy. Identifying this formulation with the published
theory requires the finite-rank variational principle in the Dirichlet
form domain, including the spin and statistics sectors. That identification
has not been formally verified.

Local compactness is a separate input in the statement of the binding result.
-/

@[expose] public section
namespace QuantumVDW.Published

/-- The effective domain and normalization of the thermal free energy
are needed only for the reference potential. -/
def ThermalReference {d : ℕ} (g : Gas d) : Prop :=
  0 < g.T → Admissible g.reference (closePacking d)

open MeasureTheory Filter Topology

end QuantumVDW.Published
