-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.Support.QuantumVDW.Box
public import RoundDrops.Support.QuantumVDW.Translate

/-!
# Published inputs

The paper cites Ruelle, *Statistical Mechanics: Rigorous Results* (1969),
for the thermodynamic theory and uses the Gibbs variational principle
in finite volume. The two propositions below specify the inputs in this
project's convention. Identifying this formulation with the published
theory requires the finite-rank variational principle in the Dirichlet
form domain, including the spin and statistics sectors. That identification
has not been formally verified.

These are propositions to be supplied to theorems that use them.
We also specify the spectral conventions for partial traces and local compactness.
-/

@[expose] public section
namespace QuantumVDW.Published

/-- The effective domain and normalization of the thermal free energy
are needed only for the reference potential. -/
def ThermalReference {d : ℕ} (g : Gas d) : Prop :=
  0 < g.T → Admissible g.reference (closePacking d)

open MeasureTheory Filter Topology

end QuantumVDW.Published
