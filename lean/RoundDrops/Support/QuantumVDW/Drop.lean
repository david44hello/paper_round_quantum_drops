-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Potentials

/-! # Reduction of the droplet bounds and cluster conclusion

We isolate the two volume estimates and the spectral argument from
the arithmetic of particle numbers.
-/

@[expose] public section

open Set Filter Topology
namespace QuantumVDW

variable {d : ℕ} {g : Gas d} {α : ℝ}

def SpectralBinding (g : Gas d) (α : ℝ) : Prop :=
  ∀ γ > 0, ∀ n : ℕ, 1 < n → StrictSplit (g.E α γ) n → g.boundCluster (g.potential α γ) n

end QuantumVDW
