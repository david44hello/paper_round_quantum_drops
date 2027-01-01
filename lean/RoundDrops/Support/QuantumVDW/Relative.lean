-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.Support.QuantumVDW.Model

/-!
# Removing the center of mass

For n + 1 particles put yᵢ = xᵢ - x₀ for i > 0. The derivative with respect
to x₀ is minus the sum of the derivatives with respect to yᵢ after removing
the common translation. The relative kinetic energy thus includes a second
square in addition to the ordinary gradient norm.
-/

@[expose] public section

open MeasureTheory Set
noncomputable section

namespace QuantumVDW

variable {d n : ℕ}

theorem relative_anchored (y : Position d n) : relative (anchored y) = y := by
  funext i
  simp [relative, anchored]

theorem relative_translation (x : Position d (n + 1)) (u : Pt d) :
    relative (fun i => x i + u) = relative x := by
  funext i
  simp [relative]

theorem anchored_relative (x : Position d (n + 1)) (i : Fin (n + 1)) :
    anchored (relative x) i = x i - x 0 := by
  cases i using Fin.cases <;> simp [anchored, relative]

theorem pair_relative (v : Pt d → ℝ) (x : Position d (n + 1)) :
    interaction v (anchored (relative x)) = interaction v x := by
  simp [interaction, anchored_relative]

end QuantumVDW
