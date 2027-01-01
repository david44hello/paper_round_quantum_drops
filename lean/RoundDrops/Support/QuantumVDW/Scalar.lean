-- Copyright (C) Dave Goel 2026--now. See LICENSE and NOTICE for earlier material.
module

public import RoundDrops.RegistryDefinitions

@[expose] public section

open _root_.MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace QuantumVDW

/-- Convexity inequality for an extended-real function. `Admissible.ne_bot` separately excludes negative infinity. -/
def ConvexFn (F : ℝ → EReal) : Prop :=
  ∀ x y s t : ℝ, 0 ≤ s → 0 ≤ t → s + t = 1 → F (s * x + t * y) ≤ (s : EReal) * F x + (t : EReal) * F y

/-- What is used of the free energy `a`. -/
structure Admissible (a : ℝ → EReal) (R : ℝ) : Prop where
  pos : 0 < R
  zero : a 0 = 0
  ne_bot : ∀ ρ, a ρ ≠ ⊥
  convex : ConvexFn a
  lsc : LowerSemicontinuous a
  top_left : ∀ ρ < 0, a ρ = ⊤
  top_right : ∀ ρ > R, a ρ = ⊤
  finite : ∀ ρ, 0 ≤ ρ → ρ < R → a ρ < ⊤

end QuantumVDW
