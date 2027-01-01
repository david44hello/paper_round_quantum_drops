-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Definitions

/-!
# Published profile hypotheses

Alberti and Bellettini, Part I, Theorems 2.4 and 3.3, and Part II,
Remark 1.6. The normal coordinate is reversed and the two pure phases
are written as 0 and ρ. Energies use the displacement integral.
-/

@[expose] public section
open QuantumVDW Set
open scoped ENNReal
noncomputable section
namespace RoundDrops.Published

variable {d : ℕ}

def homogeneous (M : Model d) (x : Pt d) : ℝ :=
  eucl x * (M.tension ((eucl x)⁻¹ • x)).toReal

structure Profiles (M : Model d) : Prop where
  optimum : ∀ e : Pt d, eucl e = 1 → ∃ g : ℝ → ℝ, M.profile g ∧ Antitone g ∧
    M.profileEnergy e g = M.tension e ∧ M.profileEnergy e g < ∞
  positive : ∃ a > 0, ∀ e : Pt d, eucl e = 1 → ENNReal.ofReal a ≤ M.tension e
  convex : ConvexOn ℝ univ (homogeneous M)

end RoundDrops.Published
