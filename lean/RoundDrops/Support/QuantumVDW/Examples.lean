-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Model
public import RoundDrops.Support.QuantumVDW.SquareWell

@[expose] public section

open MeasureTheory Set
noncomputable section

namespace QuantumVDW

variable {d : ℕ}

theorem empty_volume (d : ℕ) : volume (univ : Set (Position d 0)) = 1 := by
  rw [volume_pi]
  simp

def vacuum (g : Gas d) : Sector g 0 where
  val := fun _ _ => 1
  grad := fun _ _ _ _ => 0
  square := by
    intro σ
    let : IsFiniteMeasure (volume : Measure (Position d 0)) :=
      ⟨by rw [empty_volume]; simp⟩
    exact memLp_const _
  gradSquare := by intro σ i; exact Fin.elim0 i
  weak := by intro σ i; exact Fin.elim0 i

theorem vacuum_unit (g : Gas d) (D : Set (Pt d)) : g.normalized D (vacuum g) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Wave.mass, vacuum, integral_const, Measure.real, empty_volume]
    change Fintype.card (Fin (g.spin ^ 0)) = 1
    simp
  · intro σ
    exact Filter.Eventually.of_forall fun _ _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · intro π σ
    have : π = 1 := Subsingleton.elim _ _
    rw [this]
    cases h : g.statistics <;> simp [vacuum, Statistics.character]

theorem vacuum_energy (g : Gas d) (v : Pt d → ℝ) : g.energy v (vacuum g) = 0 := by
  simp [Gas.energy, Wave.kinetic, Wave.pair, interaction]

end QuantumVDW
