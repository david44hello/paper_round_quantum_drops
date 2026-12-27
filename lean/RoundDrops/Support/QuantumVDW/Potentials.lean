-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.WholeSpace
public import RoundDrops.Support.QuantumVDW.Inputs.Published

/-! # Short force and attraction at a fixed positive inverse range -/

@[expose] public section

open MeasureTheory Set Topology

namespace QuantumVDW

variable {d : ℕ} {g : Gas d} {v : Pt d → ℝ} {R : ℝ}

lemma IsShortForce.finiteRange (hv : IsShortForce v R) :
    ∃ B, Packing.FiniteRange v B R := by
  obtain ⟨B, hB⟩ := hv.bounded
  exact ⟨B, hB, hv.range⟩

lemma Gas.finite_potential (g : Gas d) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ R, IsShortForce (g.potential α γ) R := by
  obtain ⟨B, R, hv⟩ := Packing.finiteRange_potential g α hγ
  refine ⟨max 1 R, le_max_left _ _, ?_, ?_, ⟨B, hv.bounded⟩, fun x hx =>
    hv.range x ((le_max_right _ _).trans hx)⟩
  · intro x
    simp only [Gas.potential, g.short.even, smul_neg, g.long.even]
  · have h : Measurable fun x : Pt d => γ • x := by fun_prop
    exact g.short.measurable.sub (measurable_const.mul (g.long.measurable.comp h))

theorem admissible_of_join (h : Published.ThermalReference g)
    (join : SeparatedProduct g g.φ g.r) (trials : StrictTrials g) :
    Admissible g.reference (closePacking d) := by
  rcases g.temp_nonneg.eq_or_lt with hT | hT
  · obtain ⟨B, hv⟩ := g.short.finiteRange
    exact ground_admissible hv g.short.one_le hT.symm
      (Tiling.cube_copies (zero_le_one.trans g.short.one_le) join) trials
  · exact h hT

end QuantumVDW
