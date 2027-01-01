-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Examples

/-! # Finite-rank trials and the pressure in a cube -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section

namespace QuantumVDW

variable {d n : ℕ} {g : Gas d} {L : ℝ} {v : Pt d → ℝ}

/-- A single eigenvector of the trial density matrix with weight one. -/
def pureTrial {ψ : Sector g n} (hψ : g.normalized (cube d L) ψ) : Mixture g L where
  cutoff := n
  family := Fin.lastCases (motive := fun i : Fin (n + 1) => Finset (Sector g i.val))
    {ψ} (fun _ => ∅)
  weight := fun _ _ => 1
  nonneg := fun _ _ _ => zero_le_one
  trace := by simp [Fin.sum_univ_castSucc]
  vectors := by
    intro i
    cases i using Fin.lastCases
    · simpa using hψ
    · simp
  orthogonal := by
    intro i
    cases i using Fin.lastCases <;> simp

theorem pureTrial_payoff {ψ : Sector g n} (hψ : g.normalized (cube d L) ψ)
    (v : Pt d → ℝ) (μ : ℝ) :
    (pureTrial hψ).payoff v μ = μ * n - g.energy v ψ := by
  change (∑ i : Fin (n+1), ∑ χ ∈ (Fin.lastCases
    (motive := fun j : Fin (n+1) => Finset (Sector g j.val)) {ψ} (fun _ => ∅) i),
    (1 * (μ * (i.val : ℝ) - g.energy v χ) + g.T * Real.negMulLog 1)) = _
  rw [Fin.sum_univ_castSucc]
  simp

def payoffs (g : Gas d) (v : Pt d → ℝ) (μ L : ℝ) : Set ℝ :=
  range (fun w : Mixture g L => w.payoff v μ)

theorem zero_mem_payoffs (g : Gas d) (v : Pt d → ℝ) (μ L : ℝ) :
    0 ∈ payoffs g v μ L := by
  refine ⟨pureTrial (vacuum_unit g (cube d L)), ?_⟩
  change (pureTrial (vacuum_unit g (cube d L))).payoff v μ = 0
  rw [pureTrial_payoff, vacuum_energy]
  simp

theorem pure_le_sup {μ : ℝ} (hb : BddAbove (payoffs g v μ L))
    {ψ : Sector g n} (hψ : g.normalized (cube d L) ψ) :
    μ * n - g.energy v ψ ≤ sSup (payoffs g v μ L) :=
  le_csSup hb ⟨pureTrial hψ, pureTrial_payoff hψ v μ⟩

theorem Mixture.mono (w : Mixture g L) (v : Pt d → ℝ) :
    Monotone (w.payoff v) := by
  intro x y h
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ψ hψ =>
    add_le_add_left (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg i.val)) _)
      (w.nonneg i ψ hψ)) _

/-- At temperature zero a uniform bound on the pure states is enough. -/
theorem Mixture.payoff_le_of_pure (w : Mixture g L) (hT : g.T = 0) {μ M : ℝ}
    (h : ∀ n : ℕ, ∀ ψ : Sector g n, g.normalized (cube d L) ψ → μ * n - g.energy v ψ ≤ M) :
    w.payoff v μ ≤ M := by
  calc
    _ ≤ ∑ i, ∑ ψ ∈ w.family i, w.weight i ψ * M := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ψ hψ => ?_
      rw [hT, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (h i.val ψ (w.vectors i ψ hψ)) (w.nonneg i ψ hψ)
    _ = M := by simp only [← Finset.sum_mul, w.trace, one_mul]

def BoxRegular (g : Gas d) (v : Pt d → ℝ) : Prop :=
  (∀ μ L : ℝ, 0 < L → BddAbove (payoffs g v μ L)) ∧
  ∀ μ : ℝ, Tendsto (g.boxPressure v μ) atTop (𝓝 (g.pressure v μ))

namespace BoxRegular

theorem nonneg (h : BoxRegular g v) (μ : ℝ) : 0 ≤ g.pressure v μ := by
  refine ge_of_tendsto (h.2 μ) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact div_nonneg (le_csSup (h.1 μ L hL) (zero_mem_payoffs g v μ L)) (by positivity : 0 ≤ L ^ d)

theorem mono (h : BoxRegular g v) : Monotone (g.pressure v) := by
  intro x y hxy
  refine le_of_tendsto_of_tendsto (h.2 x) (h.2 y) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  refine div_le_div_of_nonneg_right
    (csSup_le (show (payoffs g v x L).Nonempty from ⟨0, zero_mem_payoffs g v x L⟩) ?_)
    (by positivity : 0 ≤ L ^ d)
  rintro _ ⟨w, rfl⟩
  exact (w.mono v hxy).trans (le_csSup (h.1 y L hL) ⟨w, rfl⟩)

end BoxRegular
end QuantumVDW
