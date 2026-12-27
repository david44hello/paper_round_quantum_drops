-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.BlockPairs
public import RoundDrops.Crossing

/-!
# From the finite quadratic form to the continuum energy
-/

@[expose] public section
open MeasureTheory Set QuantumVDW RoundDrops.Cut
open scoped ENNReal
noncomputable section
namespace RoundDrops.Cells

variable {d : ℕ} {B : Type*} [Fintype B] {M : Model d}

theorem finite_identity {K : B → B → ℝ} (symm : ∀ i j, K i j = K j i)
    {α : ℝ} (total : ∀ i, ∑ j, K i j = α) (u : B → ℝ) :
    (4 * ∑ i, ∑ j, edge K u i j) + 2 * (∑ i, ∑ j, K i j * u i * u j) =
      2 * α * ∑ i, (u i)^2 := by
  classical
  have hi := internal_identity symm total ∅ u
  simp only [rawEdge, Finset.notMem_empty, not_false_eq_true, and_self, ↓reduceIte,
    ← Finset.mul_sum, ← Finset.sum_div] at hi
  linarith

theorem edge_sum_nonneg {K : B → B → ℝ} (hk : ∀ i j, 0 ≤ K i j) (u : B → ℝ) :
    0 ≤ ∑ i, ∑ j, edge K u i j :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg (hk i j) (sq_nonneg _)) (by norm_num)

theorem pair_integral {Q : Cells d B} {K : B → B → ℝ} {u : B → ℝ}
    (hM : M.Conditions) (hu : ∀ i, u i ∈ Icc 0 M.ρ) (hk : ∀ i j, 0 ≤ K i j)
    (symm : ∀ i j, K i j = K j i) (total : ∀ i, ∑ j, K i j = M.α)
    (h : Q.Compatible M K u) :
    M.weighted (Grid.fluct (Q.step u)) =
      ENNReal.ofReal (4 * Q.q * ∑ i, ∑ j, edge K u i j) := by
  have hq := Q.pos
  have hα := hM.strength
  have hn (i) := (hu i).1
  have hs := edge_sum_nonneg hk u
  have hcross : 0 ≤ ∑ i, ∑ j, K i j * u i * u j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hk i j) (hn i)) (hn j)
  have hsq : (∫⁻ x, squares (Q.step u) x) = ENNReal.ofReal (Q.q * ∑ i, (u i)^2) := by
    unfold squares
    rw [Q.step_en u (fun x => ENNReal.ofReal (x^2)) (by simp), ENNReal.ofReal_mul hq.le,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg (u i))]
  have h₁ := fluctuate_identity hM (Q.valid hM hu)
  rw [hsq, cross_integral hn hk h] at h₁
  apply (ENNReal.add_left_inj (show
    2 * ENNReal.ofReal (Q.q * ∑ i, ∑ j, K i j * u i * u j) ≠ ∞ by finiteness)).mp
  rw [h₁]
  have h2 : (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) := by norm_num
  rw [h2, ← ENNReal.ofReal_mul hα.le, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ← ENNReal.ofReal_add (by positivity)
      (by positivity)]
  congr 1
  linarith [congrArg (fun x => Q.q * x) (finite_identity symm total u)]

theorem functional_eq {Q : Cells d B} {K : B → B → ℝ} {u : B → ℝ}
    (hM : M.Conditions) (hu : ∀ i, u i ∈ Icc 0 M.ρ) (hk : ∀ i j, 0 ≤ K i j)
    (symm : ∀ i j, K i j = K j i) (total : ∀ i, ∑ j, K i j = M.α)
    (h : Q.Compatible M K u) :
    M.functional (Q.step u) = ENNReal.ofReal (Q.q * energy K M.price u) := by
  have hq := Q.pos
  have hs := edge_sum_nonneg hk u
  have hp := Finset.sum_nonneg (s := Finset.univ) fun i _ => Model.price_nonneg hM (hu i)
  rw [Grid.energy_formula hM, Q.well_integral hM hu, pair_integral hM hu hk symm total h,
    show (4:ℝ≥0∞) = ENNReal.ofReal (4:ℝ) by norm_num,
    ← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 4),
    ← ENNReal.ofReal_add (by positivity) (by positivity), energy, Finset.sum_add_distrib]
  congr 1
  ring

end RoundDrops.Cells
