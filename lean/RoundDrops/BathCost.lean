-- Copyright (C) Dave Goel 2026--now. See LICENSE and NOTICE for earlier material.
module

public import RoundDrops.Bath

/-!
# Energy of a restriction of the bulk

For nonnegative pressure, the retained cost is bounded above by
half the sum of the outgoing attraction entries across the cut. The finite range
forces both genuine and averaged interactions into the fringe.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW Finset
noncomputable section
namespace RoundDrops.BathGrid.Bath

variable {d : ℕ} {M : Model d} {δ γ μ p t : ℝ} {G : BathGrid M δ}
variable (W : G.Bath γ μ p t)

theorem cutout (hp : 0 ≤ p) (A : Finset G.B) :
    W.cost A ≤ ∑ i, ∑ j, if i ∈ A ∧ j ∉ A then W.J i j / 2 else 0 := by
  unfold cost
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ A
  · simp only [hi, ite_true, true_and]
    have h (j : G.B) :
        (if j ∈ A then (W.Φ i j - W.J i j) / 2 else 0) ≤
          (W.Φ i j - W.J i j)/2 + if j ∉ A then W.J i j / 2 else 0 := by
      by_cases hj : j ∈ A <;> simp [hj]
      linarith [W.repulsive i j]
    have hsum := sum_le_sum (s := univ) fun j _ => h j
    rw [sum_add_distrib] at hsum
    have row : W.localCost i + ∑ j, (W.Φ i j - W.J i j)/2 = -p := W.row i
    linarith
  · simp [hi]

theorem price (hM : M.Conditions) (hp : 0 ≤ p) (ht : 0 < t)
    (var : ∀ i, W.var i ≤ t^2) (A : Finset G.B) :
    W.cost A ≤
      (∑ i, ∑ j, if i ∉ A ∧ j ∈ A then G.K i j * (M.ρ^2/2) else 0) +
        (G.fringe A).card * (closePacking d*t*M.α+t) := by
  have hcp := hM.positive.trans_le hM.packed
  have free (i) (hi : i ∉ G.fringe A) (j) (h : i ∈ A ∧ j ∉ A) :
      W.J i j/2 ≤ G.K i j*(M.ρ^2/2) := by
    have hz : W.J i j = 0 := by
      by_contra hx
      exact hi (G.mem_fringe.mpr ⟨h.1,j,h.2,W.range _ _ hx⟩)
    rw [hz,zero_div]
    exact mul_nonneg (G.pos _ _) (by positivity)
  have bound (i) (_ : i ∈ G.fringe A) (j) (_ : i ∈ A ∧ j ∉ A) :
      W.J i j/2 ≤ G.K i j*(M.ρ^2/2) + closePacking d*t*G.K i j + W.β i j := by
    have h := mul_le_mul_of_nonneg_left (W.second hM ht i j (var i) (var j)) (G.pos i j)
    have pair : |W.J i j - G.K i j * (∫ ω, W.n i ω * W.n j ω ∂W.P)| ≤ W.β i j :=
      W.pairs i j
    linarith [(abs_le.mp pair).2, W.nonneg i j]
  have cmp := Cut.row_error (x := fun i j => W.J i j / 2) (y := fun i j => G.K i j*(M.ρ^2/2))
    G.pos G.rows W.nonneg W.small (mul_pos hcp ht).le (G.fringe A)
    (fun i j => i ∈ A ∧ j ∉ A) free bound
  refine (W.cutout hp A).trans (cmp.trans_eq ?_)
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    simp only [G.symm j i, and_comm]

end RoundDrops.BathGrid.Bath
