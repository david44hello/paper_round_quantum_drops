-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.BlockEstimate

/-!
# Splitting the measured Hamiltonian

Kinetic and internal short-range terms are assigned to the local
cost. The matrix Φ here records just the other short-range terms.
Only the attractions between different parts must be rearranged.
-/

@[expose] public section
open Finset
noncomputable section
namespace RoundDrops.Cut.Blocks

variable {B : Type*} [DecidableEq B] [Fintype B] (X : Blocks B)

theorem split_cost {Φ K : B → B → ℝ} (ρ : ℝ) (hΦ : ∀ i j, 0 ≤ Φ i j)
    (hJ : ∀ i j, X.J i j = X.J j i) (hK : ∀ i j, K i j = K j i) :
    X.coreCost Φ K ρ + X.raw K ρ ≤ X.full Φ := by
  let f (i j : B) :=
    (if i ∈ X.A ∧ j ∈ X.A then (Φ i j - X.J i j)/2 else 0) -
    (if i ∈ X.A ∧ j ∉ X.A then K i j * (ρ*X.n i - ρ^2/2) else 0) -
    (if i ∉ X.A ∧ j ∉ X.A then X.J i j/2 else 0) +
    (if i ∉ X.A ∧ j ∈ X.A then K i j * (ρ*X.n j - ρ^2/2) - X.J i j else 0)
  let g (i j : B) := (Φ i j - X.J i j)/2
  have pair (i j : B) : f i j + f j i ≤ g i j + g j i := by
    by_cases hi : i ∈ X.A <;> by_cases hj : j ∈ X.A <;>
      simp only [f,g,hi,hj,hJ j i,hK j i,not_false_eq_true,not_true_eq_false,
        and_true, and_false, ↓reduceIte] <;>
      linarith [hΦ i j, hΦ j i]
  have h := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => pair i j
  simp only [sum_add_distrib] at h
  rw [sum_comm (f := fun i j => f j i), sum_comm (f := fun i j => g j i)] at h
  have eq (i : B) : (if i ∈ X.A then X.localCost i else 0) +
      (if i ∈ X.A then 0 else X.localCost i) = X.localCost i := by split <;> simp
  have hsum := sum_congr (rfl : (univ : Finset B) = univ) fun i _ => eq i
  rw [sum_add_distrib] at hsum
  unfold full coreCost raw sparse exterior
  simp only [f,g,sum_add_distrib,sum_sub_distrib] at h
  linarith

theorem mean_split {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i)
    (Y : Ω → Blocks B) (Φ : Ω → B → B → ℝ) {K : B → B → ℝ} (ρ : ℝ)
    (hΦ : ∀ k i j, 0 ≤ Φ k i j)
    (hJ : ∀ k i j, (Y k).J i j = (Y k).J j i) (hK : ∀ i j, K i j = K j i) :
    mean w (fun i => (Y i).coreCost (Φ i) K ρ) + mean w (fun i => (Y i).raw K ρ) ≤
      mean w (fun i => (Y i).full (Φ i)) := by
  unfold mean
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => (mul_add _ _ _).symm.le.trans
    (mul_le_mul_of_nonneg_left ((Y i).split_cost ρ (hΦ i) (hJ i) hK) (hw i))

end RoundDrops.Cut.Blocks
