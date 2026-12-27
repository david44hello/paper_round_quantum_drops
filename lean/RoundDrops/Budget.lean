-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.Crossing
public import RoundDrops.Pricing

/-!
# The part of the block charge left to pay errors
-/

@[expose] public section
open Finset
noncomputable section
namespace RoundDrops.Cut

variable {d : ℕ} {M : Model d} {B : Type*} [DecidableEq B] [Fintype B]

def deep (K : B → B → ℝ) (A D : Finset B) : Prop :=
  ∀ i ∈ D, i ∉ A ∧ ∀ j ∈ A, K i j = 0

def blockCost (M : Model d) (K : B → B → ℝ) (A : Finset B)
    (ε c : ℝ) (n : B → ℝ) (i : B) :=
  (if i ∈ A then 0 else M.charge ε c (n i)) +
    ∑ j, (rawEdge K A n i j + boundaryTerm K A M.ρ n i j)

theorem retain {K : B → B → ℝ} (hk : ∀ i j, 0 ≤ K i j)
    {A D : Finset B} (hd : deep K A D) (n : B → ℝ)
    (hn : ∀ i, 0 ≤ n i) {ε c : ℝ} (he : 0 ≤ ε) (hc : 0 ≤ c) (i : B) :
    (1-2*ε)*((if i ∈ A then 0 else M.price (min (n i) M.ρ)) +
        ∑ j, outside K A M.ρ n i j) +
      ε * (if i ∈ D then payment K M.ρ c n i else 0) ≤
      blockCost M K A ε c n i + ∑ j, loss K A M.ρ n i j := by
  have hp : 0 ≤ c * Model.penalty M.ρ (n i) := mul_nonneg hc (le_min (hn _) (sq_nonneg _))
  have hnonneg (j) : 0 ≤ outside K A M.ρ n i j := by
    have := hk i j
    unfold outside edge
    split_ifs <;> positivity
  have hs := sum_nonneg (s := univ) (fun j _ => hnonneg j)
  have hsum := sum_le_sum (s := univ) (fun j _ => outside_pair hk A n M.ρ i j)
  rw [sum_add_distrib, sum_add_distrib] at hsum
  rw [blockCost, sum_add_distrib]
  by_cases h : i ∈ D
  · obtain ⟨h₁,h₂⟩ := hd _ h
    have heq (j) : outside K A M.ρ n i j = edge K n i j := by
      by_cases hj : j ∈ A
      · simp [outside, edge, h₁, hj, h₂ _ hj]
      · simp [outside, h₁, hj]
    rw [ite_eq_right h₁, ite_eq_left h, ite_eq_right h₁, payment, Model.charge]
    simp_rw [← heq]
    linarith [mul_nonneg he hs]
  · rw [ite_eq_right h, mul_zero, add_zero]
    by_cases hi : i ∈ A
    · simp only [ite_eq_left hi]
      linarith [mul_nonneg he hs]
    · simp only [ite_eq_right hi, Model.charge]
      linarith [mul_nonneg he hs, mul_nonneg he hp]

theorem budget (hM : M.Conditions) {K : B → B → ℝ} (symm : ∀ i j, K i j = K j i)
    (hk : ∀ i j, 0 ≤ K i j) (total : ∀ i, ∑ j, K i j = M.α)
    {A D L : Finset B} (hd : deep K A D) (hl : crossing K A L)
    (n : B → ℝ) (hn : ∀ i, 0 ≤ n i) {ε c : ℝ}
    (he : 0 ≤ ε) (he' : ε ≤ 1/2) (hc : 0 ≤ c) :
    (1-2*ε) * energy K M.price (filled A M.ρ n) +
      ε * (∑ i ∈ D, payment K M.ρ c n i) ≤
      (∑ i, blockCost M K A ε c n i) + M.α/2 * ∑ i, layer L M.ρ n i := by
  have h := sum_le_sum (s := univ)
    (fun i _ => retain (M := M) hk hd n hn he hc i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter, filter_mem_eq_inter,
    univ_inter] at h
  conv_rhs at h => rw [sum_add_distrib]
  exact (add_le_add (mul_le_mul_of_nonneg_left (finite_cut symm hk (Model.price_dense hM) A n)
    (by linarith : 0 ≤ 1-2*ε)) le_rfl).trans (h.trans
      (add_le_add le_rfl (charge_loss symm hk total hl n M.ρ)))

end RoundDrops.Cut
