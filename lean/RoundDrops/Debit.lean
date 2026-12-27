-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Budget

/-!
# Comparison with the actual attractions

The attraction J is normalized per block volume as are the local
kinetic, repulsive and chemical contributions. The local contribution
may be averaged at fixed count and fixed partition.
-/

@[expose] public section
open Finset
noncomputable section
namespace RoundDrops.Cut

variable {B : Type*} [DecidableEq B] [Fintype B] {d : ℕ} {M : Model d}

def localError (A : Finset B) (n : B → ℝ) (N : ℝ) (i : B) : ℝ :=
  if i ∉ A ∧ N ≤ n i then 1 else 0

/-- Energy of sparse blocks, omitting the nonnegative short interactions
between distinct blocks. -/
def sparse (A : Finset B) (J : B → B → ℝ) (T : B → ℝ) : ℝ :=
  (∑ i, if i ∈ A then 0 else T i) -
    ∑ i, ∑ j, if i ∉ A ∧ j ∉ A then J i j / 2 else 0

/-- Cost across the partition after the dense side has received its
boundary field. -/
def exterior (A : Finset B) (K J : B → B → ℝ) (n : B → ℝ) (ρ : ℝ) : ℝ :=
  ∑ i, ∑ j, if i ∉ A ∧ j ∈ A then K i j * (ρ*n j - ρ^2/2) - J i j else 0

theorem sparse_bound {K J : B → B → ℝ} (symm : ∀ i j, K i j = K j i)
    (total : ∀ i, ∑ j, K i j = M.α)
    (A : Finset B) (T n : B → ℝ) {ε c N r p : ℝ}
    (one : ∀ i ∉ A, M.α/2 * (n i)^2 + p*n i + M.charge ε c (n i) -
      (if N ≤ n i then r else 0) ≤ T i)
    (pair : ∀ i ∉ A, (∑ j, if j ∉ A then (J i j - K i j * n i * n j) / 2 else 0) ≤ p*n i) :
    (∑ i, if i ∈ A then 0 else M.charge ε c (n i)) + (∑ i, ∑ j, rawEdge K A n i j)
      - r * (∑ i, localError A n N i) ≤ sparse A J T := by
  rw [internal_identity symm total, sparse, mul_sum, ← sum_sub_distrib, ← sum_add_distrib,
    ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ A
  · simp [localError, hi]
  have h := pair i hi
  have heq (j : B) : (if j ∉ A then (J i j - K i j * n i * n j) / 2 else 0) =
      (if j ∉ A then J i j / 2 else 0) - (if j ∉ A then K i j * n i * n j / 2 else 0) := by
    split <;> ring
  simp_rw [heq, sum_sub_distrib] at h
  simp only [localError, hi, not_false_eq_true, true_and, ↓reduceIte]
  have h' := one i hi
  by_cases hn : N ≤ n i <;> simp only [hn, ↓reduceIte] at h' ⊢ <;> linarith

theorem exterior_bound {K J : B → B → ℝ} (A G : Finset B) (n : B → ℝ) (ρ : ℝ) {e : ℝ}
    (pair : ∀ i ∉ A, (∑ j, if j ∈ A then J i j - K i j*n i*n j else 0) ≤
        e * (if i ∈ G then 1 else 0)) (he : 0 ≤ e) :
    (∑ i, ∑ j, boundaryTerm K A ρ n i j) - e * G.card ≤ exterior A K J n ρ := by
  have hc : (G.card : ℝ) = ∑ i : B, if i ∈ G then (1:ℝ) else 0 := by simp
  rw [hc, mul_sum, ← sum_sub_distrib, exterior]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ A
  · simp [boundaryTerm, hi]
    split <;> linarith
  have h (j : B) : boundaryTerm K A ρ n i j -
      (if i ∉ A ∧ j ∈ A then K i j * (ρ*n j - ρ^2/2) - J i j else 0) =
        (if j ∈ A then J i j - K i j*n i*n j else 0) := by
    by_cases hj : j ∈ A <;> simp [boundaryTerm, hi, hj]
    ring
  have heq := sum_congr (rfl : (univ : Finset B) = univ) fun j _ => h j
  rw [sum_sub_distrib] at heq
  linarith [pair i hi]

theorem error_count {K : B → B → ℝ} (hk : ∀ i j, 0 ≤ K i j)
    (A G D : Finset B) (ρ : ℝ) (n : B → ℝ) (hn : ∀ i, 0 ≤ n i)
    {c ε N r : ℝ} (hc : 0 ≤ c) (he : 0 ≤ ε) (hr : 0 ≤ r)
    (pay : ∀ i ∉ A, i ∉ G → N ≤ n i → i ∈ D ∧ r ≤ ε/8 * payment K ρ c n i) :
    r * (∑ i, localError A n N i) ≤
      r * G.card + ε/8 * ∑ i ∈ D, payment K ρ c n i := by
  have hg : (G.card : ℝ) = ∑ i : B, if i ∈ G then (1:ℝ) else 0 := by simp
  have hd : (∑ i ∈ D, payment K ρ c n i) =
      ∑ i, if i ∈ D then payment K ρ c n i else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [hg, hd, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hp : 0 ≤ payment K ρ c n i :=
    add_nonneg (mul_nonneg hc (le_min (hn i) (sq_nonneg _)))
      (sum_nonneg fun j _ => div_nonneg (mul_nonneg (hk i j) (sq_nonneg _)) (by norm_num))
  have hz : 0 ≤ ε/8 * (if i ∈ D then payment K ρ c n i else 0) :=
    mul_nonneg (by positivity) (by split; exact hp; exact le_rfl)
  by_cases h : i ∉ A ∧ N ≤ n i
  · simp only [localError, ite_eq_left h, mul_one]
    by_cases hi : i ∈ G
    · rw [ite_eq_left hi, mul_one]
      exact le_add_of_nonneg_right hz
    obtain ⟨hd', hp'⟩ := pay i h.1 hi h.2
    simpa [hi, hd'] using hp'
  · rw [localError, ite_eq_right h, mul_zero]
    exact add_nonneg (mul_nonneg hr (by split <;> norm_num)) hz

end RoundDrops.Cut
