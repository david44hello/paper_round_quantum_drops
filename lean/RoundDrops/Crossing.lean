-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.Cut

/-!
# Exact boundary correction for a finite system of blocks

The sparse endpoint is listed first. Each edge crossing the boundary
is thus counted once in a sum over all ordered pairs.
-/

@[expose] public section
open Finset
noncomputable section
namespace RoundDrops.Cut

variable {B : Type*} [DecidableEq B]

def loss (K : B → B → ℝ) (A : Finset B) (ρ : ℝ) (n : B → ℝ) (i j : B) : ℝ :=
  if i ∉ A ∧ j ∈ A then K i j * ((n i - ρ)^2 + (n j - ρ)^2) / 2 else 0

def boundaryTerm (K : B → B → ℝ) (A : Finset B) (ρ : ℝ) (n : B → ℝ) (i j : B) : ℝ :=
  if i ∉ A ∧ j ∈ A then K i j * ((ρ*n j - ρ^2/2) - n i*n j) else 0

def rawEdge (K : B → B → ℝ) (A : Finset B) (n : B → ℝ) (i j : B) :=
  if i ∈ A then 0 else if j ∈ A then K i j * (n i)^2 / 2 else edge K n i j

theorem loss_pair {K : B → B → ℝ} (symm : ∀ i j, K i j = K j i)
    (hn : ∀ i j, 0 ≤ K i j) {A L : Finset B} (cross : crossing K A L)
    (n : B → ℝ) (ρ : ℝ) (i j : B) :
    loss K A ρ n i j + loss K A ρ n j i ≤
      (K i j * layer L ρ n i + K j i * layer L ρ n j) / 2 := by
  have hl (x) : 0 ≤ layer L ρ n x := by unfold layer; split <;> positivity
  by_cases h0 : K i j = 0
  · simp [loss, symm j i, h0]
  by_cases h : i ∉ A ∧ j ∈ A
  · obtain ⟨hi, hj⟩ := cross i j h.1 h.2 h0
    simp [loss, layer, h.1, h.2, hi, hj, symm j i]
    linarith
  by_cases h' : j ∉ A ∧ i ∈ A
  · obtain ⟨hj, hi⟩ := cross j i h'.1 h'.2 (by rwa [symm j i])
    simp [loss, layer, h'.1, h'.2, hi, hj, symm j i]
    linarith
  simp only [loss, ite_eq_right h, ite_eq_right h', add_zero]
  exact div_nonneg (add_nonneg (mul_nonneg (hn i j) (hl i)) (mul_nonneg (hn j i) (hl j)))
    (by norm_num)

theorem outside_pair {K : B → B → ℝ} (hn : ∀ i j, 0 ≤ K i j)
    (A : Finset B) (n : B → ℝ) (ρ : ℝ) (i j : B) :
    outside K A ρ n i j ≤
      rawEdge K A n i j + boundaryTerm K A ρ n i j + loss K A ρ n i j := by
  by_cases hi : i ∈ A
  · simp [hi, outside, rawEdge, boundaryTerm, loss]
  by_cases hj : j ∈ A
  · simp only [outside, rawEdge, boundaryTerm, loss, hi, hj, not_false_eq_true, and_self,
      ↓reduceIte]
    linarith [mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (cut_error (n i) (n j) ρ)) (hn i j)]
  · simp [hi, hj, outside, rawEdge, boundaryTerm, loss]

variable [Fintype B]

theorem charge_loss {K : B → B → ℝ} (symm : ∀ i j, K i j = K j i)
    (hn : ∀ i j, 0 ≤ K i j) {α : ℝ} (total : ∀ i, ∑ j, K i j = α)
    {A L : Finset B} (cross : crossing K A L) (n : B → ℝ) (ρ : ℝ) :
    (∑ i, ∑ j, loss K A ρ n i j) ≤ α/2 * ∑ i, layer L ρ n i := by
  have h := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => loss_pair symm hn cross n ρ i j
  simp only [sum_add_distrib, ← sum_div] at h
  rw [sum_comm (f := fun i j => loss K A ρ n j i),
    sum_comm (f := fun i j => K j i * layer L ρ n j)] at h
  simp only [← sum_mul, total, ← mul_sum] at h
  linarith

/-- Exact identity for a subset S, using the full row mass to supply
the contributions of missing neighbors. -/
theorem internal_identity {K : B → B → ℝ} (symm : ∀ i j, K i j = K j i)
    {α : ℝ} (total : ∀ i, ∑ j, K i j = α) (A : Finset B) (n : B → ℝ) :
    (∑ i, ∑ j, rawEdge K A n i j) =
      (∑ i, if i ∈ A then 0 else α/2 * (n i)^2) -
        ∑ i, ∑ j, if i ∉ A ∧ j ∉ A then K i j * n i * n j / 2 else 0 := by
  let D (i j : B) := (if i ∈ A then 0 else K i j * (n i)^2 / 2) -
    (if i ∉ A ∧ j ∉ A then K i j * n i * n j / 2 else 0)
  have h (i j) : rawEdge K A n i j + rawEdge K A n j i = D i j + D j i := by
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
      simp [hi, hj, D, rawEdge, edge, symm j i]
    ring
  have hh := sum_congr (rfl : (univ : Finset B) = univ) fun i _ =>
    sum_congr (rfl : (univ : Finset B) = univ) fun j _ => h i j
  simp only [sum_add_distrib] at hh
  rw [sum_comm (f := fun i j => rawEdge K A n j i), sum_comm (f := fun i j => D j i)] at hh
  have he : (∑ i, ∑ j, rawEdge K A n i j) = ∑ i, ∑ j, D i j := by linarith
  rw [he, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold D
  rw [sum_sub_distrib]
  by_cases hi : i ∈ A
  · simp [hi]
  · simp only [ite_eq_right hi, ← sum_div, ← sum_mul, total]
    ring

end RoundDrops.Cut
