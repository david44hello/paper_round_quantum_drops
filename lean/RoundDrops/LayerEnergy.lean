-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Crossing
public import RoundDrops.Reference

/-!
# Interaction cost of a dense core and trial layer

On the complement of the core we extend the layer by zero. The energy
of an isolated core supplies the missing half of the boundary term.
-/

@[expose] public section
open Finset
noncomputable section
namespace RoundDrops.Cut

variable {d : ℕ} {M : Model d} {B : Type*} [Fintype B] [DecidableEq B]

def layerTerms (M : Model d) (K : B → B → ℝ) (A : Finset B) (u : B → ℝ) :=
  (∑ i, if i ∈ A then 0 else M.price (u i) + M.α/2 * (u i)^2) -
    (∑ i, ∑ j, if i ∉ A ∧ j ∉ A then K i j * u i * u j / 2 else 0) +
    ∑ i, ∑ j, if i ∉ A ∧ j ∈ A then K i j * (M.ρ^2/2 - M.ρ*u i) else 0

theorem layer_identity (hM : M.Conditions) {K : B → B → ℝ}
    (symm : ∀ i j, K i j = K j i) (rows : ∀ i, ∑ j, K i j = M.α)
    (A : Finset B) (u : B → ℝ) (core : ∀ i ∈ A, u i = M.ρ) :
    layerTerms M K A u = energy K M.price u := by
  let f := fun i j => if i ∉ A ∧ j ∈ A then K i j * (M.ρ^2/2 - M.ρ*u i) else 0
  have h (i j) : rawEdge K A u i j + f i j = outside K A M.ρ u i j := by
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
      simp [rawEdge, outside, f, hi, hj]
    ring
  have h₁ : (∑ i, ∑ j, rawEdge K A u i j) + (∑ i, ∑ j, f i j) =
      ∑ i, ∑ j, outside K A M.ρ u i j := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => h i j
  have h₂ (i j) : edge K u i j + edge K u j i =
      outside K A M.ρ u i j + outside K A M.ρ u j i := by
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · simp [edge, outside, hi, hj, core i hi, core j hj]
    · simp [edge, outside, hi, hj, core i hi, symm j i]
      ring
    · simp [edge, outside, hi, hj, core j hj, symm j i]
      ring
    · simp [outside, hi, hj]
  have h₃ := sum_congr (rfl : (univ : Finset B) = univ) fun i _ =>
    sum_congr (rfl : (univ : Finset B) = univ) fun j _ => h₂ i j
  simp only [sum_add_distrib] at h₃
  rw [sum_comm (f := fun i j => edge K u j i),
      sum_comm (f := fun i j => outside K A M.ρ u j i)] at h₃
  have term (i) : (if i ∈ A then 0 else M.price (u i) + M.α/2 * (u i)^2) =
      M.price (u i) + (if i ∈ A then 0 else M.α/2 * (u i)^2) := by
    by_cases hi : i ∈ A
    · simp [hi, core i hi, Model.price_dense hM]
    · simp [hi]
  rw [internal_identity symm rows] at h₁
  unfold layerTerms energy
  simp_rw [term, sum_add_distrib]
  unfold f at h₁
  linarith

theorem layer_upper (hM : M.Conditions) {K : B → B → ℝ}
    (symm : ∀ i j, K i j = K j i) (rows : ∀ i, ∑ j, K i j = M.α)
    (A : Finset B) (u : B → ℝ) (core : ∀ i ∈ A, u i = M.ρ)
    {bulk layerCost pairs cross e₁ e₂ e₃ e₄ : ℝ}
    (hb : bulk ≤ (∑ i, ∑ j, if i ∉ A ∧ j ∈ A then K i j * (M.ρ^2/2) else 0) + e₁)
    (hl : layerCost ≤ (∑ i, if i ∈ A then 0 else M.price (u i) + M.α/2 * (u i)^2) + e₂)
    (hp : (∑ i, ∑ j, if i ∉ A ∧ j ∉ A then K i j * u i * u j / 2 else 0) ≤ pairs + e₃)
    (hc : (∑ i, ∑ j, if i ∉ A ∧ j ∈ A then K i j * (M.ρ*u i) else 0) ≤ cross + e₄) :
    bulk + layerCost - pairs - cross ≤ energy K M.price u + (e₁+e₂+e₃+e₄) := by
  rw [← layer_identity hM symm rows A u core, layerTerms]
  have h (i j : B) : (if i ∉ A ∧ j ∈ A then K i j * (M.ρ^2/2 - M.ρ*u i) else 0) =
      (if i ∉ A ∧ j ∈ A then K i j * (M.ρ^2/2) else 0) -
      (if i ∉ A ∧ j ∈ A then K i j * (M.ρ*u i) else 0) := by
    split <;> ring
  simp_rw [h, sum_sub_distrib]
  linarith

end RoundDrops.Cut
