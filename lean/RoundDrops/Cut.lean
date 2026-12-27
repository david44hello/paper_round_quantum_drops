-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions


/-!
# The finite cut in the interaction energy

All sums are ordered. A pair crossing the cut contributes at both endpoints
to the full sum and only at its outside endpoint after the transfer.
-/

@[expose] public section
open Finset
noncomputable section
namespace RoundDrops.Cut

variable {B : Type*} [Fintype B] [DecidableEq B]

def filled (A : Finset B) (ρ : ℝ) (n : B → ℝ) (b : B) : ℝ :=
  if b ∈ A then ρ else min (n b) ρ

def energy (K : B → B → ℝ) (W : ℝ → ℝ) (v : B → ℝ) : ℝ :=
  ∑ b, (W (v b) + ∑ c, edge K v b c)

/-- The charge at the outside endpoint, with an untruncated density v. -/
def outside (K : B → B → ℝ) (A : Finset B) (ρ : ℝ) (v : B → ℝ) (b c : B) : ℝ :=
  if b ∈ A then 0 else
  if c ∈ A then K b c * (v b - ρ)^2 / 2 else edge K v b c

theorem truncate_sq (x y ρ : ℝ) :
    (min x ρ - min y ρ)^2 ≤ (x-y)^2 := by
  rw [sq_le_sq]
  simpa using abs_min_sub_min_le_max x ρ y ρ

theorem truncate_well_sq (x ρ : ℝ) : (min x ρ - ρ)^2 ≤ (x-ρ)^2 := by
  simpa using truncate_sq x ρ ρ

omit [Fintype B] in
theorem transfer {K : B → B → ℝ} (symm : ∀ b c, K b c = K c b)
    (A : Finset B) (ρ : ℝ) (n : B → ℝ) (b c : B) :
    edge K (filled A ρ n) b c + edge K (filled A ρ n) c b =
      outside K A ρ (fun i => min (n i) ρ) b c +
      outside K A ρ (fun i => min (n i) ρ) c b := by
  by_cases hb : b ∈ A <;> by_cases hc : c ∈ A <;>
    simp [edge, filled, outside, hb, hc, symm c b] <;> ring

theorem sum_transfer {K : B → B → ℝ} (symm : ∀ b c, K b c = K c b)
    (A : Finset B) (ρ : ℝ) (n : B → ℝ) :
    (∑ b, ∑ c, edge K (filled A ρ n) b c) =
      ∑ b, ∑ c, outside K A ρ (fun i => min (n i) ρ) b c := by
  have twice (f : B → B → ℝ) :
      (∑ b, ∑ c, (f b c + f c b)) = 2 * ∑ b, ∑ c, f b c := by
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun b c => f c b), two_mul]
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [← twice, ← twice]
  exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => transfer symm A ρ n b c

omit [Fintype B] in
theorem outside_mono {K : B → B → ℝ} (nonneg : ∀ b c, 0 ≤ K b c)
    (A : Finset B) (ρ : ℝ) (n : B → ℝ) (b c : B) :
    outside K A ρ (fun i => min (n i) ρ) b c ≤ outside K A ρ n b c := by
  by_cases hb : b ∈ A
  · simp [outside, hb]
  by_cases hc : c ∈ A
  · simp only [outside, ite_eq_right hb, ite_eq_left hc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (truncate_well_sq _ _) (nonneg b c)) (by norm_num)
  · simp only [outside, edge, ite_eq_right hb, ite_eq_right hc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (truncate_sq _ _ _) (nonneg b c)) (by norm_num)

theorem finite_cut {K : B → B → ℝ} (symm : ∀ b c, K b c = K c b)
    (nonneg : ∀ b c, 0 ≤ K b c) {W : ℝ → ℝ} {ρ : ℝ} (well : W ρ = 0)
    (A : Finset B) (n : B → ℝ) :
    energy K W (filled A ρ n) ≤
      ∑ b, ((if b ∈ A then 0 else W (min (n b) ρ)) + ∑ c, outside K A ρ n b c) := by
  unfold energy
  rw [sum_add_distrib, sum_add_distrib, sum_transfer symm]
  apply add_le_add
  · apply sum_le_sum
    intro b _
    by_cases hb : b ∈ A <;> simp [filled, hb, well]
  · exact sum_le_sum fun b _ => sum_le_sum fun c _ => outside_mono nonneg A ρ n b c

/-- Interaction with a dense endpoint x and an outside endpoint y, including
the term cancelled by the outside block's missing neighbors. -/
theorem cut_identity (x y ρ : ℝ) :
    x * y = (ρ * x - ρ^2 / 2) + y^2 / 2 - (y-ρ)^2 / 2 + (x-ρ) * (y-ρ) := by
  ring

theorem cut_error (x y ρ : ℝ) :
    |(x-ρ) * (y-ρ)| ≤ ((x-ρ)^2 + (y-ρ)^2) / 2 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ((x-ρ) + (y-ρ)), sq_nonneg ((x-ρ) - (y-ρ))]

section Torus

variable [AddCommGroup B]

omit [DecidableEq B] in
theorem change_offset (b : B) (f : B → ℝ) :
    (∑ c, f c) = ∑ k, f (b + k) :=
  (Equiv.sum_comp (Equiv.addLeft b) f).symm

/-- The finite inequality of Proposition 3.3 for the actual offset sums.
No restrictions are needed on densities or on W away from the dense well. -/
theorem torus {j : B → ℝ} (hj : ∀ k, 0 ≤ j k) (heven : ∀ k, j (-k) = j k)
    {W : ℝ → ℝ} {ρ : ℝ} (well : W ρ = 0) (A : Finset B) (n : B → ℝ) :
    (∑ b, (W (filled A ρ n b) +
      (∑ k, j k * (filled A ρ n b - filled A ρ n (b+k))^2) / 4)) ≤
    ∑ b ∈ Aᶜ, (W (min (n b) ρ) +
      (∑ k ∈ univ.filter (fun k => b+k ∉ A), j k * (n b - n (b+k))^2) / 4 +
      (∑ k ∈ univ.filter (fun k => b+k ∈ A), j k * (n b - ρ)^2) / 2) := by
  let K := fun b c : B => j (c-b)
  have symm (b c : B) : K b c = K c b := by
    dsimp [K]
    rw [← heven (c-b), neg_sub]
  apply le_trans _ ((finite_cut symm (fun b c => hj (c-b)) well A n).trans _)
  · unfold energy
    apply le_of_eq
    apply sum_congr rfl
    intro b _
    rw [change_offset b (edge K (filled A ρ n) b), sum_div]
    simp [edge, K]
  · apply le_of_eq
    rw [← sum_filter_of_ne (p := fun b => b ∉ A)]
    · have heq : univ.filter (fun b => b ∉ A) = Aᶜ := by ext; simp
      rw [heq]
      apply sum_congr rfl
      intro b hb
      have hb' := mem_compl.mp hb
      rw [change_offset b (outside K A ρ n b), sum_div, sum_div, sum_filter, sum_filter,
        add_assoc, ← sum_add_distrib]
      simp only [ite_eq_right hb', add_right_inj]
      apply sum_congr rfl
      intro k _
      by_cases h : b+k ∈ A <;> simp [outside, hb', edge, K, h]
    · intro b _ h hb
      exact h (by simp [outside, hb])

end Torus
end RoundDrops.Cut
