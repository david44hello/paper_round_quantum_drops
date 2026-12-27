-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.LayerEnergy
public import RoundDrops.Bulk

/-!
# Counting interaction errors at the boundary
-/

@[expose] public section
open Finset
noncomputable section
namespace RoundDrops.Cut

variable {B : Type*} [DecidableEq B] [Fintype B]

theorem row_error {K β x y : B → B → ℝ} {α e c : ℝ}
    (hk : ∀ i j, 0 ≤ K i j) (hr : ∀ i, ∑ j, K i j = α)
    (hb : ∀ i j, 0 ≤ β i j) (hs : ∀ i, ∑ j, β i j ≤ e)
    (hc : 0 ≤ c) (s : Finset B) (rel : B → B → Prop) [∀ i j, Decidable (rel i j)]
    (free : ∀ i ∉ s, ∀ j, rel i j → x i j ≤ y i j)
    (bound : ∀ i ∈ s, ∀ j, rel i j → x i j ≤ y i j + c*K i j + β i j) :
    (∑ i, ∑ j, if rel i j then x i j else 0) ≤
      (∑ i, ∑ j, if rel i j then y i j else 0) + s.card*(c*α+e) := by
  have h (i) : (∑ j, if rel i j then x i j else 0) ≤
      (∑ j, if rel i j then y i j else 0) + if i ∈ s then c*α+e else 0 := by
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi]
      have h' (j) : (if rel i j then x i j else 0) ≤
          (if rel i j then y i j else 0) + (c*K i j + β i j) := by
        split
        · next h => exact (bound i hi j h).trans_eq (add_assoc _ _ _)
        · exact le_add_of_nonneg_right (add_nonneg (mul_nonneg hc (hk i j)) (hb i j))
      have hsum := sum_le_sum (s := univ) fun j _ => h' j
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hr] at hsum
      exact hsum.trans (add_le_add le_rfl (add_le_add le_rfl (hs i)))
    · rw [ite_eq_right hi, add_zero]
      exact sum_le_sum fun j _ => by split; exact free i hi j ‹_›; exact le_rfl
  have hsum := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, nsmul_eq_mul] at hsum
  exact hsum

theorem product_error {x y a b C u v : ℝ} (hy : |y| ≤ C) (ha : |a| ≤ C)
    (hx : |x-a| ≤ u) (hz : |y-b| ≤ v) :
    |x*y-a*b| ≤ C*(u+v) := by
  have hc := (abs_nonneg y).trans hy
  rw [show x*y-a*b = (x-a)*y + a*(y-b) by ring, mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, mul_comm]
    exact mul_le_mul hy hx (abs_nonneg _) hc
  · rw [abs_mul]
    exact mul_le_mul ha hz (abs_nonneg _) hc

theorem surface_error {d : ℕ} {R δ γ C e t : ℝ} {m n : ℕ}
    (hR : 0 < R) (hγ : 0 < γ) (he : 0 ≤ e)
    (count : δ^d * ((m:ℝ)+n) ≤ C*R^(d-1))
    (budget : e*C ≤ t) :
    γ^d * ((δ/γ)^d*((m:ℝ)+n)*e) ≤ t * R^(d-1) := by
  rw [div_pow]
  calc
    _ = e * (δ^d * ((m:ℝ)+n)) := by field_simp
    _ ≤ e * (C * R^(d-1)) := mul_le_mul_of_nonneg_left count he
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right budget (pow_pos hR _).le

end RoundDrops.Cut
