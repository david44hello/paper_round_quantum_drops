-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Sphere

/-!
# The finite open cover of the sphere by the divisions into two groups

Section 7.8 of the companion paper.
-/

@[expose] public section

open Finset Filter Topology

namespace QuantumVDW.Sphere

variable {d N : ℕ}

lemma eucl_smul (t : ℝ) (y : Pt d) : eucl (t • y) = |t| * eucl y := by
  rw [eucl_eq_norm, eucl_eq_norm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

lemma radius_smul {t : ℝ} (ht : 0 ≤ t) (x : Position d N) : radius (t • x) = t * radius x := by
  unfold radius
  simp only [Pi.smul_apply, eucl_smul, mul_pow, sq_abs]
  rw [← mul_sum, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

lemma eucl_le_radius (x : Position d N) (i : Fin N) : eucl (x i) ≤ radius x :=
  Real.le_sqrt_of_sq_le
    (single_le_sum (f := fun i => eucl (x i) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))

lemma norm_le_radius (x : Position d N) : ‖x‖ ≤ radius x :=
  (pi_norm_le_iff_of_nonneg (radius_nonneg x)).2 fun i =>
    (norm_le_eucl (x i)).trans (eucl_le_radius x i)

lemma radius_pos {x : Position d N} (hx : x ≠ 0) : 0 < radius x :=
  (norm_pos_iff.2 hx).trans_le (norm_le_radius x)

lemma radius_comp_perm (x : Position d N) (π : Equiv.Perm (Fin N)) :
    radius (x ∘ π) = radius x := by
  unfold radius
  congr 1
  exact Equiv.sum_comp π fun i => eucl (x i) ^ 2

/-- The cone over `U_A`. -/
def cone (d : ℕ) (A : Finset (Fin N)) : Set (Position d N) :=
  {x | ∀ i ∈ A, ∀ j ∉ A, radius x * (N : ℝ)⁻¹ ^ 2 < eucl (x i - x j)}

/-- The divisions into two groups that are not empty, given by the first group. -/
def divisions (N : ℕ) : Finset (Finset (Fin N)) :=
  univ.filter fun A => A.Nonempty ∧ A ≠ univ

lemma mem_divisions {A : Finset (Fin N)} : A ∈ divisions N ↔ A.Nonempty ∧ A ≠ univ := by
  simp [divisions]

/-- Outside of a large ball the two groups of a cone are farther apart than the range `R`. -/
theorem range_lt_of_mem_cone {x : Position d N} {A : Finset (Fin N)} (hx : x ∈ cone d A) {R : ℝ}
    (hR : R * (N : ℝ) ^ 2 ≤ radius x) {i j : Fin N} (hi : i ∈ A) (hj : j ∉ A) :
    R < eucl (x i - x j) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast i.pos
  refine lt_of_le_of_lt ?_ (hx i hi j hj)
  calc R = R * (N : ℝ) ^ 2 * (N : ℝ)⁻¹ ^ 2 := by field_simp
    _ ≤ radius x * (N : ℝ)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hR (by positivity)

end QuantumVDW.Sphere
