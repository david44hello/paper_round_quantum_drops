-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Model
public import RoundDrops.Support.QuantumVDW.SquareWell

/-!
# The geometric covering step for bound clusters

Section 7.8 of the companion paper: on the unit sphere of the space
`∑ i, x i = 0` some division of the particles into two groups has all distances between
the groups larger than `N⁻²`.
-/

@[expose] public section

open Finset

namespace QuantumVDW.Sphere

section Growth

variable {E : Type*} [SeminormedAddCommGroup E] {N : ℕ}

/-- All proper nonempty groups are linked to their complement by a step of length at most `ε`. -/
def Linked (x : Fin N → E) (ε : ℝ) : Prop :=
  ∀ A : Finset (Fin N), A.Nonempty → A ≠ univ → ∃ i ∈ A, ∃ j ∉ A, ‖x i - x j‖ ≤ ε

/-- Growing the group of `i₀` one particle at a time. -/
theorem exists_reachable {x : Fin N → E} {ε : ℝ} (h : Linked x ε) (i₀ : Fin N) (k : ℕ)
    (hk : k + 1 ≤ N) :
    ∃ A : Finset (Fin N), i₀ ∈ A ∧ A.card = k + 1 ∧ ∀ i ∈ A, ‖x i - x i₀‖ ≤ k * ε := by
  induction k with
  | zero => exact ⟨{i₀}, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨A, h0, hc, hA⟩ := ih (by omega)
    have hne : A ≠ univ := by
      intro hu
      rw [hu, card_univ, Fintype.card_fin] at hc
      omega
    obtain ⟨i, hi, j, hj, hij⟩ := h A ⟨i₀, h0⟩ hne
    have hε : 0 ≤ ε := (norm_nonneg _).trans hij
    refine ⟨insert j A, mem_insert_of_mem h0, by rw [card_insert_of_notMem hj, hc], fun l hl => ?_⟩
    push_cast
    rcases mem_insert.1 hl with hl | hl
    · rw [hl]
      have h1 := norm_sub_le_norm_sub_add_norm_sub (x j) (x i) (x i₀)
      have h2 := hA i hi
      rw [norm_sub_rev] at hij
      linarith
    · have h2 := hA l hl
      linarith

/-- In a linked configuration all distances are at most `(N - 1) ε`. -/
theorem norm_sub_le_of_linked {x : Fin N → E} {ε : ℝ} (h : Linked x ε) (i j : Fin N) :
    ‖x i - x j‖ ≤ ((N : ℝ) - 1) * ε := by
  have hN : 0 < N := i.pos
  obtain ⟨A, -, hc, hA⟩ := exists_reachable h j (N - 1) (by omega)
  have hu : A = univ := by
    rw [← card_eq_iff_eq_univ, Fintype.card_fin]
    omega
  have h1 := hA i (hu ▸ mem_univ i)
  rwa [Nat.cast_sub hN, Nat.cast_one] at h1

/-- With center of mass zero all particles are within `(N - 1) ε` of the origin. -/
theorem norm_le_of_linked [NormedSpace ℝ E] {x : Fin N → E} {ε : ℝ} (h : Linked x ε)
    (hsum : ∑ i, x i = 0) (i : Fin N) : ‖x i‖ ≤ ((N : ℝ) - 1) * ε := by
  have hN : (0 : ℝ) < N := by exact_mod_cast i.pos
  have h1 : (N : ℝ) • x i = ∑ j, (x i - x j) := by
    rw [sum_sub_distrib, hsum, sub_zero, sum_const, card_univ, Fintype.card_fin,
      Nat.cast_smul_eq_nsmul]
  have h2 : (N : ℝ) * ‖x i‖ ≤ N * (((N : ℝ) - 1) * ε) := by
    calc (N : ℝ) * ‖x i‖ = ‖(N : ℝ) • x i‖ := by rw [norm_smul, Real.norm_of_nonneg hN.le]
      _ ≤ ∑ j, ‖x i - x j‖ := by rw [h1]; exact norm_sum_le _ _
      _ ≤ ∑ _j : Fin N, ((N : ℝ) - 1) * ε := sum_le_sum fun j _ => norm_sub_le_of_linked h i j
      _ = N * (((N : ℝ) - 1) * ε) := by simp
  exact le_of_mul_le_mul_left h2 hN

end Growth

variable {d N : ℕ}

/-- The Euclidean length of a configuration. -/
noncomputable def radius (x : Position d N) : ℝ := Real.sqrt (∑ i, eucl (x i) ^ 2)

lemma radius_nonneg (x : Position d N) : 0 ≤ radius x := Real.sqrt_nonneg _

lemma sq_radius (x : Position d N) : radius x ^ 2 = ∑ i, eucl (x i) ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma eucl_sub_eq_norm (x y : Pt d) :
    eucl (x - y) = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) - WithLp.toLp 2 y‖ := by
  rw [eucl_eq_norm]; rfl

/-- If all groups are linked with steps `ε`, each particle is within `(N - 1) ε` of zero. -/
theorem eucl_le_of_linked {x : Position d N} {ε : ℝ} (hsum : ∑ i, x i = 0)
    (h : ∀ A : Finset (Fin N), A.Nonempty → A ≠ univ → ∃ i ∈ A, ∃ j ∉ A, eucl (x i - x j) ≤ ε)
    (i : Fin N) : eucl (x i) ≤ ((N : ℝ) - 1) * ε := by
  rw [eucl_eq_norm]
  refine norm_le_of_linked (x := fun i => (WithLp.toLp 2 (x i) : EuclideanSpace ℝ (Fin d)))
    (fun A hA hA' => ?_) ?_ i
  · obtain ⟨i, hi, j, hj, hij⟩ := h A hA hA'
    exact ⟨i, hi, j, hj, by rwa [← eucl_sub_eq_norm]⟩
  · rw [← WithLp.toLp_sum, hsum, WithLp.toLp_zero]

end QuantumVDW.Sphere
