-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Tensor.Group
public import RoundDrops.Support.QuantumVDW.Tensor.Coords

/-!
# Symmetrization of functions supported in two disjoint regions

`J` is an index set on which the permutations act: one point for the wave function itself, and
the labels of the particles for its gradient.
-/

@[expose] public section

open MeasureTheory Set Function Filter

noncomputable section

namespace QuantumVDW.Tensor

variable {d n m N s : ℕ}

/-- Terms of the symmetrized sum that belong to different cosets have disjoint supports. -/
theorem ae_core (st : Statistics) {J : Type*} {A B : Set (Pt d)} (hAB : Disjoint A B)
    (act : Equiv.Perm (Fin (n + m)) → Equiv.Perm J)
    (hact : ∀ p k j, act (p * k) j = act k (act p j))
    (P : Spins s (n + m) → J → Position d (n + m) → ℂ)
    (hsym : ∀ k ∈ block n m, ∀ τ j, ∀ᵐ y : Position d (n + m),
      P (τ ∘ k) (act k j) (y ∘ k) = st.character k * P τ j y)
    (hsupp : ∀ τ j, ∀ᵐ y : Position d (n + m), P τ j y ≠ 0 →
      (∀ i, y (Fin.castAdd m i) ∈ A) ∧ ∀ i, y (Fin.natAdd n i) ∈ B)
    (τ : Spins s (n + m)) (j : J) :
    ∀ᵐ x : Position d (n + m),
      ‖∑ p : Equiv.Perm (Fin (n + m)), st.character p * P (τ ∘ p) (act p j) (x ∘ p)‖ ^ 2 =
        (Nat.card (block n m) : ℝ) *
          ∑ p : Equiv.Perm (Fin (n + m)), ‖P (τ ∘ p) (act p j) (x ∘ p)‖ ^ 2 := by
  have h1 : ∀ᵐ x : Position d (n + m), ∀ p k : Equiv.Perm (Fin (n + m)), k ∈ block n m →
      P (τ ∘ ⇑(p * k)) (act (p * k) j) (x ∘ ⇑(p * k)) =
        st.character k * P (τ ∘ p) (act p j) (x ∘ p) := by
    refine ae_all_iff.2 fun p => ae_all_iff.2 fun k => ?_
    by_cases hk : k ∈ block n m
    · filter_upwards [ae_perm p (hsym k hk (τ ∘ p) (act p j))] with x hx _
      rw [hact]
      exact hx
    · exact .of_forall fun x h => absurd h hk
  have h2 : ∀ᵐ x : Position d (n + m), ∀ p : Equiv.Perm (Fin (n + m)),
      P (τ ∘ p) (act p j) (x ∘ p) ≠ 0 →
        (∀ i, x (p (Fin.castAdd m i)) ∈ A) ∧ ∀ i, x (p (Fin.natAdd n i)) ∈ B :=
    ae_all_iff.2 fun p => ae_perm p (hsupp _ _)
  filter_upwards [h1, h2] with x hx1 hx2
  have key := norm_sum_sq_of_coset (block n m)
    (fun p => st.character p * P (τ ∘ p) (act p j) (x ∘ p)) ?_ ?_
  · simpa only [norm_mul, norm_character, one_mul] using key
  · intro p k hk
    simp only [hx1 p k hk, character_mul]
    linear_combination (st.character p * P (τ ∘ p) (act p j) (x ∘ p)) * character_mul_self st k
  · intro p q hp hq
    have hp' := hx2 p (right_ne_zero_of_mul hp)
    have hq' := hx2 q (right_ne_zero_of_mul hq)
    apply mem_block_of_left
    intro i hi
    by_contra hlt
    obtain ⟨i0, rfl⟩ : ∃ i0 : Fin n, i = Fin.castAdd m i0 := ⟨⟨i, hi⟩, by ext; simp⟩
    obtain ⟨j0, hj0⟩ : ∃ j0 : Fin m, (p⁻¹ * q) (Fin.castAdd m i0) = Fin.natAdd n j0 := by
      refine ⟨⟨((p⁻¹ * q) (Fin.castAdd m i0)).val - n, by omega⟩, ?_⟩
      ext
      simp only [Fin.val_natAdd]
      omega
    have h3 : p (Fin.natAdd n j0) = q (Fin.castAdd m i0) := by rw [← hj0]; simp
    exact Set.disjoint_left.1 hAB (hq'.1 i0) (h3 ▸ hp'.2 j0)

/-- The integral of the square of a symmetrized sum against a symmetric weight. -/
theorem sum_integral_symm (st : Statistics) {J : Type*} [Fintype J]
    (act : Equiv.Perm (Fin N) → Equiv.Perm J)
    (W : Position d N → ℝ) (hW : ∀ (p : Equiv.Perm (Fin N)) x, W (x ∘ p) = W x)
    (P : Spins s N → J → Position d N → ℂ) (h : ℝ)
    (hcore : ∀ τ j, ∀ᵐ x : Position d N,
      ‖∑ p : Equiv.Perm (Fin N), st.character p * P (τ ∘ p) (act p j) (x ∘ p)‖ ^ 2 =
        h * ∑ p : Equiv.Perm (Fin N), ‖P (τ ∘ p) (act p j) (x ∘ p)‖ ^ 2)
    (hint : ∀ τ j, Integrable fun x => W x * ‖P τ j x‖ ^ 2) :
    ∑ τ, ∑ j, ∫ x : Position d N,
        W x * ‖∑ p : Equiv.Perm (Fin N), st.character p * P (τ ∘ p) (act p j) (x ∘ p)‖ ^ 2 =
      h * (N.factorial : ℝ) * ∑ τ, ∑ j, ∫ x, W x * ‖P τ j x‖ ^ 2 := by
  let I : Spins s N → J → ℝ := fun τ j => ∫ x, W x * ‖P τ j x‖ ^ 2
  have h1 : ∀ τ j, (∫ x : Position d N,
      W x * ‖∑ p : Equiv.Perm (Fin N), st.character p * P (τ ∘ p) (act p j) (x ∘ p)‖ ^ 2) =
      ∑ p : Equiv.Perm (Fin N), h * I (τ ∘ p) (act p j) := by
    intro τ j
    calc _ = ∫ x : Position d N, ∑ p : Equiv.Perm (Fin N),
              h * (W (x ∘ p) * ‖P (τ ∘ p) (act p j) (x ∘ p)‖ ^ 2) := by
          refine integral_congr_ae ?_
          filter_upwards [hcore τ j] with x hx
          rw [hx]
          simp only [hW, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
      _ = _ := by
          rw [integral_finsetSum]
          · refine Finset.sum_congr rfl fun p _ => ?_
            rw [integral_const_mul, integral_perm p (fun y => W y * ‖P (τ ∘ p) (act p j) y‖ ^ 2)]
          · intro p _
            exact ((measurePreserving_permE p).integrable_comp_of_integrable
              (hint (τ ∘ p) (act p j))).const_mul h
  have h2 : ∀ p : Equiv.Perm (Fin N),
      ∑ τ : Spins s N, ∑ j, h * I (τ ∘ p) (act p j) = h * ∑ τ, ∑ j, I τ j := by
    intro p
    have h3 : ∀ τ : Spins s N, ∑ j, h * I (τ ∘ p) (act p j) = h * ∑ j, I (τ ∘ p) j := by
      intro τ
      rw [Equiv.sum_comp (act p) (fun j => h * I (τ ∘ p) j), Finset.mul_sum]
    simp only [h3, ← Finset.mul_sum]
    congr 1
    exact (Equiv.arrowCongr p.symm (Equiv.refl (Fin s))).sum_comp (fun τ => ∑ j, I τ j)
  simp only [h1]
  calc ∑ τ : Spins s N, ∑ j, ∑ p : Equiv.Perm (Fin N), h * I (τ ∘ p) (act p j)
      = ∑ τ : Spins s N, ∑ p : Equiv.Perm (Fin N), ∑ j, h * I (τ ∘ p) (act p j) :=
        Finset.sum_congr rfl fun τ _ => Finset.sum_comm
    _ = ∑ p : Equiv.Perm (Fin N), ∑ τ : Spins s N, ∑ j, h * I (τ ∘ p) (act p j) := Finset.sum_comm
    _ = _ := by
        simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]
        simp only [I]
        ring

end QuantumVDW.Tensor
