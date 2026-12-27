-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Model

/-!
# Finite group part of the symmetrized product
-/

@[expose] public section

noncomputable section

namespace QuantumVDW.Tensor

/-- A family on a finite group that is supported on one left coset of `H` and constant there:
the square of the sum is the order of `H` times the sum of the squares. -/
theorem norm_sum_sq_of_coset {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (F : G → ℂ)
    (h1 : ∀ p k, k ∈ H → F (p * k) = F p)
    (h2 : ∀ p q, F p ≠ 0 → F q ≠ 0 → p⁻¹ * q ∈ H) :
    ‖∑ p, F p‖ ^ 2 = (Nat.card H : ℝ) * ∑ p, ‖F p‖ ^ 2 := by
  classical
  by_cases hz : ∀ p, F p = 0
  · simp [hz]
  push Not at hz
  obtain ⟨p, hp⟩ := hz
  have key : ∀ k, F (p * k) = if k ∈ H then F p else 0 := by
    intro k
    split_ifs with hk
    · exact h1 p k hk
    · by_contra hne
      exact hk (by simpa using h2 p (p * k) hp hne)
  have hcard : Nat.card H = (Finset.univ.filter (fun k => k ∈ H)).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _
  rw [← Equiv.sum_comp (Equiv.mulLeft p) F, ← Equiv.sum_comp (Equiv.mulLeft p) (fun q => ‖F q‖ ^ 2)]
  simp only [Equiv.coe_mulLeft, key]
  have hsq : ∀ k, ‖if k ∈ H then F p else 0‖ ^ 2 = if k ∈ H then ‖F p‖ ^ 2 else 0 := by
    intro k; split_ifs <;> simp
  simp only [hsq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard, norm_mul,
    Complex.norm_natCast]
  ring

/-- Permutations of `n + m` labels that keep the first `n` labels together. -/
def block (n m : ℕ) : Subgroup (Equiv.Perm (Fin (n + m))) where
  carrier := {k | ∀ i, (k i).val < n ↔ i.val < n}
  one_mem' := by intro i; rfl
  mul_mem' := by intro a b ha hb i; exact (ha (b i)).trans (hb i)
  inv_mem' := by
    intro a ha i
    have := ha (a⁻¹ i)
    simpa using this.symm

theorem mem_block_of_left {n m : ℕ} {k : Equiv.Perm (Fin (n + m))}
    (h : ∀ i, i.val < n → (k i).val < n) : k ∈ block n m := by
  classical
  have hs : (Finset.univ.filter fun i : Fin (n + m) => i.val < n).map k.toEmbedding =
      Finset.univ.filter fun i : Fin (n + m) => i.val < n := by
    refine Finset.eq_of_subset_of_card_le ?_ (by simp)
    intro j hj
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    obtain ⟨i, hi, rfl⟩ := hj
    exact h i hi
  intro i
  refine ⟨fun hi => ?_, h i⟩
  have : k i ∈ (Finset.univ.filter fun i : Fin (n + m) => i.val < n).map k.toEmbedding := by
    rw [hs]; simpa using hi
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at this
  obtain ⟨j, hj, hji⟩ := this
  rwa [← k.injective hji]

/-- A block permutation is a pair of permutations, with the product of the signs. -/
theorem block_split {n m : ℕ} {k : Equiv.Perm (Fin (n + m))} (hk : k ∈ block n m) :
    ∃ (a : Equiv.Perm (Fin n)) (b : Equiv.Perm (Fin m)),
      (∀ i, k (Fin.castAdd m i) = Fin.castAdd m (a i)) ∧
      (∀ j, k (Fin.natAdd n j) = Fin.natAdd n (b j)) ∧
      Equiv.Perm.sign k = Equiv.Perm.sign a * Equiv.Perm.sign b := by
  let k' : Equiv.Perm (Fin n ⊕ Fin m) := finSumFinEquiv.symm.permCongr k
  have happ : ∀ s, k' s = finSumFinEquiv.symm (k (finSumFinEquiv s)) := fun s => rfl
  have hmem : k' ∈ (Equiv.Perm.sumCongrHom (Fin n) (Fin m)).range := by
    apply Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
    rintro _ ⟨i, rfl⟩
    have h : (k (Fin.castAdd m i)).val < n := (hk _).2 (by simp)
    refine ⟨⟨_, h⟩, ?_⟩
    rw [happ, Equiv.eq_symm_apply]
    ext
    simp
  obtain ⟨⟨a, b⟩, hab⟩ := hmem
  have hab' : ∀ s, k (finSumFinEquiv s) = finSumFinEquiv (Equiv.Perm.sumCongr a b s) := by
    intro s
    have h1 : k' s = Equiv.Perm.sumCongr a b s := by rw [← hab]; rfl
    rw [happ, Equiv.symm_apply_eq] at h1
    exact h1
  refine ⟨a, b, fun i => by simpa using hab' (Sum.inl i), fun j => by simpa using hab' (Sum.inr j), ?_⟩
  have h2 : Equiv.Perm.sign k' = Equiv.Perm.sign k := Equiv.Perm.sign_permCongr _ _
  rw [← h2, ← hab]
  exact Equiv.Perm.sign_sumCongr a b

section Character
variable {n m : ℕ} (s : Statistics)

theorem character_mul (p q : Equiv.Perm (Fin n)) :
    s.character (p * q) = s.character p * s.character q := by
  cases s <;> simp [Statistics.character]

theorem character_mul_self (p : Equiv.Perm (Fin n)) : s.character p * s.character p = 1 := by
  cases s
  · simp [Statistics.character]
  · rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [Statistics.character, h]

theorem norm_character (p : Equiv.Perm (Fin n)) : ‖s.character p‖ = 1 := by
  cases s
  · simp [Statistics.character]
  · rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [Statistics.character, h]

theorem character_block {k : Equiv.Perm (Fin (n + m))} {a : Equiv.Perm (Fin n)}
    {b : Equiv.Perm (Fin m)} (h : Equiv.Perm.sign k = Equiv.Perm.sign a * Equiv.Perm.sign b) :
    s.character k = s.character a * s.character b := by
  cases s <;> simp [Statistics.character, h]

end Character

end QuantumVDW.Tensor
