-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.Tiles

/-!
# The exterior of a bounded cluster on an expanding torus

Use a subsequence of odd periods 16w+1. A site outside the central
cube has a straight path of 3w zero labels starting there, obtained
by moving parallel to a different coordinate axis. Its wall must be
visible. Connectivity of the whole complement is unnecessary.
-/

@[expose] public section
open Set QuantumVDW
noncomputable section
namespace RoundDrops

variable {B : Type*} {d : ℕ}

namespace Chart
variable (C : Chart d B)

variable {C} {A : Finset B}

theorem outside_sparse (hd : 2 ≤ d) (W : C.Labels A)
    (hzero : ∀ i, ¬C.inner i → W.zero i) (i : B) (hi : ¬C.inner i) : i ∉ A := by
  classical
  have hi0 := hzero i hi
  unfold inner at hi
  push Not at hi
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b,hb⟩ : ∃ b : Fin d, b ≠ a := by
    let j : Fin d := ⟨0, by omega⟩
    let k : Fin d := ⟨1, by omega⟩
    by_cases hj : j = a
    · exact ⟨k, by rw [← hj]; exact Fin.ne_of_val_ne (by decide : (1:ℕ) ≠ 0)⟩
    exact ⟨j,hj⟩
  let path (n : ℕ) (t : Fin d) : ℤ :=
    if t = b then (if 0 ≤ C.loc i b then C.loc i b - n else C.loc i b + n)
    else C.loc i t
  have stay (n : ℕ) (hn : n ≤ 3*C.w) : ∃ j ∈ W.component i, C.loc j = path n := by
    induction n with
    | zero =>
      refine ⟨i, W.start i hi0, ?_⟩
      funext t
      by_cases ht : t = b <;> simp [path, ht]
    | succ n ih =>
      obtain ⟨j,hj,hj'⟩ := ih (by omega)
      obtain ⟨k,hk⟩ := C.covers (path (n+1)) (by
        intro t
        have h := abs_le.mp (C.valid i t)
        by_cases ht : t = b
        · subst t
          simp only [path, ite_true, Nat.cast_add, Nat.cast_one]
          rw [abs_le]
          split <;> omega
        · simpa [path, ht] using C.valid i t)
      refine ⟨k, W.step i j k hj ?_ (hzero k ?_), hk⟩
      · intro t
        rw [hj', hk]
        simp only [path, Nat.cast_add, Nat.cast_one]
        rw [abs_le]
        split_ifs <;> omega
      · intro h
        have h' := h a
        rw [hk] at h'
        exact ha.not_ge (by simpa [path, Ne.symm hb] using h')
  obtain ⟨j,hj,hj'⟩ := stay (3*C.w) le_rfl
  have hdist : C.distant i j := by
    refine ⟨b, ?_⟩
    have hw := C.pos
    rw [hj']
    simp only [path, ite_true, Nat.cast_mul, Nat.cast_ofNat]
    rw [lt_abs, abs_le]
    split <;> omega
  exact fun h => W.near i (W.large i j hi0 hj hdist) h hi0

theorem inside_bound {δ : ℝ} (hδ : 0 < δ) {i : B} (hi : C.inner i)
    {x : Pt d} (hx : x ∈ tile δ (C.loc i)) : ‖x‖ ≤ δ*(3*C.w+1) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ δ*(3*C.w+1))).mpr
  intro j
  have h : |(C.loc i j : ℝ)| ≤ 3*C.w := by exact_mod_cast hi j
  obtain ⟨hl, hr⟩ := abs_le.mp h
  obtain ⟨hl', hr'⟩ := hx j (mem_univ _)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hl hδ.le, mul_le_mul_of_nonneg_left hr hδ.le]

end Chart
end RoundDrops
