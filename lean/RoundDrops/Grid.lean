-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

/-!
# Counting the shifts that cut an interacting pair

Use the same shift in every coordinate. For any fixed coordinate at
most one shift out of n separates two points at distance at most one.
-/

@[expose] public section
open Finset QuantumVDW Set
noncomputable section
namespace RoundDrops.Grid

variable {n d : ℕ}

def interval (i : Fin n) (x : ℝ) : ℤ := ⌊(x - i.val) / n⌋

def index (i : Fin n) (x : Pt d) : Fin d → ℤ := fun j => interval i (x j)

theorem measurable_index (i : Fin n) : Measurable (index (d := d) i) := by
  unfold index interval
  fun_prop

theorem limits (i : Fin n) (x : ℝ) :
    (interval i x : ℝ)*n + i.val ≤ x ∧ x < ((interval i x : ℝ)+1)*n + i.val := by
  have hn : (0:ℝ) < n := by exact_mod_cast i.pos
  constructor
  · exact (le_sub_iff_add_le).mp ((le_div_iff₀ hn).mp (Int.floor_le _))
  · exact (sub_lt_iff_lt_add).mp ((div_lt_iff₀ hn).mp (Int.lt_floor_add_one _))

private theorem boundary (i : Fin n) {x y : ℝ} (hxy : x ≤ y)
    (hne : interval i x ≠ interval i y) :
    ∃ k : ℤ, x < ((k*n+i.val : ℤ) : ℝ) ∧ ((k*n+i.val : ℤ) : ℝ) ≤ y := by
  have h : interval i x < interval i y :=
    lt_of_le_of_ne (Int.floor_mono (div_le_div_of_nonneg_right
      (sub_le_sub hxy le_rfl) (Nat.cast_nonneg n))) hne
  have h' : (interval i x:ℝ)+1 ≤ interval i y := by
    exact_mod_cast (show interval i x + 1 ≤ interval i y by omega)
  refine ⟨interval i y, ?_⟩
  push_cast
  exact ⟨(limits i x).2.trans_le (add_le_add_left (mul_le_mul_of_nonneg_right h'
    (Nat.cast_nonneg n)) _), (limits i y).1⟩

private theorem unique_ordered {x y : ℝ} (hxy : x ≤ y) (h : y-x ≤ 1)
    (i j : Fin n) (hi : interval i x ≠ interval i y) (hj : interval j x ≠ interval j y) :
    i = j := by
  obtain ⟨a, ha, ha'⟩ := boundary i hxy hi
  obtain ⟨b, hb, hb'⟩ := boundary j hxy hj
  have h₁ : a*n+i.val < b*n+j.val+(1:ℤ) := by
    exact_mod_cast (show ((a*n+i.val:ℤ):ℝ) < ((b*n+j.val:ℤ):ℝ)+1 by linarith)
  have h₂ : b*n+j.val < a*n+i.val+(1:ℤ) := by
    exact_mod_cast (show ((b*n+j.val:ℤ):ℝ) < ((a*n+i.val:ℤ):ℝ)+1 by linarith)
  have he : a*n+i.val = b*n+j.val := by omega
  have he' := congrArg (fun z : ℤ => z % n) he
  have hmi : (i.val : ℤ) % n = i.val :=
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.isLt)
  have hmj : (j.val : ℤ) % n = j.val :=
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.isLt)
  simp only [Int.add_emod, Int.mul_emod_left, zero_add, hmi, hmj] at he'
  exact Fin.ext (by exact_mod_cast he')

theorem unique {x y : ℝ} (h : |x-y| ≤ 1) (i j : Fin n)
    (hi : interval i x ≠ interval i y) (hj : interval j x ≠ interval j y) : i = j := by
  rcases le_total x y with hxy | hxy
  · exact unique_ordered hxy (by linarith [(abs_le.mp h).1]) i j hi hj
  · exact unique_ordered hxy (abs_le.mp h).2 i j hi.symm hj.symm

theorem count (n : ℕ) (x y : Pt d) (h : ∀ k, |x k - y k| ≤ 1) :
    (Finset.univ.filter (fun i : Fin n => index i x ≠ index i y)).card ≤ d := by
  let S := fun k : Fin d => Finset.univ.filter
    (fun i : Fin n => interval i (x k) ≠ interval i (y k))
  have hcard (k) : (S k).card ≤ 1 :=
    Finset.card_le_one.mpr fun i hi j hj => unique (h k) i j
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hsub : Finset.univ.filter (fun i : Fin n => index i x ≠ index i y) ⊆
      Finset.univ.biUnion S := by
    intro i hi
    obtain ⟨k, hk⟩ := Function.ne_iff.mp (Finset.mem_filter.mp hi).2
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hk⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  exact (Finset.sum_le_sum fun k _ => hcard k).trans (by simp)

end RoundDrops.Grid
