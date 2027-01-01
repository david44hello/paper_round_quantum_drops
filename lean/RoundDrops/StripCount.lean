-- Copyright (C) Dave Goel 2026--now. See LICENSE and NOTICE for earlier material.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.Support.QuantumVDW.PackingCount

/-!
# Hard-core counts in boundary strips

Subdivide each coordinate into intervals of length 1/(d+1). For a ≥ 0 and l ≥ 1,
a box of thickness a and other sides l contains at most C(d,a) l^(d-1)
particles separated by distances at least one. Sum this bound over the two faces of every axis.
-/

@[expose] public section
open MeasureTheory Set QuantumVDW
noncomputable section
namespace RoundDrops.Strip
variable {d n : ℕ} {x : Position d n} {a l : ℝ}

theorem rectangle (hx : separated x) (s : Finset (Fin n)) (v w : Pt d)
    (hw : ∀ k, 0 ≤ w k)
    (h : ∀ i ∈ s, ∀ k, v k ≤ x i k ∧ x i k ≤ v k+w k) :
    (s.card:ℝ) ≤ ∏ k, (((d:ℝ)+1)*w k+2) := by
  let F : Finset (Fin d → ℤ) := Fintype.piFinset fun k =>
    Finset.Icc ⌊((d:ℝ)+1)*v k⌋ ⌊((d:ℝ)+1)*(v k+w k)⌋
  have hsub : s.card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun i => Packing.cell (x i)) ?_
      (Packing.cell_injective hx).injOn
    intro i hi
    simp only [F,Finset.mem_coe,Fintype.mem_piFinset,Finset.mem_Icc,Packing.cell]
    intro k
    obtain ⟨hl,hu⟩ := h i hi k
    exact ⟨Int.floor_le_floor (by gcongr), Int.floor_le_floor (by gcongr)⟩
  refine (Nat.cast_le (α := ℝ)).mpr hsub |>.trans ?_
  simp only [F,Fintype.card_piFinset,Nat.cast_prod]
  refine Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => ?_
  have hle : ⌊((d:ℝ)+1)*v k⌋ ≤ ⌊((d:ℝ)+1)*(v k+w k)⌋ :=
    Int.floor_le_floor (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hw k)) (by positivity))
  rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le (((d:ℝ)+1)*(v k+w k)),Int.lt_floor_add_one (((d:ℝ)+1)*v k)]

def factor (d : ℕ) (a : ℝ) := (2*d)*(((d:ℝ)+1)*a+2)*(d+3)^(d-1)

theorem face (hx : separated x) (ha : 0 ≤ a) (hl : 1 ≤ l) (j : Fin d) (b : ℝ)
    (s : Finset (Fin n)) (hall : ∀ i k, x i k ∈ Icc 0 l)
    (h : ∀ i ∈ s, x i j ∈ Icc b (b+a)) :
    (s.card:ℝ) ≤ (((d:ℝ)+1)*a+2)*(d+3)^(d-1)*l^(d-1) := by
  let w := fun k : Fin d => if k = j then a else l
  let v := fun k : Fin d => if k = j then b else 0
  have h₀ : ∀ k, 0 ≤ w k := fun k => by unfold w; split <;> linarith
  have f := rectangle hx s v w h₀ (by
    intro i hi k
    by_cases hk : k = j
    · subst k
      simpa [v,w] using h i hi
    · simpa [v,w,hk] using hall i k)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)] at f
  refine f.trans ?_
  have he : (∏ k ∈ Finset.univ.erase j, (((d:ℝ)+1)*w k+2)) = (((d:ℝ)+1)*l+2)^(d-1) := by
    rw [← show (Finset.univ.erase j).card = d-1 by simp, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun k hk => by simp [w,(Finset.mem_erase.mp hk).1]
  rw [he, show w j = a by simp [w],mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by have := zero_le_one.trans hl; positivity) (by linarith) _) (by positivity)

theorem count (ha : 0 ≤ a) (hl : 1 ≤ l) (h : band d a l n) :
    (n:ℝ) ≤ factor d a*l^(d-1) := by
  classical
  obtain ⟨x,hx,hall,hband⟩ := h
  let S (j : Fin d) := Finset.univ.filter (fun i => x i j ≤ a)
  let T (j : Fin d) := Finset.univ.filter (fun i => l-a ≤ x i j)
  have hc : (Finset.univ : Finset (Fin n)) ⊆ Finset.univ.biUnion (fun j => S j ∪ T j) := by
    intro i _
    obtain ⟨j,hj⟩ := hband i
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _, by simpa [S,T] using hj⟩
  have hs := (Finset.card_le_card hc).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum (fun j _ => Finset.card_union_le (S j) (T j))))
  rw [Finset.card_univ,Fintype.card_fin] at hs
  have hs' := (Nat.cast_le (α := ℝ)).mpr hs
  simp only [Nat.cast_sum,Nat.cast_add] at hs'
  have hfaces (j) := add_le_add
    (face hx ha hl j 0 (S j) hall (fun i hi =>
      ⟨(hall i j).1,by simpa using (Finset.mem_filter.mp hi).2⟩))
    (face hx ha hl j (l-a) (T j) hall (fun i hi =>
      ⟨(Finset.mem_filter.mp hi).2,by linarith [(hall i j).2]⟩))
  refine hs'.trans ((Finset.sum_le_sum fun j _ => hfaces j).trans ?_)
  rw [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold factor
  exact le_of_eq (by ring)

end RoundDrops.Strip
