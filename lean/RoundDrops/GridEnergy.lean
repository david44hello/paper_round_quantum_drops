-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Grid
public import RoundDrops.JumpCost

/-!
# Cost of splitting the unscaled functional on a dilated integer grid
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops.Grid

variable {d n : ℕ} {M : Model d} (a : ℝ)

def tag (i : Fin n) (x : Pt d) := Encodable.encode (index i (a • x))

def cell (i : Fin n) (j : ℕ) : Set (Pt d) := {x | tag a i x = j}

def part (v : Pt d → ℝ) (i : Fin n) (j : ℕ) := (cell a i j).indicator v

theorem measurable_cell (i : Fin n) (j : ℕ) : MeasurableSet (cell a (d := d) i j) :=
  ((measurable_of_countable Encodable.encode).comp ((measurable_index i).comp (continuous_const_smul a).measurable)) (measurableSet_singleton j)

theorem cover (i : Fin n) : (⋃ j : ℕ, cell a (d := d) i j) = univ :=
  eq_univ_of_forall fun x => mem_iUnion.mpr ⟨tag a i x, rfl⟩

theorem disjoint (i : Fin n) : Pairwise (Function.onFun Disjoint (cell a (d := d) i)) :=
  fun _ _ h => Set.disjoint_left.mpr fun _ hx hy => h (Eq.trans (Eq.symm hx) hy)

theorem valid_part (hM : M.Conditions) {v : Pt d → ℝ} (hv : M.admissible v)
    (i : Fin n) (j : ℕ) : M.admissible (part a v i j) := by
  refine ⟨hv.1.indicator (measurable_cell a i j), fun x => ?_,
    hv.2.2.indicator (measurable_cell a i j)⟩
  by_cases h : x ∈ cell a i j
  · simpa only [part, indicator_of_mem h] using hv.2.1 x
  · rw [part, indicator_of_notMem h]
    exact ⟨le_rfl, hM.positive.le⟩

theorem sum_mass {v : Pt d → ℝ} (hv : Integrable v) (i : Fin n) :
    HasSum (fun j => ∫ x, part a v i j x) (∫ x, v x) := by
  have h := hasSum_integral_iUnion (measurable_cell a i) (disjoint a i) (hv.integrableOn)
  rw [cover, setIntegral_univ] at h
  simpa only [part, integral_indicator (measurable_cell a i _)] using h

theorem sum_well (hM : M.Conditions) (v : Pt d → ℝ) (i : Fin n) :
    (∑' j, ∫⁻ x, (M.W (part a v i j x)).toENNReal) = ∫⁻ x, (M.W (v x)).toENNReal := by
  have h0 : M.W 0 = 0 := by
    simp [Model.W, (ground_reference M.gas hM.ground).zero]
  have eq (j : ℕ) (x : Pt d) : (M.W (part a v i j x)).toENNReal =
      (cell a i j).indicator (fun y => (M.W (v y)).toENNReal) x := by
    by_cases hx : x ∈ cell a i j <;> simp [part, hx, h0]
  simp_rw [eq, lintegral_indicator (measurable_cell a i _)]
  rw [← lintegral_iUnion (measurable_cell a i) (disjoint a i), cover, setLIntegral_univ]

def fluct (v : Pt d → ℝ) (x y : Pt d) := ENNReal.ofReal ((v x-v y)^2)

theorem point_cost (v : Pt d → ℝ) (i : Fin n) (x y : Pt d)
    (hx : 0 ≤ v x) (hy : 0 ≤ v y) :
    (∑' j, fluct (part a v i j) x y) = fluct v x y +
      if index i (a • x) ≠ index i (a • y) then ENNReal.ofReal (2*v x*v y) else 0 := by
  by_cases hh : tag a i x = tag a i y
  · have hxy : index i (a • x) = index i (a • y) := Encodable.encode_injective hh
    rw [tsum_eq_single (tag a i y)]
    · simp [fluct, part, cell, hh, hxy]
    · intro k hk
      simp [fluct, part, cell, hh, hk.symm]
  · have hxy : index i (a • x) ≠ index i (a • y) := fun he => hh (congrArg Encodable.encode he)
    rw [tsum_eq_sum (s := {tag a i x, tag a i y})]
    · rw [Finset.sum_pair hh, ite_eq_left hxy]
      have h1 : part a v i (tag a i x) x = v x := indicator_of_mem (show x ∈ cell a i _ from rfl) _
      have h2 : part a v i (tag a i y) y = v y := indicator_of_mem (show y ∈ cell a i _ from rfl) _
      have h3 : part a v i (tag a i x) y = 0 := indicator_of_notMem (Ne.symm hh) _
      have h4 : part a v i (tag a i y) x = 0 := indicator_of_notMem hh _
      unfold fluct
      rw [h1, h2, h3, h4, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
      congr 1
      ring
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [fluct, part, cell, Ne.symm hk.1, Ne.symm hk.2]

theorem all_shifts (ha : a ∈ Icc 0 1) (hM : M.Conditions) {v : Pt d → ℝ} (hv : M.admissible v)
    (n : ℕ) (x y : Pt d) :
    ENNReal.ofReal (M.J (x-y)) * (∑ i : Fin n, ∑' j, fluct (part a v i j) x y) ≤
    ENNReal.ofReal (M.J (x-y)) * (n * fluct v x y +
      ENNReal.ofReal ((d:ℝ)*2*M.ρ) * ENNReal.ofReal (v x)) := by
  by_cases hs : x-y ∈ Set.univ.pi (fun _ : Fin d => Icc (-1:ℝ) 1)
  · have hnear (k : Fin d) : |x k - y k| ≤ 1 := abs_le.mpr (hs k (mem_univ _))
    have hcnt := count n (a • x) (a • y) (by
      intro k
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub,
        abs_mul,abs_of_nonneg ha.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans (hnear k))
    have hx := (hv.2.1 x).1
    have hy := (hv.2.1 y).1
    have hρ := hM.positive
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp_rw [point_cost a v _ x y hx hy]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    apply add_le_add le_rfl
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcnt) (by positivity)) ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    linarith [mul_le_mul_of_nonneg_left (hv.2.1 y).2 (by positivity : 0 ≤ (d:ℝ)*2*v x)]
  · simp [Model.J, M.gas.long.support _ hs]

end RoundDrops.Grid
