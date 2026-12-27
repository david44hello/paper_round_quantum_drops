-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.SimpleDensity

/-!
# Interaction between cells

The compatibility condition tests only pairs with two occupied cells.
This permits cutting open a periodic box in an empty region.
-/

@[expose] public section
open MeasureTheory Set QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops.Cells

variable {d : ℕ} {B : Type*} [Fintype B] {M : Model d}

def mark (Q : Cells d B) (i : B) := (Q.region i).indicator (fun _ => (1 : ℝ≥0∞))

def Compatible (Q : Cells d B) (M : Model d) (K : B → B → ℝ) (u : B → ℝ) : Prop :=
  ∀ i j, u i ≠ 0 → u j ≠ 0 →
    M.weighted (fun x y => Q.mark i x * Q.mark j y) = ENNReal.ofReal (Q.q * K i j)

def pairProducts (v : Pt d → ℝ) (x y : Pt d) :=
  ENNReal.ofReal (v x) * ENNReal.ofReal (v y)

def squares (v : Pt d → ℝ) (x : Pt d) := ENNReal.ofReal (v x ^ 2)

theorem weighted_fin {ι : Type*} [Fintype ι] (M : Model d)
    (f : ι → Pt d → Pt d → ℝ≥0∞) (hf : ∀ i, Measurable (Function.uncurry (f i))) :
    M.weighted (fun x y => ∑ i, f i x y) = ∑ i, M.weighted (f i) := by
  simpa only [tsum_fintype] using (Grid.weighted_tsum M f hf).symm

theorem expand (Q : Cells d B) (u : B → ℝ) (x : Pt d) :
    ENNReal.ofReal (Q.step u x) = ∑ i, ENNReal.ofReal (u i) * Q.mark i x := by
  rw [Q.step_map u x ENNReal.ofReal ENNReal.ofReal_zero]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x ∈ Q.region i <;> simp [mark, h]

theorem cross_integral {Q : Cells d B} {K : B → B → ℝ} {u : B → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hK : ∀ i j, 0 ≤ K i j) (h : Q.Compatible M K u) :
    M.weighted (pairProducts (Q.step u)) =
      ENNReal.ofReal (Q.q * ∑ i, ∑ j, K i j * u i * u j) := by
  let f (p : B × B) (x y : Pt d) :=
    ENNReal.ofReal (u p.1 * u p.2) * (Q.mark p.1 x * Q.mark p.2 y)
  have hm (i) : Measurable (Q.mark i) := measurable_const.indicator (Q.meas i)
  have hf (p) : Measurable (Function.uncurry (f p)) :=
    measurable_const.mul (((hm p.1).comp measurable_fst).mul ((hm p.2).comp measurable_snd))
  have eq : pairProducts (Q.step u) = fun x y => ∑ p, f p x y := by
    funext x y
    rw [pairProducts, Q.expand, Q.expand, Finset.sum_mul_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [f, ENNReal.ofReal_mul (hu i)]
    ring
  rw [eq, weighted_fin M f hf, Fintype.sum_prod_type, Finset.mul_sum,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg Q.pos.le
      (Finset.sum_nonneg (fun j _ => mul_nonneg (mul_nonneg (hK i j) (hu i)) (hu j))))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun j _ =>
    mul_nonneg Q.pos.le (mul_nonneg (mul_nonneg (hK i j) (hu i)) (hu j)))]
  apply Finset.sum_congr rfl
  intro j _
  unfold f
  rw [Model.weighted_const _ _ ENNReal.ofReal_ne_top]
  by_cases hi : u i = 0
  · simp [hi]
  by_cases hj : u j = 0
  · simp [hj]
  rw [h i j hi hj, ← ENNReal.ofReal_mul (mul_nonneg (hu i) (hu j))]
  congr 1
  ring

theorem fluctuate_identity (hM : M.Conditions) {v : Pt d → ℝ} (hv : M.admissible v) :
    M.weighted (Grid.fluct v) + 2*M.weighted (pairProducts v) =
      2 * (ENNReal.ofReal M.α * ∫⁻ x, squares v x) := by
  have hm := hv.1
  have hp : Measurable (Function.uncurry (pairProducts v)) :=
    (hm.comp measurable_fst).ennreal_ofReal.mul (hm.comp measurable_snd).ennreal_ofReal
  have hsq : Measurable (squares v) := (hm.pow_const 2).ennreal_ofReal
  have eq : (fun x y => Grid.fluct v x y + 2 * pairProducts v x y) =
      fun x y => squares v x + squares v y := by
    funext x y
    have hx := (hv.2.1 x).1
    have hy := (hv.2.1 y).1
    unfold Grid.fluct pairProducts squares
    rw [← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    have h2 : (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) := by norm_num
    rw [h2, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
    congr 1
    ring
  rw [← Model.weighted_const M 2 (by finiteness),
    ← Model.weighted_add M _ _ (show Measurable (Function.uncurry (fun x y => 2 * pairProducts v x y))
      from measurable_const.mul hp), eq,
    Model.weighted_add M (fun x _ => squares v x) (fun _ y => squares v y)
      (hsq.comp measurable_snd), Model.weighted_first hM, Model.weighted_second hM _ hsq, two_mul]

end RoundDrops.Cells
