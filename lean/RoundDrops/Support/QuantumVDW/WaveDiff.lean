-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.LocalGap

/-!
# Differences of internal trials
The excess over the bottom is a nonnegative quadratic form on the physical subspace.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Center

variable {d n m : ℕ} {g : Gas d} {v : Pt d → ℝ} {R : ℝ}

def plus (ψ χ : Wave d n m) : Wave d n m where
  val σ y := ψ.val σ y + χ.val σ y
  grad σ i a y := ψ.grad σ i a y + χ.grad σ i a y
  square σ := (ψ.square σ).add (χ.square σ)
  gradSquare σ i a := (ψ.gradSquare σ i a).add (χ.gradSquare σ i a)
  weak σ i a u hu hc := by
    let w : Position d n := Truncate.dir i a
    have h1 (ξ : Wave d n m) :=
      Tensor.integrable_mul_test (Tensor.locInt (ξ.gradSquare σ i a)) hu.continuous hc
    have h2 (ξ : Wave d n m) :=
      Tensor.integrable_mul_test (Tensor.locInt (ξ.square σ)) (Tensor.continuous_dir hu w)
        (Tensor.compact_dir hc w)
    simp only [add_mul]
    rw [integral_add (h1 ψ) (h1 χ), integral_add (h2 ψ) (h2 χ),
      ψ.weak σ i a u hu hc,χ.weak σ i a u hu hc,neg_add]

def diff (ψ χ : Wave d n m) := plus ψ (Truncate.scale (-1) χ)

lemma diff_val (ψ χ : Wave d n m) (σ : Fin m) (y : Position d n) :
    (diff ψ χ).val σ y = ψ.val σ y - χ.val σ y := by
  simp [diff,plus,Truncate.scale_val,sub_eq_add_neg]

lemma diff_grad (ψ χ : Wave d n m) (σ : Fin m) (i : Fin n) (a : Fin d) (y : Position d n) :
    (diff ψ χ).grad σ i a y = ψ.grad σ i a y - χ.grad σ i a y := by
  simp [diff,plus,Truncate.scale_grad,sub_eq_add_neg]

lemma Physical.plus {ψ χ : Internal g n} (hp : Physical g ψ) (hc : Physical g χ) :
    Physical g (plus ψ χ) := by
  refine ⟨fun σ => ?_,fun π σ => ?_⟩
  · filter_upwards [hp.1 σ, hc.1 σ] with y h1 h2 hne
    by_contra h
    exact hne (by simp [Center.plus,not_imp_comm.mp h1 h,not_imp_comm.mp h2 h])
  · filter_upwards [hp.2 π σ, hc.2 π σ] with y h1 h2
    simp only [Center.plus,h1,h2,mul_add]

lemma Physical.diff {ψ χ : Internal g n} (hp : Physical g ψ) (hc : Physical g χ) :
    Physical g (diff ψ χ) := by
  apply hp.plus
  refine ⟨fun σ => ?_,fun π σ => ?_⟩
  · filter_upwards [hc.1 σ] with y h1 h
    exact h1 (right_ne_zero_of_mul h)
  · filter_upwards [hc.2 π σ] with y h1
    rw [Truncate.scale_val,h1,Truncate.scale_val]
    ring

lemma cost_parallelogram (ψ χ : Wave d n m) (σ : Fin m) (y : Position d n) :
    cost (plus ψ χ) σ y + cost (diff ψ χ) σ y = 2 * (cost ψ σ y + cost χ σ y) := by
  simp only [cost,gradCost,plus,diff_grad,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [add_add_add_comm, add_add_add_comm (∑ i, ∑ a, ‖ψ.grad σ i a y‖ ^ 2), mul_add]
  congr 1
  · rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => parallelogram_law_with_norm ℂ _ _
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => parallelogram_law_with_norm ℂ _ _

lemma defect_parallelogram (ψ χ : Internal g n) (e : ℝ)
    (σ : Fin (g.spin ^ (n+1))) (y : Position d n) :
    defect g v e (plus ψ χ) σ y + defect g v e (diff ψ χ) σ y =
      2 * (defect g v e ψ σ y + defect g v e χ σ y) := by
  have hv : ‖(plus ψ χ).val σ y‖ ^ 2 + ‖(diff ψ χ).val σ y‖ ^ 2 =
      2 * (‖ψ.val σ y‖ ^ 2 + ‖χ.val σ y‖ ^ 2) := by
    rw [diff_val]
    exact parallelogram_law_with_norm ℂ _ _
  unfold defect
  linear_combination g.K * (cost_parallelogram ψ χ σ y) + (interaction v (anchored y) - e) * hv

theorem excess_diff (hv : IsShortForce v R) {ψ χ : Internal g n}
    (hp : Physical g ψ) (hc : Physical g χ) :
    excess g v (diff ψ χ) ≤ 2 * (excess g v ψ + excess g v χ) := by
  refine (le_add_of_nonneg_left (excess_nonneg hv (hp.plus hc))).trans (le_of_eq ?_)
  unfold excess
  rw [← defect_total hv (hp.plus hc),← defect_total hv (hp.diff hc),
    ← defect_total hv hp, ← defect_total hv hc,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_add (defect_int hv (hp.plus hc) σ _) (defect_int hv (hp.diff hc) σ _),
    ← integral_add (defect_int hv hp σ _) (defect_int hv hc σ _), ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => defect_parallelogram ψ χ _ σ y)

end QuantumVDW.Center
