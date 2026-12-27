-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.CenterSlice

/-!
# Integrands for the energy relative to the center of mass
The bounded force is evaluated only on the hard-core support of the wave.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Center

variable {d n m : ℕ} {g : Gas d} {v : Pt d → ℝ} {R : ℝ}

def gradCost (G : Fin n → Fin d → ℂ) : ℝ :=
  (∑ i, ∑ a, ‖G i a‖ ^ 2) + ∑ a, ‖∑ i, G i a‖ ^ 2

def cost (ψ : Wave d n m) (σ : Fin m) (y : Position d n) : ℝ :=
  gradCost fun i a => ψ.grad σ i a y

lemma sumGrad_mem (ψ : Wave d n m) (σ : Fin m) (a : Fin d) :
    MemLp (fun y => ∑ i, ψ.grad σ i a y) 2 volume :=
  memLp_finsetSum _ fun i _ => ψ.gradSquare σ i a

lemma sumGrad_int (ψ : Wave d n m) (σ : Fin m) (a : Fin d) :
    Integrable fun y => ‖∑ i, ψ.grad σ i a y‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm (sumGrad_mem ψ σ a).aestronglyMeasurable).mp
    (sumGrad_mem ψ σ a)

lemma cost_int (ψ : Wave d n m) (σ : Fin m) : Integrable (cost ψ σ) :=
  (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ =>
    Localization.integrable_grad_sq ψ σ i a).add
      (integrable_finsetSum _ fun a _ => sumGrad_int ψ σ a)

lemma cost_total (ψ : Wave d n m) :
    (∑ σ, ∫ y, cost ψ σ y) = ψ.kinetic + ∑ σ, ∑ a, ∫ y, ‖∑ i, ψ.grad σ i a y‖ ^ 2 := by
  rw [Wave.kinetic, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hi (i : Fin n) : Integrable (fun y => ∑ a, ‖ψ.grad σ i a y‖ ^ 2) :=
    integrable_finsetSum _ fun a _ => Localization.integrable_grad_sq ψ σ i a
  unfold cost gradCost
  rw [integral_add (integrable_finsetSum _ fun i _ => hi i)
    (integrable_finsetSum _ fun a _ => sumGrad_int ψ σ a),
    integral_finsetSum _ (fun i _ => hi i),integral_finsetSum _ (fun a _ => sumGrad_int ψ σ a)]
  simp_rw [integral_finsetSum _ (fun a _ => Localization.integrable_grad_sq ψ σ _ a)]

lemma potential_meas (hv : Measurable v) (n : ℕ) :
    Measurable fun y : Position d n => interaction v (anchored y) := by
  have ha : Measurable (anchored : Position d n → Position d (n+1)) := by
    refine measurable_pi_iff.mpr fun j => ?_
    cases j using Fin.cases with
    | zero => simp only [anchored, Fin.cons_zero]; exact measurable_const
    | succ i => simp only [anchored, Fin.cons_succ]; exact measurable_pi_apply _
  exact (Slice.interaction_measurable hv (@id (Fin (n+1)))).comp ha

lemma potential_int (hv : IsShortForce v R) {χ : Internal g n} (hχ : Physical g χ)
    (σ : Fin (g.spin ^ (n+1))) :
    Integrable fun y => interaction v (anchored y) * ‖χ.val σ y‖ ^ 2 := by
  obtain ⟨B,hB⟩ := hv.bounded
  have hi := Packing.integrable_norm_sq χ σ
  refine (hi.const_mul (Packing.siteBound d B R * (↑(n+1) : ℝ))).mono'
    ((potential_meas hv.measurable n).aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards [hχ.1 σ] with y hy
  by_cases h : χ.val σ y = 0
  · simp [h]
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖χ.val σ y‖)]
    exact mul_le_mul_of_nonneg_right
      (Packing.abs_interaction_le ⟨hB,hv.range⟩ (hy h)) (sq_nonneg _)

def defect (g : Gas d) (v : Pt d → ℝ) (e : ℝ) (χ : Internal g n)
    (σ : Fin (g.spin ^ (n+1))) (y : Position d n) : ℝ :=
  g.K * cost χ σ y + (interaction v (anchored y) - e) * ‖χ.val σ y‖ ^ 2

lemma defect_int (hv : IsShortForce v R) {χ : Internal g n} (hχ : Physical g χ)
    (σ : Fin (g.spin ^ (n+1))) (e : ℝ) : Integrable (defect g v e χ σ) := by
  unfold defect
  simp only [sub_mul]
  exact ((cost_int χ σ).const_mul _).add
    ((potential_int hv hχ σ).sub ((Packing.integrable_norm_sq χ σ).const_mul _))

lemma defect_total (hv : IsShortForce v R) {χ : Internal g n} (hχ : Physical g χ) (e : ℝ) :
    (∑ σ, ∫ y, defect g v e χ σ y) = g.internalEnergy v χ - e * χ.mass := by
  have hs (σ : Fin (g.spin ^ (n+1))) :
      (∫ y, defect g v e χ σ y) = g.K * (∫ y, cost χ σ y) +
        ((∫ y, interaction v (anchored y) * ‖χ.val σ y‖ ^ 2) - e * ∫ y, ‖χ.val σ y‖ ^ 2) := by
    unfold defect
    simp only [sub_mul]
    have hp : Integrable (fun y => interaction v (anchored y) * ‖χ.val σ y‖ ^ 2 -
        e * ‖χ.val σ y‖ ^ 2) :=
      (potential_int hv hχ σ).sub ((Packing.integrable_norm_sq χ σ).const_mul _)
    rw [integral_add ((cost_int χ σ).const_mul g.K) hp,
      integral_sub (potential_int hv hχ σ) ((Packing.integrable_norm_sq χ σ).const_mul e),
      integral_const_mul, integral_const_mul]
  simp only [hs, Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    cost_total,Gas.internalEnergy,Wave.mass,add_sub_assoc]

theorem gradCost_le (ψ : Wave d (n+1) m) (σ : Fin m) (x : Position d (n+1)) :
    gradCost (fun i a => relGrad ψ σ i a x) ≤ ∑ i, ∑ a, ‖ψ.grad σ i a x‖ ^ 2 := by
  unfold gradCost
  conv_lhs => lhs; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => square_proj (fun j => ψ.grad σ j a x)

end QuantumVDW.Center
