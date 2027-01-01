-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Subsystem

/-! # Quadratic form of a subsystem -/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Slice

variable {d n m N : ℕ} {g : Gas d} {v : Pt d → ℝ} {R : ℝ}

/-- Integrand of the energy of a subsystem above its ground energy. -/
def charge (g : Gas d) (v : Pt d → ℝ) (ψ : Sector g N) (a : Fin n → Fin N)
    (σ : Fin (g.spin ^ N)) (x : Position d N) : ℝ :=
  g.K * (∑ i : Fin n, ∑ j : Fin d, ‖ψ.grad σ (a i) j x‖ ^ 2) +
  (interaction v (x ∘ a) - g.bottom v n) * ‖ψ.val σ x‖ ^ 2

lemma restricted_separated {x : Position d N} (hx : separated x)
    {a : Fin n → Fin N} (ha : Function.Injective a) : separated (x ∘ a) :=
  fun _ _ hij => hx _ _ (ha.ne hij)

lemma interaction_measurable (hv : Measurable v) (a : Fin n → Fin N) :
    Measurable fun x : Position d N => interaction v (x ∘ a) := by
  unfold interaction
  apply Finset.measurable_fun_sum
  intro i _
  apply Finset.measurable_fun_sum
  intro j _
  split_ifs
  · exact hv.comp ((measurable_pi_apply (a i)).sub (measurable_pi_apply (a j)))
  · exact measurable_const

lemma potential_integrable (hv : IsShortForce v R) (ψ : Sector g N)
    (hs : ∀ σ, ∀ᵐ x, ψ.val σ x ≠ 0 → separated x)
    {a : Fin n → Fin N} (ha : Function.Injective a) (σ : Fin (g.spin ^ N)) :
    Integrable (fun x : Position d N => interaction v (x ∘ a) * ‖ψ.val σ x‖ ^ 2) := by
  obtain ⟨B,hB⟩ := hv.bounded
  let C := Packing.siteBound d B R * n
  have hf := Packing.integrable_norm_sq ψ σ
  refine (hf.const_mul C).mono'
    ((interaction_measurable hv.measurable a).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [hs σ] with x hx
  by_cases h0 : ψ.val σ x = 0
  · simp [h0]
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖ψ.val σ x‖)]
    exact mul_le_mul_of_nonneg_right
      (Packing.abs_interaction_le ⟨hB,hv.range⟩ (restricted_separated (hx h0) ha)) (sq_nonneg _)

lemma kinetic_integrable (ψ : Sector g N) (a : Fin n → Fin N) (σ : Fin (g.spin ^ N)) :
    Integrable (fun x => ∑ i : Fin n, ∑ j : Fin d, ‖ψ.grad σ (a i) j x‖ ^ 2) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    by simpa using (ψ.gradSquare σ (a i) j).norm.integrable_sq

theorem charge_integrable (hv : IsShortForce v R) (ψ : Sector g N)
    (hs : ∀ σ, ∀ᵐ x, ψ.val σ x ≠ 0 → separated x)
    {a : Fin n → Fin N} (ha : Function.Injective a) (σ : Fin (g.spin ^ N)) :
    Integrable (charge g v ψ a σ) := by
  have h1 := (kinetic_integrable ψ a σ).const_mul g.K
  have h2 := (potential_integrable hv ψ hs ha σ).sub
    ((Packing.integrable_norm_sq ψ σ).const_mul (g.bottom v n))
  unfold charge
  simp only [sub_mul]
  exact h1.add h2

lemma charge_total (hv : IsShortForce v R) (ψ : Sector g n) (hs : Physical g ψ) :
    ∑ σ, ∫ x, charge g v ψ id σ x = g.energy v ψ - g.bottom v n * ψ.mass := by
  have int (σ : Fin (g.spin ^ n)) :
      (∫ x, charge g v ψ id σ x) =
      g.K * (∑ i, ∑ j, ∫ x, ‖ψ.grad σ i j x‖ ^ 2) +
      ((∫ x, interaction v x * ‖ψ.val σ x‖ ^ 2) - g.bottom v n * ∫ x, ‖ψ.val σ x‖ ^ 2) := by
    have h1 := (kinetic_integrable ψ (@id (Fin n)) σ).const_mul g.K
    have h2 := potential_integrable hv ψ hs.1 Function.injective_id σ
    have h3 := (Packing.integrable_norm_sq ψ σ).const_mul (g.bottom v n)
    have h4 (i : Fin n) (j : Fin d) : Integrable fun x => ‖ψ.grad σ i j x‖ ^ 2 := by
      simpa using (ψ.gradSquare σ i j).norm.integrable_sq
    unfold charge
    simp only [sub_mul]
    have h23 : Integrable (fun x => interaction v (x ∘ id) * ‖ψ.val σ x‖ ^ 2 -
        g.bottom v n * ‖ψ.val σ x‖ ^ 2) := h2.sub h3
    rw [integral_add h1 h23, integral_sub h2 h3, integral_const_mul, integral_const_mul]
    simp only [id_eq, Function.comp_id]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h4 i j)]
    simp_rw [integral_finsetSum _ (fun j _ => h4 _ j)]
  simp_rw [int]
  simp only [Gas.energy, Wave.kinetic, Wave.pair, Wave.mass, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, add_sub_assoc]

theorem charge_positive (hv : IsShortForce v R) (ψ : Sector g n) (hs : Physical g ψ) :
    0 ≤ ∑ σ, ∫ x, charge g v ψ id σ x := by
  obtain ⟨B,hB⟩ := hv.bounded
  rw [charge_total hv ψ hs]
  exact sub_nonneg.mpr (energy_ge_mass (B := B) (R := R) ⟨hB,hv.range⟩ hs)

end QuantumVDW.Slice
