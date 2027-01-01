-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.WaveDiff

/-!
# Comparison of the internal quadratic form with the Sobolev norm
Neither estimate requires normalization, so both apply to differences.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Center
variable {d n m : ℕ} {g : Gas d} {v : Pt d → ℝ} {R : ℝ}

lemma norm_sum_sq (z : Fin n → ℂ) : ‖∑ i, z i‖ ^ 2 ≤ n * ∑ i, ‖z i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ)) (fun i => ‖z i‖)

lemma extra_le (ψ : Wave d n m) :
    (∑ σ, ∑ a, ∫ y, ‖∑ i, ψ.grad σ i a y‖ ^ 2) ≤ n * ψ.kinetic := by
  rw [Wave.kinetic,Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [Finset.sum_comm (f := fun i a => ∫ y, ‖ψ.grad σ i a y‖ ^ 2),Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hi (i : Fin n) := Localization.integrable_grad_sq ψ σ i a
  rw [← integral_finsetSum _ (fun i _ => hi i),← integral_const_mul]
  exact integral_mono (sumGrad_int ψ σ a) ((integrable_finsetSum _ (fun i _ => hi i)).const_mul _)
    (fun y => norm_sum_sq (fun i => ψ.grad σ i a y))

lemma potential_bound {B : ℝ} (hv : Packing.FiniteRange v B R)
    {χ : Internal g n} (hχ : Physical g χ) :
    |potential χ (fun y => interaction v (anchored y))| ≤
      Packing.siteBound d B R * (↑(n+1) : ℝ) * χ.mass := by
  rw [potential,Wave.mass,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((Packing.integrable_norm_sq χ σ).const_mul _) ?_
  filter_upwards [hχ.1 σ] with y hy
  by_cases h : χ.val σ y = 0
  · simp [h]
  · rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (sq_nonneg ‖χ.val σ y‖)]
    exact mul_le_mul_of_nonneg_right (Packing.abs_interaction_le hv (hy h)) (sq_nonneg _)

theorem excess_bounds (g : Gas d) (n : ℕ) (hv : IsShortForce v R) :
    ∃ C : ℝ, ∀ χ : Internal g n, Physical g χ →
      g.K * χ.kinetic ≤ excess g v χ + C * χ.mass ∧
      excess g v χ ≤ g.K * (1 + (n:ℝ)) * χ.kinetic + C * χ.mass := by
  obtain ⟨B,hB⟩ := hv.bounded
  let E := g.bottom v (n+1)
  let P := Packing.siteBound d B R * (↑(n+1) : ℝ)
  refine ⟨P + |E|,fun χ hχ => ?_⟩
  have he := potential_bound (R := R) (B := B) ⟨hB,hv.range⟩ hχ
  have ha := (abs_le.mp he).1
  have hb := (abs_le.mp he).2
  have hm := Localization.mass_nonneg χ
  have h0 := mul_le_mul_of_nonneg_right (le_abs_self E) hm
  have h1 := mul_le_mul_of_nonneg_right (neg_le_abs E) hm
  have hx : 0 ≤ ∑ σ, ∑ a, ∫ y, ‖∑ i, χ.grad σ i a y‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hl := mul_nonneg g.kinetic_pos.le hx
  have hu := mul_le_mul_of_nonneg_left (extra_le χ) g.kinetic_pos.le
  unfold potential at ha hb
  unfold P E at *
  unfold excess Gas.internalEnergy
  constructor <;> linarith

theorem minimizing_seq (g : Gas d) (n : ℕ) (hv : IsShortForce v R) :
    ∃ ψ : ℕ → Internal g n, (∀ k, g.internalUnit (ψ k)) ∧
      (∃ C, ∀ k, (ψ k).mass + (ψ k).kinetic ≤ C) ∧
      Tendsto (fun k => excess g v (ψ k)) atTop (𝓝 0) := by
  choose ψ hp he using fun k : ℕ =>
    internal_trial g hv n (show 0 < 1 / ((k:ℝ)+1) by positivity)
  have hb (k) : excess g v (ψ k) ≤ 1 / ((k:ℝ)+1) := by
    rw [excess,(hp k).1,mul_one]
    linarith [he k]
  obtain ⟨C,hC⟩ := excess_bounds g n hv
  refine ⟨ψ,hp,⟨1 + (1+C)/g.K, fun k => ?_⟩, ?_⟩
  · rw [(hp k).1]
    refine add_le_add le_rfl ((le_div_iff₀ g.kinetic_pos).mpr ?_)
    have h := (hC _ (physical_of_unit (hp k))).1
    rw [(hp k).1,mul_one] at h
    have hlo : 1 / ((k:ℝ)+1) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; simp
    linarith [hb k]
  · exact squeeze_zero (fun k => excess_nonneg hv (physical_of_unit (hp k))) hb
      tendsto_one_div_add_atTop_nhds_zero_nat

end QuantumVDW.Center
