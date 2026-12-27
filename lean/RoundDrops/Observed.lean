-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Pixel

/-!
# From particle positions to counts in cells
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW RoundDrops.Model
open scoped ENNReal
noncomputable section
namespace RoundDrops.Cells

variable {d n : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
variable (Q : Cells d B)

def spread (i : B) (m : ℝ) := (Q.region i).indicator (fun _ => m/Q.q)

def density (b : Fin n → B) (m : ℝ) (j : B) : ℝ :=
  ∑ i, if b i = j then m/Q.q else 0

omit [DecidableEq B] [Fintype B] in
theorem spread_integral (i : B) (m : ℝ) : (∫ x, Q.spread i m x) = m := by
  rw [spread, integral_indicator_const _ (Q.meas i), smul_eq_mul, measureReal_def,
    Q.size i, ENNReal.toReal_ofReal Q.pos.le, mul_div_cancel₀ _ Q.pos.ne']

omit [DecidableEq B] [Fintype B] in
theorem spread_integrable (i : B) (m : ℝ) : Integrable (Q.spread i m) :=
  (integrable_indicator_iff (Q.meas i)).mpr
    (integrableOn_const (Q.region_finite i) (hC := by finiteness))

theorem step_density (b : Fin n → B) (m : ℝ) :
    Q.step (Q.density b m) = fun x => ∑ i, Q.spread (b i) m x := by
  funext x
  by_cases h : ∃ j, x ∈ Q.region j
  · obtain ⟨j, hj⟩ := h
    rw [Q.inside _ hj]
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : b i = j
    · simp [he, spread, hj]
    · have hx : x ∉ Q.region (b i) := fun h => Set.disjoint_left.mp (Q.disjoint he) h hj
      simp [he, spread, hx]
  · rw [Q.outside _ (not_exists.mp h)]
    exact (Finset.sum_eq_zero fun i _ => indicator_of_notMem (not_exists.mp h (b i)) _).symm

theorem step_mass (b : Fin n → B) (m : ℝ) :
    (∫ x, Q.step (Q.density b m) x) = m*n := by
  rw [Q.step_density, integral_finsetSum _ (fun i _ => Q.spread_integrable _ _)]
  simp [Q.spread_integral, mul_comm]

theorem mass_error (b : Fin n → B) (m : ℝ) (u : B → ℝ) :
    |(∫ x, Q.step u x) - m*n| ≤ Q.q * ∑ j, |Q.density b m j - u j| := by
  rw [← Q.step_mass b m, Q.step_integral, Q.step_integral, abs_sub_comm, ← mul_sub,
    abs_mul, abs_of_pos Q.pos, ← Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) Q.pos.le

theorem atom_sum (x : Position d n) (γ h : ℝ) :
    observed γ h x = fun y => ∑ i, atom (γ • x i) (γ^d) h y := by
  funext y
  unfold observed atom
  rw [Finset.mul_sum, div_pow]
  apply Finset.sum_congr rfl
  intro i _
  have he : γ • x i - y ∈ window d h ↔
      ∀ a : Fin d, γ * x i a - y a ∈ Ico (-(h/2)) (h/2) := by
    simp [window, smul_eq_mul]
  by_cases hc : γ • x i - y ∈ window d h
  · rw [indicator_of_mem hc, ite_eq_left (he.mp hc), mul_one]
  · rw [indicator_of_notMem hc, ite_eq_right (mt he.mpr hc), mul_zero]

theorem particle_bound {x : Position d n} {γ h δ : ℝ} (hg : 0 < γ)
    (hh : 0 < h) (hd : 0 ≤ δ) (hdh : 2*δ < h) (b : Fin n → B)
    (closeCell : ∀ i y, y ∈ Q.region (b i) → ‖γ • x i - y‖ ≤ δ)
    (u : B → ℝ) :
    discrepancy (observed γ h x) (averaged h (Q.step u)) ≤
      ENNReal.ofReal (γ^d*n*shellRatio d h δ + Q.q * ∑ j, |Q.density b (γ^d) j - u j|) := by
  have hm := Q.pos
  have hp : 0 ≤ shellRatio d h δ := div_nonneg
    (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) _)) (by positivity)
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (triangle _ (averaged h (Q.step (Q.density b (γ^d)))) _
    (measurable_average (Q.step_meas _)) (measurable_average (Q.step_meas _))).trans
    (add_le_add ?_ ((average_contract hh (Q.step_meas _) (Q.step_meas _)
      (Q.integrable_step _) (Q.integrable_step _)).trans_eq (Q.step_L1 _ _)))
  let f (i : Fin n) := Q.spread (b i) (γ^d)
  have hi (i) : Integrable (f i) := Q.spread_integrable _ _
  have hmeas (i) : Measurable (f i) := measurable_const.indicator (Q.meas _)
  have hbound (i) : discrepancy (atom (γ • x i) (γ^d) h) (averaged h (f i)) ≤
      ENNReal.ofReal (γ^d * shellRatio d h δ) := by
    have hn (y) : 0 ≤ f i y := indicator_nonneg (fun _ _ => by positivity) _
    have hs (y) (hy : f i y ≠ 0) := closeCell i y
      (by_contra fun h => hy (indicator_of_notMem h _))
    have he := atom_average hh hd hdh (hi i) hn hs
    rwa [show (∫ x, f i x) = γ^d from Q.spread_integral _ _] at he
  rw [atom_sum, Q.step_density, average_sum f hi]
  refine (discrepancy_sum _ _ (fun _ => measurable_atom _ _ _)
    (fun i => measurable_average (hmeas i))).trans ((Finset.sum_le_sum fun i _ => hbound i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end RoundDrops.Cells
