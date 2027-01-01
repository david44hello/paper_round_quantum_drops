-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Reading
public import RoundDrops.Absorb

/-!
# Limits and thresholds for the translated boxes
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
noncomputable section
namespace RoundDrops.Model

variable {d n : ℕ} {M : Model d} {γ δ R : ℝ}

theorem small_collar (M : Model d) {b : ℝ} (hb : 0 < b) (hd : 0 < δ) :
    ∃ g > 0, ∀ γ : ℝ, 0 < γ → γ ≤ g → 1-b ≤ M.collar γ δ := by
  have cont : ContinuousAt (fun x => M.collar x δ) 0 := by
    unfold collar
    apply ContinuousAt.pow
    exact continuousAt_const.div (by fun_prop) (by simpa using hd.ne')
  have h₀ : 1-b < M.collar 0 δ := by simp [collar, hd.ne', hb]
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.mp (cont (lt_mem_nhds h₀))
  refine ⟨r/2, half_pos hr, fun x hx hx' => ?_⟩
  have hx0 : x ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx]
    linarith
  exact (show 1-b < M.collar x δ from ball hx0).le

theorem mass_gate {E U V D s : ℝ} (hV : 0 < V) (hD : 0 < D) (hs : 0 < s) (hs' : s ≤ 1)
    (mass : V ≤ D*(U+E)) (h : E ≤ s/(2*D)*V) : 0 < U ∧ E ≤ s*U := by
  have h' : 2*D*E ≤ s*V := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
    linarith
  exact Cut.activate hV hD hs.le mass (by linarith [mul_le_of_le_one_left hV.le hs']) h'

theorem box_offset (γ R : ℝ) (hd : 0 < δ) :
    ∃ j : ℕ, ∀ i w : ℕ, i+j ≤ w → γ*R+δ+(2+δ) ≤ δ*(3*w) := by
  obtain ⟨j,hj⟩ := exists_nat_gt ((γ*R+δ+(2+δ))/(3*δ))
  rw [div_lt_iff₀ (by positivity)] at hj
  refine ⟨j, fun i w hw => ?_⟩
  have hw' : (j:ℝ) ≤ w := by exact_mod_cast (show j ≤ w by omega)
  linarith [mul_le_mul_of_nonneg_left hw' hd.le]

theorem bounded_times_null {x y : ℕ → ℝ} {L : ℝ}
    (h₁ : ∀ i, 0 ≤ x i) (h₂ : ∀ i, x i ≤ L)
    (hy : Tendsto y atTop (𝓝 0)) :
    Tendsto (fun i => x i * y i) atTop (𝓝 0) := by
  have h : Tendsto (fun i => L*|y i|) atTop (𝓝 0) := by
    simpa using hy.abs.const_mul L
  refine squeeze_zero_norm (fun i => ?_) h
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h₁ i)]
  exact mul_le_mul_of_nonneg_right (h₂ i) (abs_nonneg _)

theorem null_shifted {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun i => p (i+j)) atTop (𝓝 0) :=
  hp.comp (tendsto_atTop_mono (fun i => Nat.le_add_right i j) tendsto_id)

theorem scaled_excess {r s : ℝ} (hg : 0 < γ) (hd : 0 < δ) (h : s ≤ r*n) :
    γ^d*s/δ^d ≤ r * (γ^d*n/δ^d) := by
  rw [← mul_div_assoc, mul_left_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (pow_pos hg d).le)
    (pow_pos hd d).le

end RoundDrops.Model
