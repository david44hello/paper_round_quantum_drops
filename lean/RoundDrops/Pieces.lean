-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Scaling
public import RoundDrops.Transport

/-!
# Local estimates used to control concentration

The perimeter P is allowed to take the value infinity. The comparison
and compactness assumptions are written here in the normalization of
the present paper, with phase densities 0 and ρ.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
open scoped ENNReal symmDiff
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} (M : Model d)

def saturated (E : Set (Pt d)) := E.indicator (fun _ => M.ρ)

def supported (R : ℝ) (v : Pt d → ℝ) : Prop := ∀ x, R < ‖x‖ → v x = 0

/-- This is the one-cube limit statement (Lemma 2.4) used below. -/
def PieceLimit (P : Set (Pt d) → ℝ≥0∞) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∀ s : ℕ → ℝ, (∀ i, 1 ≤ s i) → Tendsto s atTop atTop →
    ∀ w : ℕ → Pt d → ℝ, (∀ i, M.admissible (w i)) → (∀ i, supported R (w i)) →
    (∃ B : ℝ, ∀ i, M.rescaledEnergy (s i) (w i) ≤ ENNReal.ofReal B) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ E : Set (Pt d), MeasurableSet E ∧ E ⊆ Metric.closedBall 0 R ∧ volume E ≠ ∞ ∧
      P E ≠ ∞ ∧ Tendsto (fun i => discrepancy (w (φ i)) (M.saturated E)) atTop (𝓝 0) ∧
      P E ≤ liminf (fun i => M.rescaledEnergy (s (φ i)) (w (φ i))) atTop

/-- Quantitative anisotropic isoperimetry, with a translated body of
volume m. This uses the real ratio of two finite perimeter values. -/
def WulffEstimate (P : Set (Pt d) → ℝ≥0∞) : Prop :=
  ∃ C > 0, ∀ E : Set (Pt d), MeasurableSet E → volume E ≠ ∞ → P E ≠ ∞ →
    0 < volume.real E →
    M.κ * volume.real E ^ exponent d ≤ (P E).toReal ∧
    ∃ z : Pt d, volume.real (E ∆ M.drop (M.ρ * volume.real E) z) ≤
      C * volume.real E * Real.sqrt ((P E).toReal / (M.κ * volume.real E ^ exponent d) - 1)

/-- The estimate of Lemma 2.3 in mass fractions. -/
def SmallPieces : Prop :=
  ∃ C > 0, ∀ s : ℝ, 1 ≤ s → ∀ w : Pt d → ℝ, M.admissible w →
    M.rescaledEnergy s w ≠ ∞ →
    M.fraction w ≤ C * (s⁻¹ + M.fraction w ^ (d:ℝ)⁻¹) * (M.rescaledEnergy s w).toReal

/-- A piece is moved to a common box, retaining the shift for the final
comparison. Its mass may be zero. -/
def PartitionEstimate : Prop :=
  ∃ C > 0, ∀ R : ℝ, 1 ≤ R → ∀ s : ℝ, 1 ≤ s →
    ∀ u : Pt d → ℝ, M.admissible u → (∫ x, u x) = M.ρ →
    ∃ w : ℕ → Pt d → ℝ, (∀ i, M.admissible (w i)) ∧ (∀ i, supported R (w i)) ∧
      (∀ i, ∃ b : Pt d, ∀ x, w i x ≤ u (x+b)) ∧
      HasSum (fun i => M.fraction (w i)) 1 ∧
      (∑' i, M.rescaledEnergy s (w i)) ≤ M.rescaledEnergy s u + ENNReal.ofReal (C/R)

variable {M}

theorem fraction_nonneg (hM : M.Conditions) {v : Pt d → ℝ} (hv : M.admissible v) :
    0 ≤ M.fraction v := div_nonneg (integral_nonneg fun x => (hv.2.1 x).1) hM.positive.le

theorem kappa_pos (ab : Published.Profiles M) : 0 < M.κ := by
  have hd : 0 < d := by have := M.gas.dim; omega
  exact mul_pos (by positivity) (Real.rpow_pos_of_pos (volume_pos (tension_bounds ab)) _)

/-- A partition whose total charge is below r has a nonempty piece
whose charge divided by its mass fraction is below r. -/
theorem select_piece {m : ℕ → ℝ} {F : ℕ → ℝ≥0∞} {r : ℝ}
    (hm : ∀ i, 0 ≤ m i) (sum : HasSum m 1)
    (low : (∑' i, F i) < ENNReal.ofReal r) :
    ∃ i, 0 < m i ∧ F i < ENNReal.ofReal (r * m i) := by
  by_contra! h
  have hl (i : ℕ) : ENNReal.ofReal r * ENNReal.ofReal (m i) ≤ F i := by
    rw [← ENNReal.ofReal_mul' (hm i)]
    rcases (hm i).eq_or_lt with e | hp
    · simp [← e]
    exact h i hp
  have he := tsum_le_tsum hl
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg hm sum.summable,
    sum.tsum_eq, ENNReal.ofReal_one, mul_one] at he
  exact low.not_ge he

theorem fraction_limit (hM : M.Conditions) {w : ℕ → Pt d → ℝ}
    (hw : ∀ i, M.admissible (w i)) {E : Set (Pt d)} (he : MeasurableSet E)
    (hf : volume E ≠ ∞)
    (conv : Tendsto (fun i => discrepancy (w i) (M.saturated E)) atTop (𝓝 0)) :
    Tendsto (fun i => M.fraction (w i)) atTop (𝓝 (volume.real E)) := by
  have hi : Integrable (M.saturated E) :=
    (integrable_indicator_iff he).mpr (integrableOn_const hf (hC := by finiteness))
  have lim : Tendsto (fun i => ∫ x, w i x) atTop (𝓝 (∫ x, M.saturated E x)) := by
    have h₀ := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp conv
    rw [ENNReal.toReal_zero] at h₀
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h₀.eventually (gt_mem_nhds hε)] with i h
    rw [Real.dist_eq, ← integral_sub (hw i).2.2 hi]
    apply abs_integral_le_integral_abs.trans_lt
    have ih : Integrable (fun x => |w i x - M.saturated E x|) := ((hw i).2.2.sub hi).abs
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => abs_nonneg _)
      ih.aestronglyMeasurable]
    exact h
  unfold saturated at lim
  rw [integral_indicator_const _ he, smul_eq_mul] at lim
  simpa only [fraction, mul_div_cancel_right₀ _ hM.positive.ne'] using lim.div_const M.ρ

end RoundDrops.Model
