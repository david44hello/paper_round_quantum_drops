-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Inputs.Fock
public import RoundDrops.BathCost

/-!
# Changes of the counts and of the bulk energy under removal
-/

@[expose] public section
open MeasureTheory Set QuantumVDW
noncomputable section
namespace RoundDrops.BathGrid.Bath.Cleared

variable {d : ℕ} {M : Model d} {γ δ μ p t B : ℝ} {G : BathGrid M δ}
variable {A D : Finset G.B} {W : G.Bath γ μ p t} (Y : W.Cleared A D B)

theorem old_mean (f : W.Ω → ℝ) : (∫ ω, f (Y.old ω) ∂Y.P) = ∫ ω, f ω ∂W.P := by
  rw [← Y.law, integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]

theorem delta_nn (hg : 0 < γ) (i) (hi : i ∈ A) (ω) : 0 ≤ Y.delta i ω := by
  unfold delta Bath.raw raw rawCount
  exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Y.keep i hi ω))
    (pow_pos (div_pos G.hd hg) d).le)

theorem removed {gap : ℝ} (ha : Accuracy M γ δ μ gap t) (i) (hi : i ∈ A) (ω) :
    Y.delta i ω ≤ if i ∈ D then t else 0 := by
  by_cases hd : i ∈ D
  · rw [ite_eq_left hd]
    have hsize := ha.size
    have hg := ha.pos
    have hδ := G.hd
    have h := Strip.count
      (show 0 ≤ M.gas.r+1 by linarith [M.gas.short.one_le]) hsize (Y.strip i hi hd ω)
    rw [Nat.cast_sub (Y.keep i hi ω)] at h
    have hp : 1 ≤ d := by have := M.gas.dim; omega
    unfold delta Bath.raw raw rawCount
    rw [← sub_div, div_le_iff₀ (by positivity)]
    refine h.trans ((mul_le_mul_of_nonneg_right ha.thin
      (show 0 ≤ (δ/γ)^(d-1) by positivity)).trans_eq ?_)
    rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hp]
  · simp [delta,raw,Bath.raw,Y.unchanged i hi hd,hd]

theorem short (hM : M.Conditions) (hg : 0 < γ) : Y.shortChange ≤ 0 := by
  rw [Y.shortEq]
  apply neg_nonpos.mpr
  apply Finset.sum_nonneg
  intro i hi
  apply integral_nonneg
  intro ω
  refine div_nonneg (integral_nonneg_of_ae ?_) (pow_pos (div_pos G.hd hg) d).le
  filter_upwards [Y.separation i hi ω] with y hy using hM.short y hy

theorem attraction (hg : 0 < γ) : Y.attractionLost ≤ B*Y.lost := by
  rw [Y.attractionEq,lost,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← integral_const_mul]
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro ω
  have h := Finset.sum_le_sum (s := Finset.range (W.N i (Y.old ω) - Y.N i ω))
    fun k hk => Y.perParticle i hi ω k (Finset.mem_range.mp hk)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_sub (Y.keep i hi ω)] at h
  unfold delta Bath.raw raw rawCount
  dsimp only
  rw [← sub_div,← mul_div_assoc, mul_comm B]
  exact div_le_div_of_nonneg_right h (pow_pos (div_pos G.hd hg) d).le

theorem delta_le {gap : ℝ} (ha : Accuracy M γ δ μ gap t) (i) (hi : i ∈ A) (ω) : Y.delta i ω ≤ t :=
  (Y.removed ha i hi ω).trans (by split; exact le_rfl; exact ha.small.le)

theorem lost_bounds {gap : ℝ} (ha : Accuracy M γ δ μ gap t) : 0 ≤ Y.lost ∧ Y.lost ≤ t*D.card := by
  have ht := ha.small.le
  refine ⟨Finset.sum_nonneg fun i hi => integral_nonneg (Y.delta_nn ha.pos i hi), ?_⟩
  have aux (i) (hi : i ∈ A) : (∫ ω, Y.delta i ω ∂Y.P) ≤ if i ∈ D then t else 0 := by
    have h := integral_mono (μ := Y.P) (f := Y.delta i) Integrable.of_finite
      (integrable_const (if i ∈ D then t else 0)) (Y.removed ha i hi)
    simpa using h
  refine (Finset.sum_le_sum aux).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card (by
    intro i hi
    exact (Finset.mem_filter.mp hi).2))) ht

theorem kinetic_bound {gap : ℝ} (ha : Accuracy M γ δ μ gap t) (hb : 0 ≤ B) :
    Y.kineticChange ≤ B*t*D.card := by
  have hl := ha.size
  have hl' := zero_lt_one.trans_le hl
  have hd : 1 ≤ d := by have := M.gas.dim; omega
  have cost (i) (hi : i ∈ D) : Y.volume i ≤ t*(δ/γ)^d := by
    have h := Strip.count (show 0 ≤ M.gas.r+3 by linarith [M.gas.short.one_le])
      hl (Y.centers i hi)
    refine (Y.cover i hi).trans ((mul_le_mul_of_nonneg_left h (by positivity :
      (0:ℝ) ≤ 2^d)).trans ?_)
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right ha.cubes (pow_pos hl' (d-1)).le).trans_eq ?_
    rw [mul_assoc, ← pow_succ',Nat.sub_add_cancel hd]
  have sum := Finset.sum_le_sum cost
  rw [Finset.sum_const,nsmul_eq_mul] at sum
  refine Y.kinetic.trans ((div_le_iff₀ (pow_pos hl' d)).mpr ?_)
  exact (mul_le_mul_of_nonneg_left sum hb).trans_eq (by ring)

theorem cost_le (hM : M.Conditions) {gap : ℝ} (ha : Accuracy M γ δ μ gap t) (hb : 0 ≤ B) :
    Y.cost ≤ W.cost A + (2*B)*t*D.card := by
  obtain ⟨hl,hu⟩ := Y.lost_bounds ha
  have hat : Y.attractionLost ≤ B * Y.lost := Y.attraction ha.pos
  unfold cost
  linarith [mul_nonpos_of_nonpos_of_nonneg ha.chemical hl, mul_le_mul_of_nonneg_left hu hb,
    Y.kinetic_bound ha hb,Y.short hM ha.pos]

theorem first {gap : ℝ} (ha : Accuracy M γ δ μ gap t)
    (var : ∀ i, W.var i ≤ t^2) (i) (hi : i ∈ A) :
    |Y.mean i - M.ρ| ≤ 2*t := by
  have hg := ha.pos
  have ht := ha.small
  have heq : Y.mean i = W.mean i - M.collar γ δ * ∫ ω, Y.delta i ω ∂Y.P := by
    rw [Bath.mean, ← Y.old_mean, ← integral_const_mul,
      ← integral_sub Integrable.of_finite Integrable.of_finite]
    apply integral_congr_ae
    filter_upwards with ω
    unfold delta raw Bath.raw Bath.n density
    ring
  obtain ⟨hc,hc'⟩ := Model.collar_bounds (M := M) hg G.hd
  have hlo : 0 ≤ ∫ ω, Y.delta i ω ∂Y.P := integral_nonneg (Y.delta_nn hg i hi)
  have hhi : (∫ ω, Y.delta i ω ∂Y.P) ≤ t := by
    simpa using integral_mono (μ := Y.P) (f := Y.delta i) Integrable.of_finite
      (integrable_const t) (Y.delta_le ha i hi)
  have hm := abs_le.mp (W.first ht i (var i))
  rw [heq,abs_le]
  constructor <;> linarith [mul_nonneg hc hlo,mul_le_of_le_one_left hlo hc']

/-- The true count uses the uncollared volume. The error from this
change and the loss from removal are estimated before averaging. -/
theorem count (hM : M.Conditions) {gap : ℝ} (ha : Accuracy M γ δ μ gap t)
    (var : ∀ i, W.var i ≤ t^2) (i) (hi : i ∈ A) :
    (∫ ω, |Y.raw i ω-M.ρ| ∂Y.P) ≤ (2+2*closePacking d)*t := by
  have ht := ha.small
  have h (ω) : |Y.raw i ω - M.ρ| ≤
      |W.n i (Y.old ω) - M.ρ| + (1+2*closePacking d)*t := by
    have hv : W.n i (Y.old ω) ≤ closePacking d := (W.packed _ _).2
    have hn : 0 ≤ W.raw i (Y.old ω) := raw_nonneg ha.pos G.hd _
    have he : W.n i (Y.old ω) = M.collar γ δ * W.raw i (Y.old ω) := rfl
    have hraw : W.raw i (Y.old ω) ≤ 2 * closePacking d := by
      linarith [mul_le_mul_of_nonneg_right ha.half hn]
    have hd : |Y.raw i ω-W.n i (Y.old ω)| ≤ (1+2*closePacking d)*t := by
      have hd₀ := Y.delta_nn ha.pos i hi ω
      have hd₁ := Y.delta_le ha i hi ω
      unfold delta at hd₀ hd₁
      have hcp := mul_pos (hM.positive.trans_le hM.packed) ht
      rw [abs_le]
      constructor <;> linarith [mul_le_mul_of_nonneg_right ha.collar hn,
        mul_le_mul_of_nonneg_right hraw ht.le,
        mul_le_of_le_one_left hn (Model.collar_bounds (M := M) ha.pos G.hd).2]
    exact (abs_sub_le _ (W.n i (Y.old ω)) _).trans ((add_le_add hd le_rfl).trans_eq (add_comm _ _))
  have h' := integral_mono (μ := Y.P) Integrable.of_finite Integrable.of_finite h
  rw [integral_add Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
    one_smul, Y.old_mean (fun x => |W.n i x - M.ρ|)] at h'
  linarith [W.fluct ht i (var i)]

end RoundDrops.BathGrid.Bath.Cleared
