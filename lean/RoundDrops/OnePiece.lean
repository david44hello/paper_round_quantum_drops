-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Rigidity

/-!
# Compactness on a single chosen cube

Only a piece with charge below a fixed multiple of its mass fraction
is considered. Its fraction cannot vanish, by the estimate for small pieces.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW RoundDrops.Published
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

structure Cheap (M : Model d) (R r s : ℝ) (w : Pt d → ℝ) : Prop where
  scale : 1 ≤ s
  valid : M.admissible w
  support : supported R w
  positive : 0 < M.fraction w
  at_most_one : M.fraction w ≤ 1
  charge : M.rescaledEnergy s w ≤ ENNReal.ofReal (r * M.fraction w)

theorem positive_limit (hsmall : M.SmallPieces) {s : ℕ → ℝ}
    (hs : Tendsto s atTop atTop) {w : ℕ → Pt d → ℝ} {R r m : ℝ}
    (hr : 0 < r) (cheap : ∀ i, M.Cheap R r (s i) (w i))
    (hm : Tendsto (fun i => M.fraction (w i)) atTop (𝓝 m)) : 0 < m := by
  obtain ⟨C, hc, small⟩ := hsmall
  have hd : 0 < (d:ℝ)⁻¹ := by
    have hd : 0 < d := by have := M.gas.dim; omega
    positivity
  have lower (i : ℕ) : 1 ≤ C * ((s i)⁻¹ + M.fraction (w i) ^ (d:ℝ)⁻¹) * r := by
    have h := cheap i
    have hi := h.positive
    have hs' := one_pos.trans_le h.scale
    have ht := (h.charge.trans_lt ENNReal.ofReal_lt_top).ne
    have h1 := small _ h.scale _ h.valid ht
    have h2 := (ENNReal.le_ofReal_iff_toReal_le ht (mul_pos hr hi).le).mp h.charge
    apply le_of_mul_le_mul_right _ hi
    rw [one_mul, mul_assoc _ r]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hlim := ((hs.inv_tendsto_atTop.add (hm.rpow_const (Or.inr hd.le))).const_mul C).mul_const r
  have h1 : 1 ≤ C * (0 + m ^ (d:ℝ)⁻¹) * r := ge_of_tendsto' hlim lower
  have h0 : 0 ≤ m := ge_of_tendsto' hm fun i => (cheap i).positive.le
  exact h0.lt_of_ne fun he => by
    rw [← he, Real.zero_rpow hd.ne'] at h1
    norm_num at h1

/-- Uniform rigidity for all sufficiently fine scales inside one fixed cube. -/
def Good (M : Model d) (τ s : ℝ) (w : Pt d → ℝ) : Prop :=
  1-τ < M.fraction w ∧
    ENNReal.ofReal ((1-τ)*M.κ) ≤ M.rescaledEnergy s w ∧ M.close w M.ρ (3*τ)

theorem cheap_good (hM : M.Conditions) (ab : Profiles M)
    {P : Set (Pt d) → ℝ≥0∞} (compact : M.PieceLimit P) (fmp : M.WulffEstimate P)
    (small : M.SmallPieces) {τ : ℝ} (ht : 0 < τ) (ht' : τ < 1) :
    ∃ δ > 0, ∀ R : ℝ, 1 ≤ R → ∃ s₀ > 0, ∀ s : ℝ, s₀ ≤ s →
      ∀ w : Pt d → ℝ, M.Cheap R ((1+δ)*M.κ) s w → M.Good τ s w := by
  obtain ⟨δ, hd, rigid⟩ := limit_rigidity hM ab fmp ht ht'
  let r := (1+δ)*M.κ
  have hr : 0 < r := mul_pos (by positivity) (kappa_pos ab)
  refine ⟨δ, hd, fun R hR => ?_⟩
  by_contra! h
  choose s hs w cheap bad using fun i : ℕ => h (i+1) (by positivity)
  have hs' : Tendsto s atTop atTop :=
    tendsto_atTop_mono (fun i => le_trans (by linarith : (i:ℝ) ≤ i+1) (hs i))
      tendsto_natCast_atTop_atTop
  obtain ⟨φ, hφ, E, he, _, hf, htop, conv, lb⟩ := compact R hR s
    (fun i => (cheap i).scale) hs' w (fun i => (cheap i).valid)
    (fun i => (cheap i).support) ⟨r, fun i => (cheap i).charge.trans
      (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hr.le (cheap i).at_most_one))⟩
  have hm := fraction_limit hM (fun i => (cheap (φ i)).valid) he hf conv
  have hpos := positive_limit small (hs'.comp hφ.tendsto_atTop) hr (fun i => cheap (φ i)) hm
  have hm1 := le_of_tendsto' hm fun i => (cheap (φ i)).at_most_one
  have ub : P E ≤ ENNReal.ofReal (r * volume.real E) := by
    rw [← (ENNReal.tendsto_ofReal (hm.const_mul r)).liminf_eq]
    exact lb.trans (liminf_le_liminf (.of_forall fun i => (cheap (φ i)).charge))
  obtain ⟨hl, hper, z, hz⟩ := rigid E he hf htop hpos hm1
    ((ENNReal.le_ofReal_iff_toReal_le htop (mul_pos hr hpos).le).mp ub)
  have low : ENNReal.ofReal ((1-τ)*M.κ) < P E := by
    have hp := mul_pos (sub_pos.mpr ht') (kappa_pos ab)
    rw [← ENNReal.ofReal_toReal htop]
    exact (ENNReal.ofReal_lt_ofReal_iff (hp.trans hper)).mpr hper
  have hρ := hM.positive
  have hsmall := conv.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (mul_pos ht hρ)))
  obtain ⟨i, hmass, hcost, hdist⟩ := ((hm.eventually (lt_mem_nhds hl)).and
    ((eventually_lt_of_lt_liminf (low.trans_le lb)).and hsmall)).exists
  apply bad (φ i)
  refine ⟨hmass, hcost.le, z, ?_⟩
  have hi : Measurable (M.saturated E) := measurable_const.indicator he
  refine (error_triangle hM ab hρ (w (φ i)) (M.saturated E) hi z).trans
    ((add_le_add hdist.le hz).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end RoundDrops.Model
