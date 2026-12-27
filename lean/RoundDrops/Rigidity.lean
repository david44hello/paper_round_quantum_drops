-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Pieces

/-!
# Rigidity of one limiting piece

An energy ceiling proportional to the volume rather than its surface
power forces the limiting volume to be close to one.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW RoundDrops.Published
open scoped ENNReal symmDiff
noncomputable section
namespace RoundDrops.Model
variable {d : ℕ} {M : Model d}

theorem saturated_error (hM : M.Conditions) (ab : Profiles M)
    {E : Set (Pt d)} (he : MeasurableSet E) (hf : volume E ≠ ∞)
    {V : ℝ} (hv : 0 < V) (z : Pt d) :
    M.error (M.saturated E) V z =
      ENNReal.ofReal (M.ρ * volume.real (E ∆ M.drop V z)) := by
  have hD := (drop_open hM ab hv z).measurableSet
  have hs : volume (E ∆ M.drop V z) ≠ ∞ := by
    have ht : volume (M.drop V z) ≠ ∞ := by rw [drop_volume hM ab hv]; finiteness
    exact ((measure_mono symmDiff_subset_union).trans_lt (measure_union_lt_top hf.lt_top ht.lt_top)).ne
  have eq (x : Pt d) :
      ENNReal.ofReal |M.saturated E x - (M.drop V z).indicator (fun _ => M.ρ) x| =
      (E ∆ M.drop V z).indicator (fun _ => ENNReal.ofReal M.ρ) x := by
    by_cases hx : x ∈ E <;> by_cases hy : x ∈ M.drop V z <;>
      simp [saturated, indicator, mem_symmDiff, hx, hy, abs_of_pos hM.positive]
  simp only [error, eq, lintegral_indicator (he.symmDiff hD), setLIntegral_const,
    ENNReal.ofReal_mul hM.positive.le, measureReal_def, ENNReal.ofReal_toReal hs]

theorem limit_rigidity (hM : M.Conditions) (ab : Profiles M)
    {P : Set (Pt d) → ℝ≥0∞} (fmp : M.WulffEstimate P)
    {τ : ℝ} (ht : 0 < τ) (ht' : τ < 1) :
    ∃ δ > 0, ∀ E : Set (Pt d), MeasurableSet E → volume E ≠ ∞ → P E ≠ ∞ →
      0 < volume.real E → volume.real E ≤ 1 →
      (P E).toReal ≤ (1+δ) * M.κ * volume.real E →
      1-τ < volume.real E ∧ (1-τ)*M.κ < (P E).toReal ∧
      M.close (M.saturated E) M.ρ (2*τ) := by
  obtain ⟨C, hc, iso⟩ := fmp
  obtain ⟨hp, hp'⟩ := exponent_bounds M.gas.dim
  have hk := kappa_pos ab
  have hρ := hM.positive
  have ht₀ := sub_pos.mpr ht'
  let L := (1-τ) ^ (exponent d - 1)
  have hl : 1 < L := by
    unfold L
    rw [Real.rpow_sub_one ht₀.ne', one_lt_div ht₀]
    exact Real.self_lt_rpow_of_lt_one ht₀ (by linarith) hp'
  let δ := min ((L-1)/2) ((τ/C)^2)
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hδl : 1+δ < L := by linarith [show δ ≤ (L-1)/2 from min_le_left _ _]
  have hδc : δ ≤ (τ/C)^2 := min_le_right _ _
  refine ⟨δ, hδ, ?_⟩
  intro E he hf htop hm hm' hE
  obtain ⟨hper, z, hz⟩ := iso E he hf htop hm
  let m := volume.real E
  have hmp : m ≤ m ^ exponent d := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hm hm' hp'.le
  have hlarge : 1-τ < m := by
    by_contra! hs
    have hL : L ≤ m ^ (exponent d - 1) :=
      Real.rpow_le_rpow_of_nonpos hm hs (by linarith)
    rw [Real.rpow_sub_one hm.ne'] at hL
    have ht₁ := (lt_div_iff₀ hm).mp (hδl.trans_le hL)
    have ht₂ := mul_lt_mul_of_pos_left ht₁ hk
    linarith
  have hper' := (mul_lt_mul_of_pos_right (hlarge.trans_le hmp) hk).trans_le
    ((mul_comm _ _).le.trans hper)
  refine ⟨hlarge, hper', z, ?_⟩
  have hden := mul_pos hk (Real.rpow_pos_of_pos hm (exponent d))
  have hd : (P E).toReal / (M.κ * m ^ exponent d) - 1 ≤ δ := by
    rw [sub_le_iff_le_add, div_le_iff₀ hden]
    exact hE.trans (by rw [add_comm δ, ← mul_assoc]; exact
      mul_le_mul_of_nonneg_left hmp (by positivity))
  have hs := Real.sqrt_le_iff.mpr ⟨(div_pos ht hc).le, hd.trans hδc⟩
  have hdiff : volume.real (E ∆ M.drop (M.ρ*m) z) ≤ τ :=
    hz.trans (by
      calc
        _ ≤ C * 1 * (τ/C) := by gcongr
        _ = τ := by rw [mul_one, mul_div_cancel₀ _ hc.ne'])
  have hr := resize hM ab (M.saturated E) (mul_pos hρ hm) hρ z
  rw [saturated_error hM ab he hf (mul_pos hρ hm)] at hr
  refine hr.trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hρ.le measureReal_nonneg) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_of_le_one_right hρ.le hm'))]
  have hh := mul_le_mul_of_nonneg_left hdiff hρ.le
  have hh' := mul_lt_mul_of_pos_left hlarge hρ
  dsimp only [m] at hh hh'
  linarith

end RoundDrops.Model
