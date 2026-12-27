-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Smoothing

/-!
# Replacing a particle by a uniform density on its block

The two averages coincide away from the boundary of the observation
cube. The discrepancy is bounded by the volume of a thin shell, including
for half-open cubes and particles exactly on a face.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {h t : ℝ}

def shellRatio (d : ℕ) (h t : ℝ) := ((h+2*t)^d - (h-2*t)^d) / h^d

def atom (x : Pt d) (m h : ℝ) (y : Pt d) :=
  (window d h).indicator (fun _ => m/h^d) (x-y)

theorem window_meas (d : ℕ) (h : ℝ) : MeasurableSet (window d h) :=
  MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ico

theorem measurable_atom (x : Pt d) (m h : ℝ) : Measurable (atom x m h) :=
  (measurable_const.indicator (window_meas d h)).comp (measurable_const.sub measurable_id)

theorem shell_small (d : ℕ) (h : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ δ > 0, ∀ t ∈ Icc 0 δ, shellRatio d h t ≤ a := by
  have hc : Continuous (shellRatio d h) := by unfold shellRatio; fun_prop
  have h0 : shellRatio d h 0 < a := by simpa [shellRatio] using ha
  obtain ⟨δ, hd, hd'⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt (gt_mem_nhds h0))
  refine ⟨δ/2, half_pos hd, fun t ht => ?_⟩
  have hball : t ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  exact le_of_lt (show shellRatio d h t < a from hd' hball)

theorem window_grow {x y : Pt d} (hx : x ∈ window d h) (hxy : ‖x-y‖ ≤ t) :
    y ∈ window d (h+2*t) := by
  intro j _
  have hh := hx j (mem_univ _)
  have hh' := (norm_le_pi_norm (x-y) j).trans hxy
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at hh'
  exact ⟨by linarith [hh.1, hh'.2], by linarith [hh.2, hh'.1]⟩

theorem window_mono {a b : ℝ} (h : a ≤ b) : window d a ⊆ window d b := by
  intro x hx j _
  have m := hx j (mem_univ _)
  exact ⟨by linarith [m.1], by linarith [m.2]⟩

theorem atom_average {x : Pt d} {f : Pt d → ℝ}
    (hh : 0 < h) (ht : 0 ≤ t) (ht' : 2*t < h) (hf : Integrable f)
    (hn : ∀ y, 0 ≤ f y) (hs : ∀ y, f y ≠ 0 → ‖x-y‖ ≤ t) :
    discrepancy (atom x (∫ y, f y) h) (averaged h f) ≤
      ENNReal.ofReal ((∫ y, f y) * shellRatio d h t) := by
  let m := ∫ y, f y
  let W := window d (h+2*t) \ window d (h-2*t)
  have hm : 0 ≤ m := integral_nonneg hn
  have hp := pow_pos hh d
  have hb := div_nonneg hm hp.le
  have hW : MeasurableSet W := (window_meas _ _).diff (window_meas _ _)
  let g := W.indicator (fun _ => ENNReal.ofReal (m/h^d))
  have hi : (∫⁻ y, g (x-y)) = ENNReal.ofReal (m * shellRatio d h t) := by
    simp only [sub_eq_add_neg]
    rw [lintegral_neg_eq_self (fun y => g (x+y)), lintegral_add_left_eq_self]
    have hfin : volume (window d (h-2*t)) ≠ ∞ := by
      rw [window_volume d (by linarith)]; finiteness
    unfold g
    rw [lintegral_indicator hW, setLIntegral_const]
    unfold W
    rw [measure_sdiff (window_mono (by linarith : h-2*t ≤ h+2*t))
      (window_meas _ _).nullMeasurableSet hfin,
      window_volume d (by linarith), window_volume d (by linarith),
      ← ENNReal.ofReal_sub _ (pow_nonneg (by linarith) _), ← ENNReal.ofReal_mul hb]
    congr 1
    unfold shellRatio
    ring
  refine le_trans ?_ hi.le
  apply lintegral_mono
  intro y
  have hc : 0 ≤ averaged h f y := div_nonneg (integral_nonneg fun w => hn _) hp.le
  have hd : averaged h f y ≤ m/h^d := by
    apply div_le_div_of_nonneg_right _ hp.le
    rw [show m = ∫ w, f (y+w) by exact (integral_add_left_eq_self f y).symm]
    exact setIntegral_le_integral (hf.comp_add_left y) (.of_forall fun w => hn _)
  change ENNReal.ofReal |atom x m h y - averaged h f y| ≤ g (x-y)
  by_cases hn' : x-y ∈ window d (h-2*t)
  · have hwin : x-y ∈ window d h := window_mono (by linarith) hn'
    have hfull : averaged h f y = m/h^d := by
      unfold averaged
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_add_left_eq_self]
      intro w hw
      by_contra he
      apply hw
      have hxy := hs (y+w) he
      rw [show x-(y+w) = (x-y)-w by abel] at hxy
      simpa using window_grow hn' hxy
    rw [atom, indicator_of_mem hwin, hfull, sub_self, abs_zero, ENNReal.ofReal_zero]
    exact bot_le
  by_cases hx : x-y ∈ window d (h+2*t)
  · have hm' : x-y ∈ W := ⟨hx, hn'⟩
    rw [show g (x-y) = ENNReal.ofReal (m/h^d) from indicator_of_mem hm' _]
    apply ENNReal.ofReal_le_ofReal
    by_cases hwin : x-y ∈ window d h
    · rw [atom, indicator_of_mem hwin, abs_of_nonneg (sub_nonneg.mpr hd)]
      linarith
    · rw [atom, indicator_of_notMem hwin, zero_sub, abs_neg, abs_of_nonneg hc]
      exact hd
  · have hwin : x-y ∉ window d h := fun h' => hx (window_mono (by linarith) h')
    have hzero : averaged h f y = 0 := by
      unfold averaged
      rw [setIntegral_eq_zero_of_forall_eq_zero, zero_div]
      intro w hw
      by_contra he
      apply hx
      have hxy := hs (y+w) he
      rw [show x-(y+w) = (x-y)-w by abel, norm_sub_rev] at hxy
      exact window_grow hw hxy
    rw [atom, indicator_of_notMem hwin, hzero, sub_zero, abs_zero, ENNReal.ofReal_zero]
    exact bot_le

end RoundDrops.Model
