-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Transport

/-!
# Averaging on a half-open cube
-/

@[expose] public section
open MeasureTheory Filter Set QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ}

theorem window_volume (d : ℕ) {h : ℝ} (hh : 0 < h) :
    volume (window d h) = ENNReal.ofReal (h^d) := by
  unfold window
  rw [Real.volume_pi_Ico (a := fun _ : Fin d => -(h/2)) (b := fun _ => h/2)]
  simp [show h/2 - -(h/2) = h by ring, ENNReal.ofReal_pow hh.le]

theorem window_bound {h : ℝ} (hh : 0 < h) {w : Pt d} (hw : w ∈ window d h) :
    eucl w ≤ d * h := by
  refine (Packing.eucl_le w).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
  refine (pi_norm_le_iff_of_nonneg hh.le).mpr fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  have hs := hw i (mem_univ i)
  constructor <;> linarith [hs.1, hs.2]

private theorem pointwise_average {v : Pt d → ℝ} {h : ℝ} (hh : 0 < h) (hv : Integrable v)
    (y : Pt d) (c : ℝ) :
    ENNReal.ofReal |averaged h v y - c| ≤
      (ENNReal.ofReal (h^d))⁻¹ * ∫⁻ w in window d h, ENNReal.ofReal |v (y+w) - c| := by
  have hd := pow_pos hh d
  have fi : IsFiniteMeasure (volume.restrict (window d h)) :=
    ⟨by rw [Measure.restrict_apply_univ, window_volume d hh]; exact ENNReal.ofReal_lt_top⟩
  have iv : Integrable (fun w => v (y+w)) (volume.restrict (window d h)) :=
    (hv.comp_add_left y).restrict
  have ic : Integrable (fun _ => c) (volume.restrict (window d h)) := integrable_const _
  have eq : averaged h v y - c = (∫ w in window d h, v (y+w) - c) / h^d := by
    rw [integral_sub iv ic, setIntegral_const, measureReal_def, window_volume d hh,
      ENNReal.toReal_ofReal hd.le, smul_eq_mul, sub_div, mul_div_cancel_left₀ _ hd.ne']
    rfl
  have hn := norm_integral_le_integral_norm (μ := volume.restrict (window d h))
    (fun w => v (y+w) - c)
  simp only [Real.norm_eq_abs] at hn
  rw [eq, abs_div, abs_of_pos hd, ENNReal.ofReal_div_of_pos hd, ENNReal.div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply (ENNReal.ofReal_le_ofReal hn).trans
  exact (ofReal_integral_eq_lintegral_ofReal (iv.sub ic).abs
    (Filter.Eventually.of_forall fun _ => abs_nonneg _)).le

/-- An L¹ bound for each displacement in the averaging window yields
the same bound for the average. No regularity of the target beyond
measurability is required. -/
theorem average_bound {h : ℝ} (hh : 0 < h) {v f : Pt d → ℝ}
    (hm : Measurable v) (hv : Integrable v) (hf : Measurable f) {B : ℝ≥0∞}
    (bound : ∀ w ∈ window d h, discrepancy (fun y => v (y+w)) f ≤ B) :
    discrepancy (averaged h v) f ≤ B := by
  let g (y w : Pt d) := ENNReal.ofReal |v (y+w) - f y|
  have mg : Measurable (Function.uncurry g) :=
    ((hm.comp (measurable_fst.add measurable_snd)).sub (hf.comp measurable_fst)).abs.ennreal_ofReal
  let r := ENNReal.ofReal (h^d)
  have hr : r ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hh d)).ne'
  have hi : r⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hr
  calc
    _ ≤ ∫⁻ y, r⁻¹ * ∫⁻ w in window d h, g y w :=
      lintegral_mono fun y => pointwise_average hh hv y (f y)
    _ = r⁻¹ * ∫⁻ w in window d h, ∫⁻ y, g y w := by
      rw [lintegral_const_mul' _ _ hi, lintegral_lintegral_swap mg.aemeasurable]
    _ ≤ r⁻¹ * ∫⁻ _ in window d h, B := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hwin : MeasurableSet (window d h) :=
        MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ico)
      exact lintegral_mono_ae (by
        filter_upwards [ae_restrict_mem hwin] with w hw using bound w hw)
    _ = B := by
      rw [setLIntegral_const, window_volume d hh]
      change r⁻¹ * (B*r) = B
      rw [mul_left_comm, ENNReal.inv_mul_cancel hr ENNReal.ofReal_ne_top, mul_one]

end RoundDrops.Model
