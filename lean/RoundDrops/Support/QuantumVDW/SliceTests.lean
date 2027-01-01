-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Tensor.Weak

/-! # Weak derivatives in a slice, one test function at a time -/

@[expose] public section
open MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal
noncomputable section

namespace QuantumVDW.Slice
open Tensor

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [SigmaFinite (volume : Measure E)]
  [IsLocallyFiniteMeasure (volume : Measure E)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasureSpace F] [BorelSpace F] [SigmaFinite (volume : Measure F)]
  [IsLocallyFiniteMeasure (volume : Measure F)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [BorelSpace F] [IsLocallyFiniteMeasure (volume : Measure F)] in
lemma square_sections {f : E × F → ℂ} (hf : MemLp f 2 volume) :
    ∀ᵐ y : F, MemLp (fun x : E => f (x,y)) 2 volume := by
  rw [Measure.volume_eq_prod] at hf
  have h := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  filter_upwards [hf.aestronglyMeasurable.prodMk_right, h.prod_left_ae] with y hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hi

omit [SigmaFinite (volume : Measure E)] in
lemma complex_test {u : E → ℝ} (hu : Continuous u) (hs : HasCompactSupport u) :
    MemLp (fun x => (u x : ℂ)) 2 volume :=
  (Complex.continuous_ofReal.comp hu).memLp_of_hasCompactSupport
    (hs.comp_left (g := Complex.ofReal) (by simp))

def coefficient (f : E × F → ℂ) (u : E → ℝ) (y : F) : ℂ :=
  ∫ x : E, f (x,y) * (u x : ℂ)

lemma coefficient_locally {f : E × F → ℂ} (hf : MemLp f 2 volume)
    {u : E → ℝ} (hu : Continuous u) (hs : HasCompactSupport u) :
    LocallyIntegrable (coefficient f u) volume := by
  classical
  rw [locallyIntegrable_iff]
  intro K hK
  let a := K.indicator (fun _ => (1:ℂ))
  have ha : MemLp a 2 volume := memLp_indicator_const 2 hK.measurableSet.nullMeasurableSet 1
    (Or.inr hK.measure_lt_top.ne)
  have hprod := hf.integrable_mul (memLp_tensor (complex_test hu hs) ha)
  rw [Measure.volume_eq_prod] at hprod
  refine hprod.integral_prod_right.integrableOn.congr_fun ?_ hK.measurableSet
  intro y hy
  simp [coefficient, a, hy]

lemma coefficient_integral {f : E × F → ℂ} (hf : MemLp f 2 volume)
    {u : E → ℝ} (hu : Continuous u) (hs : HasCompactSupport u)
    {v : F → ℝ} (hv : Continuous v) (ht : HasCompactSupport v) :
    (∫ p : E × F, f p * ((u p.1 * v p.2 : ℝ) : ℂ)) =
    ∫ y, v y • coefficient f u y := by
  have hi := hf.integrable_mul (memLp_tensor (complex_test hu hs) (complex_test hv ht))
  rw [Measure.volume_eq_prod] at hi ⊢
  simp only [Complex.ofReal_mul]
  change Integrable (fun p : E × F => f p * ((u p.1 : ℂ) * (v p.2 : ℂ))) (volume.prod volume) at hi
  rw [integral_prod_symm _ hi]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [coefficient, Complex.real_smul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  ring

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [SigmaFinite (volume : Measure E)] [IsLocallyFiniteMeasure (volume : Measure E)]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F] [SigmaFinite (volume : Measure F)] [IsLocallyFiniteMeasure (volume : Measure F)] in
lemma test_product {u : E → ℝ} {v : F → ℝ} (hu : HasCompactSupport u) (hv : HasCompactSupport v) :
    HasCompactSupport (fun x : E × F => u x.1 * v x.2) := by
  refine HasCompactSupport.intro (hu.isCompact.prod hv.isCompact) ?_
  intro p hp
  by_cases h : p.1 ∈ tsupport u
  · rw [image_eq_zero_of_notMem_tsupport (f := v) (fun h' => hp ⟨h,h'⟩), mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [SigmaFinite (volume : Measure E)] [IsLocallyFiniteMeasure (volume : Measure E)]
  [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F] [SigmaFinite (volume : Measure F)] [IsLocallyFiniteMeasure (volume : Measure F)] in
lemma first_derivative {u : E → ℝ} {v : F → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (p : E × F) (w : E) :
    fderiv ℝ (fun x : E × F => u x.1 * v x.2) p (w,0) = fderiv ℝ u p.1 w * v p.2 := by
  have ha := (hu.differentiable (by simp) p.1).hasFDerivAt.comp p
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have hb := (hv.differentiable (by simp) p.2).hasFDerivAt.comp p
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have h := ha.mul hb
  change fderiv ℝ ((u ∘ Prod.fst) * (v ∘ Prod.snd) : E × F → ℝ) p (w,0) = _
  rw [h.fderiv]
  simp [mul_comm]

theorem section_test {f g : E × F → ℂ} {w : E}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (h : IsWeak f g (w,0))
    (u : E → ℝ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ∀ᵐ y : F, coefficient g u y = -coefficient f (fun x => fderiv ℝ u x w) y := by
  let a := fun x => fderiv ℝ u x w
  have ha := continuous_dir hu w
  have hca := compact_dir hc w
  refine ae_eq_of_integral_contDiff_smul_eq
    (coefficient_locally hg hu.continuous hc) (coefficient_locally hf ha hca).neg ?_
  intro v hv ht
  have h1 := h (fun p => u p.1 * v p.2) ((hu.comp contDiff_fst).mul (hv.comp contDiff_snd))
    (test_product hc ht)
  simp only [first_derivative hu hv] at h1
  rw [coefficient_integral hg hu.continuous hc hv.continuous ht,
    coefficient_integral hf ha hca hv.continuous ht] at h1
  simpa only [Pi.neg_apply, smul_neg, integral_neg] using h1

end QuantumVDW.Slice
