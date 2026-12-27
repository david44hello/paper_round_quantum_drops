-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Faces

/-!
# Translation cost of a monotone profile with constant tails
-/

@[expose] public section
open MeasureTheory Filter Topology Set QuantumVDW RoundDrops.Published
open scoped ENNReal Pointwise
noncomputable section
namespace RoundDrops
variable {d : ℕ} {M : Model d}

private def step (ρ : ℝ) : ℝ → ℝ := (Iic (0 : ℝ)).indicator (fun _ => ρ)

private theorem antitone_bounds {ρ w : ℝ} {g : ℝ → ℝ} (hm : Antitone g)
    (hl : ∀ s, s ≤ -w → g s = ρ) (hr : ∀ s, w ≤ s → g s = 0) (s : ℝ) :
    0 ≤ g s ∧ g s ≤ ρ := by
  constructor
  · rcases le_total w s with h | h
    · rw [hr s h]
    · calc (0 : ℝ) = g w := (hr w le_rfl).symm
        _ ≤ g s := hm h
  · rcases le_total s (-w) with h | h
    · rw [hl s h]
    · calc g s ≤ g (-w) := hm h
        _ = ρ := hl (-w) le_rfl

private theorem step_diff {ρ t : ℝ} (ht : 0 < t) (s : ℝ) :
    step ρ s - step ρ (s + t) = (Ioc (-t) 0).indicator (fun _ => ρ) s := by
  dsimp only [step]
  by_cases hs0 : s ≤ 0
  · by_cases hst : s + t ≤ 0
    · have h1 : s ∈ Iic (0 : ℝ) := mem_Iic.mpr hs0
      have h2 : s + t ∈ Iic (0 : ℝ) := mem_Iic.mpr hst
      have h3 : s ∉ Ioc (-t) (0 : ℝ) := fun h => by linarith [(mem_Ioc.mp h).1]
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_notMem h3, sub_self]
    · have h1 : s ∈ Iic (0 : ℝ) := mem_Iic.mpr hs0
      have h2 : s + t ∉ Iic (0 : ℝ) := fun h => hst (mem_Iic.mp h)
      have h3 : s ∈ Ioc (-t) (0 : ℝ) := mem_Ioc.mpr ⟨by linarith, hs0⟩
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_mem h3, sub_zero]
  · have h1 : s ∉ Iic (0 : ℝ) := fun h => hs0 (mem_Iic.mp h)
    have h2 : s + t ∉ Iic (0 : ℝ) := fun h => by linarith [mem_Iic.mp h, ht]
    have h3 : s ∉ Ioc (-t) (0 : ℝ) := fun h => hs0 (mem_Ioc.mp h).2
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem h3,
      sub_self]

private theorem integrable_sub_step {ρ w : ℝ} (hρ : 0 < ρ) (hw : 0 < w)
    {g : ℝ → ℝ} (hm : Antitone g)
    (hl : ∀ s, s ≤ -w → g s = ρ) (hr : ∀ s, w ≤ s → g s = 0) :
    Integrable (fun s => g s - step ρ s) := by
  have hvol : (volume : Measure ℝ) (Icc (-w) w) ≠ ∞ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hconst : IntegrableOn (fun _ : ℝ => ρ) (Icc (-w) w) := integrableOn_const hvol
  have hdom : Integrable ((Icc (-w) w).indicator (fun _ : ℝ => ρ)) :=
    hconst.integrable_indicator measurableSet_Icc
  have hstep_meas : Measurable (step ρ) :=
    (measurable_const : Measurable fun _ : ℝ => ρ).indicator measurableSet_Iic
  have hmeas : AEStronglyMeasurable (fun s => g s - step ρ s) volume :=
    (hm.measurable.sub hstep_meas).aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs]
  by_cases hs : s ∈ Icc (-w) w
  · rw [Set.indicator_of_mem hs]
    have hb := antitone_bounds hm hl hr s
    dsimp only [step]
    by_cases hs0 : s ∈ Iic (0 : ℝ)
    · rw [Set.indicator_of_mem hs0]
      exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2, hρ]⟩
    · rw [Set.indicator_of_notMem hs0]
      exact abs_le.mpr ⟨by linarith [hb.1, hρ], by linarith [hb.2]⟩
  · rw [Set.indicator_of_notMem hs]
    dsimp only [step]
    by_cases hsw : s ≤ -w
    · have h0 : s ∈ Iic (0 : ℝ) := mem_Iic.mpr (by linarith [hw])
      rw [hl s hsw, Set.indicator_of_mem h0, sub_self, abs_zero]
    · have hws : w ≤ s := by
        by_contra h
        exact hs (mem_Icc.mpr ⟨by linarith, by linarith⟩)
      have h0 : s ∉ Iic (0 : ℝ) := fun h => by linarith [mem_Iic.mp h, hw, hws]
      rw [hr s hws, Set.indicator_of_notMem h0, sub_self, abs_zero]

private theorem translated_monotone_L1_pos {ρ w t : ℝ} (hρ : 0 < ρ) (hw : 0 < w) (ht : 0 < t)
    {g : ℝ → ℝ} (hm : Antitone g)
    (hl : ∀ s, s ≤ -w → g s = ρ) (hr : ∀ s, w ≤ s → g s = 0) :
    (∫⁻ s : ℝ, ENNReal.ofReal |g s - g (s + t)|) = ENNReal.ofReal (ρ * t) := by
  let f : ℝ → ℝ := fun s => g s - step ρ s
  have hf : Integrable f := integrable_sub_step hρ hw hm hl hr
  have hft : Integrable (fun s => f (s + t)) := hf.comp_add_right t
  have hvol : (volume : Measure ℝ) (Ioc (-t) 0) ≠ ∞ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hconst : IntegrableOn (fun _ : ℝ => ρ) (Ioc (-t) 0) := integrableOn_const hvol
  have hh : Integrable ((Ioc (-t) 0).indicator (fun _ : ℝ => ρ)) :=
    hconst.integrable_indicator measurableSet_Ioc
  have hdecomp : (fun s => g s - g (s + t)) =
      fun s => (f s - f (s + t)) + (Ioc (-t) 0).indicator (fun _ : ℝ => ρ) s := by
    ext s
    rw [← step_diff ht s]
    dsimp only [f]
    ring
  have hdiff_int : Integrable (fun s => g s - g (s + t)) := by
    rw [hdecomp]
    exact (hf.sub hft).add hh
  have hnonneg : ∀ s : ℝ, 0 ≤ g s - g (s + t) := fun s => by
    linarith [hm (by linarith : s ≤ s + t)]
  have habs : (fun s : ℝ => ENNReal.ofReal |g s - g (s + t)|) =
      fun s : ℝ => ENNReal.ofReal (g s - g (s + t)) := by
    ext s
    rw [abs_of_nonneg (hnonneg s)]
  have hind : (∫ s : ℝ, (Ioc (-t) 0).indicator (fun _ : ℝ => ρ) s) =
      (volume : Measure ℝ).real (Ioc (-t) 0) • ρ :=
    integral_indicator_const ρ measurableSet_Ioc
  have hshift : (∫ s : ℝ, f (s + t)) = ∫ s : ℝ, f s :=
    integral_add_right_eq_self f t
  have hint_val : (∫ s : ℝ, (g s - g (s + t))) = ρ * t := by
    calc (∫ s : ℝ, (g s - g (s + t)))
        = ∫ s : ℝ, ((f s - f (s + t)) + (Ioc (-t) 0).indicator (fun _ : ℝ => ρ) s) := by
          rw [hdecomp]
      _ = (∫ s : ℝ, (f s - f (s + t))) + ∫ s : ℝ, (Ioc (-t) 0).indicator (fun _ : ℝ => ρ) s :=
          integral_add (hf.sub hft) hh
      _ = ((∫ s : ℝ, f s) - ∫ s : ℝ, f (s + t)) +
            (volume : Measure ℝ).real (Ioc (-t) 0) • ρ := by
          rw [integral_sub hf hft, hind]
      _ = ((∫ s : ℝ, f s) - ∫ s : ℝ, f s) + ((0 : ℝ) - (-t)) • ρ := by
          rw [hshift, Real.volume_real_Ioc_of_le (by linarith : -t ≤ (0 : ℝ))]
      _ = ρ * t := by
          rw [smul_eq_mul]
          ring
  rw [habs, ← ofReal_integral_eq_lintegral_ofReal hdiff_int (Eventually.of_forall hnonneg),
    hint_val]

theorem translated_monotone_L1 {ρ w t : ℝ} (hρ : 0 < ρ) (hw : 0 < w)
    {g : ℝ → ℝ} (hm : Antitone g)
    (hl : ∀ s, s ≤ -w → g s = ρ) (hr : ∀ s, w ≤ s → g s = 0) :
    (∫⁻ s : ℝ, ENNReal.ofReal |g s - g (s+t)|) = ENNReal.ofReal (ρ*|t|) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hpos : 0 < -t := by linarith
    have hfun : (fun s : ℝ => ENNReal.ofReal |g s - g (s + t)|) =
        fun s : ℝ => ENNReal.ofReal |g (s + t) - g ((s + t) + -t)| := by
      ext s
      rw [add_neg_cancel_right, abs_sub_comm]
    have hshift :
        (∫⁻ s : ℝ, ENNReal.ofReal |g (s + t) - g ((s + t) + -t)|) =
          ∫⁻ u : ℝ, ENNReal.ofReal |g u - g (u + -t)| :=
      lintegral_add_right_eq_self (fun u : ℝ => ENNReal.ofReal |g u - g (u + -t)|) t
    rw [hfun, hshift, translated_monotone_L1_pos hρ hw hpos hm hl hr, abs_of_neg ht]
  · simp only [add_zero, sub_self, abs_zero, mul_zero, ENNReal.ofReal_zero, lintegral_const,
      zero_mul]
  · rw [abs_of_pos ht]
    exact translated_monotone_L1_pos hρ hw ht hm hl hr

end RoundDrops
