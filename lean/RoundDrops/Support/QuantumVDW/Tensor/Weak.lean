-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Model

/-!
# Weak directional derivatives

The same integration by parts formula as in `Wave.weak`, on any finite dimensional space:
linear maps, sums, uniqueness, locality and products.
-/

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology ENNReal

noncomputable section

namespace QuantumVDW.Tensor

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F]

/-- `g` is the weak derivative of `f` in the direction `w`. -/
def IsWeak (f g : E → ℂ) (w : E) : Prop :=
  ∀ u : E → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
    (∫ x, g x * (u x : ℂ)) = -(∫ x, f x * ((fderiv ℝ u x w : ℝ) : ℂ))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem integrable_mul_test {f : E → ℂ} (hf : LocallyIntegrable f) {u : E → ℝ}
    (hu : Continuous u) (hc : HasCompactSupport u) : Integrable fun x => f x * (u x : ℂ) := by
  refine (hf.integrable_smul_left_of_hasCompactSupport hu hc).congr (.of_forall fun x => ?_)
  simp [Complex.real_smul, mul_comm]

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] in
theorem continuous_dir {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (w : E) :
    Continuous fun x => fderiv ℝ u x w :=
  (hu.continuous_fderiv (by simp)).clm_apply continuous_const

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] in
theorem compact_dir {u : E → ℝ} (hc : HasCompactSupport u) (w : E) :
    HasCompactSupport fun x => fderiv ℝ u x w :=
  hc.fderiv_apply (𝕜 := ℝ) w

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem IsWeak.const_mul {f g : E → ℂ} {w : E} (h : IsWeak f g w) (c : ℂ) :
    IsWeak (fun x => c * f x) (fun x => c * g x) w := by
  intro u hu hc
  simp only [mul_assoc, integral_const_mul, h u hu hc, mul_neg]

omit [FiniteDimensional ℝ E] in
theorem IsWeak.sum {ι : Type*} (s : Finset ι) {f g : ι → E → ℂ} {w : E}
    (h : ∀ i ∈ s, IsWeak (f i) (g i) w)
    (hf : ∀ i ∈ s, LocallyIntegrable (f i)) (hg : ∀ i ∈ s, LocallyIntegrable (g i)) :
    IsWeak (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, g i x) w := by
  intro u hu hc
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ fun i hi => integrable_mul_test (hg i hi) hu.continuous hc,
    integral_finsetSum _ fun i hi => integrable_mul_test (hf i hi) (continuous_dir hu w) (compact_dir hc w),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i hi => h i hi u hu hc

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem IsWeak.congr {f f' g g' : E → ℂ} {w : E} (h : IsWeak f g w)
    (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') : IsWeak f' g' w := by
  intro u hu hc
  have h1 : (∫ x, g' x * (u x : ℂ)) = ∫ x, g x * (u x : ℂ) :=
    integral_congr_ae (by filter_upwards [hg] with x hx; rw [hx])
  have h2 : (∫ x, f' x * ((fderiv ℝ u x w : ℝ) : ℂ)) = ∫ x, f x * ((fderiv ℝ u x w : ℝ) : ℂ) :=
    integral_congr_ae (by filter_upwards [hf] with x hx; rw [hx])
  rw [h1, h2]
  exact h u hu hc

/-- Weak derivatives are unique. -/
theorem IsWeak.unique {f g g' : E → ℂ} {w : E} (h : IsWeak f g w) (h' : IsWeak f g' w)
    (hg : LocallyIntegrable g) (hg' : LocallyIntegrable g') : g =ᵐ[volume] g' := by
  refine ae_eq_of_integral_contDiff_smul_eq hg hg' fun u hu hc => ?_
  have h1 := (h u hu hc).trans (h' u hu hc).symm
  simpa only [Complex.real_smul, mul_comm] using h1

/-- A weak derivative vanishes on each open set on which the function vanishes. -/
theorem IsWeak.zero_on {f g : E → ℂ} {w : E} (h : IsWeak f g w) (hg : LocallyIntegrable g)
    {U : Set E} (hU : IsOpen U) (hf : ∀ᵐ x : E, x ∈ U → f x = 0) :
    ∀ᵐ x : E, x ∈ U → g x = 0 := by
  refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg.locallyIntegrableOn U)
    fun u hu hc hs => ?_
  have h1 := h u hu hc
  have h2 : (∫ x, f x * ((fderiv ℝ u x w : ℝ) : ℂ)) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hf] with x hx
    by_cases hxU : x ∈ U
    · simp [hx hxU]
    · have : fderiv ℝ u x = 0 := by
        by_contra hne
        exact hxU (hs (support_fderiv_subset ℝ hne))
      simp [this]
  rw [h2, neg_zero] at h1
  simpa only [Complex.real_smul, mul_comm] using h1

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Weak derivatives in new linear coordinates that keep the measure. -/
theorem IsWeak.comp_equiv {f g : F → ℂ} {w : E} (e : E ≃L[ℝ] F)
    (he : MeasurePreserving e (volume : Measure E) (volume : Measure F))
    (h : IsWeak f g (e w)) : IsWeak (fun x => f (e x)) (fun x => g (e x)) w := by
  intro u hu hc
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  let u' : F → ℝ := fun y => u (e.symm y)
  have hu' : ContDiff ℝ ∞ u' := hu.comp e.symm.contDiff
  have hc' : HasCompactSupport u' := hc.comp_homeomorph e.symm.toHomeomorph
  have huu : u = u' ∘ e := by ext x; simp [u']
  have hd : ∀ x, fderiv ℝ u x w = fderiv ℝ u' (e x) (e w) := by
    intro x
    conv_lhs => rw [huu, e.comp_right_fderiv]
    rfl
  have h1 : (∫ x, g (e x) * (u x : ℂ)) = ∫ y, g y * (u' y : ℂ) := by
    rw [← he.integral_comp hemb]
    simp [u']
  have h2 : (∫ x, f (e x) * ((fderiv ℝ u x w : ℝ) : ℂ)) =
      ∫ y, f y * ((fderiv ℝ u' y (e w) : ℝ) : ℂ) := by
    rw [← he.integral_comp hemb]
    simp only [hd]
  rw [h1, h2]
  exact h u' hu' hc'

section Product
variable [SigmaFinite (volume : Measure E)] [SigmaFinite (volume : Measure F)]
  [IsLocallyFiniteMeasure (volume : Measure E)] [IsLocallyFiniteMeasure (volume : Measure F)]

omit [IsLocallyFiniteMeasure (volume : Measure E)] [IsLocallyFiniteMeasure (volume : Measure F)]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [BorelSpace F] [SigmaFinite (volume : Measure E)]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [SigmaFinite (volume : Measure F)] in
theorem memLp_tensor {f : E → ℂ} {g : F → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    MemLp (fun p : E × F => f p.1 * g p.2) 2 volume := by
  have hm : AEStronglyMeasurable (fun p : E × F => f p.1 * g p.2) volume :=
    hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd
  rw [memLp_two_iff_integrable_sq_norm hm]
  have h1 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have h2 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  refine (h1.mul_prod h2).congr (.of_forall fun p => ?_)
  simp [mul_pow]

omit [FiniteDimensional ℝ E] in
theorem IsWeak.tensor_left {f f' : E → ℂ} {g : F → ℂ} {w : E} (h : IsWeak f f' w)
    (hf : MemLp f 2 volume) (hf' : MemLp f' 2 volume) (hg : MemLp g 2 volume) :
    IsWeak (fun p : E × F => f p.1 * g p.2) (fun p : E × F => f' p.1 * g p.2) (w, 0) := by
  intro u hu hc
  have : IsLocallyFiniteMeasure (volume : Measure (E × F)) :=
    inferInstanceAs (IsLocallyFiniteMeasure ((volume : Measure E).prod (volume : Measure F)))
  have hi1 := integrable_mul_test ((memLp_tensor hf' hg).locallyIntegrable (by norm_num)) hu.continuous hc
  have hi2 := integrable_mul_test ((memLp_tensor hf hg).locallyIntegrable (by norm_num))
    (continuous_dir hu (w, (0 : F))) (compact_dir hc (w, (0 : F)))
  rw [Measure.volume_eq_prod] at hi1 hi2 ⊢
  rw [integral_prod_symm _ hi1, integral_prod_symm _ hi2, ← integral_neg]
  refine integral_congr_ae (.of_forall fun y => ?_)
  let q : E → ℝ := fun x => u (x, y)
  have hq : ContDiff ℝ ∞ q := hu.comp (contDiff_id.prodMk contDiff_const)
  have hqc : HasCompactSupport q := by
    refine HasCompactSupport.intro (hc.isCompact.image continuous_fst) fun x hx => ?_
    change u (x, y) = 0
    exact image_eq_zero_of_notMem_tsupport (f := u) fun hxy => hx ⟨(x, y), hxy, rfl⟩
  have hd : ∀ x, fderiv ℝ q x w = fderiv ℝ u (x, y) (w, 0) := by
    intro x
    have h1 : HasFDerivAt q ((fderiv ℝ u (x, y)).comp ((ContinuousLinearMap.id ℝ E).prod 0)) x :=
      HasFDerivAt.comp x ((hu.differentiable (by simp)) (x, y)).hasFDerivAt
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))
    rw [h1.fderiv]
    simp
  have h1 := h q hq hqc
  calc (∫ x, f' x * g y * (u (x, y) : ℂ)) = g y * ∫ x, f' x * (q x : ℂ) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x => by simp only [q]; ring)
    _ = -∫ x, f x * g y * ((fderiv ℝ u (x, y) (w, 0) : ℝ) : ℂ) := by
        rw [h1, mul_neg, ← integral_const_mul]
        congr 1
        exact integral_congr_ae (.of_forall fun x => by simp only [hd]; ring)

theorem IsWeak.tensor_right {f : E → ℂ} {g g' : F → ℂ} {w : F} (h : IsWeak g g' w)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hg' : MemLp g' 2 volume) :
    IsWeak (fun p : E × F => f p.1 * g p.2) (fun p : E × F => f p.1 * g' p.2) (0, w) := by
  have h1 := h.tensor_left (g := f) hg hg' hf
  have h2 := IsWeak.comp_equiv (w := ((0 : E), w)) (ContinuousLinearEquiv.prodComm ℝ E F)
    (Measure.measurePreserving_swap (μ := (volume : Measure E)) (ν := (volume : Measure F))) h1
  simpa only [ContinuousLinearEquiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, mul_comm] using h2

end Product

end QuantumVDW.Tensor
