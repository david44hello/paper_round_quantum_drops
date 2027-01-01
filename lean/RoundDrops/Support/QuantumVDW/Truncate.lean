-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.PackingStability

/-!
# Localization of a wave in a bounded region

A wave is multiplied by a smooth function `w`. The weak derivatives obey the product rule. With the cutoffs `c (t • x)`,
where `c` is a smooth function of the sum of all squared coordinates, the mass, the kinetic energy and the pair energy
converge as `t → 0+`. After normalization the energy loss is smaller than any `ε > 0`.
-/

@[expose] public section

open _root_.MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section

namespace QuantumVDW.Truncate

variable {d n m : ℕ}

/-- The unit vector of coordinate `a` of particle `i`. -/
abbrev dir (i : Fin n) (a : Fin d) : Position d n := Pi.single i (Pi.single a 1)

/-! ## The product rule -/

lemma integrable_mul_test {f : Position d n → ℂ} (hf : MemLp f 2 volume) {k : Position d n → ℝ} (hk : Continuous k)
    (hck : HasCompactSupport k) : Integrable fun x => f x * (k x : ℂ) := by
  have h1 : MemLp (fun x => (k x : ℂ)) 2 (volume : Measure (Position d n)) :=
    (Complex.continuous_ofReal.comp hk).memLp_of_hasCompactSupport (hck.comp_left (g := Complex.ofReal) Complex.ofReal_zero)
  exact hf.integrable_mul h1

lemma continuous_partial {w : Position d n → ℝ} (hw : ContDiff ℝ ∞ w) (e : Position d n) :
    Continuous fun x => fderiv ℝ w x e :=
  (hw.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The product rule for the weak derivatives of a wave. -/
theorem weak_mul (ψ : Wave d n m) {w : Position d n → ℝ} (hw : ContDiff ℝ ∞ w) (σ : Fin m) (i : Fin n) (a : Fin d)
    (u : Position d n → ℝ) (hu : ContDiff ℝ ∞ u) (hcu : HasCompactSupport u) :
    (∫ x, ((w x : ℂ) * ψ.grad σ i a x + ((fderiv ℝ w x (dir i a) : ℝ) : ℂ) * ψ.val σ x) * (u x : ℂ)) =
      -(∫ x, ((w x : ℂ) * ψ.val σ x) * ((fderiv ℝ u x (dir i a) : ℝ) : ℂ)) := by
  have h1 := ψ.weak σ i a (fun x => w x * u x) (hw.mul hu) hcu.mul_left
  have I1 : Integrable fun x => ψ.grad σ i a x * ((w x * u x : ℝ) : ℂ) :=
    integrable_mul_test (ψ.gradSquare σ i a) (hw.continuous.mul hu.continuous) hcu.mul_left
  have I2 : Integrable fun x => ψ.val σ x * ((fderiv ℝ w x (dir i a) * u x : ℝ) : ℂ) :=
    integrable_mul_test (ψ.square σ) ((continuous_partial hw _).mul hu.continuous) hcu.mul_left
  have hdu : HasCompactSupport fun x => fderiv ℝ u x (dir i a) := hcu.fderiv_apply ℝ _
  have I3 : Integrable fun x => ψ.val σ x * ((w x * fderiv ℝ u x (dir i a) : ℝ) : ℂ) :=
    integrable_mul_test (ψ.square σ) (hw.continuous.mul (continuous_partial hu _)) hdu.mul_left
  have h2 : ∀ x, fderiv ℝ (fun x => w x * u x) x (dir i a) =
      w x * fderiv ℝ u x (dir i a) + fderiv ℝ w x (dir i a) * u x := by
    intro x
    have hwx : DifferentiableAt ℝ w x := (hw.differentiable (by simp)).differentiableAt
    have hux : DifferentiableAt ℝ u x := (hu.differentiable (by simp)).differentiableAt
    have h := (hwx.hasFDerivAt.mul hux.hasFDerivAt).fderiv
    change fderiv ℝ (fun x => w x * u x) x = _ at h
    rw [h]
    simp [mul_comm]
  have h3 : (∫ x, ψ.val σ x * ((fderiv ℝ (fun x => w x * u x) x (dir i a) : ℝ) : ℂ)) =
      (∫ x, ψ.val σ x * ((w x * fderiv ℝ u x (dir i a) : ℝ) : ℂ)) +
        ∫ x, ψ.val σ x * ((fderiv ℝ w x (dir i a) * u x : ℝ) : ℂ) := by
    rw [← integral_add I3 I2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [h2]
    push_cast; ring
  have h4 : (∫ x, ((w x : ℂ) * ψ.grad σ i a x + ((fderiv ℝ w x (dir i a) : ℝ) : ℂ) * ψ.val σ x) * (u x : ℂ)) =
      (∫ x, ψ.grad σ i a x * ((w x * u x : ℝ) : ℂ)) +
        ∫ x, ψ.val σ x * ((fderiv ℝ w x (dir i a) * u x : ℝ) : ℂ) := by
    rw [← integral_add I1 I2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    push_cast; ring
  have h5 : (∫ x, ((w x : ℂ) * ψ.val σ x) * ((fderiv ℝ u x (dir i a) : ℝ) : ℂ)) =
      ∫ x, ψ.val σ x * ((w x * fderiv ℝ u x (dir i a) : ℝ) : ℂ) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    push_cast; ring
  rw [h4, h5, h1, h3]
  ring

lemma memLp_mul {f : Position d n → ℂ} (hf : MemLp f 2 volume) {k : Position d n → ℝ} (hk : Continuous k) {C : ℝ}
    (hC : ∀ x, |k x| ≤ C) : MemLp (fun x => (k x : ℂ) * f x) 2 volume := by
  refine hf.of_le_mul (c := C) ((Complex.continuous_ofReal.comp hk).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- A smooth function that is bounded together with its first derivative. -/
structure Multiplier (w : Position d n → ℝ) (C D : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ w
  bound : ∀ x, |w x| ≤ C
  slope : ∀ x, ‖fderiv ℝ w x‖ ≤ D

lemma Multiplier.partial_le {w : Position d n → ℝ} {C D : ℝ} (hw : Multiplier w C D) (e x : Position d n) :
    |fderiv ℝ w x e| ≤ D * ‖e‖ := by
  rw [← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hw.slope x) (norm_nonneg _))

/-- The product of a wave with a smooth function. -/
def mulSmooth (ψ : Wave d n m) {w : Position d n → ℝ} {C D : ℝ} (hw : Multiplier w C D) : Wave d n m where
  val σ x := (w x : ℂ) * ψ.val σ x
  grad σ i a x := (w x : ℂ) * ψ.grad σ i a x + ((fderiv ℝ w x (dir i a) : ℝ) : ℂ) * ψ.val σ x
  square σ := memLp_mul (ψ.square σ) hw.smooth.continuous hw.bound
  gradSquare σ i a := (memLp_mul (ψ.gradSquare σ i a) hw.smooth.continuous hw.bound).add
    (memLp_mul (ψ.square σ) (continuous_partial hw.smooth _) (hw.partial_le _))
  weak σ i a u hu hcu := weak_mul ψ hw.smooth σ i a u hu hcu

lemma multiplier_const (b : ℝ) : Multiplier (fun _ : Position d n => b) |b| 0 :=
  ⟨contDiff_const, fun _ => le_rfl, fun x => by simp⟩

/-- The multiple of a wave by a real number. -/
def scale (b : ℝ) (ψ : Wave d n m) : Wave d n m := mulSmooth ψ (multiplier_const b)

lemma scale_val (b : ℝ) (ψ : Wave d n m) (σ : Fin m) (x : Position d n) : (scale b ψ).val σ x = b * ψ.val σ x := rfl

lemma scale_grad (b : ℝ) (ψ : Wave d n m) (σ : Fin m) (i : Fin n) (a : Fin d) (x : Position d n) :
    (scale b ψ).grad σ i a x = b * ψ.grad σ i a x := by
  simp [scale, mulSmooth]

lemma norm_sq_mul (b : ℝ) (z : ℂ) : ‖(b : ℂ) * z‖ ^ 2 = b ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma mass_scale (b : ℝ) (ψ : Wave d n m) : (scale b ψ).mass = b ^ 2 * ψ.mass := by
  simp only [Wave.mass, scale_val, norm_sq_mul, integral_const_mul, Finset.mul_sum]

lemma kinetic_scale (b : ℝ) (ψ : Wave d n m) : (scale b ψ).kinetic = b ^ 2 * ψ.kinetic := by
  simp only [Wave.kinetic, scale_grad, norm_sq_mul, integral_const_mul, Finset.mul_sum]

lemma pair_scale (b : ℝ) (ψ : Wave d n m) (v : Pt d → ℝ) : (scale b ψ).pair v = b ^ 2 * ψ.pair v := by
  simp only [Wave.pair, scale_val, norm_sq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  ring

lemma energy_scale (g : Gas d) (v : Pt d → ℝ) (b : ℝ) (ψ : Sector g n) :
    g.energy v (scale b ψ) = b ^ 2 * g.energy v ψ := by
  rw [Gas.energy, Gas.energy, kinetic_scale, pair_scale]; ring

/-! ## The cutoffs -/

/-- The sum of all squared coordinates. -/
def radiusSq (x : Position d n) : ℝ := ∑ i, ∑ a, x i a ^ 2

/-- Equal to `1` for `radiusSq x ≤ 1` and to `0` for `2 ≤ radiusSq x`. -/
def bump (x : Position d n) : ℝ := Real.smoothTransition (2 - radiusSq x)

/-- The cutoff with the parameter `t`. -/
def cutoff (t : ℝ) (x : Position d n) : ℝ := bump (t • x)

lemma radiusSq_perm (x : Position d n) (π : Equiv.Perm (Fin n)) : radiusSq (x ∘ π) = radiusSq x :=
  Equiv.sum_comp π fun i => ∑ a, x i a ^ 2

lemma sq_le_radiusSq (x : Position d n) (i : Fin n) (a : Fin d) : x i a ^ 2 ≤ radiusSq x :=
  (Finset.single_le_sum (f := fun a => x i a ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)).trans
    (Finset.single_le_sum (f := fun i => ∑ a, x i a ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))

lemma contDiff_bump : ContDiff ℝ ∞ (bump : Position d n → ℝ) := by
  have h1 : ContDiff ℝ ∞ (radiusSq : Position d n → ℝ) := by
    unfold radiusSq
    fun_prop
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub h1)

lemma abs_lt_two_of_bump {x : Position d n} (hx : bump x ≠ 0) (i : Fin n) (a : Fin d) : |x i a| < 2 := by
  have h1 : 0 < 2 - radiusSq x := by
    by_contra h
    exact hx (Real.smoothTransition.zero_of_nonpos (not_lt.1 h))
  have h2 := sq_le_radiusSq x i a
  refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
  linarith

lemma hasCompactSupport_bump : HasCompactSupport (bump : Position d n → ℝ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Position d n) 2) fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun a => ?_
  exact (abs_lt_two_of_bump hx i a).le

lemma bump_nonneg (x : Position d n) : 0 ≤ bump x := Real.smoothTransition.nonneg _

lemma bump_le_one (x : Position d n) : bump x ≤ 1 := Real.smoothTransition.le_one _

lemma bump_zero : bump (0 : Position d n) = 1 :=
  Real.smoothTransition.one_of_one_le (by simp [radiusSq])

lemma cutoff_perm (t : ℝ) (x : Position d n) (π : Equiv.Perm (Fin n)) : cutoff t (x ∘ π) = cutoff t x := by
  have h1 : t • (x ∘ π) = (t • x) ∘ π := rfl
  rw [cutoff, cutoff, bump, bump, h1, radiusSq_perm]

/-- The cutoff vanishes outside of a bounded region. -/
lemma abs_lt_of_cutoff {t : ℝ} (ht : 0 < t) {x : Position d n} (hx : cutoff t x ≠ 0) (i : Fin n) (a : Fin d) :
    |x i a| < 2 / t := by
  have h1 := abs_lt_two_of_bump hx i a
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht] at h1
  rw [lt_div_iff₀ ht]; linarith

lemma exists_slope (d n : ℕ) : ∃ M, 0 ≤ M ∧ ∀ x : Position d n, ‖fderiv ℝ (bump : Position d n → ℝ) x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (hasCompactSupport_bump (d := d) (n := n)).fderiv ℝ |>.exists_bound_of_continuous
    (contDiff_bump.continuous_fderiv (by simp))
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

lemma fderiv_cutoff (t : ℝ) (x : Position d n) : fderiv ℝ (cutoff t) x = t • fderiv ℝ (bump : Position d n → ℝ) (t • x) :=
  fderiv_comp_smul t

/-- The derivative of the cutoff is at most a constant times `t`. -/
lemma multiplier_cutoff {M : ℝ} (hM : ∀ x : Position d n, ‖fderiv ℝ (bump : Position d n → ℝ) x‖ ≤ M) (t : ℝ) :
    Multiplier (cutoff t : Position d n → ℝ) 1 (|t| * M) where
  smooth := contDiff_bump.comp (contDiff_const_smul t)
  bound x := abs_le.2 ⟨by linarith [bump_nonneg (t • x), show cutoff t x = bump (t • x) from rfl], bump_le_one _⟩
  slope x := by
    rw [fderiv_cutoff, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)

lemma norm_dir_le (i : Fin n) (a : Fin d) : ‖(dir i a : Position d n)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun b => ?_
  by_cases hj : j = i
  · subst hj
    by_cases hb : b = a
    · subst hb; simp [dir]
    · simp [dir, hb]
  · simp [dir, hj]

lemma tendsto_cutoff (x : Position d n) : Tendsto (fun t : ℝ => cutoff t x) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Continuous fun t : ℝ => cutoff t x := contDiff_bump.continuous.comp (by fun_prop)
  have h2 := h1.tendsto 0
  rw [show cutoff 0 x = 1 by rw [cutoff, zero_smul, bump_zero]] at h2
  exact h2.mono_left nhdsWithin_le_nhds

/-! ## Convergence of mass, kinetic energy and pair energy -/

/-- Convergence of the integrals of `f * w t`. A function `f` that is not measurable has the integral zero, and then the
products are also not measurable for all `t` near the limit. -/
lemma tendsto_integral_mul {X : Type*} [MeasurableSpace X] {μ : Measure X} {l : Filter ℝ} [l.IsCountablyGenerated]
    {f : X → ℝ} {w : ℝ → X → ℝ} (hf : AEStronglyMeasurable f μ → Integrable f μ)
    (hw : ∀ t, AEStronglyMeasurable (w t) μ) (hb : ∀ t x, |w t x| ≤ 1) (hlim : ∀ x, Tendsto (fun t => w t x) l (𝓝 1)) :
    Tendsto (fun t => ∫ x, f x * w t x ∂μ) l (𝓝 (∫ x, f x ∂μ)) := by
  have hpt : ∀ x, Tendsto (fun t => f x * w t x) l (𝓝 (f x)) := fun x => by
    simpa using (hlim x).const_mul (f x)
  by_cases hm : AEStronglyMeasurable f μ
  · refine tendsto_integral_filter_of_dominated_convergence (fun x => |f x|) (Eventually.of_forall fun t => hm.mul (hw t))
      (Eventually.of_forall fun t => Eventually.of_forall fun x => ?_) (hf hm).abs (Eventually.of_forall hpt)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb t x)
  · have h1 : ∀ᶠ t in l, ¬ AEStronglyMeasurable (fun x => f x * w t x) μ := by
      by_contra h
      have h' : ∃ᶠ t in l, AEStronglyMeasurable (fun x => f x * w t x) μ := h
      obtain ⟨ts, hts, hmeas⟩ := exists_seq_forall_of_frequently h'
      exact hm (aestronglyMeasurable_of_tendsto_ae atTop (f := fun k x => f x * w (ts k) x) hmeas (Eventually.of_forall fun x => (hpt x).comp hts))
    rw [integral_undef fun h => hm h.1]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1] with t ht
    exact (integral_undef fun h => ht h.1).symm

variable {M : ℝ} (hM : ∀ x : Position d n, ‖fderiv ℝ (bump : Position d n → ℝ) x‖ ≤ M)

/-- The wave times the cutoff. -/
def cut (ψ : Wave d n m) (t : ℝ) : Wave d n m := mulSmooth ψ (multiplier_cutoff hM t)

lemma cutoff_sq_le (t : ℝ) (x : Position d n) : |cutoff t x ^ 2| ≤ 1 := by
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (bump_nonneg _) (bump_le_one _)

lemma measurable_cutoff_sq (t : ℝ) :
    AEStronglyMeasurable (fun x : Position d n => cutoff t x ^ 2) (volume : Measure (Position d n)) :=
  ((contDiff_bump.continuous.comp (continuous_const_smul t)).pow 2).aestronglyMeasurable

lemma tendsto_cutoff_sq (x : Position d n) : Tendsto (fun t : ℝ => cutoff t x ^ 2) (𝓝[>] 0) (𝓝 1) := by
  simpa using (tendsto_cutoff x).pow 2

lemma tendsto_mass (ψ : Wave d n m) : Tendsto (fun t => (cut hM ψ t).mass) (𝓝[>] 0) (𝓝 ψ.mass) := by
  refine tendsto_finsetSum _ fun σ _ => ?_
  have h1 := tendsto_integral_mul (l := 𝓝[>] (0:ℝ)) (f := fun x => ‖ψ.val σ x‖ ^ 2)
    (fun _ => Packing.integrable_norm_sq ψ σ) measurable_cutoff_sq cutoff_sq_le tendsto_cutoff_sq
  refine h1.congr fun t => integral_congr_ae (Eventually.of_forall fun x => ?_)
  change _ = ‖(cutoff t x : ℂ) * ψ.val σ x‖ ^ 2
  rw [norm_sq_mul, mul_comm]

/-- No measurability of `v` is needed. -/
lemma tendsto_pair {v : Pt d → ℝ} {C : ℝ} (hv : ∀ x : Position d n, separated x → |interaction v x| ≤ C)
    (ψ : Wave d n m) (hψ : ∀ σ, ∀ᵐ x ∂volume, ψ.val σ x ≠ 0 → separated x) :
    Tendsto (fun t => (cut hM ψ t).pair v) (𝓝[>] 0) (𝓝 (ψ.pair v)) := by
  refine tendsto_finsetSum _ fun σ _ => ?_
  have h0 : AEStronglyMeasurable (fun x => interaction v x * ‖ψ.val σ x‖ ^ 2) volume →
      Integrable fun x => interaction v x * ‖ψ.val σ x‖ ^ 2 := by
    intro hm
    refine ((Packing.integrable_norm_sq ψ σ).const_mul C).mono' hm ?_
    filter_upwards [hψ σ] with x hx
    by_cases hx0 : ψ.val σ x = 0
    · simp [hx0]
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ ‖ψ.val σ x‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right (hv x (hx hx0)) (by positivity)
  have h1 := tendsto_integral_mul (l := 𝓝[>] (0:ℝ)) h0 measurable_cutoff_sq cutoff_sq_le tendsto_cutoff_sq
  refine h1.congr fun t => integral_congr_ae (Eventually.of_forall fun x => ?_)
  change _ = interaction v x * ‖(cutoff t x : ℂ) * ψ.val σ x‖ ^ 2
  rw [norm_sq_mul]; ring

lemma tendsto_kinetic (ψ : Wave d n m) : Tendsto (fun t => (cut hM ψ t).kinetic) (𝓝[>] 0) (𝓝 ψ.kinetic) := by
  refine tendsto_finsetSum _ fun σ _ => tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun a _ => ?_
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hg : Integrable fun x => ‖ψ.grad σ i a x‖ ^ 2 := by simpa using (ψ.gradSquare σ i a).norm.integrable_sq
  set A : ℝ := M * ‖(dir i a : Position d n)‖ with hA
  have hA0 : 0 ≤ A := by positivity
  have hle : ∀ t x, |fderiv ℝ (cutoff t : Position d n → ℝ) x (dir i a)| ≤ |t| * A := fun t x => by
    have := (multiplier_cutoff hM t).partial_le (dir i a) x
    rwa [mul_assoc] at this
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => 2 * ‖ψ.grad σ i a x‖ ^ 2 + 2 * A ^ 2 * ‖ψ.val σ x‖ ^ 2) (Eventually.of_forall fun t => ?_) ?_
    ((hg.const_mul 2).add ((Packing.integrable_norm_sq ψ σ).const_mul (2 * A ^ 2))) (Eventually.of_forall fun x => ?_)
  · exact ((cut hM ψ t).gradSquare σ i a).aestronglyMeasurable.norm.pow 2
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
    refine Eventually.of_forall fun x => ?_
    change ‖‖(cutoff t x : ℂ) * ψ.grad σ i a x + ((fderiv ℝ (cutoff t) x (dir i a) : ℝ) : ℂ) * ψ.val σ x‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : ‖(cutoff t x : ℂ) * ψ.grad σ i a x‖ ≤ ‖ψ.grad σ i a x‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) ((multiplier_cutoff hM t).bound x)
    have h2 : ‖((fderiv ℝ (cutoff t) x (dir i a) : ℝ) : ℂ) * ψ.val σ x‖ ≤ A * ‖ψ.val σ x‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ((hle t x).trans ?_) (norm_nonneg _)
      rw [abs_of_pos ht.1]
      exact mul_le_of_le_one_left hA0 ht.2.le
    have h3 := (norm_add_le _ _).trans (add_le_add h1 h2)
    calc _ ≤ (‖ψ.grad σ i a x‖ + A * ‖ψ.val σ x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ ≤ _ := by nlinarith [sq_nonneg (‖ψ.grad σ i a x‖ - A * ‖ψ.val σ x‖)]
  · have h1 : Tendsto (fun t : ℝ => fderiv ℝ (cutoff t : Position d n → ℝ) x (dir i a)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm (fun t => (Real.norm_eq_abs _).trans_le (hle t x)) ?_
      have h2 : Continuous fun t : ℝ => |t| * A := by fun_prop
      have h3 := h2.tendsto 0
      simp only [abs_zero, zero_mul] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ => (cutoff t x : ℂ) * ψ.grad σ i a x +
        ((fderiv ℝ (cutoff t) x (dir i a) : ℝ) : ℂ) * ψ.val σ x) (𝓝[>] 0) (𝓝 (((1:ℝ):ℂ) * ψ.grad σ i a x + ((0:ℝ):ℂ) * ψ.val σ x)) :=
      (((Complex.continuous_ofReal.tendsto _).comp (tendsto_cutoff x)).mul_const _).add
        (((Complex.continuous_ofReal.tendsto _).comp h1).mul_const _)
    have h3 := h2.norm.pow 2
    rw [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero] at h3
    exact h3

/-! ## The localization theorem -/

variable {g : Gas d} {v : Pt d → ℝ} {B R : ℝ}

lemma tendsto_energy (hv : Packing.FiniteRange v B R) {D : Set (Pt d)} {ψ : Sector g n} (hψ : g.normalized D ψ) :
    Tendsto (fun t => g.energy v (cut hM ψ t)) (𝓝[>] 0) (𝓝 (g.energy v ψ)) :=
  ((tendsto_kinetic hM ψ).const_mul g.K).add (tendsto_pair hM (fun _ hx => Packing.abs_interaction_le hv hx) ψ fun σ => by
    filter_upwards [hψ.2.1 σ] with x hx h0 using (hx h0).1)

/-- The normalized product with the cutoff. -/
lemma normalized_cut {D : Set (Pt d)} {ψ : Sector g n} (hψ : g.normalized D ψ) {t : ℝ} (ht : 0 < t)
    (hmass : 0 < (cut hM ψ t).mass) :
    g.normalized (D ∩ {x | ∀ j, |x j| < 2 / t}) (scale (Real.sqrt (cut hM ψ t).mass)⁻¹ (cut hM ψ t)) := by
  refine ⟨?_, fun σ => ?_, fun π σ => ?_⟩
  · rw [mass_scale, inv_pow, Real.sq_sqrt hmass.le, inv_mul_cancel₀ hmass.ne']
  · filter_upwards [hψ.2.1 σ] with x hx h0
    have h1 : (cutoff t x : ℂ) * ψ.val σ x ≠ 0 := right_ne_zero_of_mul h0
    have h2 := hx (right_ne_zero_of_mul h1)
    have h3 : cutoff t x ≠ 0 := by simpa using left_ne_zero_of_mul h1
    exact ⟨h2.1, fun i => ⟨h2.2 i, fun a => abs_lt_of_cutoff ht h3 i a⟩⟩
  · filter_upwards [hψ.2.2 π σ] with x hx
    change _ * ((cutoff t (x ∘ π) : ℂ) * ψ.val _ (x ∘ π)) = _ * (_ * ((cutoff t x : ℂ) * ψ.val _ x))
    rw [hx, cutoff_perm]; ring

/-- The localization keeps the domain `D` of the wave. -/
theorem exists_localized (hv : Packing.FiniteRange v B R) {D : Set (Pt d)} (ψ : Sector g n) (hψ : g.normalized D ψ)
    {ε : ℝ} (hε : 0 < ε) : ∃ L > 0, ∃ χ : Sector g n,
      g.normalized (D ∩ {x | ∀ j, |x j| < L}) χ ∧ g.energy v χ < g.energy v ψ + ε := by
  obtain ⟨M, -, hM⟩ := exists_slope d n
  have h1 := tendsto_mass hM ψ
  rw [hψ.1] at h1
  have h2 := (h1.inv₀ one_ne_zero).mul (tendsto_energy hM hv hψ)
  rw [inv_one, one_mul] at h2
  have h3 := (h1.eventually (lt_mem_nhds zero_lt_one)).and
    ((h2.eventually (gt_mem_nhds (lt_add_of_pos_right (g.energy v ψ) hε))).and self_mem_nhdsWithin)
  obtain ⟨t, hmass, henergy, ht⟩ := h3.exists
  have ht0 : (0:ℝ) < t := ht
  refine ⟨2 / t, by positivity, _, normalized_cut hM hψ ht0 hmass, ?_⟩
  rw [energy_scale, inv_pow, Real.sq_sqrt hmass.le]
  exact henergy

/-- Every normalized wave is approximated by a normalized wave in a bounded region, with an energy loss below `ε`. -/
theorem exists_bounded_wave : ∀ {d n : ℕ} (g : Gas d) {v : Pt d → ℝ} {B R : ℝ}, Packing.FiniteRange v B R →
    ∀ ψ : Sector g n, g.normalized Set.univ ψ → ∀ ε > 0, ∃ L > 0, ∃ χ : Sector g n,
      g.normalized {x | ∀ j, |x j| < L} χ ∧ g.energy v χ < g.energy v ψ + ε := by
  intro d n g v B R hv ψ hψ ε hε
  simpa only [univ_inter] using exists_localized hv ψ hψ hε

end QuantumVDW.Truncate
