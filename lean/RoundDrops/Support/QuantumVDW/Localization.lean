-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Truncate

/-!
# The IMS localization formula for the waves of the model

Let `w z` be finitely many smooth functions, bounded together with their first derivatives, with `∑ z, w z x ^ 2 = 1`.
Then the masses and the potential energies of the products `w z * ψ` add up to those of `ψ`, and the kinetic energies add
up to the kinetic energy of `ψ` plus the localization cost `∫ (∑ z, |∇ w z| ^ 2) |ψ| ^ 2`. The mixed terms cancel because
of `∑ z, w z * ∂ (w z) = 0`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section

namespace QuantumVDW.Localization

open Truncate

variable {d n m : ℕ} {Z : Type*} [Fintype Z]

/-! ## Pointwise identities -/

lemma norm_sq_combine (a b : ℝ) (G V : ℂ) :
    ‖(a : ℂ) * G + (b : ℂ) * V‖ ^ 2 =
      a ^ 2 * ‖G‖ ^ 2 + a * b * (2 * (G.re * V.re + G.im * V.im)) + b ^ 2 * ‖V‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  ring

/-- The derivative of the partition identity: `∑ w ∂w = 0`. -/
theorem sum_mul_partial {w : Z → Position d n → ℝ} (hw : ∀ z, ContDiff ℝ ∞ (w z)) (hsum : ∀ x, ∑ z, w z x ^ 2 = 1)
    (x e : Position d n) : ∑ z, w z x * fderiv ℝ (w z) x e = 0 := by
  have h1 : ∀ z, HasFDerivAt (fun y => w z y * w z y) (w z x • fderiv ℝ (w z) x + w z x • fderiv ℝ (w z) x) x :=
    fun z => by
      have h := (((hw z).differentiable (by simp)) x).hasFDerivAt
      exact h.mul h
  have h2 : HasFDerivAt (fun y => ∑ z, w z y * w z y)
      (∑ z, (w z x • fderiv ℝ (w z) x + w z x • fderiv ℝ (w z) x)) x := HasFDerivAt.fun_sum fun z _ => h1 z
  have h3 : HasFDerivAt (fun y => ∑ z, w z y * w z y) (0 : Position d n →L[ℝ] ℝ) x := by
    have h : (fun y => ∑ z, w z y * w z y) = fun _ => (1 : ℝ) := by
      funext y
      rw [← hsum y]
      exact Finset.sum_congr rfl fun z _ => (sq _).symm
    rw [h]
    exact hasFDerivAt_const 1 x
  have h4 := congrArg (fun T : Position d n →L[ℝ] ℝ => T e) (h2.unique h3)
  simp [Finset.sum_add_distrib] at h4
  linarith

/-- The IMS identity at one point, for one partial derivative. -/
theorem sum_norm_sq {w : Z → Position d n → ℝ} (hw : ∀ z, ContDiff ℝ ∞ (w z)) (hsum : ∀ x, ∑ z, w z x ^ 2 = 1)
    (x e : Position d n) (G V : ℂ) :
    ∑ z, ‖(w z x : ℂ) * G + ((fderiv ℝ (w z) x e : ℝ) : ℂ) * V‖ ^ 2 =
      ‖G‖ ^ 2 + (∑ z, fderiv ℝ (w z) x e ^ 2) * ‖V‖ ^ 2 := by
  simp only [norm_sq_combine, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hsum, sum_mul_partial hw hsum]
  ring

/-! ## The kinetic energy -/

/-- The localization cost `∫ (∑ z, |∇ w z| ^ 2) |ψ| ^ 2`. -/
def cost (w : Z → Position d n → ℝ) (ψ : Wave d n m) : ℝ :=
  ∑ σ, ∑ i, ∑ a, ∫ x, (∑ z, fderiv ℝ (w z) x (dir i a) ^ 2) * ‖ψ.val σ x‖ ^ 2

variable {w : Z → Position d n → ℝ} {C D : ℝ}

lemma integrable_grad_sq (ψ : Wave d n m) (σ : Fin m) (i : Fin n) (a : Fin d) :
    Integrable fun x => ‖ψ.grad σ i a x‖ ^ 2 := by
  simpa using (ψ.gradSquare σ i a).norm.integrable_sq

lemma integrable_cost (hw : ∀ z, Multiplier (w z) C D) (ψ : Wave d n m) (σ : Fin m) (e : Position d n) :
    Integrable fun x => (∑ z, fderiv ℝ (w z) x e ^ 2) * ‖ψ.val σ x‖ ^ 2 := by
  simp only [Finset.sum_mul]
  refine integrable_finsetSum _ fun z _ => ?_
  have h := (memLp_mul (ψ.square σ) (continuous_partial (hw z).smooth e) ((hw z).partial_le e)).norm.integrable_sq
  simpa only [norm_sq_mul] using h

/-- **The IMS localization formula** (Proposition 4.2 (b) of the companion paper, for one wave function). -/
theorem sum_kinetic (hw : ∀ z, Multiplier (w z) C D) (hsum : ∀ x, ∑ z, w z x ^ 2 = 1) (ψ : Wave d n m) :
    ∑ z, (mulSmooth ψ (hw z)).kinetic =
      ψ.kinetic + ∑ σ, ∑ i, ∑ a, ∫ x, (∑ z, fderiv ℝ (w z) x (dir i a) ^ 2) * ‖ψ.val σ x‖ ^ 2 := by
  simp only [Wave.kinetic]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← integral_finsetSum _ fun z _ => integrable_grad_sq (mulSmooth ψ (hw z)) σ i a,
    ← integral_add (integrable_grad_sq ψ σ i a) (integrable_cost hw ψ σ (dir i a))]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    sum_norm_sq (fun z => (hw z).smooth) hsum x (dir i a) (ψ.grad σ i a x) (ψ.val σ x))

theorem sum_kinetic_eq_cost (hw : ∀ z, Multiplier (w z) C D) (hsum : ∀ x, ∑ z, w z x ^ 2 = 1) (ψ : Wave d n m) :
    ∑ z, (mulSmooth ψ (hw z)).kinetic = ψ.kinetic + cost w ψ :=
  sum_kinetic hw hsum ψ

/-! ## Mass and potential energy -/

theorem sum_mass (hw : ∀ z, Multiplier (w z) C D) (hsum : ∀ x, ∑ z, w z x ^ 2 = 1) (ψ : Wave d n m) :
    ∑ z, (mulSmooth ψ (hw z)).mass = ψ.mass := by
  simp only [Wave.mass]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_finsetSum _ fun z _ => Packing.integrable_norm_sq (mulSmooth ψ (hw z)) σ]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change ∑ z, ‖(w z x : ℂ) * ψ.val σ x‖ ^ 2 = _
  simp only [norm_sq_mul]
  rw [← Finset.sum_mul, hsum, one_mul]

/-- The potential energy of the pair force `v` is a convergent integral. -/
def PairIntegrable (ψ : Wave d n m) (v : Pt d → ℝ) : Prop :=
  ∀ σ, Integrable fun x => interaction v x * ‖ψ.val σ x‖ ^ 2

lemma sq_le_one (hsum : ∀ x, ∑ z, w z x ^ 2 = 1) (z : Z) (x : Position d n) : w z x ^ 2 ≤ 1 := by
  rw [← hsum x]
  exact Finset.single_le_sum (f := fun z => w z x ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ z)

lemma PairIntegrable.mulSmooth {ψ : Wave d n m} {v : Pt d → ℝ} (hψ : PairIntegrable ψ v)
    (hw : ∀ z, Multiplier (w z) C D) (hsum : ∀ x, ∑ z, w z x ^ 2 = 1) (z : Z) :
    PairIntegrable (mulSmooth ψ (hw z)) v := by
  intro σ
  have h1 : (fun x => interaction v x * ‖(Truncate.mulSmooth ψ (hw z)).val σ x‖ ^ 2) =
      fun x => w z x ^ 2 * (interaction v x * ‖ψ.val σ x‖ ^ 2) := by
    funext x
    change interaction v x * ‖(w z x : ℂ) * ψ.val σ x‖ ^ 2 = _
    rw [norm_sq_mul]; ring
  rw [h1]
  refine (hψ σ).norm.mono' (((hw z).smooth.continuous.pow 2).aestronglyMeasurable.mul (hψ σ).1)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg (w z x))]
  exact mul_le_of_le_one_left (norm_nonneg _) (sq_le_one hsum z x)

theorem sum_pair (hw : ∀ z, Multiplier (w z) C D) (hsum : ∀ x, ∑ z, w z x ^ 2 = 1) (ψ : Wave d n m) {v : Pt d → ℝ}
    (hψ : PairIntegrable ψ v) : ∑ z, (mulSmooth ψ (hw z)).pair v = ψ.pair v := by
  simp only [Wave.pair]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_finsetSum _ fun z _ => hψ.mulSmooth hw hsum z σ]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change ∑ z, interaction v x * ‖(w z x : ℂ) * ψ.val σ x‖ ^ 2 = _
  simp only [norm_sq_mul]
  rw [← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]

/-! ## The energy -/

/-- The energies of the pieces add up to the energy of the wave plus `K` times the localization cost. -/
theorem sum_energy (g : Gas d) (v : Pt d → ℝ) (hw : ∀ z, Multiplier (w z) C D) (hsum : ∀ x, ∑ z, w z x ^ 2 = 1)
    (ψ : Sector g n) (hψ : PairIntegrable ψ v) :
    ∑ z, g.energy v (mulSmooth ψ (hw z)) = g.energy v ψ + g.K * cost w ψ := by
  simp only [Gas.energy, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_kinetic_eq_cost hw hsum, sum_pair hw hsum ψ hψ]
  ring

end QuantumVDW.Localization
