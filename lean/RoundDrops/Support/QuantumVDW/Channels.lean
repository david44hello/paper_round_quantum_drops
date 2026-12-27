-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Radial
public import RoundDrops.Support.QuantumVDW.Center
public import RoundDrops.Support.QuantumVDW.Localization

/-!
# Localization on absolute space with no restriction on the center of mass
The inner cutoff has bounded relative support and the outer cutoffs have small derivatives.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
namespace QuantumVDW.Channels
open Sphere Center Truncate

variable {d n N : ℕ} {q : ℝ}

def project (d n : ℕ) : Position d (n+1) →L[ℝ] centered d (n+1) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => ⟨fun i => x i - mean x, by
      rw [mem_centered, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ,mean, smul_smul, mul_inv_cancel₀ (by positivity),one_smul, sub_self]⟩
    map_add' := by
      intro x y
      apply Subtype.ext
      funext i
      simp [mean, Finset.sum_add_distrib,smul_add]
      abel
    map_smul' := by
      intro c x
      apply Subtype.ext
      funext i
      simp [mean, ← Finset.smul_sum,smul_sub,smul_comm c] }

lemma project_apply (x : Position d (n+1)) (i : Fin (n+1)) :
    (project d n x : Position d (n+1)) i = x i - mean x := rfl

lemma project_perm (x : Position d (n+1)) (π : Equiv.Perm (Fin (n+1))) :
    project d n (x ∘ π) = permute π (project d n x) := by
  apply Subtype.ext
  funext i
  simp [permute,project_apply,mean_perm]

lemma project_diff (x : Position d (n+1)) (i j : Fin (n+1)) :
    (project d n x : Position d (n+1)) i - (project d n x : Position d (n+1)) j = x i - x j := by
  simp [project_apply]

lemma rel_norm (x : Position d (n+1)) : ‖relative x‖ ≤ 2 * radius (project d n x : Position d (n+1)) := by
  let y : Position d (n+1) := project d n x
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (radius_nonneg _))).mpr fun i => ?_
  have h (j) : ‖y j‖ ≤ radius y := (norm_le_pi_norm y j).trans (norm_le_radius y)
  change ‖x i.succ - x 0‖ ≤ 2 * radius y
  rw [← project_diff, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h _) (h _))

def mask (q : ℝ) (z : Channel (n+1)) (x : Position d (n+1)) : ℝ := w z (project d n x, q)

lemma pair_ne_zero (hq : 0 < q) (x : centered d N) : (x,q) ≠ 0 :=
  fun he => hq.ne' (congrArg Prod.snd he)

lemma squares (hq : 0 < q) (x : Position d (n+1)) : ∑ z, mask q z x ^ 2 = 1 :=
  sum_sq (pair_ne_zero hq _)

lemma inner_support (hq : 0 < q) {x : Position d (n+1)} (hx : mask q none x ≠ 0) :
    ‖relative x‖ ≤ 4 * q := by
  have h : radius (project d n x : Position d (n+1)) ^ 2 < 3 * q ^ 2 :=
    lt_of_not_ge fun he => hx (inner_zero (pair_ne_zero hq _) he)
  exact (rel_norm x).trans (by nlinarith [sq_nonneg (radius (project d n x : Position d (n+1)) - 2*q)])

lemma outer_separated {R : ℝ} (hq : 0 < q) (hR : R * (↑(n+1) : ℝ) ^ 2 ≤ q)
    {A : {A // A ∈ divisions (n+1)}} {x : Position d (n+1)} (hx : mask q (some A) x ≠ 0)
    {i j : Fin (n+1)} (hi : i ∈ A.val) (hj : j ∉ A.val) : R ≤ eucl (x i - x j) := by
  obtain ⟨h1,h2⟩ := outer_support A (pair_ne_zero hq (project d n x)) hx
  have ht : q ≤ radius (project d n x : Position d (n+1)) := by
    change q ^ 2 < radius (project d n x : Position d (n+1)) ^ 2 at h1
    nlinarith [radius_nonneg (project d n x : Position d (n+1))]
  rw [← project_diff]
  exact (range_lt_of_mem_cone h2 (hR.trans ht) hi hj).le

theorem slopes (d n : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℝ, 0 < q → ∀ z : Channel (n+1),
    Multiplier (mask (d := d) q z) 1 (M / q) := by
  choose C hC using fun z : Channel (n+1) =>
    exists_fderiv_bound (F := Plane d (n+1)) (smooth z) (homogeneous z)
  let D := (project d n).prod (0 : Position d (n+1) →L[ℝ] ℝ)
  let S := ∑ z, |C z|
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨S * ‖D‖,mul_nonneg hs (norm_nonneg D),fun q hq z => ?_⟩
  let f := fun x : Position d (n+1) => (project d n x,q)
  have hsm (x : Position d (n+1)) := smooth z (f x) (pair_ne_zero hq _)
  refine ⟨contDiff_iff_contDiffAt.mpr fun x =>
    (hsm x).comp x ((project d n).contDiff.prodMk contDiff_const).contDiffAt, fun x => ?_, fun x => ?_⟩
  · nlinarith [Localization.sq_le_one (squares hq) z x, sq_abs (mask q z x)]
  · have hdf : HasFDerivAt f D x :=
      (project d n).hasFDerivAt.prodMk (hasFDerivAt_const q x)
    have hw := ((hsm x).differentiableAt (by simp)).hasFDerivAt.comp x hdf
    have hh : q ≤ ‖f x‖ := by
      simpa only [f,Real.norm_eq_abs,abs_of_pos hq] using norm_snd_le (f x)
    have hh' : C z ≤ S := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun z => |C z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ z))
    have hd := (hC z (f x) (pair_ne_zero hq _)).trans (div_le_div₀ hs hh' hq hh)
    change ‖fderiv ℝ (w z ∘ f) x‖ ≤ _
    rw [hw.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hd (norm_nonneg D)

end QuantumVDW.Channels
