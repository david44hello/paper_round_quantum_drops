-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.SpherePartition

/-!
# A radial channel and the separated channels
Treat the cutoff length as another coordinate so that the full partition is homogeneous.
-/

@[expose] public section
open Finset Filter Topology
open scoped ContDiff
noncomputable section
namespace QuantumVDW.Channels
open Sphere

variable {d N : ℕ}

abbrev Plane (d N : ℕ) := centered d N × ℝ
abbrev Channel (N : ℕ) := Option {A // A ∈ divisions N}

def r (p : Plane d N) := radius (p.1 : Position d N)
def fraction (p : Plane d N) := 4 * (r p ^ 2 / (r p ^ 2 + p.2 ^ 2)) - 2
def angle (p : Plane d N) := Real.smoothTransition (fraction p) * (Real.pi / 2)

def w : Channel N → Plane d N → ℝ
  | none => fun p => Real.cos (angle p)
  | some A => fun p => Real.sin (angle p) * chi A.val p.1

lemma r_sq_smooth : ContDiff ℝ ∞ fun p : Plane d N => r p ^ 2 :=
  contDiff_sq_radius.comp ((centered d N).subtypeL.contDiff.comp contDiff_fst)

lemma denom_pos {p : Plane d N} (hp : p ≠ 0) : 0 < r p ^ 2 + p.2 ^ 2 := by
  rcases eq_or_ne p.1 0 with h | h
  · have hn : p.2 ≠ 0 := fun h' => hp (Prod.ext h h')
    positivity
  · have hr : 0 < r p := radius_pos (fun he => h (Subtype.ext he))
    positivity

lemma angle_smooth {p : Plane d N} (hp : p ≠ 0) : ContDiffAt ℝ ∞ angle p := by
  have hf : ContDiffAt ℝ ∞ fraction p :=
    (contDiffAt_const.mul (r_sq_smooth.contDiffAt.div
      (r_sq_smooth.contDiffAt.add (contDiffAt_snd.pow 2)) (denom_pos hp).ne')).sub contDiffAt_const
  exact ((Real.smoothTransition.contDiffAt (n := ⊤)).comp p hf).mul contDiffAt_const

lemma angle_zero {p : Plane d N} (hp : p ≠ 0) (h : r p ^ 2 ≤ p.2 ^ 2) : angle p = 0 := by
  have he : fraction p ≤ 0 := by
    unfold fraction
    have : r p ^ 2 / (r p ^ 2 + p.2 ^ 2) ≤ 1/2 := by
      rw [div_le_iff₀ (denom_pos hp)]
      linarith
    linarith
  rw [angle,Real.smoothTransition.zero_of_nonpos he,zero_mul]

lemma inner_zero {p : Plane d N} (hp : p ≠ 0) (h : 3 * p.2 ^ 2 ≤ r p ^ 2) :
    w none p = 0 := by
  have he : 1 ≤ fraction p := by
    unfold fraction
    have : 3/4 ≤ r p ^ 2 / (r p ^ 2 + p.2 ^ 2) := by
      rw [le_div_iff₀ (denom_pos hp)]
      linarith
    linarith
  change Real.cos (angle p) = 0
  rw [angle, Real.smoothTransition.one_of_one_le he,one_mul,Real.cos_pi_div_two]

lemma at_center {p : Plane d N} (hp : p ≠ 0) (h : p.1 = 0) :
    r p ^ 2 < p.2 ^ 2 := by
  have hn : p.2 ≠ 0 := fun h' => hp (Prod.ext h h')
  have hr : r p ^ 2 = 0 := by simp [r,h, sq_radius, eucl]
  rw [hr]
  positivity

lemma smooth (z : Channel N) (p : Plane d N) (hp : p ≠ 0) : ContDiffAt ℝ ∞ (w z) p := by
  cases z with
  | none => exact (angle_smooth hp).cos
  | some A =>
    by_cases h : p.1 = 0
    · have h0 : w (some A) =ᶠ[𝓝 p] (fun _ => (0:ℝ)) := by
        filter_upwards [eventually_ne_nhds hp,
          r_sq_smooth.continuous.continuousAt.eventually_lt
            (continuous_snd.pow 2).continuousAt (at_center hp h)] with x hx hlt
        simp [w,angle_zero hx hlt.le]
      exact contDiffAt_const.congr_of_eventuallyEq h0
    · exact (angle_smooth hp).sin.mul ((contDiffAt_chi A.val h).comp p contDiffAt_fst)

lemma homogeneous (z : Channel N) (t : ℝ) (ht : 0 < t) (p : Plane d N) :
    w z (t • p) = w z p := by
  have h1 : (t • p).1 = t • p.1 := rfl
  have h2 : (t • p).2 = t * p.2 := rfl
  have ha : angle (t • p) = angle p := by
    simp only [angle,fraction,r,h1,h2,Submodule.coe_smul,
      radius_smul ht.le,mul_pow,← mul_add,mul_div_mul_left _ _ (pow_pos ht 2).ne']
  cases z <;> simp only [w,ha,h1,chi_smul _ ht]

lemma sum_sq {p : Plane d N} (hp : p ≠ 0) : ∑ z : Channel N, w z p ^ 2 = 1 := by
  rw [Fintype.sum_option]
  by_cases h : p.1 = 0
  · simp [w, angle_zero hp (at_center hp h).le]
  · simp only [w, mul_pow, ← mul_sum]
    rw [← Finset.sum_subtype (divisions N) (fun _ => Iff.rfl) (fun A => chi A p.1 ^ 2),
      sum_sq_chi h, mul_one, add_comm, Real.sin_sq_add_cos_sq]

lemma w_perm (π : Equiv.Perm (Fin N)) (x : centered d N) (q : ℝ) :
    w none (permute π x,q) = w none (x,q) ∧
    ∀ A : {A // A ∈ divisions N}, A.val.map π.toEmbedding = A.val →
      w (some A) (permute π x,q) = w (some A) (x,q) := by
  have h : angle (permute π x,q) = angle (x,q) := by
    simp [angle,fraction,r,permute,radius_comp_perm]
  exact ⟨by simp only [w,h],fun A hA => by simp only [w,h,chi_permute,hA]⟩

lemma outer_support (A : {A // A ∈ divisions N}) {p : Plane d N} (hp : p ≠ 0)
    (h : w (some A) p ≠ 0) : p.2 ^ 2 < r p ^ 2 ∧ (p.1 : Position d N) ∈ cone d A.val := by
  have hr : p.2 ^ 2 < r p ^ 2 := by
    by_contra! he
    exact h (by simp [w,angle_zero hp he])
  have hx : p.1 ≠ 0 := fun he => (at_center hp he).not_ge hr.le
  exact ⟨hr, mem_cone_of_mem_tsupport_chi A.val hx (subset_tsupport _ (right_ne_zero_of_mul h))⟩

end QuantumVDW.Channels
