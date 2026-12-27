-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.SphereCover

/-!
# The smooth partition into divisions

Section 7.8 of the companion paper: on the space of configurations with center
of mass zero there are functions `χ_A ≥ 0` that are smooth outside of the origin, homogeneous of
degree zero, supported in the cones, permuted by the particles, with `∑ χ_A² = 1` and
`∑ |∇χ_A|² ≤ C / |x|²`.
-/

@[expose] public section

open Finset Filter Topology
open scoped ContDiff

namespace QuantumVDW.Sphere

variable {d N : ℕ}

/-- The covering step with a general step length. -/
theorem exists_division_of_lt {x : Position d N} (hsum : ∑ i, x i = 0) {ε : ℝ}
    (hε : (N : ℝ) * (((N : ℝ) - 1) * ε) ^ 2 < radius x ^ 2) :
    ∃ A ∈ divisions N, ∀ i ∈ A, ∀ j ∉ A, ε < eucl (x i - x j) := by
  by_contra hcon
  push Not at hcon
  have hb := eucl_le_of_linked (ε := ε) hsum fun A h1 h2 => hcon A (mem_divisions.2 ⟨h1, h2⟩)
  refine absurd hε (not_lt.2 ?_)
  rw [sq_radius]
  refine (sum_le_sum fun i _ => pow_le_pow_left₀ (eucl_nonneg _) (hb i) 2).trans ?_
  simp

/-- The square of the distance relative to the square of the length. -/
noncomputable def ratio (i j : Fin N) (x : Position d N) : ℝ :=
  eucl (x i - x j) ^ 2 / radius x ^ 2

/-- The threshold for the relative squares, twice the one of the cones. -/
noncomputable def threshold (N : ℕ) : ℝ := 2 * (N : ℝ)⁻¹ ^ 4

/-- A smooth function that is positive where the group `A` is clearly separated. -/
noncomputable def bump (A : Finset (Fin N)) (x : Position d N) : ℝ :=
  ∏ i ∈ A, ∏ j ∈ Aᶜ, Real.smoothTransition (ratio i j x - threshold N)

theorem exists_bump_pos {x : Position d N} (hsum : ∑ i, x i = 0) (hx : x ≠ 0) :
    ∃ A ∈ divisions N, 0 < bump A x := by
  have hr := radius_pos hx
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; exact (hx (Subsingleton.elim _ _)).elim
    · exact h
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt : (N : ℝ) * (((N : ℝ) - 1) * (Real.sqrt 2 * (N : ℝ)⁻¹ ^ 2 * radius x)) ^ 2
      < radius x ^ 2 := by
    have h1 : (N : ℝ) * (((N : ℝ) - 1) * (Real.sqrt 2 * (N : ℝ)⁻¹ ^ 2 * radius x)) ^ 2
        = radius x ^ 2 * (2 * ((N : ℝ) - 1) ^ 2 / N ^ 3) := by
      rw [mul_pow, mul_pow, mul_pow, hs]
      field_simp
    have h2 : 2 * ((N : ℝ) - 1) ^ 2 / N ^ 3 < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith [mul_nonneg hN0.le (sq_nonneg ((N : ℝ) - 1))]
    rw [h1]
    have h3 : 0 < radius x ^ 2 := by positivity
    nlinarith
  obtain ⟨A, hA, h⟩ := exists_division_of_lt hsum hlt
  refine ⟨A, hA, prod_pos fun i hi => prod_pos fun j hj => Real.smoothTransition.pos_of_pos ?_⟩
  have h1 := pow_lt_pow_left₀ (h i hi j (by simpa using hj)) (by positivity) (two_ne_zero)
  rw [sub_pos, ratio, lt_div_iff₀ (by positivity), threshold]
  calc 2 * (N : ℝ)⁻¹ ^ 4 * radius x ^ 2 = (Real.sqrt 2 * (N : ℝ)⁻¹ ^ 2 * radius x) ^ 2 := by
        rw [mul_pow, mul_pow, hs]; ring
    _ < _ := h1

/-! ### Smoothness and symmetry of the unnormalized functions -/

lemma sq_eucl (y : Pt d) : eucl y ^ 2 = ∑ a, y a ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma contDiff_sq_eucl_sub (i j : Fin N) :
    ContDiff ℝ ∞ fun x : Position d N => eucl (x i - x j) ^ 2 := by
  simp only [sq_eucl, Pi.sub_apply]
  fun_prop

lemma contDiff_sq_radius : ContDiff ℝ ∞ fun x : Position d N => radius x ^ 2 := by
  simp only [sq_radius, sq_eucl]
  fun_prop

lemma contDiffAt_ratio (i j : Fin N) {x : Position d N} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (ratio i j) x :=
  (contDiff_sq_eucl_sub i j).contDiffAt.div contDiff_sq_radius.contDiffAt
    (pow_pos (radius_pos hx) 2).ne'

lemma contDiffAt_bump (A : Finset (Fin N)) {x : Position d N} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (bump A) x := by
  unfold bump
  refine contDiffAt_prod fun i _ => contDiffAt_prod fun j _ => ?_
  exact (Real.smoothTransition.contDiffAt (n := ⊤)).comp x
    ((contDiffAt_ratio i j hx).sub contDiffAt_const)

lemma ratio_smul (i j : Fin N) {t : ℝ} (ht : 0 < t) (x : Position d N) :
    ratio i j (t • x) = ratio i j x := by
  unfold ratio
  rw [radius_smul ht.le, Pi.smul_apply, Pi.smul_apply, ← smul_sub, eucl_smul, abs_of_pos ht,
    mul_pow, mul_pow, mul_div_mul_left _ _ (pow_pos ht 2).ne']

lemma bump_smul (A : Finset (Fin N)) {t : ℝ} (ht : 0 < t) (x : Position d N) :
    bump A (t • x) = bump A x := by
  simp only [bump, ratio_smul _ _ ht]

lemma bump_map (A : Finset (Fin N)) (π : Equiv.Perm (Fin N)) (x : Position d N) :
    bump (A.map π.toEmbedding) x = bump A (x ∘ π) := by
  have hc : (A.map π.toEmbedding)ᶜ = Aᶜ.map π.toEmbedding := by
    ext i; simp [mem_map_equiv]
  unfold bump
  rw [hc, prod_map]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_map]
  refine prod_congr rfl fun j _ => ?_
  simp [ratio, radius_comp_perm]

/-- The sum of the squares. -/
noncomputable def total (x : Position d N) : ℝ := ∑ A ∈ divisions N, bump A x ^ 2

lemma total_pos {x : Position d N} (hsum : ∑ i, x i = 0) (hx : x ≠ 0) : 0 < total x := by
  obtain ⟨A, hA, h⟩ := exists_bump_pos hsum hx
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨A, hA, pow_pos h 2⟩

lemma total_comp_perm (x : Position d N) (π : Equiv.Perm (Fin N)) :
    total (x ∘ π) = total x := by
  unfold total
  refine sum_equiv (Equiv.finsetCongr π) (fun A => ?_) fun A _ => ?_
  · rw [mem_divisions, mem_divisions, Equiv.finsetCongr_apply, map_nonempty]
    refine and_congr_right fun _ => not_congr ?_
    rw [← card_eq_iff_eq_univ, ← card_eq_iff_eq_univ, card_map]
  · rw [Equiv.finsetCongr_apply, bump_map]

/-! ### The partition on the space with center of mass zero -/

/-- The space `X` of the configurations with center of mass zero. -/
def centered (d N : ℕ) : Submodule ℝ (Position d N) where
  carrier := {x | ∑ i, x i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    simp [sum_add_distrib, hx, hy]
  smul_mem' := by
    intro t x hx
    simp only [Set.mem_ofPred_eq] at *
    simp [← smul_sum, hx]

lemma mem_centered {x : Position d N} : x ∈ centered d N ↔ ∑ i, x i = 0 := Iff.rfl

/-- The functions `χ_A` of the companion paper. -/
noncomputable def chi (A : Finset (Fin N)) (x : centered d N) : ℝ :=
  bump A (x : Position d N) / Real.sqrt (total (x : Position d N))

theorem sum_sq_chi {x : centered d N} (hx : x ≠ 0) : ∑ A ∈ divisions N, chi A x ^ 2 = 1 := by
  have h1 : 0 < total (x : Position d N) := total_pos x.2 fun h => hx (Subtype.ext h)
  simp only [chi, div_pow, Real.sq_sqrt h1.le]
  rw [← sum_div]
  exact div_self h1.ne'

theorem chi_smul (A : Finset (Fin N)) {t : ℝ} (ht : 0 < t) (x : centered d N) :
    chi A (t • x) = chi A x := by
  simp only [chi, total, Submodule.coe_smul, bump_smul _ ht]

theorem contDiffAt_chi (A : Finset (Fin N)) {x : centered d N} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (chi A) x := by
  have hx' : (x : Position d N) ≠ 0 := fun h => hx (Subtype.ext h)
  have h1 : ∀ B : Finset (Fin N),
      ContDiffAt ℝ ∞ (fun y : centered d N => bump B (y : Position d N)) x := fun B =>
    ContDiffAt.comp x (g := bump B) (contDiffAt_bump B hx')
      (centered d N).subtypeL.contDiff.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun y : centered d N => total (y : Position d N)) x :=
    ContDiffAt.sum fun B _ => (h1 B).pow 2
  have h3 := total_pos x.2 hx'
  exact (h1 A).div (h2.sqrt h3.ne') (Real.sqrt_pos.2 h3).ne'

/-- Outside of the origin the closed support of `χ_A` is in the open cone of `A`. -/
theorem mem_cone_of_mem_tsupport_chi (A : Finset (Fin N)) {x : centered d N} (hx : x ≠ 0)
    (h : x ∈ tsupport (chi (d := d) A)) : (x : Position d N) ∈ cone d A := by
  have hx' : (x : Position d N) ≠ 0 := fun h => hx (Subtype.ext h)
  have hr := radius_pos hx'
  intro i hi j hj
  by_contra hle
  rw [not_lt] at hle
  have hN : (0 : ℝ) < N := by exact_mod_cast i.pos
  have h1 : ratio i j (x : Position d N) < threshold N := by
    rw [ratio, div_lt_iff₀ (by positivity), threshold]
    refine (pow_le_pow_left₀ (eucl_nonneg _) hle 2).trans_lt ?_
    have h2 : 0 < (N : ℝ)⁻¹ ^ 4 * radius (x : Position d N) ^ 2 := by positivity
    nlinarith
  have h2 : ContinuousAt (fun y : centered d N => ratio i j (y : Position d N)) x :=
    ContinuousAt.comp (g := ratio i j) (contDiffAt_ratio i j hx').continuousAt
      continuous_subtypeVal.continuousAt
  have h3 : chi (d := d) A =ᶠ[𝓝 x] 0 := by
    filter_upwards [h2.eventually_lt continuousAt_const h1] with y hy
    have h4 : bump A (y : Position d N) = 0 :=
      prod_eq_zero hi (prod_eq_zero (mem_compl.2 hj)
        (Real.smoothTransition.zero_of_nonpos (by linarith)))
    simp [chi, h4]
  exact notMem_tsupport_iff_eventuallyEq.2 h3 h

/-- Permutation of the particles on the space `X`. -/
def permute (π : Equiv.Perm (Fin N)) (x : centered d N) : centered d N :=
  ⟨(x : Position d N) ∘ π, by
    rw [mem_centered]
    exact (Equiv.sum_comp π fun i => (x : Position d N) i).trans x.2⟩

theorem chi_permute (A : Finset (Fin N)) (π : Equiv.Perm (Fin N)) (x : centered d N) :
    chi A (permute π x) = chi (A.map π.toEmbedding) x := by
  simp only [chi, permute, total_comp_perm, bump_map]

/-! ### The gradient bound -/

/-- A smooth function of degree zero has a gradient of at most `C / ‖x‖`. -/
theorem exists_fderiv_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : F → ℝ} (hf : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x)
    (hh : ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = f x) :
    ∃ C, ∀ x, x ≠ 0 → ‖fderiv ℝ f x‖ ≤ C / ‖x‖ := by
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  have hc : ContinuousOn (fderiv ℝ f) (Metric.sphere (0 : F) 1) := fun x hx => by
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    exact ((hf x hx0).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : F) 1).exists_bound_of_continuousOn hc
  refine ⟨C, fun x hx => ?_⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : fderiv ℝ f x = ‖x‖⁻¹ • fderiv ℝ f (‖x‖⁻¹ • x) := by
    rw [← fderiv_comp_smul]
    congr 1
    funext y
    exact (hh _ (inv_pos.2 hn) y).symm
  have h2 : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : F) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  rw [h1, norm_smul, norm_inv, norm_norm, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hC _ h2) (inv_nonneg.2 hn.le)

end QuantumVDW.Sphere
