-- Copyright (C) Dave Goel 2026--now. See LICENSE and NOTICE for earlier material.
module

public import RoundDrops.Support.QuantumVDW.Model

/-!
# Trial vectors from strict packings


For every finite configuration of points in the open cube with all Euclidean
distances above one, there is a smooth normalized wave function in the hard-core
sector with the statistics of the gas, bosonic or fermionic.

1. `smoothWave`: a smooth compactly supported function is a `Wave`, by
   integration by parts.
2. `exists_bump`: a bump equal to one at `x`, zero at its other permutations,
   supported in strict packings.
3. `antisum`: the sum over permutations weighted by the character of the gas.
4. `exists_trial`: the normalized trial vector.
-/

@[expose] public section

open _root_.MeasureTheory Filter Set Topology
open scoped ENNReal ComplexConjugate ContDiff

noncomputable section

namespace QuantumVDW.PackingTrial

variable {d n m : ℕ}

/-! ## Smooth functions with compact support are waves -/

theorem continuous_partial {F : Position d n → ℂ} (hF : ContDiff ℝ ∞ F) (v : Position d n) :
    Continuous fun x => fderiv ℝ F x v :=
  (hF.continuous_fderiv (by simp)).clm_apply continuous_const

theorem compact_partial {F : Position d n → ℂ} (hc : HasCompactSupport F) (v : Position d n) :
    HasCompactSupport fun x => fderiv ℝ F x v :=
  hc.fderiv_apply (𝕜 := ℝ) v

theorem fderiv_ofReal {u : Position d n → ℝ} (hu : ContDiff ℝ ∞ u) (x v : Position d n) :
    fderiv ℝ (fun y => (u y : ℂ)) x v = ((fderiv ℝ u x v : ℝ) : ℂ) := by
  have hd : HasFDerivAt u (fderiv ℝ u x) x :=
    (hu.differentiable (by simp) x).hasFDerivAt
  have h1 := (Complex.ofRealCLM.hasFDerivAt (x := u x)).comp x hd
  have h2 : fderiv ℝ (fun y => (u y : ℂ)) x = Complex.ofRealCLM.comp (fderiv ℝ u x) :=
    h1.fderiv
  rw [h2]
  rfl

theorem weak_of_smooth {F : Position d n → ℂ} (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (v : Position d n) (u : Position d n → ℝ) (hu : ContDiff ℝ ∞ u) :
    (∫ x, fderiv ℝ F x v * (u x : ℂ)) =
      -(∫ x, F x * ((fderiv ℝ u x v : ℝ) : ℂ)) := by
  have hU : ContDiff ℝ ∞ fun y => (u y : ℂ) := Complex.ofRealCLM.contDiff.comp hu
  have h1 : Integrable (fun x => fderiv ℝ F x v * (u x : ℂ)) :=
    ((continuous_partial hF v).mul hU.continuous).integrable_of_hasCompactSupport
      ((compact_partial hc v).mul_right)
  have h2 : Integrable (fun x => F x * fderiv ℝ (fun y => (u y : ℂ)) x v) :=
    (hF.continuous.mul (continuous_partial hU v)).integrable_of_hasCompactSupport hc.mul_right
  have h3 : Integrable (fun x => F x * (u x : ℂ)) :=
    (hF.continuous.mul hU.continuous).integrable_of_hasCompactSupport hc.mul_right
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℂ) h1 h2 h3
    (fun x _ => hF.differentiable (by simp) x) (fun x _ => hU.differentiable (by simp) x)
  simp only [fderiv_ofReal hu] at key
  rw [key, neg_neg]

/-- A smooth function with compact support, used for every component. -/
def smoothWave (m : ℕ) (F : Position d n → ℂ) (hF : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport F) : Wave d n m where
  val := fun _ => F
  grad := fun _ i a x => fderiv ℝ F x (Pi.single i (Pi.single a 1))
  square := fun _ => hF.continuous.memLp_of_hasCompactSupport hc
  gradSquare := fun _ _ _ =>
    (continuous_partial hF _).memLp_of_hasCompactSupport (compact_partial hc _)
  weak := fun _ _ _ u hu _ => weak_of_smooth hF hc _ u hu

@[simp] theorem smoothWave_val (F : Position d n → ℂ) (hF : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport F) (σ : Fin m) : (smoothWave m F hF hc).val σ = F := rfl

theorem smoothWave_mass (F : Position d n → ℂ) (hF : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport F) :
    (smoothWave m F hF hc).mass = m * ∫ x, ‖F x‖ ^ 2 := by
  simp [Wave.mass]

theorem integral_sq_pos {F : Position d n → ℂ} (hF : Continuous F) (hc : HasCompactSupport F)
    {x : Position d n} (hx : F x ≠ 0) : 0 < ∫ y, ‖F y‖ ^ 2 := by
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := x)
    (hF.norm.pow 2) ?_ (fun y => by positivity) (by simpa using hx)
  exact hc.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)

/-! ## The statistics character -/

theorem character_one (s : Statistics) : s.character (1 : Equiv.Perm (Fin n)) = 1 := by
  cases s <;> simp [Statistics.character]

theorem character_mul (s : Statistics) (π τ : Equiv.Perm (Fin n)) :
    s.character (π * τ) = s.character π * s.character τ := by
  cases s <;> simp [Statistics.character]

theorem character_inv (s : Statistics) (π : Equiv.Perm (Fin n)) :
    s.character π⁻¹ = s.character π := by
  cases s <;> simp [Statistics.character]

/-! ## Strict packings -/

/-- Points of `D` with all Euclidean distances above one. -/
def strictPacking (D : Set (Pt d)) (n : ℕ) : Set (Position d n) :=
  {y | (∀ i, y i ∈ D) ∧ ∀ i j, i ≠ j → 1 < eucl (y i - y j)}

theorem continuous_eucl : Continuous (eucl : Pt d → ℝ) := by
  unfold eucl
  fun_prop

theorem isOpen_cube (L : ℝ) : IsOpen (cube d L) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

theorem isOpen_strictPacking {D : Set (Pt d)} (hD : IsOpen D) :
    IsOpen (strictPacking D n) := by
  have h1 : IsOpen {y : Position d n | ∀ i, y i ∈ D} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => hD.preimage (continuous_apply i)
  have h2 : IsOpen {y : Position d n | ∀ i j, i ≠ j → 1 < eucl (y i - y j)} := by
    simp only [ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => ?_
    exact isOpen_lt continuous_const
      (continuous_eucl.comp ((continuous_apply i).sub (continuous_apply j)))
  exact h1.inter h2

theorem strictPacking_perm {D : Set (Pt d)} {y : Position d n} (π : Equiv.Perm (Fin n))
    (hy : y ∘ π ∈ strictPacking D n) : y ∈ strictPacking D n := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · simpa using hy.1 (π.symm i)
  · simpa using hy.2 (π.symm i) (π.symm j) (by simpa using hij)

theorem strictPacking_injective {D : Set (Pt d)} {y : Position d n}
    (hy : y ∈ strictPacking D n) : Function.Injective y := by
  intro i j hij
  by_contra hne
  have h := hy.2 i j hne
  have h0 : eucl (y i - y j) = 0 := by simp [hij, eucl]
  linarith

theorem perm_ne {D : Set (Pt d)} {y : Position d n} (hy : y ∈ strictPacking D n)
    {π : Equiv.Perm (Fin n)} (hπ : π ≠ 1) : y ∘ π ≠ y := by
  intro h
  exact hπ (Equiv.ext fun i => strictPacking_injective hy (congrFun h i))

/-- A smooth bump at a strict packing which vanishes at its other permutations. -/
theorem exists_bump {D : Set (Pt d)} (hD : IsOpen D) {x : Position d n}
    (hx : x ∈ strictPacking D n) :
    ∃ f : Position d n → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ y, f y ≠ 0 → y ∈ strictPacking D n) ∧ f x = 1 ∧
      ∀ π : Equiv.Perm (Fin n), π ≠ 1 → f (x ∘ π) = 0 := by
  let bad : Set (Position d n) := (fun π : Equiv.Perm (Fin n) => x ∘ π) '' {π | π ≠ 1}
  have hbad : IsClosed bad := ((toFinite _).image _).isClosed
  have hU : strictPacking D n ∩ badᶜ ∈ 𝓝 x := by
    refine ((isOpen_strictPacking hD).inter hbad.isOpen_compl).mem_nhds ⟨hx, ?_⟩
    rintro ⟨π, hπ, h⟩
    exact perm_ne hx hπ h
  obtain ⟨f, hsub, hcomp, hsmooth, -, hone⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) hU
  refine ⟨f, hsmooth, hcomp, fun y hy => (hsub (subset_tsupport f hy)).1, hone, ?_⟩
  intro π hπ
  by_contra hne
  exact (hsub (subset_tsupport f hne)).2 ⟨π, hπ, rfl⟩

/-! ## Averaging over permutations -/

/-- Relabeling the particles. -/
def permHomeo (d : ℕ) (π : Equiv.Perm (Fin n)) : Position d n ≃ₜ Position d n where
  toFun := fun y => y ∘ π
  invFun := fun y => y ∘ π.symm
  left_inv := fun y => by ext i; simp
  right_inv := fun y => by ext i; simp
  continuous_toFun := continuous_pi fun i => continuous_apply (π i)
  continuous_invFun := continuous_pi fun i => continuous_apply (π.symm i)

/-- The sum over all relabelings with the character of the statistics. -/
def antisum (s : Statistics) (f : Position d n → ℝ) (y : Position d n) : ℂ :=
  ∑ τ : Equiv.Perm (Fin n), s.character τ * (f (y ∘ τ) : ℂ)

theorem antisum_perm (s : Statistics) (f : Position d n → ℝ) (π : Equiv.Perm (Fin n))
    (y : Position d n) : antisum s f (y ∘ π) = s.character π * antisum s f y := by
  unfold antisum
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft π⁻¹)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h : (y ∘ π) ∘ (π⁻¹ * τ : Equiv.Perm (Fin n)) = y ∘ τ := by ext i; simp
  simp only [Equiv.coe_mulLeft, h, character_mul, character_inv, mul_assoc]

theorem antisum_contDiff (s : Statistics) {f : Position d n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (antisum s f) := by
  unfold antisum
  refine ContDiff.sum fun τ _ => contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ?_)
  exact hf.comp (contDiff_pi.mpr fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Pt d) (τ i)).contDiff)

theorem antisum_compact (s : Statistics) {f : Position d n → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (antisum s f) := by
  have h : antisum s f = ∑ τ : Equiv.Perm (Fin n),
      fun y : Position d n => s.character τ * (f (y ∘ τ) : ℂ) := by
    ext y; simp [antisum]
  rw [h]
  refine Finset.sum_induction _ HasCompactSupport (fun _ _ => HasCompactSupport.add)
    HasCompactSupport.zero fun τ _ => ?_
  exact (hf.comp_homeomorph (permHomeo d τ)).comp_left
    (g := fun t : ℝ => s.character τ * (t : ℂ)) (by simp)

theorem antisum_support (s : Statistics) {f : Position d n → ℝ} {D : Set (Pt d)}
    (hf : ∀ y, f y ≠ 0 → y ∈ strictPacking D n) {y : Position d n} (hy : antisum s f y ≠ 0) :
    y ∈ strictPacking D n := by
  obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  refine strictPacking_perm τ (hf _ fun h => hτ ?_)
  simp [h]

theorem antisum_one (s : Statistics) {f : Position d n → ℝ} {x : Position d n} (h1 : f x = 1)
    (h0 : ∀ π : Equiv.Perm (Fin n), π ≠ 1 → f (x ∘ π) = 0) : antisum s f x = 1 := by
  unfold antisum
  rw [Finset.sum_eq_single 1 (fun τ _ hτ => by simp [h0 τ hτ]) (by simp)]
  simp [character_one, h1]

/-! ## The trial vector -/

/-- A smooth normalized state, the same function for all spins, supported in strict packings. -/
theorem exists_smooth_trial (g : Gas d) {D : Set (Pt d)} (hD : IsOpen D) {x : Position d n}
    (hx : x ∈ strictPacking D n) :
    ∃ (F : Position d n → ℂ) (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F),
      F x ≠ 0 ∧ (∀ y, F y ≠ 0 → y ∈ strictPacking D n) ∧
      (∀ (π : Equiv.Perm (Fin n)) y, F (y ∘ π) = g.statistics.character π * F y) ∧
      g.normalized D (smoothWave (g.spin ^ n) F hF hc) := by
  obtain ⟨f, hfs, hfc, hfsupp, h1, h0⟩ := exists_bump hD hx
  set A := antisum g.statistics f with hA
  have hAs : ContDiff ℝ ∞ A := antisum_contDiff _ hfs
  have hAc : HasCompactSupport A := antisum_compact _ hfc
  have hAx : A x = 1 := antisum_one _ h1 h0
  have hI : 0 < ∫ y, ‖A y‖ ^ 2 :=
    integral_sq_pos hAs.continuous hAc (x := x) (by simp [hAx])
  have hspin : (0 : ℝ) < ((g.spin ^ n : ℕ) : ℝ) := by exact_mod_cast pow_pos g.spin_pos n
  set M : ℝ := ((g.spin ^ n : ℕ) : ℝ) * ∫ y, ‖A y‖ ^ 2 with hM
  have hMpos : 0 < M := mul_pos hspin hI
  let c : ℝ := (Real.sqrt M)⁻¹
  have hcpos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hMpos)
  have hcsq : c ^ 2 * M = 1 := by
    rw [inv_pow, Real.sq_sqrt hMpos.le, inv_mul_cancel₀ hMpos.ne']
  have hF : ContDiff ℝ ∞ fun y => (c : ℂ) * A y := contDiff_const.mul hAs
  have hc : HasCompactSupport fun y => (c : ℂ) * A y := hAc.mul_left
  have hsupp : ∀ y, (c : ℂ) * A y ≠ 0 → y ∈ strictPacking D n := fun y hy =>
    antisum_support _ hfsupp (right_ne_zero_of_mul hy)
  have hperm : ∀ (π : Equiv.Perm (Fin n)) y,
      (c : ℂ) * A (y ∘ π) = g.statistics.character π * ((c : ℂ) * A y) := fun π y => by
    rw [hA, antisum_perm]; ring
  refine ⟨fun y => (c : ℂ) * A y, hF, hc, ?_, hsupp, hperm, ?_, ?_, ?_⟩
  · simp [hAx, hcpos.ne']
  · rw [smoothWave_mass]
    have hsq : ∀ y, ‖(c : ℂ) * A y‖ ^ 2 = c ^ 2 * ‖A y‖ ^ 2 := fun y => by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [hsq, integral_const_mul]
    rw [← hcsq, hM]; ring
  · intro σ
    refine Eventually.of_forall fun y hy => ?_
    have hy' := hsupp y hy
    exact ⟨fun i j hij => (hy'.2 i j hij).le, hy'.1⟩
  · intro π σ
    exact Eventually.of_forall fun y => hperm π y

/-- **Trial vector for a strict packing in any open domain.** -/
theorem exists_trial_open (g : Gas d) {D : Set (Pt d)} (hD : IsOpen D) (n : ℕ)
    (x : Position d n) (hx : ∀ i, x i ∈ D) (hsep : ∀ i j, i ≠ j → 1 < eucl (x i - x j)) :
    ∃ ψ : Sector g n, g.normalized D ψ := by
  obtain ⟨F, hF, hc, -, -, -, h⟩ := exists_smooth_trial g hD (x := x) ⟨hx, hsep⟩
  exact ⟨_, h⟩

/-- **Trial vector for a strict packing in the cube.** -/
theorem exists_trial (g : Gas d) (L : ℝ) (n : ℕ) (x : Position d n)
    (hx : ∀ i, x i ∈ cube d L) (hsep : ∀ i j, i ≠ j → 1 < eucl (x i - x j)) :
    ∃ ψ : Sector g n, g.normalized (cube d L) ψ :=
  exists_trial_open g (isOpen_cube L) n x hx hsep

/-! ## Packings with contact, in a slightly larger cube -/

end QuantumVDW.PackingTrial
