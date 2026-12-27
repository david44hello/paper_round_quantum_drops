-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Slicing
public import RoundDrops.Support.QuantumVDW.Tensor
public import RoundDrops.Support.QuantumVDW.Truncate
public import RoundDrops.Support.QuantumVDW.GroundBounds

/-! # Coordinates of a subsystem of particles -/

@[expose] public section
open Set Filter MeasureTheory Topology
noncomputable section
namespace QuantumVDW.Slice

variable {d n m N : ℕ} {g : Gas d}

abbrev Frame (n m N : ℕ) := (Fin n ⊕ Fin m) ≃ Fin N

def left (e : Frame n m N) (i : Fin n) := e (.inl i)
def right (e : Frame n m N) (j : Fin m) := e (.inr j)

def combine {X : Type*} (e : Frame n m N) (x : Fin n → X) (y : Fin m → X) :
    Fin N → X := (Sum.elim x y) ∘ e.symm

@[simp] theorem combine_left {X : Type*} (e : Frame n m N) (x : Fin n → X) (y : Fin m → X)
    (i : Fin n) : combine e x y (left e i) = x i := by simp [combine,left]

@[simp] theorem combine_right {X : Type*} (e : Frame n m N) (x : Fin n → X) (y : Fin m → X)
    (i : Fin m) : combine e x y (right e i) = y i := by simp [combine,right]

lemma combine_eta {X : Type*} (e : Frame n m N) (x : Fin N → X) :
    combine e (x ∘ left e) (x ∘ right e) = x := by
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  cases i <;> simp [combine,left,right]

def split (d : ℕ) (e : Frame n m N) : Position d N ≃L[ℝ] Position d n × Position d m :=
  ((LinearEquiv.funCongrLeft ℝ (Pt d) e).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℝ (Pt d))).toContinuousLinearEquiv

lemma split_apply (e : Frame n m N) (x : Position d N) :
    split d e x = (x ∘ left e,x ∘ right e) := rfl

lemma combine_split (e : Frame n m N) (x : Position d n) (y : Position d m) :
    (split d e).symm (x,y) = combine e x y := by
  apply (split d e).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, split_apply]
  exact Prod.ext (by funext i; simp) (by funext i; simp)

theorem split_preserves (d : ℕ) (e : Frame n m N) :
    MeasurePreserving (split d e) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => Pt d)).comp
    (volume_preserving_arrowCongr' e.symm (MeasurableEquiv.refl (Pt d))
      (MeasurePreserving.id _))

theorem combine_preserves (d : ℕ) (e : Frame n m N) :
    MeasurePreserving (split d e).symm volume volume :=
  (show MeasurePreserving (split d e).toHomeomorph.toMeasurableEquiv volume volume from
    split_preserves d e).symm

theorem combine_single (e : Frame n m N) (i : Fin n) (a : Pt d) :
    (split d e).symm (Pi.single i a, 0) = Pi.single (left e i) a := by
  apply (split d e).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, split_apply]
  refine Prod.ext ?_ ?_
  · funext j
    simp [Pi.single_apply,left]
  · funext j
    simp [left,right]

lemma ae_combine (e : Frame n m N) {p : Position d N → Prop}
    (h : ∀ᵐ x, p x) : ∀ᵐ y : Position d m, ∀ᵐ x : Position d n, p (combine e x y) := by
  have hh := (combine_preserves d e).quasiMeasurePreserving.ae h
  rw [Measure.volume_eq_prod] at hh
  have ht := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hh)
  simpa only [Prod.swap_prod_mk,combine_split] using ht

def lift (e : Frame n m N) (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin N) :=
  e.permCongr (Equiv.Perm.sumCongr π (1 : Equiv.Perm (Fin m)))

@[simp] theorem lift_left (e : Frame n m N) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    lift e π (left e i) = left e (π i) := by simp [lift,left]

@[simp] theorem lift_right (e : Frame n m N) (π : Equiv.Perm (Fin n)) (i : Fin m) :
    lift e π (right e i) = right e i := by simp [lift,right]

theorem character_lift (s : Statistics) (e : Frame n m N) (π : Equiv.Perm (Fin n)) :
    s.character (lift e π) = s.character π := by
  have he : Equiv.Perm.sign (lift e π) = Equiv.Perm.sign π := by
    rw [lift, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, map_one, mul_one]
  cases s <;> simp [Statistics.character,he]

lemma combine_perm {X : Type*} (e : Frame n m N) (x : Fin n → X) (y : Fin m → X)
    (π : Equiv.Perm (Fin n)) : combine e x y ∘ lift e π = combine e (x ∘ π) y := by
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  cases i with
  | inl i => change combine e x y (lift e π (left e i)) = combine e (x ∘ π) y (left e i); simp
  | inr i => change combine e x y (lift e π (right e i)) = combine e (x ∘ π) y (right e i); simp

/-- Domain and symmetry without requiring unit mass. -/
def Physical (g : Gas d) (ψ : Sector g n) : Prop :=
  (∀ σ, ∀ᵐ x, ψ.val σ x ≠ 0 → separated x) ∧
  (∀ π : Equiv.Perm (Fin n), ∀ σ : Spins g.spin n, ∀ᵐ x : Position d n,
    ψ.val (spinIndex g n (σ ∘ π)) (x ∘ π) =
      g.statistics.character π * ψ.val (spinIndex g n σ) x)

theorem energy_ge_mass {v : Pt d → ℝ} {R B : ℝ} (hv : Packing.FiniteRange v B R)
    {ψ : Sector g n} (hψ : Physical g ψ) : g.bottom v n * ψ.mass ≤ g.energy v ψ := by
  have hn : 0 ≤ ψ.mass := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  rcases hn.eq_or_lt with hz | hp
  · have h1 := Packing.abs_pair_le_mass hv ψ hψ.1
    rw [← hz, mul_zero] at h1
    have h2 := mul_nonneg g.kinetic_pos.le (Packing.kinetic_nonneg ψ)
    rw [Gas.energy, ← hz, mul_zero]
    linarith [(abs_le.mp h1).1]
  · let c := (Real.sqrt ψ.mass)⁻¹
    have hnorm : g.normalized univ (Truncate.scale c ψ) := by
      refine ⟨?_, fun σ => ?_, fun π σ => ?_⟩
      · rw [Truncate.mass_scale, show c = (Real.sqrt ψ.mass)⁻¹ from rfl, inv_pow,
          Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
      · filter_upwards [hψ.1 σ] with x hx h
        exact ⟨hx (right_ne_zero_of_mul h),fun _ => mem_univ _⟩
      · filter_upwards [hψ.2 π σ] with x hx
        rw [Truncate.scale_val, hx, Truncate.scale_val]
        ring
    have h := bottom_le_energy hv hnorm
    rw [Truncate.energy_scale, show c = (Real.sqrt ψ.mass)⁻¹ from rfl, inv_pow, Real.sq_sqrt hp.le,
      inv_mul_eq_div] at h
    exact (le_div_iff₀ hp).mp h

end QuantumVDW.Slice
