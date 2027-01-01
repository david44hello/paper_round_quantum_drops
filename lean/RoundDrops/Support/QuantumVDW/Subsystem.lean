-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Frame

/-! # Wave functions on subsets of the particle coordinates -/

@[expose] public section

open Set Filter MeasureTheory Topology
noncomputable section
namespace QuantumVDW.Slice
open Tensor

variable {d n m N : ℕ} {g : Gas d}

def spin (g : Gas d) (e : Frame n m N) (τ : Spins g.spin m) (k : Fin (g.spin ^ n)) :=
  spinIndex g N (combine e ((spinIndex g n).symm k) τ)

def Restricts (e : Frame n m N) (g : Gas d) (ψ : Sector g N) : Prop :=
  (∀ σ, ∀ᵐ x, ψ.val σ x ≠ 0 → separated x) ∧
  (∀ π : Equiv.Perm (Fin n), ∀ σ : Spins g.spin N, ∀ᵐ x : Position d N,
    ψ.val (spinIndex g N (σ ∘ lift e π)) (x ∘ lift e π) =
      g.statistics.character (lift e π) * ψ.val (spinIndex g N σ) x)

def val (e : Frame n m N) (ψ : Sector g N) (τ : Spins g.spin m) (k : Fin (g.spin ^ n))
    (y : Position d m) (x : Position d n) := ψ.val (spin g e τ k) (combine e x y)

def grad (e : Frame n m N) (ψ : Sector g N) (τ : Spins g.spin m) (k : Fin (g.spin ^ n))
    (i : Fin n) (j : Fin d) (y : Position d m) (x : Position d n) :=
  ψ.grad (spin g e τ k) (left e i) j (combine e x y)

theorem section_mem (e : Frame n m N) {f : Position d N → ℂ} (hf : MemLp f 2 volume) :
    ∀ᵐ y : Position d m, MemLp (fun x => f (combine e x y)) 2 volume := by
  have h := square_sections (hf.comp_measurePreserving (combine_preserves d e))
  simpa only [Function.comp_apply, combine_split] using h

theorem section_grad (e : Frame n m N) (ψ : Sector g N) (τ : Spins g.spin m)
    (k : Fin (g.spin ^ n)) (i : Fin n) (j : Fin d) :
    ∀ᵐ y : Position d m, IsWeak (val e ψ τ k y) (grad e ψ τ k i j y) (Pi.single i (Pi.single j 1)) := by
  let r := spin g e τ k
  let w : Pt d := Pi.single j 1
  have h : IsWeak (ψ.val r) (ψ.grad r (left e i) j) ((split d e).symm (Pi.single i w,0)) := by
    rw [combine_single]
    exact ψ.weak r (left e i) j
  have h' := h.comp_equiv (split d e).symm (combine_preserves d e)
  have hs := ae_weak_section ((ψ.square r).comp_measurePreserving (combine_preserves d e))
    ((ψ.gradSquare r (left e i) j).comp_measurePreserving (combine_preserves d e)) h'
  simp only [Function.comp_apply, combine_split] at hs
  exact hs

theorem section_symmetry (e : Frame n m N) (ψ : Sector g N) (hr : Restricts e g ψ)
    (τ : Spins g.spin m) (π : Equiv.Perm (Fin n)) (σ : Spins g.spin n) :
    ∀ᵐ y : Position d m, ∀ᵐ x : Position d n,
      val e ψ τ (spinIndex g n (σ ∘ π)) y (x ∘ π) =
        g.statistics.character π * val e ψ τ (spinIndex g n σ) y x := by
  have h := ae_combine e (hr.2 π (combine e σ τ))
  simpa only [val, spin, Equiv.symm_apply_apply, combine_perm, character_lift] using h

theorem section_separated (e : Frame n m N) (ψ : Sector g N) (hr : Restricts e g ψ)
    (τ : Spins g.spin m) (k : Fin (g.spin ^ n)) :
    ∀ᵐ y : Position d m, ∀ᵐ x : Position d n, val e ψ τ k y x ≠ 0 → separated x := by
  filter_upwards [ae_combine e (hr.1 (spin g e τ k))] with y hy
  filter_upwards [hy] with x hx
  intro h i j hij
  have hne : left e i ≠ left e j := by simpa [left] using hij
  simpa only [combine_left] using hx h _ _ hne

/-- A wave with the required symmetry in a group of n particles gives a
physical n-particle wave for almost all positions of the remaining particles,
for each fixed choice of their spins. -/
theorem exists_subsystem (e : Frame n m N) (ψ : Sector g N) (hr : Restricts e g ψ)
    (τ : Spins g.spin m) :
    ∀ᵐ y : Position d m, ∃ χ : Sector g n, Physical g χ ∧
      (∀ k, χ.val k = val e ψ τ k y) ∧
      (∀ k i j, χ.grad k i j = grad e ψ τ k i j y) := by
  have hv : ∀ᵐ y, ∀ k, MemLp (val e ψ τ k y) 2 volume :=
    ae_all_iff.mpr fun k => section_mem e (ψ.square (spin g e τ k))
  have hg : ∀ᵐ y, ∀ k i j, MemLp (grad e ψ τ k i j y) 2 volume :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      section_mem e (ψ.gradSquare (spin g e τ k) (left e i) j)
  have hw : ∀ᵐ y, ∀ k i j, IsWeak (val e ψ τ k y) (grad e ψ τ k i j y)
      (Pi.single i (Pi.single j 1)) :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      section_grad e ψ τ k i j
  have hsep := ae_all_iff.mpr (section_separated e ψ hr τ)
  have hsym := ae_all_iff.mpr fun π => ae_all_iff.mpr (section_symmetry e ψ hr τ π)
  filter_upwards [hv,hg,hw,hsep,hsym] with y h1 h2 h3 h4 h5
  let χ : Sector g n :=
    { val := fun k => val e ψ τ k y
      grad := fun k i j => grad e ψ τ k i j y
      square := h1
      gradSquare := h2
      weak := h3 }
  exact ⟨χ, ⟨h4,h5⟩, fun _ => rfl, fun _ _ _ => rfl⟩

end QuantumVDW.Slice
