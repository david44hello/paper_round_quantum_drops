-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.GroundBounds

/-! # Translations of zero-extended wave functions -/

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section

namespace QuantumVDW

variable {d n m : ℕ}

def shiftAll (n : ℕ) (a : Pt d) : Position d n := fun _ => a

theorem translate_weak (ψ : Wave d n m) (b : Position d n) (σ : Fin m)
    (i : Fin n) (j : Fin d) (u : Position d n → ℝ) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) :
    (∫ x, ψ.grad σ i j (x - b) * (u x : ℂ)) =
      -(∫ x, ψ.val σ (x - b) * (↑(fderiv ℝ u x (Pi.single i (Pi.single j 1))) : ℂ)) := by
  let f : Position d n → Position d n := fun x => x + b
  have hs : ContDiff ℝ ∞ (u ∘ f) := hu.comp (contDiff_id.add contDiff_const)
  have hsupport : HasCompactSupport (u ∘ f) := hc.comp_homeomorph (Homeomorph.addRight b)
  have he : ∀ x, fderiv ℝ (u ∘ f) x = fderiv ℝ u (x + b) := by
    intro x
    have h : HasFDerivAt f (ContinuousLinearMap.id ℝ (Position d n)) x :=
      (hasFDerivAt_id x).add_const b
    rw [fderiv_comp x (hu.differentiable (by simp) (f x)) h.differentiableAt, h.fderiv,
      ContinuousLinearMap.comp_id]
  have h := ψ.weak σ i j (u ∘ f) hs hsupport
  rw [← integral_add_right_eq_self (fun x => ψ.grad σ i j (x - b) * (u x : ℂ)) b,
    ← integral_add_right_eq_self (fun x => ψ.val σ (x - b) *
      (↑(fderiv ℝ u x (Pi.single i (Pi.single j 1))) : ℂ)) b]
  simp only [he, Function.comp_apply, f, add_sub_cancel_right] at h ⊢
  exact h

def Wave.shift (ψ : Wave d n m) (b : Position d n) : Wave d n m where
  val := fun σ x => ψ.val σ (x - b)
  grad := fun σ i j x => ψ.grad σ i j (x - b)
  square := fun σ => (ψ.square σ).comp_measurePreserving (measurePreserving_sub_right volume b)
  gradSquare := fun σ i j =>
    (ψ.gradSquare σ i j).comp_measurePreserving (measurePreserving_sub_right volume b)
  weak := translate_weak ψ b

theorem Wave.shift_mass (ψ : Wave d n m) (b : Position d n) :
    (ψ.shift b).mass = ψ.mass := by
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact integral_sub_right_eq_self (fun x => ‖ψ.val σ x‖ ^ 2) b

theorem Wave.shift_kinetic (ψ : Wave d n m) (b : Position d n) :
    (ψ.shift b).kinetic = ψ.kinetic := by
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  exact integral_sub_right_eq_self (fun x => ‖ψ.grad σ i j x‖ ^ 2) b

theorem interaction_shift (v : Pt d → ℝ) (a : Pt d) (x : Position d n) :
    interaction v (x - shiftAll n a) = interaction v x := by
  simp [interaction, shiftAll]

theorem Wave.shift_pair (ψ : Wave d n m) (a : Pt d) (v : Pt d → ℝ) :
    (ψ.shift (shiftAll n a)).pair v = ψ.pair v := by
  refine Finset.sum_congr rfl fun σ _ => ?_
  simpa only [Wave.shift, interaction_shift] using integral_sub_right_eq_self (μ := volume)
    (fun x => interaction v x * ‖ψ.val σ x‖ ^ 2) (shiftAll n a)

variable {g : Gas d}

theorem energy_shift (ψ : Sector g n) (a : Pt d) (v : Pt d → ℝ) :
    g.energy v (ψ.shift (shiftAll n a)) = g.energy v ψ := by
  rw [Gas.energy, Gas.energy, Wave.shift_pair, Wave.shift_kinetic]

def translated (D : Set (Pt d)) (a : Pt d) := {x | x - a ∈ D}

theorem normalized_shift {D : Set (Pt d)} {ψ : Sector g n} (h : g.normalized D ψ) (a : Pt d) :
    g.normalized (translated D a) (ψ.shift (shiftAll n a)) := by
  have hmp := (measurePreserving_sub_right volume (shiftAll n a)).quasiMeasurePreserving
  refine ⟨(Wave.shift_mass _ _).trans h.1, fun σ => ?_, fun π σ => ?_⟩
  · filter_upwards [hmp.ae (h.2.1 σ)] with x hx
    intro hne
    obtain ⟨hs, hd⟩ := hx hne
    exact ⟨by simpa [separated, shiftAll] using hs, hd⟩
  · exact hmp.ae (h.2.2 π σ)

end QuantumVDW
