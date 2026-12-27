-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Packet
public import RoundDrops.Support.QuantumVDW.InternalForm

/-!
# Restoring the translational coordinate
Multiplying an internal wave by a function of the center preserves the full symmetry.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Center
open Tensor

variable {d n m : ℕ} {g : Gas d}

def extGrad (ψ : Wave d n m) (σ : Fin m) (j : Fin (n+1)) (a : Fin d) (y : Position d n) :=
  extend (fun i => ψ.grad σ i a y) j

lemma extGrad_mem (ψ : Wave d n m) (σ : Fin m) (j : Fin (n+1)) (a : Fin d) :
    MemLp (extGrad ψ σ j a) 2 volume := by
  cases j using Fin.cases with
  | zero =>
    unfold extGrad
    simp only [extend_zero]
    exact (sumGrad_mem ψ σ a).neg
  | succ i =>
    unfold extGrad
    simp only [extend_succ]
    exact ψ.gradSquare σ i a

lemma extGrad_weak (ψ : Wave d n m) (σ : Fin m) (j : Fin (n+1)) (a : Fin d) :
    IsWeak (ψ.val σ) (extGrad ψ σ j a) (relative (Pi.single j (Pi.single a 1))) := by
  let u : Pt d := Pi.single a 1
  cases j using Fin.cases with
  | zero =>
    have h : relative (Pi.single (0 : Fin (n+1)) u) =
        (-1 : ℝ) • (∑ i : Fin n, (Pi.single i u : Position d n)) := by
      funext i
      simp [relative,Finset.sum_apply,Pi.single_apply]
    have hw := IsWeak.dir_sum Finset.univ (g := fun i => ψ.grad σ i a)
      (w := fun i => Pi.single i u) (fun i _ => ψ.weak σ i a)
      (locInt (ψ.square σ)) (fun i _ => locInt (ψ.gradSquare σ i a))
    rw [show Pi.single a (1:ℝ) = u by rfl, h]
    exact (hw.dir_smul (-1)).congr .rfl (.of_forall fun y => by simp [extGrad])
  | succ i =>
    have h : relative (Pi.single i.succ u) = Pi.single i u := by
      funext k
      simp [relative,Pi.single_apply]
    rw [show Pi.single a (1:ℝ) = u by rfl,h]
    unfold extGrad
    simp only [extend_succ]
    exact ψ.weak σ i a

def gradProduct (ψ : Wave d n m) (b : Packet d) (σ : Fin m) (j : Fin (n+1)) (a : Fin d)
    (p : Position d n × Pt d) : ℂ :=
  extGrad ψ σ j a p.1 * (b.f p.2 : ℂ) +
    (((↑(n+1) : ℝ)⁻¹ : ℝ) : ℂ) * (ψ.val σ p.1 * (b.df a p.2 : ℂ))

lemma gradProduct_mem (ψ : Wave d n m) (b : Packet d) (σ : Fin m) (j : Fin (n+1)) (a : Fin d) :
    MemLp (gradProduct ψ b σ j a) 2 volume :=
  (memLp_tensor (extGrad_mem ψ σ j a) b.square).add
    ((memLp_tensor (ψ.square σ) (b.gradSquare a)).const_mul _)

lemma gradProduct_weak (ψ : Wave d n m) (b : Packet d) (σ : Fin m) (j : Fin (n+1)) (a : Fin d) :
    IsWeak (fun p : Position d n × Pt d => ψ.val σ p.1 * (b.f p.2 : ℂ))
      (gradProduct ψ b σ j a) (coords d n (Pi.single j (Pi.single a 1))) := by
  let c : ℝ := (↑(n+1) : ℝ)⁻¹
  let u : Pt d := Pi.single a 1
  have h1 := (extGrad_weak ψ σ j a).tensor_left (ψ.square σ) (extGrad_mem ψ σ j a) b.square
  have h2 := ((b.weak a).tensor_right (ψ.square σ) b.square (b.gradSquare a)).dir_smul c
  have he : coords d n (Pi.single j u) =
      (relative (Pi.single j u), (0 : Pt d)) + c • ((0 : Position d n),u) := by
    simp [coords_apply,mean,c,Pi.single_apply]
  rw [show Pi.single a (1:ℝ) = u by rfl,he]
  have : IsLocallyFiniteMeasure (volume : Measure (Position d n × Pt d)) :=
    inferInstanceAs (IsLocallyFiniteMeasure ((volume : Measure (Position d n)).prod
      (volume : Measure (Pt d))))
  exact h1.dir_add h2
    ((memLp_tensor (ψ.square σ) b.square).locallyIntegrable (by norm_num))
    ((memLp_tensor (extGrad_mem ψ σ j a) b.square).locallyIntegrable (by norm_num))
    (((memLp_tensor (ψ.square σ) (b.gradSquare a)).const_mul (c:ℂ)).locallyIntegrable (by norm_num))

def lift (ψ : Wave d n m) (b : Packet d) : Wave d (n+1) m where
  val σ x := ψ.val σ (relative x) * (b.f (mean x) : ℂ)
  grad σ j a := gradProduct ψ b σ j a ∘ coords d n
  square σ := (memLp_tensor (ψ.square σ) b.square).comp_measurePreserving (preserves d n)
  gradSquare σ j a := (gradProduct_mem ψ b σ j a).comp_measurePreserving (preserves d n)
  weak σ j a := (gradProduct_weak ψ b σ j a).comp_equiv (coords d n) (preserves d n)

theorem lift_physical {χ : Internal g n} (hχ : Physical g χ) (b : Packet d) :
    Slice.Physical g (lift χ b) := by
  refine ⟨fun σ => ?_, fun π σ => ?_⟩
  · filter_upwards [ae_relative (hχ.1 σ)] with x hx h
    exact (separated_iff _).mp (hx (left_ne_zero_of_mul h))
  · filter_upwards [ae_relative (hχ.2 π σ)] with x hx
    simp only [lift, relative_perm x π, mean_perm,hx, mul_assoc]

end QuantumVDW.Center
