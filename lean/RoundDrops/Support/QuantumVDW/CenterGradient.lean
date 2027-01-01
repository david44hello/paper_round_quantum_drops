-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Center
public import RoundDrops.Support.QuantumVDW.Direction

/-!
# The internal derivative
At fixed mean the derivative in each relative coordinate subtracts the average derivative.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Center
open Tensor

variable {d n m N : ℕ}

def extend (z : Fin n → ℂ) : Fin (n+1) → ℂ := Fin.cons (-(∑ i, z i)) z

@[simp] theorem extend_zero (z : Fin n → ℂ) :
    extend z 0 = -(∑ i, z i) := by simp [extend]

@[simp] theorem extend_succ (z : Fin n → ℂ) (i : Fin n) :
    extend z i.succ = z i := by simp [extend]

theorem sum_extend (z : Fin n → ℂ) : ∑ i, extend z i = 0 := by
  simp [Fin.sum_univ_succ]

lemma square_extend (z : Fin n → ℂ) (c : ℂ) :
    ∑ i, ‖extend z i + c‖ ^ 2 =
      (∑ i, ‖z i‖ ^ 2) + ‖∑ i, z i‖ ^ 2 + (↑(n+1) : ℝ) * ‖c‖ ^ 2 := by
  simp only [norm_add_sq_real, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner,
    sum_extend, inner_zero_left, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [Fin.sum_univ_succ,extend_zero, norm_neg,add_comm _ (∑ i : Fin n, ‖extend z i.succ‖ ^ 2)]
  simp only [extend_succ]

def avg (z : Fin N → ℂ) := (((N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i, z i

def proj (z : Fin (n+1) → ℂ) (i : Fin n) := z i.succ - avg z

lemma extend_proj (z : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    extend (proj z) i + avg z = z i := by
  cases i using Fin.cases with
  | succ i => simp [proj]
  | zero =>
    have h : ((n:ℂ)+1) * avg z = z 0 + ∑ i : Fin n, z i.succ := by
      unfold avg
      push_cast
      rw [Fin.sum_univ_succ, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast
        (show (n:ℝ) + 1 ≠ 0 by positivity)), one_mul]
    rw [extend_zero]
    simp only [proj,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    linear_combination h

lemma square_proj (z : Fin (n+1) → ℂ) :
    (∑ i, ‖proj z i‖ ^ 2) + ‖∑ i, proj z i‖ ^ 2 ≤ ∑ i, ‖z i‖ ^ 2 := by
  have h := square_extend (proj z) (avg z)
  simp only [extend_proj] at h
  rw [h]
  exact le_add_of_nonneg_right (by positivity)

lemma inv_basis (i : Fin n) (u : Pt d) :
    (coords d n).symm (Pi.single i u,0) =
    Pi.single i.succ u + (-((↑(n+1) : ℝ)⁻¹)) • (∑ j : Fin (n+1), Pi.single j u) := by
  have h1 : anchored (Pi.single i u) = Pi.single i.succ u := by
    funext j
    cases j using Fin.cases <;> simp [anchored, Pi.single_apply]
  have h2 : ∑ j : Fin (n+1), (Pi.single i.succ u : Position d (n+1)) j = u := by
    simp [Pi.single_apply]
  rw [inv_apply]
  funext j
  simp only [assemble,h1,mean,h2,Pi.add_apply,Pi.smul_apply,Finset.sum_apply]
  rw [show ∑ k : Fin (n+1), (Pi.single k u : Position d (n+1)) j = u by
      simp [Pi.single_apply]]
  simp

def relGrad (ψ : Wave d (n+1) m) (σ : Fin m) (i : Fin n) (a : Fin d)
    (x : Position d (n+1)) := proj (fun j => ψ.grad σ j a x) i

theorem partial_square (ψ : Wave d (n+1) m) (σ : Fin m) (i : Fin n) (a : Fin d) :
    MemLp (relGrad ψ σ i a) 2 volume :=
  (ψ.gradSquare σ i.succ a).sub ((memLp_finsetSum _ fun j _ => ψ.gradSquare σ j a).const_mul _)

theorem partial_weak (ψ : Wave d (n+1) m) (σ : Fin m) (i : Fin n) (a : Fin d) :
    IsWeak (ψ.val σ) (relGrad ψ σ i a)
      ((coords d n).symm (Pi.single i (Pi.single a 1),0)) := by
  let u : Pt d := Pi.single a 1
  have hv := (ψ.square σ).locallyIntegrable (by norm_num)
  have hg (j) := (ψ.gradSquare σ j a).locallyIntegrable (by norm_num)
  have ht := IsWeak.dir_sum Finset.univ (g := fun j => ψ.grad σ j a)
    (w := fun j => Pi.single j u) (fun j _ => ψ.weak σ j a) hv (fun j _ => hg j)
  let c := -((↑(n+1) : ℝ)⁻¹)
  have h0 : IsWeak (ψ.val σ) (ψ.grad σ i.succ a) (Pi.single i.succ u) := ψ.weak σ i.succ a
  have h1 := h0.dir_add (ht.dir_smul c) hv (hg _)
    (((memLp_finsetSum _ fun j _ => ψ.gradSquare σ j a).const_mul (c:ℂ)).locallyIntegrable (by norm_num))
  rw [inv_basis]
  refine h1.congr .rfl (.of_forall fun x => ?_)
  simp [c,relGrad,proj,avg,sub_eq_add_neg]

end QuantumVDW.Center
