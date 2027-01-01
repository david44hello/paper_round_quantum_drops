-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.SubsystemEnergy

/-! # Splitting a wave according to assignments of particles to boxes -/

@[expose] public section
open MeasureTheory Filter Set Topology
noncomputable section
namespace QuantumVDW.Slice

variable {d N : ℕ} {g : Gas d} {v : Pt d → ℝ} {R : ℝ}
variable {Z : Type*} [Fintype Z] [DecidableEq Z]

def outside (s : Finset (Fin N)) := Fintype.card {i : Fin N // i ∉ s}

def frame (s : Finset (Fin N)) : Frame s.card (outside s) N :=
  (Equiv.sumCongr (s.orderIsoOfFin rfl).toEquiv
    (Fintype.equivFin {i : Fin N // i ∉ s}).symm).trans (Equiv.sumCompl fun i => i ∈ s)

theorem left_order (s : Finset (Fin N)) (i : Fin s.card) :
    left (frame s) i = s.orderEmbOfFin rfl i := rfl

lemma left_mem (s : Finset (Fin N)) (i : Fin s.card) : left (frame s) i ∈ s :=
  s.orderEmbOfFin_mem rfl i

lemma sum_left (s : Finset (Fin N)) (f : Fin N → ℝ) :
    ∑ i, f (left (frame s) i) = ∑ i ∈ s, f i := by
  rw [Finset.sum_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl) f]
  exact Equiv.sum_comp (s.orderIsoOfFin rfl).toEquiv (fun i => f i.val)

def fiber (a : Fin N → Z) (z : Z) := Finset.univ.filter fun i => a i = z

def grouped (g : Gas d) (ψ : Sector g N) (a : Fin N → Z) : Prop :=
  (∀ σ, ∀ᵐ x, ψ.val σ x ≠ 0 → separated x) ∧
  (∀ π : Equiv.Perm (Fin N), a ∘ π = a → ∀ σ : Spins g.spin N, ∀ᵐ x : Position d N,
    ψ.val (spinIndex g N (σ ∘ π)) (x ∘ π) =
      g.statistics.character π * ψ.val (spinIndex g N σ) x)

omit [Fintype Z] in
theorem fiber_invariant (a : Fin N → Z) (z : Z) (π : Equiv.Perm (Fin (fiber a z).card)) :
    a ∘ lift (frame (fiber a z)) π = a := by
  let s := fiber a z
  have hl (i : Fin s.card) : a (left (frame s) i) = z :=
    (Finset.mem_filter.mp (left_mem s i)).2
  funext i
  obtain ⟨j,rfl⟩ := (frame s).surjective i
  cases j with
  | inl j =>
    change a (lift (frame s) π (left (frame s) j)) = a (left (frame s) j)
    rw [lift_left, hl, hl]
  | inr j =>
    change a (lift (frame s) π (right (frame s) j)) = a (right (frame s) j)
    rw [lift_right]

omit [Fintype Z] in
lemma restricts_fiber {a : Fin N → Z} {ψ : Sector g N} (h : grouped g ψ a) (z : Z) :
    Restricts (frame (fiber a z)) g ψ :=
  ⟨h.1, fun π => h.2 _ (fiber_invariant a z π)⟩

def sameBox (v : Pt d → ℝ) (a : Fin N → Z) (x : Position d N) : ℝ :=
  ∑ i, ∑ j, if i < j ∧ a i = a j then v (x i - x j) else 0

def cutPairs (v : Pt d → ℝ) (a : Fin N → Z) (x : Position d N) : ℝ :=
  ∑ i, ∑ j, if i < j ∧ a i ≠ a j then v (x i - x j) else 0

omit [Fintype Z] in
lemma same_add_cut (v : Pt d → ℝ) (a : Fin N → Z) (x : Position d N) :
    sameBox v a x + cutPairs v a x = interaction v x := by
  simp only [sameBox,cutPairs,interaction,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : a i = a j <;> simp [h]

lemma interaction_frame (v : Pt d → ℝ) (x : Position d N) (s : Finset (Fin N)) :
    interaction v (x ∘ left (frame s)) =
      ∑ i ∈ s, ∑ j ∈ s, if i < j then v (x i - x j) else 0 := by
  unfold interaction
  simp_rw [← sum_left s]
  simp only [Function.comp_apply,left_order,OrderEmbedding.lt_iff_lt]

lemma sum_interaction_fiber (v : Pt d → ℝ) (a : Fin N → Z) (x : Position d N) :
    ∑ z, interaction v (x ∘ left (frame (fiber a z))) = sameBox v a x := by
  simp_rw [interaction_frame]
  unfold sameBox
  rw [← Finset.sum_fiberwise Finset.univ a]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i hi => ?_
  have h : a i = z := (Finset.mem_filter.mp hi).2
  rw [fiber,Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases he : a j = z
  · simp [h, he]
  · simp [h, he, Ne.symm he]

def sumBottom (g : Gas d) (v : Pt d → ℝ) (a : Fin N → Z) :=
  ∑ z, g.bottom v (fiber a z).card

theorem sum_charge (g : Gas d) (v : Pt d → ℝ) (a : Fin N → Z) (ψ : Sector g N)
    (σ : Fin (g.spin ^ N)) (x : Position d N) :
    ∑ z, charge g v ψ (left (frame (fiber a z))) σ x =
      g.K * (∑ i, ∑ j, ‖ψ.grad σ i j x‖ ^ 2) +
      (sameBox v a x - sumBottom g v a) * ‖ψ.val σ x‖ ^ 2 := by
  simp only [charge, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_sub_distrib, sum_interaction_fiber, sumBottom]
  congr 2
  exact (Finset.sum_congr rfl fun z _ => sum_left (fiber a z)
    (fun i => ∑ j, ‖ψ.grad σ i j x‖ ^ 2)).trans (Finset.sum_fiberwise Finset.univ a _)

end QuantumVDW.Slice
