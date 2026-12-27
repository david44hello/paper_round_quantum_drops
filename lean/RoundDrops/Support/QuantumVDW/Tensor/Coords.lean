-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Model

/-!
# Particle coordinates: exchange and splitting
-/

@[expose] public section

open MeasureTheory Set Function Filter

noncomputable section

namespace QuantumVDW.Tensor

variable {d n m N : ℕ}

/-- Exchange of the particles as a linear map. -/
def permE (π : Equiv.Perm (Fin N)) : Position d N ≃L[ℝ] Position d N :=
  (LinearEquiv.funCongrLeft ℝ (Pt d) π).toContinuousLinearEquiv

@[simp] theorem permE_apply (π : Equiv.Perm (Fin N)) (x : Position d N) : permE π x = x ∘ π := rfl

theorem measurePreserving_permE (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (permE π : Position d N → Position d N) volume volume :=
  volume_preserving_arrowCongr' π.symm (MeasurableEquiv.refl (Pt d)) (MeasurePreserving.id _)

theorem permE_single (π : Equiv.Perm (Fin N)) (i : Fin N) (w : Pt d) :
    permE π (Pi.single i w) = Pi.single (π⁻¹ i) w := by
  ext j : 1
  simp only [permE_apply, comp_apply, Pi.single_apply, Equiv.Perm.eq_inv_iff_eq]

/-- The first `n` and the last `m` particles. -/
def splitE (d n m : ℕ) : Position d (n + m) ≃L[ℝ] Position d n × Position d m :=
  ((LinearEquiv.funCongrLeft ℝ (Pt d) finSumFinEquiv).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℝ (Pt d))).toContinuousLinearEquiv

theorem splitE_apply (x : Position d (n + m)) :
    splitE d n m x = (x ∘ Fin.castAdd m, x ∘ Fin.natAdd n) := rfl

theorem measurePreserving_splitE :
    MeasurePreserving (splitE d n m) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => Pt d)).comp
    (volume_preserving_arrowCongr' finSumFinEquiv.symm (MeasurableEquiv.refl (Pt d))
      (MeasurePreserving.id _))

theorem splitE_single_left (i : Fin n) (w : Pt d) :
    splitE d n m (Pi.single (Fin.castAdd m i) w) = (Pi.single i w, 0) := by
  rw [splitE_apply]
  refine Prod.ext ?_ ?_
  · ext j : 1
    simp [Pi.single_apply]
  · ext j : 1
    have : Fin.natAdd n j ≠ Fin.castAdd m i := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [this]

theorem splitE_single_right (i : Fin m) (w : Pt d) :
    splitE d n m (Pi.single (Fin.natAdd n i) w) = (0, Pi.single i w) := by
  rw [splitE_apply]
  refine Prod.ext ?_ ?_
  · ext j : 1
    have : Fin.castAdd m j ≠ Fin.natAdd n i := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [this]
  · ext j : 1
    simp [Pi.single_apply]

theorem ae_perm (π : Equiv.Perm (Fin N)) {p : Position d N → Prop} (h : ∀ᵐ x, p x) :
    ∀ᵐ x : Position d N, p (x ∘ π) :=
  (measurePreserving_permE π).quasiMeasurePreserving.ae h

theorem ae_left {p : Position d n → Prop} (h : ∀ᵐ x, p x) :
    ∀ᵐ x : Position d (n + m), p (x ∘ Fin.castAdd m) :=
  (measurePreserving_splitE (d := d) (n := n) (m := m)).quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst.ae h)

theorem ae_right {p : Position d m → Prop} (h : ∀ᵐ x, p x) :
    ∀ᵐ x : Position d (n + m), p (x ∘ Fin.natAdd n) :=
  (measurePreserving_splitE (d := d) (n := n) (m := m)).quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_snd.ae h)

theorem integral_perm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (π : Equiv.Perm (Fin N)) (f : Position d N → G) :
    (∫ x : Position d N, f (x ∘ π)) = ∫ x, f x :=
  (measurePreserving_permE π).integral_comp (permE π).toHomeomorph.measurableEmbedding f

theorem integral_split (f : Position d n → ℝ) (g : Position d m → ℝ) :
    (∫ x : Position d (n + m), f (x ∘ Fin.castAdd m) * g (x ∘ Fin.natAdd n)) =
      (∫ x, f x) * ∫ x, g x := by
  rw [← integral_prod_mul (μ := (volume : Measure (Position d n)))
    (ν := (volume : Measure (Position d m))) f g]
  exact (measurePreserving_splitE (d := d) (n := n) (m := m)).integral_comp
    (splitE d n m).toHomeomorph.measurableEmbedding (fun p => f p.1 * g p.2)

theorem integrable_split {f : Position d n → ℝ} {g : Position d m → ℝ}
    (hf : Integrable f) (hg : Integrable g) :
    Integrable fun x : Position d (n + m) => f (x ∘ Fin.castAdd m) * g (x ∘ Fin.natAdd n) :=
  (measurePreserving_splitE (d := d) (n := n) (m := m)).integrable_comp_of_integrable (hf.mul_prod hg)

/-! ### The interaction -/

/-- The pair energy does not depend on the order of the particles. -/
theorem interaction_perm {v : Pt d → ℝ} (hv : ∀ x, v (-x) = v x) (π : Equiv.Perm (Fin N))
    (x : Position d N) : interaction v (x ∘ π) = interaction v x := by
  have key : ∀ y : Position d N, 2 * interaction v y =
      ∑ i, ∑ j, if i ≠ j then v (y i - y j) else 0 := by
    intro y
    have h1 : interaction v y = ∑ i, ∑ j, if j < i then v (y i - y j) else 0 := by
      rw [interaction, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← hv, neg_sub]
    rw [two_mul]
    nth_rewrite 2 [h1]
    rw [interaction, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have h2 : 2 * interaction v (x ∘ π) = 2 * interaction v x := by
    rw [key, key, ← Equiv.sum_comp π (fun i => ∑ j, if i ≠ j then v (x i - x j) else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp π (fun j => if π i ≠ j then v (x (π i) - x j) else 0)]
    simp
  linarith

/-- Particles at distance at least the range do not interact. -/
theorem interaction_split {v : Pt d → ℝ} (x : Position d (n + m))
    (h : ∀ i j, v (x (Fin.castAdd m i) - x (Fin.natAdd n j)) = 0) :
    interaction v x = interaction v (x ∘ Fin.castAdd m) + interaction v (x ∘ Fin.natAdd n) := by
  have h1 : ∀ (i : Fin n) (j : Fin m), ¬ Fin.natAdd n j < Fin.castAdd m i := by
    intro i j hij
    have := Fin.lt_def.1 hij
    simp at this
    omega
  unfold interaction
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_add, Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin m))), add_zero]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hij : Fin.castAdd m i < Fin.castAdd m j ↔ i < j := Iff.rfl
      simp only [hij, comp_apply]
    · intro j _
      rw [h i j, ite_self]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_add, Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin n))), zero_add]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp
    · intro j _
      simp [h1 j i]

end QuantumVDW.Tensor
