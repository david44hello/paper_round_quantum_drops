-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Relative
public import RoundDrops.Support.QuantumVDW.Frame

/-!
# Jacobi coordinates for equal masses
The relative coordinates and the mean position preserve product volume by two translations.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Center

variable {d n N : ℕ}

def mean (x : Position d N) : Pt d := (N : ℝ)⁻¹ • ∑ i, x i

theorem mean_perm (x : Position d N) (π : Equiv.Perm (Fin N)) :
    mean (x ∘ π) = mean x := by
  simp only [mean,Function.comp_apply, Equiv.sum_comp π x]

theorem mean_shift (x : Position d (n+1)) (u : Pt d) :
    mean (fun i => x i + u) = mean x + u := by
  simp only [mean, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (by positivity : (↑(n+1) : ℝ) ≠ 0), one_smul]

def assemble (y : Position d n) (q : Pt d) : Position d (n+1) :=
  fun i => anchored y i + (q - mean (anchored y))

theorem relative_assemble (y : Position d n) (q : Pt d) :
    relative (assemble y q) = y := by
  unfold assemble
  rw [relative_translation,relative_anchored]

theorem mean_assemble (y : Position d n) (q : Pt d) :
    mean (assemble y q) = q := by
  unfold assemble
  rw [mean_shift, add_comm,sub_add_cancel]

theorem assemble_relative (x : Position d (n+1)) : assemble (relative x) (mean x) = x := by
  have h : anchored (relative x) = fun i => x i + -x 0 := by
    funext i
    rw [anchored_relative, sub_eq_add_neg]
  funext i
  rw [assemble,h,mean_shift, add_comm (mean x), ← sub_sub, sub_neg_eq_add]
  simp

def coords (d n : ℕ) : Position d (n+1) ≃L[ℝ] Position d n × Pt d :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (relative x,mean x)
      invFun := fun p => assemble p.1 p.2
      left_inv := assemble_relative
      right_inv := fun p => Prod.ext (relative_assemble _ _) (mean_assemble _ _)
      map_add' := by
        intro x z
        refine Prod.ext ?_ ?_
        · funext i
          simp only [relative, Prod.fst_add, Pi.add_apply]
          abel
        · simp only [mean, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib, smul_add]
      map_smul' := by
        intro c x
        refine Prod.ext ?_ ?_
        · funext i
          simp [relative,smul_sub]
        · simp [mean, ← Finset.smul_sum, smul_comm c] }

theorem coords_apply (x : Position d (n+1)) :
    coords d n x = (relative x, mean x) := rfl

theorem inv_apply (y : Position d n) (q : Pt d) :
    (coords d n).symm (y,q) = assemble y q := rfl

theorem relative_perm (x : Position d (n+1)) (π : Equiv.Perm (Fin (n+1))) :
    relative (x ∘ π) = relative (anchored (relative x) ∘ π) := by
  funext i
  simp [relative,anchored_relative]

theorem assemble_perm (y : Position d n) (q : Pt d) (π : Equiv.Perm (Fin (n+1))) :
    assemble y q ∘ π = assemble (relative (anchored y ∘ π)) q := by
  apply (coords d n).injective
  simp only [coords_apply, relative_perm (assemble y q), mean_perm,
    relative_assemble, mean_assemble]

theorem separated_iff (x : Position d (n+1)) :
    separated (anchored (relative x)) ↔ separated x := by
  simp [separated,anchored_relative]

theorem preserves (d n : ℕ) : MeasurePreserving (coords d n) volume volume := by
  have h₀ : MeasurePreserving (fun x : Position d (n+1) => (x 0,fun i : Fin n => x i.succ))
      volume volume := by
    have h := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Pt d) 0
    convert h using 1
    funext x
    refine Prod.ext rfl ?_
    funext i
    change x i.succ = x (Fin.succAbove 0 i)
    rw [Fin.succAbove_zero]
  have h₁ : MeasurePreserving (fun p : Pt d × Position d n => (p.1,p.2 - fun _ => p.1))
      volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).skew_product
      (g := fun u y => y - fun _ => u) (by unfold Function.uncurry; fun_prop)
      (.of_forall fun u => (measurePreserving_sub_right volume (fun _ => u)).map_eq)
  have h₂ : MeasurePreserving (fun p : Position d n × Pt d => (p.1,p.2 + mean (anchored p.1)))
      volume volume := by
    have hm : ∀ y : Position d n, mean (anchored y) = ((↑(n+1) : ℝ)⁻¹ • ∑ i, y i) := by
      intro y
      simp [mean,Fin.sum_univ_succ,anchored]
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).skew_product
      (g := fun y u => u + mean (anchored y)) (by simp only [hm]; fun_prop)
      (.of_forall fun y => (measurePreserving_add_right volume (mean (anchored y))).map_eq)
  have h₃ : MeasurePreserving (@Prod.swap (Pt d) (Position d n)) volume volume :=
    Measure.measurePreserving_swap
  convert h₂.comp (h₃.comp (h₁.comp h₀)) using 1
  funext x
  change (relative x, mean x) = (relative x, x 0 + mean (anchored (relative x)))
  have he := congrFun (assemble_relative x) 0
  simp [assemble,show anchored (relative x) 0 = 0 by simp [anchored]] at he
  exact Prod.ext rfl (by dsimp; linear_combination (norm := abel) he)

theorem inv_preserves (d n : ℕ) : MeasurePreserving (coords d n).symm volume volume :=
  (show MeasurePreserving (coords d n).toHomeomorph.toMeasurableEquiv volume volume from
    preserves d n).symm

theorem ae_assemble {p : Position d (n+1) → Prop} (h : ∀ᵐ x, p x) :
    ∀ᵐ q : Pt d, ∀ᵐ y : Position d n, p (assemble y q) := by
  have hh := (inv_preserves d n).quasiMeasurePreserving.ae h
  rw [Measure.volume_eq_prod] at hh
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hh)

theorem ae_relative {p : Position d n → Prop} (h : ∀ᵐ y, p y) :
    ∀ᵐ x : Position d (n+1), p (relative x) :=
  (preserves d n).quasiMeasurePreserving.fst.ae h

end QuantumVDW.Center
