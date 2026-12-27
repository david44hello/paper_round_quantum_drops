-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Lift

/-!
# Energy of a product with a free center
All mixed terms cancel. The residual cost is the free kinetic energy divided by particle number.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Center

variable {d n m : ℕ} {g : Gas d}

lemma factor (f : Position d n → ℝ) (u : Pt d → ℝ) :
    (∫ x : Position d (n+1), f (relative x) * u (mean x)) = (∫ y, f y) * ∫ q, u q := by
  have h := (preserves d n).integral_comp (coords d n).toHomeomorph.measurableEmbedding
    (fun p => f p.1 * u p.2)
  rw [Measure.volume_eq_prod,integral_prod_mul] at h
  exact h

lemma lift_val_sq (ψ : Wave d n m) (b : Packet d) (σ : Fin m) (x : Position d (n+1)) :
    ‖(lift ψ b).val σ x‖ ^ 2 = ‖ψ.val σ (relative x)‖ ^ 2 * b.f (mean x) ^ 2 := by
  simp [lift,mul_pow]

lemma lift_mass (ψ : Wave d n m) (b : Packet d) : (lift ψ b).mass = ψ.mass * b.mass := by
  simp only [Wave.mass,lift_val_sq,Packet.mass,Finset.sum_mul]
  exact Finset.sum_congr rfl fun σ _ => factor (fun y => ‖ψ.val σ y‖ ^ 2) (fun q => b.f q ^ 2)

def potential (ψ : Wave d n m) (f : Position d n → ℝ) :=
  ∑ σ, ∫ y, f y * ‖ψ.val σ y‖ ^ 2

lemma lift_potential (ψ : Internal g n) (b : Packet d) (f : Position d n → ℝ) :
    Slice.meanPotential (g := g) (lift ψ b) (fun x => f (relative x)) = potential ψ f * b.mass := by
  simp only [Slice.meanPotential,potential,lift_val_sq, ← mul_assoc, Finset.sum_mul]
  exact Finset.sum_congr rfl fun σ _ =>
    factor (fun y => f y * ‖ψ.val σ y‖ ^ 2) (fun q => b.f q ^ 2)

lemma lift_pair (ψ : Internal g n) (b : Packet d) (v : Pt d → ℝ) :
    (lift ψ b).pair v = potential ψ (fun y => interaction v (anchored y)) * b.mass := by
  simpa only [Slice.meanPotential,pair_relative,Wave.pair] using
    lift_potential (g := g) ψ b (fun y => interaction v (anchored y))

lemma ext_mul (z : Fin n → ℂ) (u : ℂ) (j : Fin (n+1)) :
    extend (fun i => z i * u) j = extend z j * u := by
  cases j using Fin.cases <;> simp [Finset.sum_mul]

def partCost (ψ : Wave d n m) (σ : Fin m) (a : Fin d) (y : Position d n) :=
  (∑ i, ‖ψ.grad σ i a y‖ ^ 2) + ‖∑ i, ψ.grad σ i a y‖ ^ 2

theorem lift_square (ψ : Wave d n m) (b : Packet d) (σ : Fin m)
    (a : Fin d) (x : Position d (n+1)) :
    (∑ j, ‖(lift ψ b).grad σ j a x‖ ^ 2) =
    partCost ψ σ a (relative x) * b.f (mean x) ^ 2 +
      (↑(n+1) : ℝ)⁻¹ * (‖ψ.val σ (relative x)‖ ^ 2 * b.df a (mean x) ^ 2) := by
  let N : ℝ := ↑(n+1)
  let z := fun i => ψ.grad σ i a (relative x)
  let c := ((N⁻¹ : ℝ) : ℂ) * (ψ.val σ (relative x) * (b.df a (mean x) : ℂ))
  have h := square_extend (fun i => z i * (b.f (mean x) : ℂ)) c
  simp only [ext_mul, ← Finset.sum_mul] at h
  change (∑ j, ‖extend z j * (b.f (mean x) : ℂ) + c‖ ^ 2) = _
  have hN : N ≠ 0 := by unfold N; positivity
  have hc : N * ‖c‖ ^ 2 =
      N⁻¹ * (‖ψ.val σ (relative x)‖ ^ 2 * b.df a (mean x) ^ 2) := by
    unfold c
    rw [Truncate.norm_sq_mul, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, ← mul_assoc N, sq, ← mul_assoc N, mul_inv_cancel₀ hN, one_mul]
  rw [h]
  change _ + N * ‖c‖ ^ 2 = _
  rw [hc]
  simp only [norm_mul, mul_pow, Complex.norm_real,Real.norm_eq_abs,sq_abs,
    ← Finset.sum_mul,partCost,z,add_mul,N]

lemma int_prod {f : Position d n → ℝ} {u : Pt d → ℝ} (hf : Integrable f) (hu : Integrable u) :
    Integrable fun x : Position d (n+1) => f (relative x) * u (mean x) :=
  (preserves d n).integrable_comp_of_integrable (hf.mul_prod hu)

theorem lift_axis (ψ : Wave d n m) (b : Packet d) (σ : Fin m) (a : Fin d) :
    (∑ j, ∫ x, ‖(lift ψ b).grad σ j a x‖ ^ 2) =
    ((∑ i, ∫ y, ‖ψ.grad σ i a y‖ ^ 2) + (∫ y, ‖∑ i, ψ.grad σ i a y‖ ^ 2)) * b.mass +
      (↑(n+1) : ℝ)⁻¹ * ((∫ y, ‖ψ.val σ y‖ ^ 2) * (∫ q, b.df a q ^ 2)) := by
  have hi := integrable_finsetSum Finset.univ fun i _ => Localization.integrable_grad_sq ψ σ i a
  have hc : Integrable (partCost ψ σ a) := hi.add (sumGrad_int ψ σ a)
  have hb : Integrable (fun q => b.f q ^ 2) := by simpa using b.square.norm.integrable_sq
  have hd : Integrable (fun q => b.df a q ^ 2) := by simpa using (b.gradSquare a).norm.integrable_sq
  rw [← integral_finsetSum _ (fun j _ => Localization.integrable_grad_sq (lift ψ b) σ j a)]
  simp_rw [lift_square]
  rw [integral_add (int_prod hc hb)
        ((int_prod (Packing.integrable_norm_sq ψ σ) hd).const_mul (↑(n+1) : ℝ)⁻¹),
    integral_const_mul, factor (partCost ψ σ a) (fun q => b.f q ^ 2),
    factor (fun y => ‖ψ.val σ y‖ ^ 2) (fun q => b.df a q ^ 2)]
  unfold partCost
  rw [integral_add hi (sumGrad_int ψ σ a),
    integral_finsetSum _ (fun i _ => Localization.integrable_grad_sq ψ σ i a)]
  rfl

theorem lift_kinetic (ψ : Wave d n m) (b : Packet d) :
    (lift ψ b).kinetic = (ψ.kinetic + ∑ σ, ∑ a, ∫ y, ‖∑ i, ψ.grad σ i a y‖ ^ 2) * b.mass +
      (↑(n+1) : ℝ)⁻¹ * (ψ.mass * b.kin) := by
  simp only [Wave.kinetic, Wave.mass,Packet.kin]
  rw [← Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i a => ∫ y, ‖ψ.grad σ i a y‖ ^ 2)]
  simp only [lift_axis,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]

theorem lift_energy (ψ : Internal g n) (b : Packet d) (v : Pt d → ℝ) :
    g.energy v (lift ψ b) = g.internalEnergy v ψ * b.mass +
      (g.K * (↑(n+1) : ℝ)⁻¹ * ψ.mass) * b.kin := by
  rw [Gas.energy,lift_kinetic,lift_pair (g := g), Gas.internalEnergy]
  unfold potential
  ring

end QuantumVDW.Center
