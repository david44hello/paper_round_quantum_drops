-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Assignment
public import RoundDrops.Support.QuantumVDW.LocalizationStates

/-! # Energy of particles assigned to separate boxes -/

@[expose] public section
open Set MeasureTheory Filter Topology
noncomputable section
namespace QuantumVDW.Slice

variable {d N : ℕ} {g : Gas d} {v : Pt d → ℝ} {R : ℝ}
variable {Z : Type*} [Fintype Z] [DecidableEq Z]

def meanPotential (ψ : Sector g N) (b : Position d N → ℝ) :=
  ∑ σ, ∫ x, b x * ‖ψ.val σ x‖ ^ 2

def finitePotential (ψ : Sector g N) (b : Position d N → ℝ) : Prop :=
  ∀ σ, Integrable fun x => b x * ‖ψ.val σ x‖ ^ 2

lemma total_identity (ψ : Sector g N) (hint : Localization.PairIntegrable ψ v)
    {b : Position d N → ℝ} (hb : finitePotential ψ b) (s : ℝ) :
    (∑ σ, ∫ x,
      g.K * (∑ i, ∑ j, ‖ψ.grad σ i j x‖ ^ 2) +
      (interaction v x * ‖ψ.val σ x‖ ^ 2 + b x * ‖ψ.val σ x‖ ^ 2 - s * ‖ψ.val σ x‖ ^ 2))
      = g.energy v ψ + meanPotential ψ b - s * ψ.mass := by
  have aux (σ : Fin (g.spin ^ N)) :
      (∫ x, g.K * (∑ i, ∑ j, ‖ψ.grad σ i j x‖ ^ 2) +
        (interaction v x * ‖ψ.val σ x‖ ^ 2 + b x * ‖ψ.val σ x‖ ^ 2 - s * ‖ψ.val σ x‖ ^ 2)) =
        g.K * (∑ i, ∑ j, ∫ x, ‖ψ.grad σ i j x‖ ^ 2) +
        ((∫ x, interaction v x * ‖ψ.val σ x‖ ^ 2) +
         (∫ x, b x * ‖ψ.val σ x‖ ^ 2) - s * ∫ x, ‖ψ.val σ x‖ ^ 2) := by
    have h1 : Integrable (fun x => g.K * (∑ i, ∑ j, ‖ψ.grad σ i j x‖ ^ 2)) :=
      (kinetic_integrable ψ (@id (Fin N)) σ).const_mul _
    have h2 : Integrable (fun x => interaction v x * ‖ψ.val σ x‖ ^ 2 + b x * ‖ψ.val σ x‖ ^ 2) :=
      (hint σ).add (hb σ)
    have h3 := (Packing.integrable_norm_sq ψ σ).const_mul s
    have h4 : Integrable (fun x => interaction v x * ‖ψ.val σ x‖ ^ 2 +
      b x * ‖ψ.val σ x‖ ^ 2 - s * ‖ψ.val σ x‖ ^ 2) := h2.sub h3
    rw [integral_add h1 h4, integral_sub h2 h3, integral_add (hint σ) (hb σ),
      integral_const_mul, integral_const_mul]
    have h5 (i : Fin N) (j : Fin d) : Integrable fun x => ‖ψ.grad σ i j x‖ ^ 2 :=
      Localization.integrable_grad_sq ψ σ i j
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h5 i j)]
    simp_rw [integral_finsetSum _ (fun j _ => h5 _ j)]
  simp_rw [aux]
  simp only [Gas.energy, Wave.kinetic, Wave.pair, Wave.mass, meanPotential,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- The cost of deleting inter-box interactions is charged only where the
wave is nonzero. The kinetic energy of every subsystem is counted once. -/
theorem split_energy (hv : IsShortForce v R) {ψ : Sector g N} {a : Fin N → Z}
    (hp : grouped g ψ a) {b : Position d N → ℝ} (hb : finitePotential ψ b)
    (hcut : ∀ σ, ∀ᵐ x : Position d N, ψ.val σ x ≠ 0 → -cutPairs v a x ≤ b x) :
    sumBottom g v a * ψ.mass ≤ g.energy v ψ + meanPotential ψ b := by
  obtain ⟨B,hB⟩ := hv.bounded
  have hint := Localization.pairIntegrable_of_finiteRange (B := B) (R := R)
    ⟨hB,hv.range⟩ hv.measurable ψ hp.1
  let q := fun z σ => charge g v ψ (left (frame (fiber a z))) σ
  have hi (z : Z) (σ) : Integrable (q z σ) := charge_integrable hv ψ hp.1 (left_injective _) σ
  have hn : 0 ≤ ∑ z, ∑ σ, ∫ x, q z σ x :=
    Finset.sum_nonneg fun z _ => subsystem_energy hv _ ψ (restricts_fiber hp z)
  rw [Finset.sum_comm] at hn
  rw [← sub_nonneg, ← total_identity ψ hint hb]
  refine hn.trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [← integral_finsetSum _ (fun z _ => hi z σ)]
  have h1 : Integrable (fun x => g.K * (∑ i, ∑ j, ‖ψ.grad σ i j x‖ ^ 2)) :=
    (kinetic_integrable ψ (@id (Fin N)) σ).const_mul _
  have h2 := ((hint σ).add (hb σ)).sub ((Packing.integrable_norm_sq ψ σ).const_mul (sumBottom g v a))
  refine integral_mono_ae (integrable_finsetSum _ (fun z _ => hi z σ)) (h1.add h2) ?_
  filter_upwards [hcut σ] with x hx
  simp only [q, sum_charge]
  by_cases h0 : ψ.val σ x = 0
  · simp [h0]
  · have hle := mul_le_mul_of_nonneg_right (hx h0) (sq_nonneg ‖ψ.val σ x‖)
    rw [← same_add_cut v a x]
    linarith

/-- Separated channels have no interaction cost. -/
theorem split_energy_exact (hv : IsShortForce v R) {ψ : Sector g N} {a : Fin N → Z}
    (hp : grouped g ψ a)
    (hsep : ∀ σ, ∀ᵐ x : Position d N, ψ.val σ x ≠ 0 →
      ∀ i j, a i ≠ a j → R ≤ eucl (x i - x j)) :
    sumBottom g v a * ψ.mass ≤ g.energy v ψ := by
  have hz : finitePotential ψ (fun _ => 0) := fun σ => by simp
  have hcut : ∀ σ, ∀ᵐ x : Position d N, ψ.val σ x ≠ 0 → -cutPairs v a x ≤ 0 := by
    intro σ
    filter_upwards [hsep σ] with x hx hne
    have he : cutPairs v a x = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h
      · exact hv.range _ (hx hne i j h.2)
      · rfl
    rw [he, neg_zero]
  simpa [meanPotential] using split_energy hv hp hz hcut

end QuantumVDW.Slice
