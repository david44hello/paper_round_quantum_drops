-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.CenterGradient
public import RoundDrops.Support.QuantumVDW.SplitEnergy

/-!
# Relative waves cut at fixed mean
Fubini supplies spin components and their weak derivatives on one common set of full measure.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Center
open Tensor

variable {d n m : ℕ} {g : Gas d}

def Physical (g : Gas d) (ψ : Internal g n) : Prop :=
  (∀ σ, ∀ᵐ y ∂volume, ψ.val σ y ≠ 0 → separated (anchored y)) ∧
  (∀ π : Equiv.Perm (Fin (n+1)), ∀ σ : Spins g.spin (n+1), ∀ᵐ y : Position d n,
    ψ.val (spinIndex g (n+1) (σ ∘ π)) (relative (anchored y ∘ π)) =
      g.statistics.character π * ψ.val (spinIndex g (n+1) σ) y)

theorem physical_of_unit {χ : Internal g n} (h : g.internalUnit χ) : Physical g χ := h.2

theorem unit_of_mass {χ : Internal g n} (h : Physical g χ) (hm : χ.mass = 1) :
    g.internalUnit χ := ⟨hm,h⟩

theorem exists_slice {ψ : Sector g (n+1)} (hψ : Slice.Physical g ψ) :
    ∀ᵐ q : Pt d, ∃ χ : Internal g n, Physical g χ ∧
      (∀ σ y, χ.val σ y = ψ.val σ (assemble y q)) ∧
      (∀ σ i a y, χ.grad σ i a y = relGrad ψ σ i a (assemble y q)) := by
  let f := fun σ => ψ.val σ ∘ (coords d n).symm
  let k := fun σ i a => relGrad ψ σ i a ∘ (coords d n).symm
  have hf (σ) : MemLp (f σ) 2 volume := (ψ.square σ).comp_measurePreserving (inv_preserves d n)
  have hk (σ i a) : MemLp (k σ i a) 2 volume :=
    (partial_square ψ σ i a).comp_measurePreserving (inv_preserves d n)
  have hw (σ i a) : IsWeak (f σ) (k σ i a) (Pi.single i (Pi.single a 1),0) :=
    (partial_weak ψ σ i a).comp_equiv _ (inv_preserves d n)
  have h1 := ae_all_iff.mpr fun σ => Slice.square_sections (hf σ)
  have h2 := ae_all_iff.mpr fun σ => ae_all_iff.mpr fun i => ae_all_iff.mpr fun a =>
    Slice.square_sections (hk σ i a)
  have h3 := ae_all_iff.mpr fun σ => ae_all_iff.mpr fun i => ae_all_iff.mpr fun a =>
    Slice.ae_weak_section (hf σ) (hk σ i a) (hw σ i a)
  have h4 := ae_all_iff.mpr fun σ => ae_assemble (hψ.1 σ)
  have h5 := ae_all_iff.mpr fun π => ae_all_iff.mpr fun σ => ae_assemble (hψ.2 π σ)
  filter_upwards [h1,h2,h3,h4,h5] with q hv hg hweak hsep hsym
  let χ : Internal g n := {
    val := fun σ y => ψ.val σ (assemble y q)
    grad := fun σ i a y => relGrad ψ σ i a (assemble y q)
    square := hv
    gradSquare := hg
    weak := hweak }
  refine ⟨χ, ⟨fun σ => ?_, fun π σ => ?_⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  · filter_upwards [hsep σ] with y hy hne
    simpa only [relative_assemble] using (separated_iff _).mpr (hy hne)
  · filter_upwards [hsym π σ] with y hy
    rw [assemble_perm] at hy
    exact hy

theorem energy_scale (v : Pt d → ℝ) (χ : Internal g n) (c : ℝ) :
    g.internalEnergy v (Truncate.scale c χ) = c ^ 2 * g.internalEnergy v χ := by
  simp only [Gas.internalEnergy, Truncate.kinetic_scale, Truncate.scale_grad,
    Truncate.scale_val, ← Finset.mul_sum, Truncate.norm_sq_mul, integral_const_mul,
    mul_left_comm (interaction _ _) (c ^ 2)]
  ring

theorem homogeneous (v : Pt d → ℝ) (e : ℝ)
    (h : ∀ χ : Internal g n, g.internalUnit χ → e ≤ g.internalEnergy v χ)
    (χ : Internal g n) (hχ : Physical g χ) :
    e * χ.mass ≤ g.internalEnergy v χ := by
  rcases (Localization.mass_nonneg χ).eq_or_lt with h0 | hp
  · have hpair : (∑ σ, ∫ y, interaction v (anchored y) * ‖χ.val σ y‖ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun σ _ => integral_eq_zero_of_ae ?_
      filter_upwards [Localization.val_ae_zero h0.symm σ] with y hy
      simp [hy]
    rw [← h0, mul_zero, Gas.internalEnergy, hpair, add_zero]
    exact mul_nonneg g.kinetic_pos.le (add_nonneg (Packing.kinetic_nonneg χ)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _))
  · let c := (Real.sqrt χ.mass)⁻¹
    have hn : g.internalUnit (Truncate.scale c χ) := by
      refine ⟨Localization.mass_normalize hp,fun σ => ?_,fun π σ => ?_⟩
      · filter_upwards [hχ.1 σ] with y hy hne
        exact hy (right_ne_zero_of_mul hne)
      · filter_upwards [hχ.2 π σ] with y hy
        rw [Truncate.scale_val,hy,Truncate.scale_val]
        ring
    have he := h _ hn
    rw [energy_scale, show c = (Real.sqrt χ.mass)⁻¹ from rfl, inv_pow, Real.sq_sqrt hp.le,
      inv_mul_eq_div] at he
    exact (le_div_iff₀ hp).mp he

end QuantumVDW.Center
