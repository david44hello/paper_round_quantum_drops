-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.LiftEnergy
public import RoundDrops.Support.QuantumVDW.InternalTrial

/-!
# Identification of the minimum energy after removing the center of mass
Both inequalities hold with arbitrary spin and either choice of statistics.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Center

variable {d n : ℕ} {g : Gas d} {v : Pt d → ℝ} {R : ℝ}

theorem transfer_lower {e : ℝ} {f : Position d n → ℝ}
    (h : ∀ ψ : Sector g (n+1), Slice.Physical g ψ → e * ψ.mass ≤ g.energy v ψ +
      Slice.meanPotential ψ (fun x => f (relative x)))
    {χ : Internal g n} (hχ : Physical g χ) :
    e * χ.mass ≤ g.internalEnergy v χ + potential χ f := by
  by_contra! hlt
  obtain ⟨b,hb⟩ := Packet.arbitrarily_slow d (g.K * (↑(n+1) : ℝ)⁻¹ * χ.mass)
    (sub_pos.mpr hlt)
  have he := h _ (lift_physical hχ b)
  rw [lift_mass, lift_energy (g := g), lift_potential (g := g)] at he
  linarith

theorem internal_lower (hv : IsShortForce v R) {χ : Internal g n} (hχ : Physical g χ) :
    g.bottom v (n+1) * χ.mass ≤ g.internalEnergy v χ := by
  obtain ⟨B,hB⟩ := hv.bounded
  have h := transfer_lower (g := g) (e := g.bottom v (n+1)) (v := v) (f := fun _ => 0)
    (fun ψ hψ => by
      simpa [Slice.meanPotential] using
        Slice.energy_ge_mass (B := B) (R := R) ⟨hB,hv.range⟩ hψ) hχ
  simpa [potential] using h

theorem internal_min (hv : IsShortForce v R) {χ : Internal g n} (hχ : g.internalUnit χ) :
    g.bottom v (n+1) ≤ g.internalEnergy v χ := by
  simpa only [hχ.1,mul_one] using internal_lower hv (physical_of_unit hχ)

end QuantumVDW.Center
