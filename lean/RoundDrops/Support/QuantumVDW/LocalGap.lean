-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.ChannelEnergy

/-!
# A compact region controls every near minimizer
This estimate also applies to differences of trials and thus needs only one use of local compactness.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Center

variable {d n m : ℕ} {g : Gas d} {v : Pt d → ℝ} {R : ℝ}

def ballMass (L : ℝ) (ψ : Wave d n m) : ℝ :=
  ∑ σ, ∫ y in Metric.closedBall 0 L, ‖ψ.val σ y‖ ^ 2

def excess (g : Gas d) (v : Pt d → ℝ) (χ : Internal g n) :=
  g.internalEnergy v χ - g.bottom v (n+1) * χ.mass

lemma excess_nonneg (hv : IsShortForce v R) {χ : Internal g n} (hp : Physical g χ) :
    0 ≤ excess g v χ := sub_nonneg.mpr (internal_lower hv hp)

lemma penalty_value (χ : Wave d n m) (L δ : ℝ) :
    potential χ (Channels.penalty L δ) = 2 * δ * ballMass L χ := by
  classical
  rw [potential,ballMass,Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_const_mul,← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Channels.penalty,indicator_apply]
  split <;> simp

open Channels in
theorem local_gap (hv : IsShortForce v R) (hs : StrictSplit (g.bottom v) (n+1)) :
    ∃ L > 0, ∃ δ > 0, ∀ χ : Internal g n, Physical g χ →
      δ * χ.mass ≤ excess g v χ + 2 * δ * ballMass L χ := by
  obtain ⟨δ,hδ,hgap⟩ := gap hs
  obtain ⟨M,hM,hw⟩ := slopes d n
  let N : ℝ := ↑(n+1)
  let A : ℝ := g.K * (N * d * (Fintype.card (Channel (n+1)) * M ^ 2))
  let q := max (R * N ^ 2) (max 1 (A / δ))
  have h1 : 1 ≤ q := le_max_of_le_right (le_max_left _ _)
  have hq := zero_lt_one.trans_le h1
  have h2 : A / δ ≤ q := le_max_of_le_right (le_max_right _ _)
  have h3 : A / q ^ 2 ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    exact ((div_le_iff₀ hδ).mp h2).trans (by rw [mul_comm q]; gcongr; nlinarith)
  have h4 : g.K * (N * d * (Fintype.card (Channel (n+1)) * (M / q) ^ 2)) ≤ δ := by
    refine le_trans (le_of_eq ?_) h3
    unfold A
    rw [div_pow]
    ring
  have ha (ψ : Sector g (n+1)) (hp : Slice.Physical g ψ) :
      (g.bottom v (n+1) + δ) * ψ.mass ≤ g.energy v ψ +
        Slice.meanPotential ψ (fun x => penalty (4*q) δ (relative x)) := by
    have hb := channel_estimate hv hq (le_max_left _ _) hδ hgap (hw q hq) hp
    have hc := mul_le_mul_of_nonneg_left (cost_bound (div_nonneg hM hq.le) (hw q hq) ψ)
      g.kinetic_pos.le
    rw [← mul_assoc] at hc
    have hd := hc.trans (mul_le_mul_of_nonneg_right h4 (Localization.mass_nonneg ψ))
    linarith
  refine ⟨4*q, by positivity, δ,hδ,fun χ hχ => ?_⟩
  have he := transfer_lower (f := penalty (4*q) δ) ha hχ
  rw [penalty_value] at he
  unfold excess
  linarith

end QuantumVDW.Center
