-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Ground
public import RoundDrops.Support.QuantumVDW.Domain
public import RoundDrops.Support.QuantumVDW.PackingStability

/-! # Quantitative bounds for the Dirichlet ground state pressure -/

@[expose] public section

open MeasureTheory Filter Set Topology
noncomputable section

namespace QuantumVDW

open Packing

variable {d n : ℕ} {g : Gas d} {v : Pt d → ℝ} {B R : ℝ}

theorem normalized_mono {D D' : Set (Pt d)} {ψ : Sector g n}
    (h : g.normalized D ψ) (hs : D ⊆ D') : g.normalized D' ψ := by
  refine ⟨h.1, fun σ => ?_, h.2.2⟩
  filter_upwards [h.2.1 σ] with x hx
  exact fun hv => ⟨(hx hv).1, fun i => hs ((hx hv).2 i)⟩

theorem bottom_le_energy (hv : FiniteRange v B R) {D : Set (Pt d)}
    {ψ : Sector g n} (hψ : g.normalized D ψ) : g.bottom v n ≤ g.energy v ψ :=
  csInf_le (energies_bddBelow hv g n) ⟨ψ, normalized_mono hψ (subset_univ _), rfl⟩

theorem bottom_zero (hv : FiniteRange v B R) (g : Gas d) : g.bottom v 0 = 0 := by
  have h := bottom_le_energy hv (vacuum_unit g univ)
  rw [vacuum_energy] at h
  exact le_antisymm h (by simpa using bottom_ge hv g 0)

theorem pure_bound (hv : FiniteRange v B R) (hR : 1 ≤ R)
    (μ : ℝ) {L : ℝ} (hL : 0 < L) {ψ : Sector g n} (hψ : g.normalized (cube d L) ψ) :
    μ * n - g.energy v ψ ≤ max (μ + siteBound d B R) 0 * closePacking d * (L+R)^d := by
  have hN : (n : ℝ) ≤ packingCount d L := by exact_mod_cast particles_le_packingCount hψ
  have hcp := closePacking_pos d
  have hN' : (n : ℝ) ≤ closePacking d * (L+R)^d := by
    refine (hN.trans (packingCount_le_closePacking hL)).trans ?_
    gcongr
  calc μ * n - g.energy v ψ ≤ (μ + siteBound d B R) * n := by linarith [energy_ge hv hψ]
       _ ≤ max (μ + siteBound d B R) 0 * n :=
         mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n)
       _ ≤ max (μ + siteBound d B R) 0 * closePacking d * (L+R)^d := by
         rw [mul_assoc]
         exact mul_le_mul_of_nonneg_left hN' (le_max_right _ _)

theorem stable_cubes (hv : FiniteRange v B R) (hR : 1 ≤ R) (g : Gas d) :
    StableInCubes g v R :=
  fun μ => ⟨max (μ + siteBound d B R) 0 * closePacking d,
    fun _ hL _ _ hψ => pure_bound hv hR μ hL hψ⟩

theorem ground_upper (hv : FiniteRange v B R) (hR : 1 ≤ R) (hT : g.T = 0)
    (copies : CubeCopies g v R) (μ : ℝ) :
    g.pressure v μ ≤ max (μ + siteBound d B R) 0 * closePacking d := by
  have hr := zero_le_one.trans hR
  rw [(ground_regular hT hr (stable_cubes hv hR g) copies).2 μ]
  refine csSup_le ⟨_, 1, one_pos, rfl⟩ ?_
  rintro _ ⟨L, hL, rfl⟩
  change 0 < L at hL
  refine (div_le_iff₀ (by positivity : 0 < (L+R)^d)).mpr ?_
  refine csSup_le ⟨0, zero_mem_payoffs g v μ L⟩ ?_
  rintro _ ⟨w, rfl⟩
  exact w.payoff_le_of_pure hT (fun _ _ h => pure_bound hv hR μ hL h)

/-- Approximation of the whole-space infimum by zero extensions from large cubes. -/
def CubeCore (g : Gas d) (v : Pt d → ℝ) : Prop :=
  ∀ n : ℕ, ∀ ε > 0, ∃ L > 0, ∃ ψ : Sector g n,
    g.normalized (cube d L) ψ ∧ g.energy v ψ < g.bottom v n + ε

/-- At zero temperature the vanishing of pressure is equivalent to all the
whole-space particle-number lower bounds, simultaneously. -/
theorem zero_iff_energy (hv : FiniteRange v B R) (hR : 1 ≤ R) (hT : g.T = 0)
    (copies : CubeCopies g v R) (core : CubeCore g v) (μ : ℝ) :
    g.pressure v μ = 0 ↔ ∀ n : ℕ, μ * n ≤ g.bottom v n := by
  have hr := zero_le_one.trans hR
  have st := stable_cubes hv hR g
  have reg := (ground_regular hT hr st copies).1
  constructor
  · intro hz n
    by_contra! hn
    obtain ⟨L, hL, ψ, hψ, hE⟩ := core n _ (sub_pos.mpr hn)
    have h := cube_trial_bound hT hr st copies μ hL hψ
    rw [hz, zero_mul] at h
    linarith
  · intro he
    refine le_antisymm (le_of_tendsto (reg.2 μ) ?_) (reg.nonneg μ)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity : 0 ≤ L ^ d)
    refine csSup_le ⟨0, zero_mem_payoffs g v μ L⟩ ?_
    rintro _ ⟨w, rfl⟩
    exact w.payoff_le_of_pure hT fun n ψ hψ =>
      sub_nonpos.mpr ((he n).trans (bottom_le_energy hv hψ))

end QuantumVDW
