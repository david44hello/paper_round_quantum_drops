-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Assembly
public import RoundDrops.Support.QuantumVDW.PackingTrial
public import RoundDrops.Support.QuantumVDW.Drop
public import RoundDrops.Support.QuantumVDW.Scalar
public import RoundDrops.RegistryDefinitions
public import RoundDrops.Support.QuantumVDW.Relative

/-! # Results for the Hamiltonian

The ground-state pressure limit, the reference domain, the scalar theorem,
and the vacuum threshold use the actual spin-dependent trial spaces.
The estimates still needed for the other conclusions are separate arguments
of the reduction theorems.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
namespace QuantumVDW

variable {d : ℕ}

theorem strict_trials (g : Gas d) : StrictTrials g :=
  fun L _ => PackingTrial.exists_trial g L

/-- The zero-temperature reference free energy has the full density domain. -/
theorem ground_reference (g : Gas d) (hT : g.T = 0) :
    Admissible g.reference (closePacking d) :=
  reference_domain (strict_trials g) (fun h => False.elim (hT.not_gt h))

/-- At every fixed inverse range the ground energy is subadditive. -/
theorem subadditive_energy (g : Gas d) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Subadditive (g.E α γ) := gas_subadditive (strict_trials g) α hγ

/-- Characterization of the vacuum edge, also when the short force has
an attractive part. No smallness assumption on the inverse range is needed. -/
theorem ground_threshold (g : Gas d) (hT : g.T = 0) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ z : ℝ, (∀ n : ℕ, z * n ≤ g.E α γ n) ∧
      Tendsto (fun n : ℕ => g.E α γ n / n) atTop (𝓝 z) ∧
      ∀ μ : ℝ, g.p α γ μ = 0 ↔ μ ≤ z := by
  have hs := subadditive_energy g α hγ
  obtain ⟨B,R,hv⟩ := Packing.finiteRange_potential g α hγ
  let c := Packing.siteBound d B R
  have hc : 0 ≤ c := Packing.siteBound_nonneg _ _ _
  have hb : BddBelow (range fun n : ℕ => g.E α γ n / n) := by
    refine ⟨-c, ?_⟩
    rintro _ ⟨n,rfl⟩
    by_cases hn : n = 0
    · simp [hn, hc]
    · exact (le_div_iff₀ (by positivity : 0 < (n : ℝ))).mpr (Packing.bottom_ge hv g n)
  have ht := hs.tendsto_lim hb
  have lo (n : ℕ) : hs.lim * n ≤ g.E α γ n := by
    by_cases hn : n = 0
    · simp [hn, Gas.E, bottom_zero hv g]
    · exact (le_div_iff₀ (by positivity : 0 < (n : ℝ))).mp (hs.lim_le_div hb hn)
  refine ⟨hs.lim, lo, ht, fun μ => ?_⟩
  rw [vacuum_edge (strict_trials g) hT α hγ μ]
  constructor
  · intro H
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (le_div_iff₀ (by positivity : 0 < (n : ℝ))).mpr (H n)
  · exact fun h n => (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)).trans (lo n)

end QuantumVDW
