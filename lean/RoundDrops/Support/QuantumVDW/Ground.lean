-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Box
public import RoundDrops.Support.QuantumVDW.Replication

/-! # Zero-temperature Dirichlet thermodynamic limit

We separate the geometric construction of independent copies from the passage
to a limit. The latter works at arbitrary real side lengths.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section

namespace QuantumVDW

variable {d : ℕ} {g : Gas d} {v : Pt d → ℝ} {R : ℝ}

def Gas.tot (g : Gas d) (v : Pt d → ℝ) (μ L : ℝ) := sSup (payoffs g v μ L)

/-- Geometric construction needed for the zero-temperature replication argument. -/
def CubeCopies (g : Gas d) (v : Pt d → ℝ) (R : ℝ) : Prop :=
  ∀ L > 0, ∀ n : ℕ, ∀ ψ : Sector g n, g.normalized (cube d L) ψ →
    ∀ k : ℕ, 1 ≤ k → ∀ M : ℝ, k * (L + R) ≤ M →
      ∃ χ : Sector g (k^d * n), g.normalized (cube d M) χ ∧
        g.energy v χ ≤ (k : ℝ)^d * g.energy v ψ

/-- A volume bound on the energy with a chemical potential. -/
def StableInCubes (g : Gas d) (v : Pt d → ℝ) (R : ℝ) : Prop :=
  ∀ μ : ℝ, ∃ C : ℝ, ∀ L > 0, ∀ n : ℕ, ∀ ψ : Sector g n,
    g.normalized (cube d L) ψ → μ * n - g.energy v ψ ≤ C * (L + R)^d

lemma bounded_ground (hT : g.T = 0) (stable : StableInCubes g v R)
    (μ L : ℝ) (hL : 0 < L) : BddAbove (payoffs g v μ L) := by
  obtain ⟨C, hC⟩ := stable μ
  refine ⟨C * (L+R)^d, ?_⟩
  rintro _ ⟨w, rfl⟩
  exact w.payoff_le_of_pure hT (hC L hL)

lemma bounded_densities (hT : g.T = 0) (hR : 0 ≤ R) (stable : StableInCubes g v R) (μ : ℝ) :
    BddAbove (separatedDensities (g.tot v μ) d R) := by
  obtain ⟨C, hC⟩ := stable μ
  refine ⟨C, ?_⟩
  rintro _ ⟨L, hL, rfl⟩
  change 0 < L at hL
  refine (div_le_iff₀ (by positivity : 0 < (L+R)^d)).mpr ?_
  refine csSup_le ⟨0, zero_mem_payoffs g v μ L⟩ ?_
  rintro _ ⟨w, rfl⟩
  exact w.payoff_le_of_pure hT (hC L hL)

lemma copies_le (hT : g.T = 0) (hR : 0 ≤ R) (stable : StableInCubes g v R)
    (copies : CubeCopies g v R) (μ L : ℝ) (hL : 0 < L)
    (k : ℕ) (hk : 1 ≤ k) (M : ℝ) (hM : k * (L + R) ≤ M) :
    (k : ℝ)^d * g.tot v μ L ≤ g.tot v μ M := by
  have hk0 : 0 < k := hk
  have hk' : 0 < (k : ℝ)^d := by positivity
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  rw [mul_comm, ← le_div_iff₀ hk']
  refine csSup_le ⟨0, zero_mem_payoffs g v μ L⟩ ?_
  rintro _ ⟨w, rfl⟩
  refine w.payoff_le_of_pure hT ?_
  intro n ψ hψ
  obtain ⟨χ, hχ, hE⟩ := copies L hL n ψ hψ k hk M hM
  have h := pure_le_sup (bounded_ground hT stable μ M hM0) hχ
  push_cast at h
  apply (le_div_iff₀ hk').mpr
  unfold Gas.tot
  linarith

theorem ground_regular (hT : g.T = 0) (hR : 0 ≤ R) (stable : StableInCubes g v R)
    (copies : CubeCopies g v R) :
    BoxRegular g v ∧ ∀ μ : ℝ, g.pressure v μ = sSup (separatedDensities (g.tot v μ) d R) := by
  have lim (μ : ℝ) : Tendsto (g.boxPressure v μ) atTop
      (𝓝 (sSup (separatedDensities (g.tot v μ) d R))) :=
    replication_limit hR (bounded_densities hT hR stable μ) (copies_le hT hR stable copies μ)
  have eqn (μ : ℝ) : g.pressure v μ = sSup (separatedDensities (g.tot v μ) d R) :=
    (lim μ).limUnder_eq
  exact ⟨⟨bounded_ground hT stable, fun μ => by rw [eqn]; exact lim μ⟩, eqn⟩

theorem cube_trial_bound (hT : g.T = 0) (hR : 0 ≤ R) (stable : StableInCubes g v R)
    (copies : CubeCopies g v R) (μ : ℝ) {L : ℝ} (hL : 0 < L)
    {n : ℕ} {ψ : Sector g n} (hψ : g.normalized (cube d L) ψ) :
    μ * n - g.energy v ψ ≤ g.pressure v μ * (L + R)^d := by
  have h := (ground_regular hT hR stable copies).2 μ
  rw [h]
  have hle : g.tot v μ L / (L + R)^d ≤ sSup (separatedDensities (g.tot v μ) d R) :=
    le_csSup (bounded_densities hT hR stable μ) ⟨L, hL, rfl⟩
  exact (pure_le_sup (bounded_ground hT stable μ L hL) hψ).trans
    ((div_le_iff₀ (by positivity : 0 < (L+R)^d)).mp hle)

end QuantumVDW
