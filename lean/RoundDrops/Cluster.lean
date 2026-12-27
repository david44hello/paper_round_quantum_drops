-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Binding
public import RoundDrops.RegistryDefinitions
public import RoundDrops.Definitions
public import RoundDrops.Support.QuantumVDW.Results
public import RoundDrops.Support.QuantumVDW.Spectral

/-!
# One bound cluster

The geometric argument needs only the sharp asymptotic with positive
coefficient. The proof of positivity below uses the coarse bound once.
-/

@[expose] public section

open QuantumVDW Filter Topology
namespace RoundDrops

variable {d : ℕ}

/-- Uniform in both range and particle number, with strict binding
for some particle number larger than one. -/
theorem sharp_binding {E : ℝ → ℕ → ℝ} {μ : ℝ → ℝ} {A : ℝ}
    (hd : 2 ≤ d) (hA : 0 < A) (sharp : Sharp d E μ A)
    (sub : ∀ γ : ℝ, 0 < γ → Subadditive (E γ))
    {η : ℝ} (hη : 0 < η) (hη' : η < 1/2) :
    ∃ c > 0, ∃ γ₀ > 0, ∃ V₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ N : ℕ, Large d V₀ γ N →
        BalancedCost (E γ) (exponent d) γ η c N ∧
        ∃ k : ℕ, (1-η) * N ≤ k ∧ k ≤ N ∧ 1 < k ∧ StrictSplit (E γ) k := by
  obtain ⟨hp, hp'⟩ := exponent_bounds hd
  have ha := half_pos hη
  obtain ⟨ε, hε, b, hb, gap⟩ := power_gap hp hp' ha (by linarith)
  obtain ⟨g, hg, V, hV, est⟩ := sharp ε hε
  let T := max 4 (V / (η/2))
  have hT : 0 < T := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4) (le_max_left _ _)
  refine ⟨b*A, mul_pos hb hA, min g 1, lt_min hg one_pos, T, hT, ?_⟩
  intro γ hγ hsmall N hN
  have hdγ := pow_pos hγ d
  have h₁ : γ ^ d ≤ 1 := pow_le_one₀ hγ.le (le_min_iff.mp hsmall).2
  have h₄ : 4 ≤ (N : ℝ) := calc
    _ ≤ T := le_max_left _ _
    _ ≤ T / γ^d := (le_div_iff₀ hdγ).mpr (mul_le_of_le_one_right hT.le h₁)
    _ ≤ _ := hN
  have hn : 0 < (N : ℝ) := by linarith
  have threshold : V / γ^d ≤ η/2 * N := by
    have hv : V ≤ T * (η/2) := (div_le_iff₀ ha).mp (le_max_right _ _)
    have ht : T ≤ N * γ^d := (div_le_iff₀ hdγ).mp hN
    exact (div_le_iff₀ hdγ).mpr
      (hv.trans ((mul_le_mul_of_nonneg_right ht ha.le).trans_eq (by ring)))
  have h := est γ hγ (le_min_iff.mp hsmall).1
  have hi := (h N (threshold.trans (by nlinarith))).2
  have balanced : BalancedCost (E γ) (exponent d) γ (η/2) (b*A) N := by
    intro k hkl hku
    have hkn : k ≤ N := by
      have : (k : ℝ) ≤ N := by nlinarith
      exact_mod_cast this
    have hrest : η/2 * N ≤ (↑(N-k) : ℝ) := by
      rw [Nat.cast_sub hkn]
      linarith
    exact split_cost hγ hA hn ha hkl hku gap
      (h k (threshold.trans hkl)).1 (h (N-k) (threshold.trans hrest)).1 hi
  refine ⟨fun k hkl hku => balanced k (by nlinarith) (by nlinarith),
    strict_piece (sub γ hγ) hη hη' h₄ ?_⟩
  intro j hj hj'
  have hpos : 0 < b * A * scale (exponent d) γ N := by unfold scale; positivity
  exact sub_pos.mp (hpos.trans_le (balanced j hj hj'))

namespace Model

variable {M : Model d}

/-- In particular the bulk limit used in the statement is well defined. -/
theorem bulk_limit (hM : M.Conditions) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => M.E γ n / n) atTop (𝓝 (M.bulk γ)) ∧
    ∀ n : ℕ, M.bulk γ * n ≤ M.E γ n := by
  obtain ⟨z, hlo, hlim, _⟩ := ground_threshold M.gas hM.ground M.α hγ
  have he : M.bulk γ = z := hlim.limUnder_eq
  rw [he]
  exact ⟨hlim, hlo⟩

theorem coefficient_pos (rough : RoundDrops.Published.Coarse M) (sharp : M.Surface) :
    0 < M.coefficient := by
  obtain ⟨c, hc, _, _, g, hg, lo⟩ := rough
  obtain ⟨r, hr, v, hv, hi⟩ := sharp 1 one_pos
  let γ := min g r
  have hγ : 0 < γ := lt_min hg hr
  obtain ⟨n, hn⟩ := exists_nat_gt (v / γ^d)
  have hn0 : 0 < (n : ℝ) := (div_pos hv (pow_pos hγ d)).trans hn
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (by exact_mod_cast hn0)
  have hs : 0 < scale (exponent d) γ n := by unfold scale; positivity
  have h₁ := (lo γ hγ (min_le_left _ _) n hn1).1
  have h₂ := (hi γ hγ (min_le_right _ _) n hn.le).2
  have hp := (mul_pos hc (lt_min hn0 hs)).trans_le (h₁.trans h₂)
  by_contra! he
  exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) he) hs.le)

/-- Corollary 1.3 from Theorem 1.1, (1.5) and local Rellich compactness.
Both subadditivity and the spectral step are proved for the indicated gas. -/
theorem cluster_of_surface (rough : RoundDrops.Published.Coarse M)
    (rellich : QuantumVDW.Published.Rellich) (sharp : M.Surface) : M.Cluster := by
  intro η hη hη'
  obtain ⟨c, hc, g, hg, V, hV, h⟩ := sharp_binding M.gas.dim (coefficient_pos rough sharp)
    sharp (fun _ hγ => subadditive_energy M.gas M.α hγ) hη hη'
  refine ⟨c, hc, g, hg, V, hV, fun γ hγ hg' N hN => ?_⟩
  obtain ⟨a, k, hk, hkn, hk1, hs⟩ := h γ hγ hg' N hN
  exact ⟨a, k, hk, hkn, hs, spectral_binding M.gas M.α rellich γ hγ k hk1 hs⟩

end Model
end RoundDrops
