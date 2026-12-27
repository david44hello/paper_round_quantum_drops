-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.LargeBox

/-!
# The range and particle-number thresholds in the comparison

The small-excess condition is imposed per particle, so the threshold
for the scaled particle number is chosen after the grid parameters.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

/-- The remaining finite-box construction. The bound L is fixed before
the moment tolerance t. The collar tolerance b and mesh ceiling δ₀ are
chosen before the inverse range and the excess threshold. -/
def BoxConstruction (M : Model d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/8 → ∃ L > 0, ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∀ b : ℝ, 0 < b → ∀ δ₀ : ℝ, 0 < δ₀ → ∃ δ > 0, δ ≤ δ₀ ∧ ∃ g > 0, ∃ r > 0,
      ∀ γ : ℝ, 0 < γ → γ ≤ g → ∀ n : ℕ, 1 ≤ n → ∀ R : ℝ, 0 < R → ∀ ψ : Sector M.gas n,
      M.gas.normalized {x | ∀ i, |x i| < R} ψ →
      M.gas.energy (M.gas.potential M.α γ) ψ - M.bulk γ * n ≤ r*n →
      ∃ X : M.Boxes ψ γ δ ε (γ^d * (M.gas.energy (M.gas.potential M.α γ) ψ - M.bulk γ * n)),
        ∀ᶠ ν in atTop, (X.A ν).Density b t L

theorem surface_to_volume (hd : 2 ≤ d) {C r γ : ℝ}
    (hc : 0 < C) (hr : 0 < r) (hg : 0 < γ) {n : ℕ}
    (hn : Large d ((C/r)^d) γ n) :
    C * scale (exponent d) γ n ≤ r*n := by
  have hd₀ : 0 < d := by omega
  have hq := pow_pos hg d
  have hv : (C/r)^d ≤ γ^d*n := ((div_le_iff₀ hq).mp hn).trans_eq (mul_comm _ _)
  have hvol := (pow_pos (div_pos hc hr) d).trans_le hv
  have he : ((C/r)^d)^((d:ℝ)⁻¹) = C/r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hc hr).le,
      mul_inv_cancel₀ (by positivity), Real.rpow_one]
  have hroot := Real.rpow_le_rpow (pow_pos (div_pos hc hr) d).le hv
    (show 0 ≤ (d:ℝ)⁻¹ by positivity)
  rw [he, div_le_iff₀ hr] at hroot
  apply le_of_mul_le_mul_left _ hq
  rw [mul_left_comm (γ^d), scale_identity hd hg]
  refine (mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hvol.le (exponent d))).trans_eq ?_
  rw [mul_right_comm, ← Real.rpow_add hvol]
  have hd' : (0:ℝ) < d := by exact_mod_cast hd₀
  rw [show (d:ℝ)⁻¹ + exponent d = 1 by unfold exponent; field_simp; ring, Real.rpow_one]
  ring

theorem grid_of_boxes (hM : M.Conditions) (coarse : Published.Coarse M)
    (boxes : M.BoxConstruction) : M.GridComparison := by
  intro a ha ha' δ₀ hδ
  let ε := a/8
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1/8 := by unfold ε; linarith
  obtain ⟨L, hl, build⟩ := boxes ε he he'
  let t := min 1 (a/(28*L))
  have ht : 0 < t := lt_min one_pos (by positivity)
  have ht' : t ≤ 1 := min_le_left _ _
  have htL := (le_div_iff₀ (show 0 < 28*L by positivity)).mp
    (show t ≤ a/(28*L) from min_le_right _ _)
  obtain ⟨δ, hd, hd', g, hg, r, hr, build'⟩ := build t ht ht' (a/4) (by positivity) δ₀ hδ
  obtain ⟨c, hc, C, hC, g', hg', est⟩ := coarse
  have hv := pow_pos (div_pos (show 0 < C+1 by positivity) hr) d
  refine ⟨δ, hd, hd', min g g', lt_min hg hg', _, hv, ?_⟩
  intro γ hγ hs n hn R hR ψ hp hE
  have hn0 := (div_pos hv (pow_pos hγ d)).trans_le hn
  have hn' : 1 ≤ n := Nat.succ_le_of_lt (by exact_mod_cast hn0)
  obtain ⟨lo, hi⟩ := est γ hγ (le_min_iff.mp hs).2 n hn'
  let s := M.gas.energy (M.gas.potential M.α γ) ψ - M.bulk γ * n
  have sp : 0 < scale (exponent d) γ n := by unfold scale; positivity
  have hpos : 0 < s := by
    obtain ⟨_, _, hf⟩ := Packing.finiteRange_potential M.gas M.α hγ
    have hle : M.E γ n ≤ M.gas.energy (M.gas.potential M.α γ) ψ := bottom_le_energy hf hp
    exact ((mul_pos hc (lt_min hn0 sp)).trans_le lo).trans_le (sub_le_sub hle le_rfl)
  have hsmall : s ≤ r*n := by
    have hpow := surface_to_volume M.gas.dim (show 0 < C+1 by positivity) hr hγ hn
    have hu := hi.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
    unfold s
    linarith
  obtain ⟨X, hdens⟩ := build' γ hγ (le_min_iff.mp hs).1 n hn' R hR ψ hp hsmall
  exact X.select hM hγ (mul_pos (pow_pos hγ d) hpos) he he'
    (by unfold ε; linarith) ht ht' (by linarith) hdens

end RoundDrops.Model
