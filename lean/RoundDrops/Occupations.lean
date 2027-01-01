-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.Trials
public import RoundDrops.States

/-!
# Trial states with a variable particle number

Disintegrate with respect to the particle number. Only sectors of
positive probability affect any estimate.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
noncomputable section
namespace RoundDrops.Model

variable {d n : ℕ} {M : Model d} {γ : ℝ}

theorem State.energy_lower (S : M.State n) (hγ : 0 < γ) {t : ℝ}
    (h : S.hasEnergy γ t) : M.E γ n ≤ t := by
  obtain ⟨_, _, hv⟩ := Packing.finiteRange_potential M.gas M.α hγ
  have h₁ := S.trace.mul_right (M.E γ n)
  rw [one_mul] at h₁
  exact hasSum_le (fun i =>
    mul_le_mul_of_nonneg_left (bottom_le_energy hv (S.unit i)) (S.nonneg i)) h₁ h

namespace Occupation
variable (T : M.Occupation γ)

def meanCount := ∫ n : ℕ, (n:ℝ) ∂T.P
def energy (μ : ℝ) := ∫ n, T.value n - μ*n ∂T.P

theorem energy_shift (μ ν : ℝ) :
    T.energy ν = T.energy μ + (μ-ν)*T.meanCount := by
  unfold energy meanCount
  rw [integral_sub T.finiteEnergy (T.finiteCount.const_mul ν),
    integral_sub T.finiteEnergy (T.finiteCount.const_mul μ),
    integral_const_mul, integral_const_mul]
  ring

theorem lower (hM : M.Conditions) (hγ : 0 < γ) (μ : ℝ) :
    Integrable (M.scaledCost γ) T.P ∧ (∫ n, M.scaledCost γ n ∂T.P) ≤
      γ^d * (T.energy μ + (μ-M.bulk γ) * T.meanCount) := by
  have hi : Integrable (fun n => T.value n - M.bulk γ*n) T.P :=
    T.finiteEnergy.sub (T.finiteCount.const_mul _)
  have hlo (n) : 0 ≤ M.excess γ n := sub_nonneg.mpr ((bulk_limit hM hγ).2 n)
  have hup : ∀ᵐ n ∂T.P, M.excess γ n ≤ T.value n - M.bulk γ*n := by
    filter_upwards [T.realized] with n hn
    obtain ⟨S, hS⟩ := hn
    exact sub_le_sub (S.energy_lower hγ hS) le_rfl
  have he : Integrable (M.excess γ) T.P := by
    refine hi.mono' (measurable_of_countable _).aestronglyMeasurable ?_
    filter_upwards [hup] with n hn
    rw [Real.norm_of_nonneg (hlo n)]
    exact hn
  refine ⟨he.const_mul _, ?_⟩
  unfold scaledCost
  rw [integral_const_mul, ← T.energy_shift μ (M.bulk γ)]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae he hi hup) (pow_pos hγ d).le

theorem count_error {V V' r : ℝ}
    (h : (∫ n : ℕ, |γ^d*n - V'| ∂T.P) ≤ r)
    (h' : |V'-V| ≤ r) :
    Integrable (fun n : ℕ => |γ^d*n-V|) T.P ∧
      (∫ n : ℕ, |γ^d*n-V| ∂T.P) ≤ 2*r := by
  have hi (x : ℝ) : Integrable (fun n : ℕ => |γ^d*n-x|) T.P :=
    ((T.finiteCount.const_mul _).sub (integrable_const _)).abs
  refine ⟨hi V, ?_⟩
  have hle (n : ℕ) : |γ^d*n-V| ≤ |γ^d*n-V'| + |V'-V| := abs_sub_le _ _ _
  have hm := integral_mono (hi V) ((hi V').add (integrable_const _)) hle
  simp only [Pi.add_apply] at hm
  rw [integral_add (hi V') (integrable_const _), integral_const, probReal_univ, one_smul] at hm
  linarith

end Occupation
end RoundDrops.Model
