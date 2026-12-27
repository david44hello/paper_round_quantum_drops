-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Model

/-! # The effective density interval of the pressure dual -/

@[expose] public section

open MeasureTheory Set Filter Topology
namespace QuantumVDW

lemma le_dual (p : ℝ → ℝ) (ρ μ : ℝ) : ((μ * ρ - p μ : ℝ) : EReal) ≤ dual p ρ :=
  le_iSup (fun μ : ℝ => ((μ * ρ - p μ : ℝ) : EReal)) μ

lemma dual_ne_bot (p : ℝ → ℝ) (ρ : ℝ) : dual p ρ ≠ ⊥ :=
  ((EReal.bot_lt_coe _).trans_le (le_dual p ρ 0)).ne'

lemma dual_convex (p : ℝ → ℝ) : ConvexFn (dual p) := by
  intro x y s t hs ht hst
  refine iSup_le fun μ => ?_
  have e : μ * (s * x + t * y) - p μ = s * (μ * x - p μ) + t * (μ * y - p μ) := by
    linear_combination (p μ) * hst
  rw [e, EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_dual p x μ) (by exact_mod_cast hs))
    (mul_le_mul_of_nonneg_left (le_dual p y μ) (by exact_mod_cast ht))

lemma dual_lsc (p : ℝ → ℝ) : LowerSemicontinuous (dual p) := by
  refine lowerSemicontinuous_iSup fun μ => Continuous.lowerSemicontinuous ?_
  exact continuous_coe_real_ereal.comp (by fun_prop)

/-- Growth of pressure at large positive chemical potential and a vacuum
limit at the negative end imply the required convex free energy properties. -/
theorem dual_admissible {p : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hp : ∀ x, 0 ≤ p x) (hm : Monotone p)
    (hzero : ∀ ε > 0, ∃ x, p x < ε)
    (hu : ∃ B : ℝ, ∀ μ ≥ 0, p μ ≤ μ * R + B)
    (hl : ∀ ρ < R, ∃ ρ' > ρ, ∃ c : ℝ, ∀ μ : ℝ, μ * ρ' - c ≤ p μ) :
    Admissible (dual p) R := by
  refine ⟨hR, ?_, dual_ne_bot p, dual_convex p, dual_lsc p, ?_, ?_, ?_⟩
  · refine le_antisymm (iSup_le fun μ => ?_) ?_
    · rw [mul_zero, zero_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact neg_nonpos.mpr (hp μ)
    · by_contra! he
      have hfin := he.trans EReal.zero_lt_top
      let z := (dual p 0).toReal
      have hz : (z : EReal) = dual p 0 := EReal.coe_toReal hfin.ne (dual_ne_bot p 0)
      have hz0 : z < 0 := by
        rw [← EReal.coe_lt_coe_iff, EReal.coe_zero, hz]
        exact he
      obtain ⟨x, hx⟩ := hzero (-z) (neg_pos.mpr hz0)
      have h := le_dual p 0 x
      rw [← hz, EReal.coe_le_coe_iff] at h
      linarith
  · intro ρ hρ
    rw [EReal.eq_top_iff_forall_lt]
    intro y
    let z := |y| + p 0 + 1
    have hz : 0 < z := by unfold z; linarith [abs_nonneg y, hp 0]
    refine lt_of_lt_of_le ?_ (le_dual p ρ (z / ρ))
    rw [div_mul_cancel₀ _ hρ.ne, EReal.coe_lt_coe_iff]
    have h := hm (div_nonpos_of_nonneg_of_nonpos hz.le hρ.le)
    unfold z at *
    linarith [le_abs_self y]
  · intro ρ hρ
    obtain ⟨B, hB⟩ := hu
    rw [EReal.eq_top_iff_forall_lt]
    intro y
    let z := |y| + |B| + 1
    have hpos : 0 < ρ - R := sub_pos.mpr hρ
    let μ := z / (ρ - R)
    have hμ : 0 < μ := by unfold μ z; positivity
    refine lt_of_lt_of_le ?_ (le_dual p ρ μ)
    rw [EReal.coe_lt_coe_iff]
    have he : μ * (ρ - R) = z := div_mul_cancel₀ _ hpos.ne'
    unfold z at he
    linarith [le_abs_self y, le_abs_self B, hB μ hμ.le]
  · intro ρ hρ0 hρ
    obtain ⟨ρ', hρ', c, hc⟩ := hl ρ hρ
    refine lt_of_le_of_lt (iSup_le fun μ => ?_) (EReal.coe_lt_top (max c 0))
    rw [EReal.coe_le_coe_iff]
    rcases le_total 0 μ with h | h
    · refine le_trans ?_ (le_max_left _ _)
      nlinarith [hc μ]
    · refine le_trans ?_ (le_max_right _ _)
      nlinarith [hp μ]

end QuantumVDW
