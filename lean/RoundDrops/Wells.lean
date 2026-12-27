-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Pieces

/-!
# The two wells

At zero temperature the short interaction has nonnegative reference
energy. The negative chemical potential therefore gives a linear estimate
at zero. Near either well the assumed quadratic estimate controls the
square of the distance to the nearer phase.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

theorem unperturbed_nonneg (hM : M.Conditions) (n : ℕ) : 0 ≤ M.gas.bottom M.gas.φ n := by
  obtain ⟨ψ, hψ⟩ := line_trial (strict_trials M.gas) n
  refine le_csInf ⟨_, ψ, hψ, rfl⟩ ?_
  rintro _ ⟨χ, hχ, rfl⟩
  apply add_nonneg (mul_nonneg M.gas.kinetic_pos.le (Packing.kinetic_nonneg _))
  apply Finset.sum_nonneg
  intro σ _
  apply integral_nonneg_of_ae
  filter_upwards [hχ.2.1 σ] with x hx
  by_cases hz : χ.val σ x = 0
  · simp [hz]
  refine mul_nonneg ?_ (sq_nonneg _)
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split
  · next hij => exact hM.short _ ((hx hz).1 i j hij.ne)
  · exact le_rfl

theorem reference_nonneg (hM : M.Conditions) (t : ℝ) : 0 ≤ M.gas.reference t := by
  have hp : M.gas.p 0 1 0 = 0 := by
    apply (vacuum_edge (strict_trials M.gas) hM.ground 0 one_pos 0).mpr
    intro n
    have heq : M.gas.potential 0 1 = M.gas.φ := by ext; simp [Gas.potential]
    rw [Gas.E, heq, zero_mul]
    exact unperturbed_nonneg hM n
  have h0 : M.gas.pressure M.gas.φ 0 = 0 := by
    have heq : M.gas.potential 0 1 = M.gas.φ := by ext; simp [Gas.potential]
    rwa [Gas.p, heq] at hp
  unfold Gas.reference dual
  simpa [h0] using le_iSup (fun μ : ℝ =>
    ((μ*t - M.gas.pressure M.gas.φ μ : ℝ) : EReal)) 0

theorem real_lower {x : ℝ} {y : EReal} (h : (x : EReal) ≤ y) :
    ENNReal.ofReal x ≤ y.toENNReal := by
  have he := EReal.toENNReal_le_toENNReal h
  rwa [EReal.toENNReal_of_ne_top (EReal.coe_ne_top x), EReal.toReal_coe] at he

def wellDist (ρ t : ℝ) := min t |t - ρ| ^ 2

theorem well_lower (hM : M.Conditions) :
    ∃ c > 0, ∀ t ∈ Icc 0 M.ρ,
      ENNReal.ofReal (c * wellDist M.ρ t) ≤ (M.W t).toENNReal := by
  obtain ⟨c, hc, h⟩ := hM.lower
  exact ⟨c, hc, fun t ht => real_lower (h t ⟨ht.1, ht.2.trans hM.packed⟩)⟩

theorem low_linear (hM : M.Conditions) :
    ∃ k > 0, ∀ t ∈ Icc 0 (M.ρ/2), ENNReal.ofReal (k*t) ≤ (M.W t).toENNReal := by
  obtain ⟨c, hc, h⟩ := hM.lower
  have hα := hM.strength
  have hneg := neg_pos.mpr hM.negative
  let k := min (-M.μ/2) (c*(-M.μ/M.α))
  refine ⟨k, lt_min (by positivity) (by positivity), ?_⟩
  intro t ht
  have h0 := ht.1
  have hρ := hM.positive
  have h1 : t ≤ M.ρ := by linarith [ht.2]
  apply real_lower
  rcases le_total t (-M.μ/M.α) with hs | hs
  · have h₁ : k*t ≤ -M.μ/2*t := mul_le_mul_of_nonneg_right (min_le_left _ _) h0
    refine le_trans ?_ (EReal.sub_le_sub (reference_nonneg hM t)
      (le_refl ((M.α / 2 * t^2 + M.μ * t : ℝ) : EReal)))
    rw [← EReal.coe_zero, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    nlinarith [mul_le_mul_of_nonneg_right ((le_div_iff₀ hα).mp hs) h0]
  · refine le_trans ?_ (h t ⟨h0, h1.trans hM.packed⟩)
    rw [EReal.coe_le_coe_iff, abs_of_nonpos (sub_nonpos.mpr h1),
      min_eq_left (by linarith [ht.2] : t ≤ -(t-M.ρ))]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) h0).trans
      (by
        rw [mul_assoc, sq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs h0) hc.le)

def phase (ρ t : ℝ) : ℝ := if ρ/2 < t then 1 else 0

theorem phase_measurable (ρ : ℝ) : Measurable (phase ρ) :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem phase_nonneg (ρ t : ℝ) : 0 ≤ phase ρ t := by unfold phase; split <;> norm_num

theorem phase_le {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) :
    phase ρ t ≤ 2/ρ * t := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
  unfold phase
  split <;> linarith

theorem jump_bound {x y ρ : ℝ} (hx : x ∈ Icc 0 ρ) (hy : y ∈ Icc 0 ρ) :
    ρ^2 * |phase ρ x - phase ρ y| ≤ 3 * ((x-y)^2 + wellDist ρ x + wellDist ρ y) := by
  unfold wellDist phase
  rw [abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_nonpos (sub_nonpos.mpr hy.2)]
  split_ifs with a b b
  · simp; positivity
  · rw [min_eq_right (by linarith : -(x-ρ) ≤ x), min_eq_left (by linarith : y ≤ -(y-ρ))]
    norm_num
    nlinarith [sq_nonneg ((x-y) - (ρ-x)), sq_nonneg ((x-y) - y), sq_nonneg ((ρ-x) - y)]
  · rw [min_eq_left (by linarith : x ≤ -(x-ρ)), min_eq_right (by linarith : -(y-ρ) ≤ y)]
    norm_num
    nlinarith [sq_nonneg ((y-x) - (ρ-y)), sq_nonneg ((y-x) - x), sq_nonneg ((ρ-y) - x)]
  · simp; positivity

end RoundDrops.Model
