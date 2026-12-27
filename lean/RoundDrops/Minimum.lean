-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Reference

/-!
# Equivalence with the minimizing chemical potential

The isolated positive zero and the separation condition imply the
minimum over every positive density with finite reference energy.
-/

@[expose] public section
open QuantumVDW Set
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

def specific (M : Model d) (x : ℝ) := M.a x / x - M.α/2*x

def physical (M : Model d) : Set ℝ :=
  {x | 0 < x ∧ M.gas.reference x < ⊤}

theorem dense_physical (hM : M.Conditions) : M.ρ ∈ M.physical := by
  refine ⟨hM.positive, ?_⟩
  rw [← a_eq hM (right_mem_Icc.mpr hM.positive.le)]
  exact EReal.coe_lt_top _

theorem specific_identity {x : ℝ} (hx : 0 < x) :
    x * (M.specific x - M.μ) = M.price x := by
  unfold specific price
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hx.ne']
  ring

theorem specific_dense (hM : M.Conditions) : M.specific M.ρ = M.μ := by
  have hh := specific_identity (M := M) hM.positive
  rw [price_dense hM] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hM.positive.ne')

theorem specific_strict (hM : M.Conditions) {x : ℝ} (hx : x ∈ M.physical) (ne : x ≠ M.ρ) :
    M.μ < M.specific x := by
  have ha := ground_reference M.gas hM.ground
  have hcp : x ≤ closePacking d := by
    by_contra! h
    exact hx.2.ne (ha.top_right x h)
  have he : M.W x = (M.price x : EReal) := by
    unfold W price a
    rw [EReal.coe_sub, EReal.coe_toReal hx.2.ne (ha.ne_bot x)]
  obtain ⟨c, hc, lower⟩ := hM.lower
  have hh := lower x ⟨hx.1.le,hcp⟩
  rw [he, EReal.coe_le_coe_iff, ← specific_identity hx.1] at hh
  have hpos := mul_pos hc (sq_pos_of_pos (lt_min hx.1 (abs_pos.mpr (sub_ne_zero.mpr ne))))
  exact sub_pos.mp (pos_of_mul_pos_right (hpos.trans_le hh) hx.1.le)

theorem chemical_minimum (hM : M.Conditions) :
    IsLeast (M.specific '' M.physical) M.μ ∧
    ∀ x ∈ M.physical, M.specific x = M.μ ↔ x = M.ρ := by
  refine ⟨⟨⟨M.ρ, dense_physical hM, specific_dense hM⟩, ?_⟩, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rcases eq_or_ne x M.ρ with rfl | h
    · exact (specific_dense hM).symm.le
    · exact (specific_strict hM hx h).le
  · intro x hx
    exact ⟨fun he => by_contra fun ne => (specific_strict hM hx ne).ne he.symm,
      fun he => he.symm ▸ specific_dense hM⟩

theorem strong_attraction (hM : M.Conditions) :
    M.gas.reference M.ρ < ((M.α/2*M.ρ^2 : ℝ) : EReal) := by
  rw [← a_eq hM (right_mem_Icc.mpr hM.positive.le), EReal.coe_lt_coe_iff]
  have h := price_dense hM
  unfold price at h
  linarith [mul_neg_of_neg_of_pos hM.negative hM.positive]

end RoundDrops.Model
