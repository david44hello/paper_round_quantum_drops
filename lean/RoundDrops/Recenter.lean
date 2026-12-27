-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.Central

/-!
# Reducing a translation modulo whole blocks

The count record uses the block containing the translation as its
origin. The two lemmas below pass from arbitrary periodic images
to proximity statements in the chart.
-/

@[expose] public section
open Set QuantumVDW
noncomputable section
namespace RoundDrops

variable {B : Type} {d n : ℕ} {δ γ t : ℝ} {C : Chart d B}

theorem recenter_bound (hg : 0 < γ) (hd : 0 < δ) (v : Pt d) :
    ‖γ • recenter γ δ v‖ ≤ δ := by
  apply (pi_norm_le_iff_of_nonneg hd.le).mpr
  intro a
  rw [Pi.smul_apply, smul_eq_mul, recenter, mul_div_cancel₀ _ hg.ne',Real.norm_eq_abs,abs_le]
  have hl := (le_div_iff₀ hd).mp (Int.floor_le (v a/δ))
  have hu := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (v a/δ))
  constructor <;> linarith

theorem Chart.imageMember.opened {i : B} {x : Pt d} (h : C.imageMember δ i x)
    (hd : 0 < δ) (hx : ‖x‖ ≤ t) (hw : t+(2+δ) ≤ δ*(3*C.w)) :
    x ∈ tile δ (C.loc i) := by
  intro a _
  obtain ⟨z,h₁,h₂⟩ := h a
  have hv := (norm_le_pi_norm x a).trans hx
  rw [Real.norm_eq_abs, abs_le] at hv
  have hb : |(C.loc i a:ℝ)| ≤ 8*C.w := by exact_mod_cast C.valid i a
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  have hp : 0 < δ*(16*C.w+1) := by positivity
  have hn := mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) C.w)
  have hz : z = 0 := by
    rcases lt_trichotomy z 0 with hneg|h0|hpos
    · have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      exfalso
      linarith [mul_le_mul_of_nonneg_left hz' hp.le,mul_le_mul_of_nonneg_left hl hd.le]
    · exact h0
    · have hz' : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
      exfalso
      linarith [mul_le_mul_of_nonneg_left hz' hp.le,mul_le_mul_of_nonneg_left hu hd.le]
  subst z
  simp only [Int.cast_zero, mul_zero, add_zero] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem Chart.smoothing_near {i : B} (hd : 0 < δ) (f : Pt d → ℝ)
    (support : ∀ x, x ∉ univ.pi (fun _ => Icc (-2:ℝ) 2) → f x = 0)
    (x : Position d n) (z : Fin n → Fin d → ℤ)
    (h : 0 < γ^d * ∑ k, f (C.testVector δ i (x k) (z k))) :
    ∃ k, C.nearby δ (2+δ) i (x k) := by
  have hne : ∃ k, f (C.testVector δ i (x k) (z k)) ≠ 0 := by
    by_contra! he
    simp [he] at h
  obtain ⟨k,hk⟩ := hne
  have hmem : C.testVector δ i (x k) (z k) ∈ univ.pi (fun _ => Icc (-2:ℝ) 2) :=
    by_contra fun hh => hk (support _ hh)
  refine ⟨k,fun a => ⟨-z k a,?_⟩⟩
  obtain ⟨hl,hu⟩ := hmem a (mem_univ _)
  simp only [testVector] at hl hu
  rw [Int.cast_neg,abs_le]
  constructor <;> linarith

end RoundDrops
