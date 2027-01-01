-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.GridEnergy

/-!
# Translation of cells to a common bounded cube
-/

@[expose] public section
open MeasureTheory Set QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops.Grid

variable {d n : ℕ} {M : Model d}

theorem diameter (i : Fin n) (j : ℕ) (x y : Pt d) (hx : x ∈ cell 1 i j) (hy : y ∈ cell 1 i j) :
    ‖x-y‖ ≤ (n:ℝ) := by
  have he : index i x = index i y := by
    have ht : tag 1 i x = tag 1 i y := Eq.trans hx (Eq.symm hy)
    simpa only [tag,one_smul] using Encodable.encode_injective ht
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).mpr fun k => ?_
  have hk : interval i (x k) = interval i (y k) := congrFun he k
  have h₁ := limits i (x k)
  have h₂ := limits i (y k)
  rw [hk] at h₁
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

theorem origin (i : Fin n) (j : ℕ) :
    ∃ b : Pt d, ∀ x ∈ cell 1 i j, ‖x-b‖ ≤ (n:ℝ) := by
  by_cases h : (cell 1 (d := d) i j).Nonempty
  · obtain ⟨b, hb⟩ := h
    exact ⟨b, fun x hx => diameter i j x b hx hb⟩
  · exact ⟨0, fun x hx => (h ⟨x,hx⟩).elim⟩

theorem translate_energy (M : Model d) (f : Pt d → ℝ) (b : Pt d) :
    M.functional (fun x => f (x+b)) = M.functional f := by
  have h (x : Pt d) :
      (∫⁻ y, ENNReal.ofReal (M.J (x-y) * (f (x+b) - f (y+b))^2)) =
      (∫⁻ y, ENNReal.ofReal (M.J (x+b-y) * (f (x+b) - f y)^2)) := by
    rw [← lintegral_add_right_eq_self (fun y =>
      ENNReal.ofReal (M.J (x+b-y) * (f (x+b) - f y)^2)) b]
    simp
  unfold Model.functional
  simp_rw [h]
  rw [lintegral_add_right_eq_self (fun x => (M.W (f x)).toENNReal),
    lintegral_add_right_eq_self (fun x =>
      ∫⁻ y, ENNReal.ofReal (M.J (x-y) * (f x - f y)^2))]

def moved (s : ℝ) (v : Pt d → ℝ) (i : Fin n) (j : ℕ) (b : Pt d) : Pt d → ℝ :=
  Model.rescale s (fun x => part 1 v i j (x+b))

theorem move_energy {s : ℝ} (hs : 0 < s) (v : Pt d → ℝ) (i : Fin n) (j : ℕ) (b : Pt d) :
    M.rescaledEnergy s (moved s v i j b) =
      M.functional (part 1 v i j) / ENNReal.ofReal ((s^d)^exponent d) := by
  rw [moved, Model.scale_energy hs, translate_energy]

theorem move_mass (hM : M.Conditions) {s : ℝ} (hs : 0 < s) {v : Pt d → ℝ}
    (hv : Integrable v) (hm : (∫ x, v x) = s^d * M.ρ) (i : Fin n) (b : ℕ → Pt d) :
    HasSum (fun j => M.fraction (moved s v i j (b j))) 1 := by
  have h := ((sum_mass 1 hv i).mul_left (s^d)⁻¹).div_const M.ρ
  rw [hm, inv_mul_cancel_left₀ (pow_pos hs d).ne', div_self hM.positive.ne'] at h
  simp only [Model.fraction, moved, Model.scale_integral hs, integral_add_right_eq_self]
  exact h

theorem move_support {s R : ℝ} (hs : 0 < s) (hn : (n:ℝ) ≤ R*s)
    (v : Pt d → ℝ) (i : Fin n) (j : ℕ) {b : Pt d}
    (hb : ∀ x ∈ cell 1 i j, ‖x-b‖ ≤ (n:ℝ)) : Model.supported R (moved s v i j b) := by
  intro x hx
  have h : s • x + b ∉ cell 1 i j := by
    intro hm
    have hg := (hb _ hm).trans hn
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at hg
    nlinarith
  exact indicator_of_notMem h _

end RoundDrops.Grid
