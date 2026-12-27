-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.NormalProfile
public import RoundDrops.Small

/-!
# Comparing the open-cube and whole-space energies

Both Jacobian factors are retained in the double integral. Restriction
to the cube discards only nonnegative terms.
-/

@[expose] public section
open MeasureTheory Filter Set Topology QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d} {s : ℝ}

theorem expand_integral (hs : 0 < s) (f : Pt d → ℝ≥0∞) :
    (∫⁻ x, f x) = ENNReal.ofReal (s^d) * ∫⁻ x, f (s • x) := by
  rw [scale_lintegral hs, ← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hs d).le,
    mul_inv_cancel₀ (pow_pos hs d).ne', ENNReal.ofReal_one, one_mul]

theorem expand_pair (hs : 0 < s) (f : Pt d → Pt d → ℝ≥0∞) :
    (∫⁻ x, ∫⁻ y, f x y) =
      ENNReal.ofReal (s^d) * (ENNReal.ofReal (s^d) * ∫⁻ x, ∫⁻ y, f (s • x) (s • y)) := by
  rw [expand_integral hs (fun x => ∫⁻ y, f x y)]
  simp_rw [expand_integral hs (f := f (s • _))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem whole_energy (hM : M.Conditions) (hs : 0 < s) {w : Pt d → ℝ} (hw : M.admissible w) :
    M.interfaceData.energy univ s (M.encode ∘ w) * ENNReal.ofReal ((s^d)^exponent d) =
      M.functional (rescale s⁻¹ w) := by
  have hmul : ENNReal.ofReal s * ENNReal.ofReal ((s^d)^exponent d) = ENNReal.ofReal (s^d) := by
    rw [← ENNReal.ofReal_mul hs.le,scaled_power M.gas.dim hs,mul_div_cancel₀ _ hs.ne']
  have hpot (x) := W_encoded hM (hw.2.1 x)
  unfold Interface.energy functional
  rw [Measure.restrict_univ, add_mul]
  congr 1
  · rw [expand_integral hs (fun x => (M.W (rescale s⁻¹ w x)).toENNReal)]
    simp only [Function.comp_apply,hpot,rescale,inv_smul_smul₀ hs.ne']
    rw [mul_right_comm,hmul]
  · rw [expand_pair hs (fun x y => ENNReal.ofReal
        (M.J (x-y)*(rescale s⁻¹ w x-rescale s⁻¹ w y)^2))]
    simp only [Function.comp_apply,encode_interaction hM,rescale,
      inv_smul_smul₀ hs.ne',smul_sub,div_eq_mul_inv]
    rw [mul_right_comm _ (4:ℝ≥0∞)⁻¹, mul_right_comm _ (∫⁻ _, ∫⁻ _, _),
      mul_right_comm (ENNReal.ofReal s),hmul]
    ac_rfl

theorem restricted_energy (hM : M.Conditions) (hs : 0 < s) {w : Pt d → ℝ}
    (hw : M.admissible w) (U : Set (Pt d)) :
    M.interfaceData.energy U s (M.encode ∘ w) ≤ M.rescaledEnergy s w := by
  have hp : 0 < ENNReal.ofReal ((s^d)^exponent d) := by positivity
  rw [rescaledEnergy,← whole_energy hM hs hw, ENNReal.mul_div_cancel_right hp.ne'
    ENNReal.ofReal_ne_top]
  unfold Interface.energy
  rw [Measure.restrict_univ]
  refine add_le_add (mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le)
    (ENNReal.div_le_div_right (mul_le_mul_of_nonneg_left ?_ bot_le) _)
  exact (setLIntegral_le_lintegral U _).trans (lintegral_mono fun _ =>
    setLIntegral_le_lintegral U _)

end RoundDrops.Model
