-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Wells

/-!
# Displacements and the two phases

The L¹ cost of a displacement n h is at most n times the cost of h.
Averaging this inequality against the original kernel avoids differentiating
the profile or imposing compact support.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

def changeCost (f : Pt d → ℝ) (h : Pt d) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal |f x - f (x+h)|

def oscillation (M : Model d) (f : Pt d → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ h, ENNReal.ofReal (M.J h) * changeCost f ((n:ℝ) • h)

theorem chain (f : Pt d → ℝ) (hf : Measurable f) (h : Pt d) (n : ℕ) :
    changeCost f ((n:ℝ) • h) ≤ (n : ℝ≥0∞) * changeCost f h := by
  induction n with
  | zero => simp [changeCost]
  | succ n ih =>
    let u := (n:ℝ) • h
    have hm : Measurable (fun x => ENNReal.ofReal |f x - f (x+u)|) :=
      (hf.sub (hf.comp (measurable_id.add_const u))).abs.ennreal_ofReal
    have he : changeCost f (u+h) ≤ changeCost f u + changeCost f h := by
      unfold changeCost
      rw [← lintegral_add_right_eq_self (fun x => ENNReal.ofReal |f x - f (x+h)|) u,
        ← lintegral_add_left hm]
      apply lintegral_mono
      intro x
      simp only [← add_assoc]
      exact (ENNReal.ofReal_le_ofReal (abs_sub_le _ (f (x+u)) _)).trans ENNReal.ofReal_add_le
    rw [Nat.cast_succ, add_smul, one_smul, Nat.cast_succ, add_mul, one_mul]
    exact he.trans (add_le_add ih le_rfl)

theorem oscillation_chain (M : Model d) (f : Pt d → ℝ) (hf : Measurable f) (n : ℕ) :
    M.oscillation f n ≤ n * M.oscillation f 1 := by
  unfold oscillation
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro h
  simp only [Nat.cast_one, one_smul]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (chain _ hf h n) (by positivity)

theorem J_meas (M : Model d) : Measurable M.J :=
  measurable_const.mul M.gas.long.measurable

theorem J_nonneg (hM : M.Conditions) (h : Pt d) : 0 ≤ M.J h :=
  mul_nonneg hM.strength.le (M.gas.long.nonneg h)

theorem J_mass (hM : M.Conditions) : (∫⁻ h, ENNReal.ofReal (M.J h)) = ENNReal.ofReal M.α := by
  have hi : Integrable M.gas.J := by
    by_contra hn
    exact one_ne_zero (M.gas.unit_mass.symm.trans (integral_undef hn))
  have hj : Integrable M.J := hi.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hj (.of_forall (J_nonneg hM))]
  simp [J, integral_const_mul, M.gas.unit_mass]

theorem oscillation_swap (M : Model d) (f : Pt d → ℝ) (hf : Measurable f) (n : ℕ) :
    M.oscillation f n = ∫⁻ x, ∫⁻ h, ENNReal.ofReal (M.J h) *
      ENNReal.ofReal |f x - f (x + (n:ℝ) • h)| := by
  let g := fun h x : Pt d => ENNReal.ofReal (M.J h) *
    ENNReal.ofReal |f x - f (x + (n:ℝ) • h)|
  have mg : Measurable (Function.uncurry g) :=
    (M.J_meas.comp measurable_fst).ennreal_ofReal.mul
      ((hf.comp measurable_snd).sub
        (hf.comp (measurable_snd.add (measurable_fst.const_smul (n:ℝ))))).abs.ennreal_ofReal
  rw [← lintegral_lintegral_swap mg.aemeasurable]
  exact lintegral_congr fun h =>
    (lintegral_const_mul' _ (fun x => ENNReal.ofReal |f x - f (x + (n:ℝ) • h)|)
      ENNReal.ofReal_ne_top).symm

theorem phase_meas {v : Pt d → ℝ} (hv : M.admissible v) :
    Measurable (fun x => phase M.ρ (v x)) := (phase_measurable _).comp hv.1

theorem phase_volume (hM : M.Conditions) {v : Pt d → ℝ} (hv : M.admissible v) :
    (∫⁻ x, ENNReal.ofReal (phase M.ρ (v x))) ≤ ENNReal.ofReal (2/M.ρ * ∫ x, v x) := by
  have hρ := hM.positive
  have hvn (x) := (hv.2.1 x).1
  rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hv.2.2
    (.of_forall hvn), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun x => by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (phase_le hρ (hvn x))

end RoundDrops.Model
