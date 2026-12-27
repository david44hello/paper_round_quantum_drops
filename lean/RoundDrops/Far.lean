-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.JumpCost

/-!
# The phase cost of a long displacement

At each starting point the distribution of the endpoint has density at
most the kernel bound divided by n^d. Choose n so that this distribution
puts less than half its mass on the high-density phase.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

theorem J_ceiling (hM : M.Conditions) : ∃ B > 0, ∀ x, M.J x ≤ B := by
  obtain ⟨D, hD⟩ := M.gas.long.bounded
  refine ⟨max 1 (M.α*D), one_pos.trans_le (le_max_left _ _), fun x => ?_⟩
  exact (mul_le_mul_of_nonneg_left (hD x) hM.strength.le).trans (le_max_right _ _)

theorem far_endpoint (hM : M.Conditions) {B : ℝ} (hb : 0 < B)
    {v : Pt d → ℝ} (hv : M.admissible v) {n : ℕ} (hn : 0 < (n:ℝ))
    (hsize : 4 * B * M.fraction v ≤ M.α * (n:ℝ)^d) (x : Pt d) :
    (∫⁻ h, ENNReal.ofReal B * ENNReal.ofReal (phase M.ρ (v (x + (n:ℝ) • h)))) ≤
      ENNReal.ofReal (M.α/2) := by
  have hρ := hM.positive
  let f := fun y => ENNReal.ofReal (phase M.ρ (v y))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change ENNReal.ofReal B * (∫⁻ h : Pt d, (fun y => f (x+y)) ((n:ℝ) • h)) ≤ _
  rw [scale_lintegral hn (fun y => f (x+y)), lintegral_add_left_eq_self]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (phase_volume hM hv)
    (by positivity : 0 ≤ ENNReal.ofReal ((n:ℝ)^d)⁻¹)) (by positivity : 0 ≤ ENNReal.ofReal B)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ ((n:ℝ)^d)⁻¹), ← ENNReal.ofReal_mul hb.le]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (4 * B * M.fraction v) / (2 * (n:ℝ)^d) := by unfold fraction; ring
    _ ≤ (M.α * (n:ℝ)^d) / (2 * (n:ℝ)^d) := div_le_div_of_nonneg_right hsize (by positivity)
    _ = _ := by field_simp

theorem far_start (hM : M.Conditions) {B : ℝ} (hb : 0 < B) (hJ : ∀ x, M.J x ≤ B)
    {v : Pt d → ℝ} (hv : M.admissible v) {n : ℕ} (hn : 0 < (n:ℝ))
    (hsize : 4 * B * M.fraction v ≤ M.α * (n:ℝ)^d) (x : Pt d) :
    ENNReal.ofReal (M.α/2) * ENNReal.ofReal (phase M.ρ (v x)) ≤
      ∫⁻ h, ENNReal.ofReal (M.J h) *
        ENNReal.ofReal |phase M.ρ (v x) - phase M.ρ (v (x + (n:ℝ) • h))| := by
  by_cases hx : M.ρ/2 < v x
  · have hp : phase M.ρ (v x) = 1 := ite_eq_left hx
    rw [hp, ENNReal.ofReal_one, mul_one]
    let f := fun h => phase M.ρ (v (x + (n:ℝ) • h))
    have hf : Measurable f := (phase_meas hv).comp
      (measurable_const.add (measurable_id.const_smul (n:ℝ)))
    let F := fun h => ENNReal.ofReal (M.J h) * ENNReal.ofReal |1 - f h|
    let G := fun h => ENNReal.ofReal B * ENNReal.ofReal (f h)
    have hG : Measurable G := measurable_const.mul hf.ennreal_ofReal
    have hpoint (h : Pt d) : ENNReal.ofReal (M.J h) ≤ F h + G h := by
      have hnn : 0 ≤ f h := phase_nonneg _ _
      unfold F G
      rw [← ENNReal.ofReal_mul (J_nonneg hM h), ← ENNReal.ofReal_mul hb.le]
      refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (1-f h)) (J_nonneg hM h),
        mul_le_mul_of_nonneg_right (hJ h) hnn]
    have h : ENNReal.ofReal M.α ≤ (∫⁻ h, F h) + (∫⁻ h, G h) := by
      rw [← lintegral_add_right _ hG, ← J_mass hM]
      exact lintegral_mono hpoint
    apply ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (M.α/2)) ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_add (half_pos hM.strength).le (half_pos hM.strength).le, add_halves]
    exact h.trans (add_le_add le_rfl (far_endpoint hM hb hv hn hsize x))
  · simp [phase, hx]

theorem mass_of_phase (hM : M.Conditions) {B : ℝ} (hb : 0 < B) (hJ : ∀ x, M.J x ≤ B)
    {v : Pt d → ℝ} (hv : M.admissible v) {n : ℕ} (hn : 0 < (n:ℝ))
    (hsize : 4 * B * M.fraction v ≤ M.α * (n:ℝ)^d) :
    ENNReal.ofReal (M.α/2) * (∫⁻ x, ENNReal.ofReal (phase M.ρ (v x))) ≤
      n * M.oscillation (fun x => phase M.ρ (v x)) 1 := by
  refine le_trans ?_ (oscillation_chain _ _ (phase_meas hv) n)
  rw [oscillation_swap _ _ (phase_meas hv),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono (far_start hM hb hJ hv hn hsize)

theorem mass_decomposition (hM : M.Conditions) :
    ∃ k > 0, ∀ v : Pt d → ℝ, M.admissible v →
    ENNReal.ofReal (∫ x, v x) ≤
      ENNReal.ofReal M.ρ * (∫⁻ x, ENNReal.ofReal (phase M.ρ (v x))) +
      ENNReal.ofReal k⁻¹ * M.functional v := by
  obtain ⟨k, hk, low⟩ := low_linear hM
  refine ⟨k, hk, fun v hv => ?_⟩
  have hρ := hM.positive
  have hm := (phase_meas hv).ennreal_ofReal
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_self_add : (∫⁻ x, (M.W (v x)).toENNReal) ≤ M.functional v) (by positivity)))
  rw [ofReal_integral_eq_lintegral_ofReal hv.2.2 (.of_forall fun x => (hv.2.1 x).1),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (show Measurable (fun x => ENNReal.ofReal M.ρ *
        ENNReal.ofReal (phase M.ρ (v x))) from measurable_const.mul hm)]
  apply lintegral_mono
  intro x
  by_cases hx : M.ρ/2 < v x
  · have hp : phase M.ρ (v x) = 1 := ite_eq_left hx
    simp only [hp, ENNReal.ofReal_one, mul_one]
    exact (ENNReal.ofReal_le_ofReal (hv.2.1 x).2).trans le_self_add
  · have h := low (v x) ⟨(hv.2.1 x).1, le_of_not_gt hx⟩
    refine le_trans ?_ le_add_self
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ENNReal.ofReal k⁻¹))
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel_left₀ hk.ne']

end RoundDrops.Model
