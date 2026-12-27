-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Jump

/-!
# Controlling phase changes by the energy
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

def weighted (M : Model d) (f : Pt d → Pt d → ℝ≥0∞) :=
  ∫⁻ x, ∫⁻ y, ENNReal.ofReal (M.J (x-y)) * f x y

theorem weighted_mono {f g : Pt d → Pt d → ℝ≥0∞} (h : ∀ x y, f x y ≤ g x y) :
    M.weighted f ≤ M.weighted g :=
  lintegral_mono fun x => lintegral_mono fun y =>
    mul_le_mul_of_nonneg_left (h x y) (by positivity)

theorem weighted_add (M : Model d) (f g : Pt d → Pt d → ℝ≥0∞)
    (hg : Measurable (Function.uncurry g)) :
    M.weighted (fun x y => f x y + g x y) = M.weighted f + M.weighted g := by
  have hm : Measurable (Function.uncurry fun x y => ENNReal.ofReal (M.J (x-y)) * g x y) :=
    (M.J_meas.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal.mul hg
  unfold weighted
  rw [← lintegral_add_right _ hm.lintegral_prod_right]
  apply lintegral_congr
  intro x
  simp only [mul_add]
  exact lintegral_add_right _ (hm.comp (measurable_const.prodMk measurable_id))

theorem weighted_const (M : Model d) (a : ℝ≥0∞) (ha : a ≠ ∞)
    (f : Pt d → Pt d → ℝ≥0∞) :
    M.weighted (fun x y => a * f x y) = a * M.weighted f := by
  unfold weighted
  rw [← lintegral_const_mul' _ _ ha]
  apply lintegral_congr
  intro x
  rw [← lintegral_const_mul' _ _ ha]
  exact lintegral_congr fun _ => mul_left_comm _ _ _

theorem weighted_first (hM : M.Conditions) (f : Pt d → ℝ≥0∞) :
    M.weighted (fun x _ => f x) = ENNReal.ofReal M.α * ∫⁻ x, f x := by
  unfold weighted
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  have hh : Measurable (fun y => ENNReal.ofReal (M.J (x-y))) :=
    (M.J_meas.comp (measurable_const.sub measurable_id)).ennreal_ofReal
  rw [lintegral_mul_const _ hh]
  have he : (∫⁻ y, ENNReal.ofReal (M.J (x-y))) = ENNReal.ofReal M.α := by
    rw [← J_mass hM, ← lintegral_add_left_eq_self (fun h => ENNReal.ofReal (M.J h)) x,
      ← lintegral_neg_eq_self (fun y => ENNReal.ofReal (M.J (x+y)))]
    simp [sub_eq_add_neg]
  rw [he]

theorem weighted_second (hM : M.Conditions) (f : Pt d → ℝ≥0∞) (hf : Measurable f) :
    M.weighted (fun _ y => f y) = ENNReal.ofReal M.α * ∫⁻ x, f x := by
  have hm : Measurable (Function.uncurry fun x y => ENNReal.ofReal (M.J (x-y)) * f y) :=
    (M.J_meas.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal.mul (hf.comp measurable_snd)
  rw [← weighted_first hM f]
  unfold weighted
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro x
  have he : M.J (x-y) = M.J (y-x) := by
    unfold J
    rw [← M.gas.long.even (x-y), neg_sub]
  rw [he]

theorem oscillation_one (M : Model d) (f : Pt d → ℝ) (hf : Measurable f) :
    M.oscillation f 1 = M.weighted (fun x y => ENNReal.ofReal |f x - f y|) := by
  rw [oscillation_swap M _ hf]
  unfold weighted
  apply lintegral_congr
  intro x
  rw [← lintegral_add_left_eq_self (fun y => ENNReal.ofReal (M.J (x-y)) *
    ENNReal.ofReal |f x - f y|) x]
  simp [J, M.gas.long.even]

theorem quadratic_le (hM : M.Conditions) (v : Pt d → ℝ) :
    M.weighted (fun x y => ENNReal.ofReal ((v x - v y)^2)) ≤ 4 * M.functional v := by
  have h : M.weighted (fun x y => ENNReal.ofReal ((v x - v y)^2)) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (M.J (x-y) * (v x - v y)^2) := by
    simp only [weighted, ENNReal.ofReal_mul (J_nonneg hM _)]
  rw [h, functional, mul_add, ENNReal.mul_div_cancel (by norm_num) (by finiteness)]
  exact le_add_self

theorem wellDist_le {c : ℝ} (hc : 0 < c)
    (h : ∀ t ∈ Icc 0 M.ρ, ENNReal.ofReal (c * wellDist M.ρ t) ≤ (M.W t).toENNReal)
    {v : Pt d → ℝ} (hv : M.admissible v) :
    (∫⁻ x, ENNReal.ofReal (wellDist M.ρ (v x))) ≤ ENNReal.ofReal c⁻¹ * M.functional v := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_self_add : (∫⁻ x, (M.W (v x)).toENNReal)
    ≤ M.functional v) (by positivity))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h _ (hv.2.1 x)) (by positivity))
  rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel_left₀ hc.ne']

theorem oscillation_bound (hM : M.Conditions) :
    ∃ C > 0, ∀ v : Pt d → ℝ, M.admissible v →
      M.oscillation (fun x => phase M.ρ (v x)) 1 ≤ ENNReal.ofReal C * M.functional v := by
  obtain ⟨c, hc, h⟩ := well_lower hM
  have hρ := hM.positive
  have hα := hM.strength
  refine ⟨3 / M.ρ^2 * (4 + (M.α*c⁻¹ + M.α*c⁻¹)), by positivity, fun v hv => ?_⟩
  let f := fun x y => ENNReal.ofReal ((v x - v y)^2)
  let g := fun x => ENNReal.ofReal (wellDist M.ρ (v x))
  have hg : Measurable g := by unfold g wellDist; have := hv.1; fun_prop
  have hpt (x y : Pt d) :
      ENNReal.ofReal |phase M.ρ (v x) - phase M.ρ (v y)| ≤
      ENNReal.ofReal (3/M.ρ^2) * (f x y + (g x + g y)) := by
    unfold f g
    have hw (x) : 0 ≤ wellDist M.ρ (v x) := sq_nonneg _
    rw [← ENNReal.ofReal_add (hw _) (hw _),
      ← ENNReal.ofReal_add (sq_nonneg _) (add_nonneg (hw _) (hw _)),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith [jump_bound (hv.2.1 x) (hv.2.1 y)]
  rw [oscillation_one M _ (phase_meas hv)]
  refine (weighted_mono hpt).trans ?_
  rw [weighted_const _ _ ENNReal.ofReal_ne_top,
    weighted_add _ f (fun x y => g x + g y)
      ((hg.comp measurable_fst).add (hg.comp measurable_snd)),
    weighted_add _ (fun x _ => g x) (fun _ y => g y) (hg.comp measurable_snd),
    weighted_first hM, weighted_second hM g hg, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul hα.le, mul_assoc, add_mul, add_mul]
  have hgt := mul_le_mul_of_nonneg_left (wellDist_le hc h hv)
    (by positivity : 0 ≤ ENNReal.ofReal M.α)
  rw [← mul_assoc] at hgt
  norm_num
  exact mul_le_mul_of_nonneg_left (add_le_add (quadratic_le hM v) (add_le_add hgt hgt))
    (by positivity)

end RoundDrops.Model
