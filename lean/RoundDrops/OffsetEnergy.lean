-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Layer

/-!
# Energy under a perturbed translation
-/

@[expose] public section
open MeasureTheory Filter Topology Set QuantumVDW RoundDrops.Published
open scoped ENNReal Pointwise
noncomputable section
namespace RoundDrops
variable {d : ℕ} {M : Model d}

private theorem sq_sub_le {ρ x y u : ℝ}
    (hx : x ∈ Icc 0 ρ) (hy : y ∈ Icc 0 ρ) (hu : u ∈ Icc 0 ρ) :
    (x - y) ^ 2 ≤ (x - u) ^ 2 + 2 * ρ * |y - u| := by
  rcases le_total y u with hyu | huy
  · rw [abs_of_nonpos (sub_nonpos.mpr hyu)]
    have h1 : 0 ≤ (u - y) * (2 * (ρ - x) + u + y) :=
      mul_nonneg (sub_nonneg.mpr hyu) (by linarith [hx.2, hu.1, hy.1])
    linarith [show (x - u) ^ 2 + 2 * ρ * -(y - u) - (x - y) ^ 2 =
      (u - y) * (2 * (ρ - x) + u + y) by ring]
  · rw [abs_of_nonneg (sub_nonneg.mpr huy)]
    have h1 : 0 ≤ (y - u) * (2 * x + (ρ - y) + (ρ - u)) :=
      mul_nonneg (sub_nonneg.mpr huy) (by linarith [hx.1, hy.2, hu.2])
    linarith [show (x - u) ^ 2 + 2 * ρ * (y - u) - (x - y) ^ 2 =
      (y - u) * (2 * x + (ρ - y) + (ρ - u)) by ring]

private theorem kernel_pointwise (hM : M.Conditions) {e : Pt d} {g : ℝ → ℝ}
    (hg : M.profile g) {B : Pt d → ℝ} (s : ℝ) (z : Pt d) :
    ENNReal.ofReal (M.J z * (g s - g (s - B z)) ^ 2) ≤
      ENNReal.ofReal (M.J z * (g s - g (s - z ⬝ᵥ e)) ^ 2) +
        ENNReal.ofReal (2 * M.ρ * M.J z) *
          ENNReal.ofReal |g (s - B z) - g (s - z ⬝ᵥ e)| := by
  have hsq := sq_sub_le (hg.2.1 s) (hg.2.1 (s - B z)) (hg.2.1 (s - z ⬝ᵥ e))
  have hmul := mul_le_mul_of_nonneg_left hsq (Model.J_nonneg hM z)
  have hrew :
      M.J z * ((g s - g (s - z ⬝ᵥ e)) ^ 2 + 2 * M.ρ * |g (s - B z) - g (s - z ⬝ᵥ e)|) =
        M.J z * (g s - g (s - z ⬝ᵥ e)) ^ 2 +
          (2 * M.ρ * M.J z) * |g (s - B z) - g (s - z ⬝ᵥ e)| := by
    ring
  rw [hrew] at hmul
  calc ENNReal.ofReal (M.J z * (g s - g (s - B z)) ^ 2)
      ≤ ENNReal.ofReal (M.J z * (g s - g (s - z ⬝ᵥ e)) ^ 2 +
          (2 * M.ρ * M.J z) * |g (s - B z) - g (s - z ⬝ᵥ e)|) :=
        ENNReal.ofReal_le_ofReal hmul
    _ ≤ ENNReal.ofReal (M.J z * (g s - g (s - z ⬝ᵥ e)) ^ 2) +
          ENNReal.ofReal ((2 * M.ρ * M.J z) * |g (s - B z) - g (s - z ⬝ᵥ e)|) :=
        ENNReal.ofReal_add_le
    _ = ENNReal.ofReal (M.J z * (g s - g (s - z ⬝ᵥ e)) ^ 2) +
          ENNReal.ofReal (2 * M.ρ * M.J z) *
            ENNReal.ofReal |g (s - B z) - g (s - z ⬝ᵥ e)| := by
        rw [ENNReal.ofReal_mul' (abs_nonneg (g (s - B z) - g (s - z ⬝ᵥ e)))]

private theorem measurable_dot_right (e : Pt d) : Measurable (fun z : Pt d => z ⬝ᵥ e) := by
  have hc : Continuous (fun z : Pt d => z ⬝ᵥ e) :=
    Continuous.dotProduct (continuous_id : Continuous fun z : Pt d => z) continuous_const
  exact hc.measurable

private theorem measurable_interaction_kernel (M : Model d) {g : ℝ → ℝ} (hg : Measurable g)
    {F : Pt d → ℝ} (hF : Measurable F) :
    Measurable (Function.uncurry fun (s : ℝ) (z : Pt d) =>
      ENNReal.ofReal (M.J z * (g s - g (s - F z)) ^ 2)) := by
  have hp1 : Measurable (fun p : ℝ × Pt d => p.1) := measurable_fst
  have hp2 : Measurable (fun p : ℝ × Pt d => p.2) := measurable_snd
  have hJ : Measurable (fun p : ℝ × Pt d => M.J p.2) := (Model.J_meas M).comp hp2
  have hg1 : Measurable (fun p : ℝ × Pt d => g p.1) := hg.comp hp1
  have hg2 : Measurable (fun p : ℝ × Pt d => g (p.1 - F p.2)) := hg.comp (hp1.sub (hF.comp hp2))
  exact ENNReal.measurable_ofReal.comp (hJ.mul ((hg1.sub hg2).pow_const (2 : ℕ)))

private theorem lintegral_div_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ≥0∞) : (∫⁻ x, f x / 4 ∂μ) = (∫⁻ x, f x ∂μ) / 4 := by
  have h40 : (4 : ℝ≥0∞) ≠ 0 := by
    intro h
    have h' : (4 : ℝ≥0∞).toReal = (0 : ℝ≥0∞).toReal := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofNat, ENNReal.toReal_zero] at h'
    norm_num at h'
  have h4 : (4 : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr h40
  simp_rw [div_eq_mul_inv]
  exact lintegral_mul_const' (4 : ℝ≥0∞)⁻¹ f h4

private theorem shift_diff (M : Model d) {g : ℝ → ℝ}
    (shift : ∀ t : ℝ, (∫⁻ s : ℝ, ENNReal.ofReal |g s - g (s + t)|) =
      ENNReal.ofReal (M.ρ * |t|))
    (u v : ℝ) :
    (∫⁻ s : ℝ, ENNReal.ofReal |g (s - u) - g (s - v)|) =
      ENNReal.ofReal (M.ρ * |u - v|) := by
  calc (∫⁻ s : ℝ, ENNReal.ofReal |g (s - u) - g (s - v)|)
      = ∫⁻ s : ℝ, ENNReal.ofReal |g (s - u) - g ((s - u) + (u - v))| :=
        lintegral_congr fun s => by rw [show s - v = (s - u) + (u - v) by ring]
    _ = ∫⁻ s : ℝ, ENNReal.ofReal |g s - g (s + (u - v))| :=
        lintegral_sub_right_eq_self (μ := volume)
          (fun s : ℝ => ENNReal.ofReal |g s - g (s + (u - v))|) u
    _ = ENNReal.ofReal (M.ρ * |u - v|) := shift (u - v)

private theorem error_integral_le (hM : M.Conditions) {e : Pt d}
    {g : ℝ → ℝ} (hg : M.profile g)
    (shift : ∀ t : ℝ, (∫⁻ s : ℝ, ENNReal.ofReal |g s - g (s + t)|) =
      ENNReal.ofReal (M.ρ * |t|))
    {a : ℝ} {B : Pt d → ℝ} (hb : Measurable B)
    (close : ∀ z, |B z - z ⬝ᵥ e| ≤ a) :
    (∫⁻ s : ℝ, ∫⁻ z : Pt d,
      ENNReal.ofReal (2 * M.ρ * M.J z) * ENNReal.ofReal |g (s - B z) - g (s - z ⬝ᵥ e)|) ≤
      ENNReal.ofReal (2 * M.α * M.ρ ^ 2 * a) := by
  have hp1 : Measurable (fun p : ℝ × Pt d => p.1) := measurable_fst
  have hp2 : Measurable (fun p : ℝ × Pt d => p.2) := measurable_snd
  have hdot : Measurable (fun z : Pt d => z ⬝ᵥ e) := measurable_dot_right e
  have habs : Measurable (fun x : ℝ => |x|) :=
    (continuous_abs : Continuous fun x : ℝ => |x|).measurable
  have h1 : Measurable (fun p : ℝ × Pt d => ENNReal.ofReal (2 * M.ρ * M.J p.2)) :=
    ENNReal.measurable_ofReal.comp (((Model.J_meas M).comp hp2).const_mul (2 * M.ρ))
  have hga : Measurable (fun p : ℝ × Pt d => g (p.1 - B p.2)) :=
    hg.1.comp (hp1.sub (hb.comp hp2))
  have hgb : Measurable (fun p : ℝ × Pt d => g (p.1 - p.2 ⬝ᵥ e)) :=
    hg.1.comp (hp1.sub (hdot.comp hp2))
  have h2 : Measurable (fun p : ℝ × Pt d =>
      ENNReal.ofReal |g (p.1 - B p.2) - g (p.1 - p.2 ⬝ᵥ e)|) :=
    ENNReal.measurable_ofReal.comp (habs.comp (hga.sub hgb))
  have hE : Measurable (Function.uncurry fun (s : ℝ) (z : Pt d) =>
      ENNReal.ofReal (2 * M.ρ * M.J z) *
        ENNReal.ofReal |g (s - B z) - g (s - z ⬝ᵥ e)|) :=
    h1.mul h2
  have hstep : ∀ z : Pt d,
      (∫⁻ s : ℝ, ENNReal.ofReal (2 * M.ρ * M.J z) *
        ENNReal.ofReal |g (s - B z) - g (s - z ⬝ᵥ e)|) ≤
        ENNReal.ofReal (2 * M.ρ ^ 2 * a) * ENNReal.ofReal (M.J z) := by
    intro z
    have hle : (2 * M.ρ * M.J z) * (M.ρ * |B z - z ⬝ᵥ e|) ≤
        (2 * M.ρ ^ 2 * a) * M.J z := by
      have h0 : 0 ≤ 2 * M.ρ * M.J z :=
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM.positive.le) (Model.J_nonneg hM z)
      have h1' : M.ρ * |B z - z ⬝ᵥ e| ≤ M.ρ * a :=
        mul_le_mul_of_nonneg_left (close z) hM.positive.le
      calc (2 * M.ρ * M.J z) * (M.ρ * |B z - z ⬝ᵥ e|)
          ≤ (2 * M.ρ * M.J z) * (M.ρ * a) := mul_le_mul_of_nonneg_left h1' h0
        _ = (2 * M.ρ ^ 2 * a) * M.J z := by ring
    calc (∫⁻ s : ℝ, ENNReal.ofReal (2 * M.ρ * M.J z) *
            ENNReal.ofReal |g (s - B z) - g (s - z ⬝ᵥ e)|)
        = ENNReal.ofReal (2 * M.ρ * M.J z) *
            ∫⁻ s : ℝ, ENNReal.ofReal |g (s - B z) - g (s - z ⬝ᵥ e)| :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (2 * M.ρ * M.J z) * ENNReal.ofReal (M.ρ * |B z - z ⬝ᵥ e|) := by
          rw [shift_diff M shift (B z) (z ⬝ᵥ e)]
      _ = ENNReal.ofReal ((2 * M.ρ * M.J z) * (M.ρ * |B z - z ⬝ᵥ e|)) :=
          (ENNReal.ofReal_mul' (p := 2 * M.ρ * M.J z)
            (mul_nonneg hM.positive.le (abs_nonneg (B z - z ⬝ᵥ e)))).symm
      _ ≤ ENNReal.ofReal ((2 * M.ρ ^ 2 * a) * M.J z) :=
          ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal (2 * M.ρ ^ 2 * a) * ENNReal.ofReal (M.J z) :=
          ENNReal.ofReal_mul' (Model.J_nonneg hM z)
  calc (∫⁻ s : ℝ, ∫⁻ z : Pt d, ENNReal.ofReal (2 * M.ρ * M.J z) *
          ENNReal.ofReal |g (s - B z) - g (s - z ⬝ᵥ e)|)
      = ∫⁻ z : Pt d, ∫⁻ s : ℝ, ENNReal.ofReal (2 * M.ρ * M.J z) *
          ENNReal.ofReal |g (s - B z) - g (s - z ⬝ᵥ e)| := by
        refine lintegral_lintegral_swap ?_
        exact hE.aemeasurable
    _ ≤ ∫⁻ z : Pt d, ENNReal.ofReal (2 * M.ρ ^ 2 * a) * ENNReal.ofReal (M.J z) :=
        lintegral_mono hstep
    _ = ENNReal.ofReal (2 * M.ρ ^ 2 * a) * ∫⁻ z : Pt d, ENNReal.ofReal (M.J z) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (2 * M.ρ ^ 2 * a) * ENNReal.ofReal M.α := by
        rw [Model.J_mass hM]
    _ = ENNReal.ofReal ((2 * M.ρ ^ 2 * a) * M.α) :=
        (ENNReal.ofReal_mul' (p := 2 * M.ρ ^ 2 * a) hM.strength.le).symm
    _ = ENNReal.ofReal (2 * M.α * M.ρ ^ 2 * a) :=
        congrArg ENNReal.ofReal (by ring)

theorem offset_energy (hM : M.Conditions) {e : Pt d} (he : eucl e = 1)
    {g : ℝ → ℝ} (hg : M.profile g)
    (shift : ∀ t : ℝ, (∫⁻ s : ℝ, ENNReal.ofReal |g s-g (s+t)|) =
      ENNReal.ofReal (M.ρ*|t|))
    {a : ℝ} (ha : 0 ≤ a) {B : Pt d → ℝ} (hb : Measurable B)
    (close : ∀ z, |B z - z ⬝ᵥ e| ≤ a) :
    (∫⁻ s : ℝ, (M.W (g s)).toENNReal +
      (∫⁻ z, ENNReal.ofReal (M.J z * (g s - g (s-B z))^2)) / 4) ≤
      M.profileEnergy e g + ENNReal.ofReal (M.α*M.ρ^2*a) := by
  have _ := he
  have hdot : Measurable (fun z : Pt d => z ⬝ᵥ e) := measurable_dot_right e
  have hKB : Measurable (Function.uncurry fun (s : ℝ) (z : Pt d) =>
      ENNReal.ofReal (M.J z * (g s - g (s - B z)) ^ 2)) :=
    measurable_interaction_kernel M hg.1 hb
  have hKdot : Measurable (Function.uncurry fun (s : ℝ) (z : Pt d) =>
      ENNReal.ofReal (M.J z * (g s - g (s - z ⬝ᵥ e)) ^ 2)) :=
    measurable_interaction_kernel M hg.1 hdot
  have hmeasB0 : Measurable (fun s : ℝ =>
      ∫⁻ z : Pt d, ENNReal.ofReal (M.J z * (g s - g (s - B z)) ^ 2)) := by
    refine Measurable.lintegral_prod_right ?_
    exact hKB
  have hmeasB : Measurable (fun s : ℝ =>
      (∫⁻ z : Pt d, ENNReal.ofReal (M.J z * (g s - g (s - B z)) ^ 2)) / 4) :=
    hmeasB0.div_const (4 : ℝ≥0∞)
  have hmeasRef : Measurable (fun s : ℝ =>
      ∫⁻ z : Pt d, ENNReal.ofReal (M.J z * (g s - g (s - z ⬝ᵥ e)) ^ 2)) := by
    refine Measurable.lintegral_prod_right ?_
    exact hKdot
  have hinter :
      (∫⁻ s : ℝ, ∫⁻ z : Pt d, ENNReal.ofReal (M.J z * (g s - g (s - B z)) ^ 2)) ≤
        (∫⁻ s : ℝ, ∫⁻ z : Pt d, ENNReal.ofReal (M.J z * (g s - g (s - z ⬝ᵥ e)) ^ 2)) +
          ENNReal.ofReal (2 * M.α * M.ρ ^ 2 * a) := by
    have hinner : ∀ s : ℝ,
        (∫⁻ z : Pt d, ENNReal.ofReal (M.J z * (g s - g (s - B z)) ^ 2)) ≤
          (∫⁻ z : Pt d, ENNReal.ofReal (M.J z * (g s - g (s - z ⬝ᵥ e)) ^ 2)) +
            ∫⁻ z : Pt d, ENNReal.ofReal (2 * M.ρ * M.J z) *
              ENNReal.ofReal |g (s - B z) - g (s - z ⬝ᵥ e)| := by
      intro s
      have hslice : Measurable (fun z : Pt d =>
          ENNReal.ofReal (M.J z * (g s - g (s - z ⬝ᵥ e)) ^ 2)) :=
        hKdot.of_uncurry_left
      calc (∫⁻ z : Pt d, ENNReal.ofReal (M.J z * (g s - g (s - B z)) ^ 2))
          ≤ ∫⁻ z : Pt d,
              (ENNReal.ofReal (M.J z * (g s - g (s - z ⬝ᵥ e)) ^ 2) +
                ENNReal.ofReal (2 * M.ρ * M.J z) *
                  ENNReal.ofReal |g (s - B z) - g (s - z ⬝ᵥ e)|) :=
            lintegral_mono fun z => kernel_pointwise hM hg s z
        _ = (∫⁻ z : Pt d, ENNReal.ofReal (M.J z * (g s - g (s - z ⬝ᵥ e)) ^ 2)) +
              ∫⁻ z : Pt d, ENNReal.ofReal (2 * M.ρ * M.J z) *
                ENNReal.ofReal |g (s - B z) - g (s - z ⬝ᵥ e)| :=
            lintegral_add_left hslice _
    calc (∫⁻ s : ℝ, ∫⁻ z : Pt d, ENNReal.ofReal (M.J z * (g s - g (s - B z)) ^ 2))
        ≤ ∫⁻ s : ℝ,
            ((∫⁻ z : Pt d, ENNReal.ofReal (M.J z * (g s - g (s - z ⬝ᵥ e)) ^ 2)) +
              ∫⁻ z : Pt d, ENNReal.ofReal (2 * M.ρ * M.J z) *
                ENNReal.ofReal |g (s - B z) - g (s - z ⬝ᵥ e)|) :=
          lintegral_mono hinner
      _ = (∫⁻ s : ℝ, ∫⁻ z : Pt d, ENNReal.ofReal (M.J z * (g s - g (s - z ⬝ᵥ e)) ^ 2)) +
            ∫⁻ s : ℝ, ∫⁻ z : Pt d, ENNReal.ofReal (2 * M.ρ * M.J z) *
              ENNReal.ofReal |g (s - B z) - g (s - z ⬝ᵥ e)| :=
          lintegral_add_left hmeasRef _
      _ ≤ (∫⁻ s : ℝ, ∫⁻ z : Pt d, ENNReal.ofReal (M.J z * (g s - g (s - z ⬝ᵥ e)) ^ 2)) +
            ENNReal.ofReal (2 * M.α * M.ρ ^ 2 * a) :=
          add_le_add (le_refl (_ : ℝ≥0∞)) (error_integral_le hM hg shift hb close)
  have hdiv :
      (∫⁻ s : ℝ, ∫⁻ z : Pt d, ENNReal.ofReal (M.J z * (g s - g (s - B z)) ^ 2)) / 4 ≤
        (∫⁻ s : ℝ, ∫⁻ z : Pt d, ENNReal.ofReal (M.J z * (g s - g (s - z ⬝ᵥ e)) ^ 2)) / 4 +
          ENNReal.ofReal (M.α * M.ρ ^ 2 * a) := by
    have herr : ENNReal.ofReal (2 * M.α * M.ρ ^ 2 * a) / 4 ≤
        ENNReal.ofReal (M.α * M.ρ ^ 2 * a) := by
      have h4 : ENNReal.ofReal (2 * M.α * M.ρ ^ 2 * a / 4) =
          ENNReal.ofReal (2 * M.α * M.ρ ^ 2 * a) / 4 := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4), ENNReal.ofReal_ofNat]
      rw [← h4]
      refine ENNReal.ofReal_le_ofReal ?_
      have hprod : 0 ≤ M.α * M.ρ ^ 2 * a :=
        mul_nonneg (mul_nonneg hM.strength.le (sq_nonneg M.ρ)) ha
      rw [show 2 * M.α * M.ρ ^ 2 * a / 4 = (M.α * M.ρ ^ 2 * a) / 2 by ring]
      linarith
    calc (∫⁻ s : ℝ, ∫⁻ z : Pt d, ENNReal.ofReal (M.J z * (g s - g (s - B z)) ^ 2)) / 4
        ≤ ((∫⁻ s : ℝ, ∫⁻ z : Pt d, ENNReal.ofReal (M.J z * (g s - g (s - z ⬝ᵥ e)) ^ 2)) +
            ENNReal.ofReal (2 * M.α * M.ρ ^ 2 * a)) / 4 :=
          ENNReal.div_le_div_right hinter 4
      _ = (∫⁻ s : ℝ, ∫⁻ z : Pt d, ENNReal.ofReal (M.J z * (g s - g (s - z ⬝ᵥ e)) ^ 2)) / 4 +
            ENNReal.ofReal (2 * M.α * M.ρ ^ 2 * a) / 4 := ENNReal.add_div
      _ ≤ (∫⁻ s : ℝ, ∫⁻ z : Pt d, ENNReal.ofReal (M.J z * (g s - g (s - z ⬝ᵥ e)) ^ 2)) / 4 +
            ENNReal.ofReal (M.α * M.ρ ^ 2 * a) := add_le_add (le_refl (_ : ℝ≥0∞)) herr
  calc (∫⁻ s : ℝ, (M.W (g s)).toENNReal +
          (∫⁻ z, ENNReal.ofReal (M.J z * (g s - g (s - B z)) ^ 2)) / 4)
      = (∫⁻ s : ℝ, (M.W (g s)).toENNReal) +
          ∫⁻ s : ℝ, (∫⁻ z, ENNReal.ofReal (M.J z * (g s - g (s - B z)) ^ 2)) / 4 :=
        lintegral_add_right _ hmeasB
    _ = (∫⁻ s : ℝ, (M.W (g s)).toENNReal) +
          (∫⁻ s : ℝ, ∫⁻ z, ENNReal.ofReal (M.J z * (g s - g (s - B z)) ^ 2)) / 4 := by
        rw [lintegral_div_four]
    _ ≤ (∫⁻ s : ℝ, (M.W (g s)).toENNReal) +
          ((∫⁻ s : ℝ, ∫⁻ z, ENNReal.ofReal (M.J z * (g s - g (s - z ⬝ᵥ e)) ^ 2)) / 4 +
            ENNReal.ofReal (M.α * M.ρ ^ 2 * a)) :=
        add_le_add (le_refl (_ : ℝ≥0∞)) hdiv
    _ = M.profileEnergy e g + ENNReal.ofReal (M.α * M.ρ ^ 2 * a) := by
        rw [Model.profileEnergy, add_assoc]

end RoundDrops
