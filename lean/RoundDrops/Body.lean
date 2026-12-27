-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Wulff
public import RoundDrops.Inputs.Tension

/-!
# Geometry of translated Wulff bodies

Compactness of the Euclidean sphere converts the profile hypotheses into
uniform bounds. Volumes are computed with product Lebesgue measure.
-/

@[expose] public section

open MeasureTheory Set QuantumVDW RoundDrops.Published
open scoped ENNReal Pointwise
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

private theorem sphere_compact (d : ℕ) : IsCompact {e : Pt d | eucl e = 1} := by
  refine (isCompact_closedBall (0 : Pt d) 1).of_isClosed_subset
    (isClosed_eq continuous_eucl continuous_const) ?_
  intro e he
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_eucl e).trans_eq he

theorem homogeneous_unit {e : Pt d} (h : eucl e = 1) :
    homogeneous M e = (M.tension e).toReal := by simp [homogeneous, h]

theorem tension_bounds (ab : Profiles M) : M.TensionBounds := by
  obtain ⟨a, ha, h⟩ := ab.positive
  have hc : Continuous (homogeneous M) :=
    continuousOn_univ.mp (ab.convex.continuousOn isOpen_univ)
  obtain ⟨b, hb⟩ := (sphere_compact d).bddAbove_image hc.continuousOn
  refine ⟨a, ha, max 1 b, one_pos.trans_le (le_max_left _ _), fun e he => ⟨h e he, ?_⟩⟩
  obtain ⟨_, _, _, heq, hf⟩ := ab.optimum e he
  have hb' : homogeneous M e ≤ b := hb (mem_image_of_mem _ he)
  rw [homogeneous_unit he] at hb'
  have hfin : M.tension e ≠ ∞ := (heq ▸ hf : M.tension e < ∞).ne
  exact (ENNReal.ofReal_toReal hfin).symm.le.trans
    (ENNReal.ofReal_le_ofReal (hb'.trans (le_max_right _ _)))

theorem wulff_iff (ab : Profiles M) (x : Pt d) :
    x ∈ M.wulff ↔ ∀ e : Pt d, eucl e = 1 → x ⬝ᵥ e < homogeneous M e := by
  obtain ⟨a, ha, h⟩ := ab.positive
  unfold wulff
  simp only [mem_ofPred_eq]
  refine forall_congr' fun e => forall_congr' fun he => ?_
  obtain ⟨_, _, _, heq, hf⟩ := ab.optimum e he
  have hn : M.tension e ≠ ∞ := (heq ▸ hf : M.tension e < ∞).ne
  have hp := ENNReal.toReal_pos (((ENNReal.ofReal_pos.mpr ha).trans_le (h e he)).ne') hn
  rw [homogeneous_unit he, ← ENNReal.ofReal_lt_ofReal_iff hp, ENNReal.ofReal_toReal hn]

theorem wulff_open (ab : Profiles M) : IsOpen M.wulff := by
  have hc : Continuous (homogeneous M) :=
    continuousOn_univ.mp (ab.convex.continuousOn isOpen_univ)
  let G : Set (Pt d × Pt d) := {p | p.1 ⬝ᵥ p.2 < homogeneous M p.2}
  have hG : IsOpen G :=
    isOpen_lt (continuous_fst.dotProduct continuous_snd) (hc.comp continuous_snd)
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have hsub : ({x} : Set (Pt d)) ×ˢ {e | eucl e = 1} ⊆ G := by
    rintro ⟨y,e⟩ ⟨hy, he⟩
    obtain rfl : y = x := hy
    exact (wulff_iff ab _).mp hx e he
  obtain ⟨U, V, hu, _, hxU, heV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton (sphere_compact d) hG hsub
  exact ⟨U, fun y hy => (wulff_iff ab _).mpr (fun e he =>
    hUV (show (y,e) ∈ U ×ˢ V from ⟨hy, heV he⟩)), hu, hxU rfl⟩

theorem wulff_contract {x : Pt d} (hx : x ∈ M.wulff)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : u • x ∈ M.wulff := by
  intro e he
  rw [smul_dotProduct, smul_eq_mul, ENNReal.ofReal_mul hu]
  exact (mul_le_of_le_one_left (by positivity) (ENNReal.ofReal_le_one.mpr hu')).trans_lt (hx e he)

def dilation (M : Model d) (V : ℝ) :=
  (V / M.ρ) ^ ((d : ℝ)⁻¹) * volume.real M.wulff ^ (-(d : ℝ)⁻¹)

theorem dilation_pos (hM : M.Conditions) (ab : Profiles M) {V : ℝ} (hv : 0 < V) :
    0 < M.dilation V :=
  mul_pos (Real.rpow_pos_of_pos (div_pos hv hM.positive) _)
    (Real.rpow_pos_of_pos (volume_pos (tension_bounds ab)) _)

theorem drop_preimage (M : Model d) (V : ℝ) (z : Pt d) :
    M.drop V z = (fun x => -z+x) ⁻¹' (M.dilation V • M.wulff) := by
  rw [← image_add_left, ← image_smul, image_image]
  rfl

theorem drop_open (hM : M.Conditions) (ab : Profiles M) {V : ℝ} (hv : 0 < V) (z : Pt d) :
    IsOpen (M.drop V z) := by
  rw [drop_preimage]
  exact ((wulff_open ab).smul₀ (dilation_pos hM ab hv).ne').preimage
    (continuous_const.add continuous_id)

theorem drop_volume (hM : M.Conditions) (ab : Profiles M) {V : ℝ} (hv : 0 < V) (z : Pt d) :
    volume (M.drop V z) = ENNReal.ofReal (V / M.ρ) := by
  have hd : d ≠ 0 := by have := M.gas.dim; omega
  have hvol := volume_pos (tension_bounds ab)
  have htop := (ENNReal.toReal_pos_iff.mp hvol).2.ne
  have hpos := dilation_pos hM ab hv
  have hpow : M.dilation V ^ d = (V / M.ρ) * (volume.real M.wulff)⁻¹ := by
    rw [dilation, mul_pow, Real.rpow_inv_natCast_pow (div_pos hv hM.positive).le hd,
      Real.rpow_neg hvol.le, inv_pow, Real.rpow_inv_natCast_pow hvol.le hd]
  rw [drop_preimage, measure_preimage_add, Measure.addHaar_smul,
    show Module.finrank ℝ (Pt d) = d by simp [Pt],
    abs_of_pos (pow_pos hpos _), ← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul
      (pow_pos hpos _).le, hpow]
  change ENNReal.ofReal (_ * _ * volume.real M.wulff) = _
  rw [mul_assoc, inv_mul_cancel₀ hvol.ne', mul_one]

theorem drop_nested (hM : M.Conditions) (ab : Profiles M)
    {V U : ℝ} (hv : 0 < V) (hvu : V ≤ U) (z : Pt d) :
    M.drop V z ⊆ M.drop U z := by
  have hd := dilation_pos hM ab hv
  have hu := dilation_pos hM ab (hv.trans_le hvu)
  have hle : M.dilation V ≤ M.dilation U := by
    unfold dilation
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (div_pos hv hM.positive).le
        (div_le_div_of_nonneg_right hvu hM.positive.le) (by positivity))
      (Real.rpow_nonneg (volume_pos (tension_bounds ab)).le _)
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨(M.dilation V / M.dilation U) • x,
    wulff_contract hx (div_pos hd hu).le ((div_le_one hu).mpr hle), ?_⟩
  change z + M.dilation U • (M.dilation V / M.dilation U) • x = z + M.dilation V • x
  rw [smul_smul, mul_div_cancel₀ _ hu.ne']

end RoundDrops.Model
