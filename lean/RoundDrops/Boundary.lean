-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Average

/-!
# Uniform control of the boundary under translations

For a fixed loss of volume, all shifts in the averaging window preserve
a common inner body once the dilation is large enough.
-/

@[expose] public section

open MeasureTheory Set Filter Topology QuantumVDW RoundDrops.Published
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

theorem drop_iff_dot (hM : M.Conditions) (ab : Profiles M) {V : ℝ} (hv : 0 < V)
    (z x : Pt d) :
    x ∈ M.drop V z ↔ ∀ e : Pt d, eucl e = 1 →
      (x-z) ⬝ᵥ e < M.dilation V * homogeneous M e := by
  have ht := dilation_pos hM ab hv
  change x ∈ (fun y => z + M.dilation V • y) '' M.wulff ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩ e he
    rw [add_sub_cancel_left, smul_dotProduct, smul_eq_mul]
    exact mul_lt_mul_of_pos_left ((wulff_iff ab _).mp hy e he) ht
  · intro h
    refine ⟨(M.dilation V)⁻¹ • (x-z), (wulff_iff ab _).mpr ?_, ?_⟩
    · intro e he
      rw [smul_dotProduct, smul_eq_mul, inv_mul_lt_iff₀ ht]
      exact h e he
    · dsimp only
      rw [smul_inv_smul₀ ht.ne', add_sub_cancel]

theorem interior_uniform (hM : M.Conditions) (ab : Profiles M)
    {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (hr' : r < 1) :
    ∃ V₀ > 0, ∀ V : ℝ, V₀ ≤ V → ∀ z : Pt d, ∀ w ∈ window d h,
      M.drop (r*V) z ⊆ M.drop V (z+w) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by have := M.gas.dim; omega)
  obtain ⟨a, ha, low⟩ := ab.positive
  have hlo (e : Pt d) (he : eucl e = 1) : a ≤ homogeneous M e := by
    obtain ⟨_, _, _, h₁, h₂⟩ := ab.optimum e he
    rw [homogeneous_unit he]
    have hi := ENNReal.toReal_mono ((h₁ ▸ h₂ : M.tension e < ∞).ne) (low e he)
    rwa [ENNReal.toReal_ofReal ha.le] at hi
  have hvol := volume_pos (tension_bounds ab)
  have hlim : Tendsto M.dilation atTop atTop := by
    have hg := (tendsto_rpow_atTop (inv_pos.mpr hd)).comp
      (tendsto_id.atTop_div_const hM.positive)
    exact hg.atTop_mul_const (Real.rpow_pos_of_pos hvol _)
  let c := r ^ (d:ℝ)⁻¹
  have hc : c < 1 := Real.rpow_lt_one hr.le hr' (inv_pos.mpr hd)
  have hl := hlim.atTop_mul_const (mul_pos (sub_pos.mpr hc) ha)
  obtain ⟨V₀, hv₀⟩ := eventually_atTop.1 (hl.eventually (eventually_ge_atTop ((d:ℝ)*h)))
  refine ⟨max 1 V₀, one_pos.trans_le (le_max_left _ _), ?_⟩
  intro V hV z w hw
  obtain ⟨hv₁, hv⟩ := max_le_iff.mp hV
  have hvp := one_pos.trans_le hv₁
  have hdv := dilation_pos hM ab hvp
  have eq : M.dilation (r*V) = c * M.dilation V := by
    unfold dilation
    rw [mul_div_assoc, Real.mul_rpow hr.le (div_pos hvp hM.positive).le, mul_assoc]
  intro x hx
  refine (drop_iff_dot hM ab hvp _ _).mpr fun e he => ?_
  have h₁ := (drop_iff_dot hM ab (mul_pos hr hvp) _ _).mp hx e he
  rw [eq] at h₁
  have h₂ : (-w) ⬝ᵥ e ≤ (d:ℝ)*h :=
    (dot_le_length (-w) e he).trans ((eucl_neg w).le.trans (window_bound hh hw))
  have h₃ : (d:ℝ)*h ≤ M.dilation V * ((1-c)*a) := hv₀ V hv
  have h₄ := mul_le_mul_of_nonneg_left (hlo e he) (mul_pos hdv (sub_pos.mpr hc)).le
  rw [show x-(z+w) = (x-z) + (-w) by abel, add_dotProduct]
  linarith

private theorem cost_of_inclusion (hM : M.Conditions) (ab : Profiles M) (v : Pt d → ℝ)
    {U V : ℝ} (hu : 0 < U) (hv : 0 < V) (z y : Pt d) (sub : M.drop U z ⊆ M.drop V y) :
    M.error v V y ≤ M.error v U z + ENNReal.ofReal (V-U) := by
  let S := M.drop V y \ M.drop U z
  have h₁ := (drop_open hM ab hu z).measurableSet
  have h₂ := (drop_open hM ab hv y).measurableSet
  have hs : MeasurableSet S := h₂.diff h₁
  let f : Pt d → ℝ≥0∞ := S.indicator (fun _ => ENNReal.ofReal M.ρ)
  have hf : Measurable f := measurable_const.indicator hs
  have htop : volume (M.drop U z) ≠ ∞ := by rw [drop_volume hM ab hu]; finiteness
  have he : (∫⁻ x, f x) = ENNReal.ofReal (V-U) := by
    unfold f S
    rw [lintegral_indicator hs, setLIntegral_const, measure_sdiff sub h₁.nullMeasurableSet htop,
      drop_volume hM ab hv, drop_volume hM ab hu, ← ENNReal.ofReal_sub _ (div_pos hu hM.positive).le,
      ← ENNReal.ofReal_mul hM.positive.le, ← sub_div, mul_div_cancel₀ _ hM.positive.ne']
  unfold error
  rw [← he, ← lintegral_add_right _ hf]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ M.drop U z
  · simp [hx, sub hx]
  by_cases hx' : x ∈ M.drop V y
  · have hsx : x ∈ S := ⟨hx', hx⟩
    simp only [f, indicator_of_mem hsx, indicator_of_mem hx', indicator_of_notMem hx, sub_zero]
    exact (ENNReal.ofReal_le_ofReal (show |v x - M.ρ| ≤ |v x| + M.ρ by
      simpa [abs_of_pos hM.positive] using abs_sub (v x) M.ρ)).trans ENNReal.ofReal_add_le
  · simp [hx, hx']

theorem average_stability (hM : M.Conditions) (ab : Profiles M) : M.AverageStability := by
  intro h hh a ha
  let ε := min (a/2) (1/2)
  have he : 0 < ε := lt_min (by positivity) (by norm_num)
  have he1 : ε ≤ 1/2 := min_le_right _ _
  have hea : ε ≤ a/2 := min_le_left _ _
  let r := 1-ε
  have hr : 0 < r := by unfold r; linarith
  have hr' : r < 1 := sub_lt_self _ he
  obtain ⟨V₀, hv₀, inner⟩ := interior_uniform hM ab hh hr hr'
  refine ⟨V₀, hv₀, ?_⟩
  intro V hV v hval z
  have hv := hv₀.trans_le hV
  have hu := mul_pos hr hv
  have hm := (drop_open hM ab hv z).measurableSet
  apply average_bound hh hval.1 hval.2.2 (measurable_const.indicator hm)
  intro w hw
  have heq : discrepancy (fun y => v (y+w)) ((M.drop V z).indicator (fun _ => M.ρ)) =
      M.error v V (z+w) := by
    unfold discrepancy error
    rw [← lintegral_add_right_eq_self (fun x =>
      ENNReal.ofReal |v x - (M.drop V (z+w)).indicator (fun _ => M.ρ) x|) w]
    apply lintegral_congr
    intro x
    have hmem : x+w ∈ M.drop V (z+w) ↔ x ∈ M.drop V z := by
      rw [drop_iff_dot hM ab hv, drop_iff_dot hM ab hv, add_sub_add_right_eq_sub]
    by_cases hx : x ∈ M.drop V z
    · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx]
    · rw [indicator_of_notMem (mt hmem.mp hx), indicator_of_notMem hx]
  rw [heq]
  refine (cost_of_inclusion hM ab v hu hv z (z+w) (inner V hV z w hw)).trans ?_
  have hle : r*V ≤ V := mul_le_of_le_one_left hv.le hr'.le
  refine (add_le_add_left (resize hM ab v hv hu z) _).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hle), add_assoc,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hle) (sub_nonneg.mpr hle)]
  exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by unfold r; nlinarith))

end RoundDrops.Model
