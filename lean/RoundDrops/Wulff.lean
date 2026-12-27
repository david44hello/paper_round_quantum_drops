-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Definitions
public import RoundDrops.Support.QuantumVDW.PackingCount
public import RoundDrops.Support.QuantumVDW.SquareWell

/-!
# Euclidean symmetry of the density functional

The product norm on coordinates is used for topology only. Rotations and
reflections are performed in the Euclidean space with its Lebesgue measure.
-/

@[expose] public section

open MeasureTheory Set QuantumVDW
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace RoundDrops.Model
variable {d : ℕ} {M : Model d}

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev liftPt (x : Pt d) : Euc d := WithLp.toLp 2 x

theorem eucl_scale (a : ℝ) (x : Pt d) : eucl (a • x) = |a| * eucl x := by
  rw [eucl_eq_norm, eucl_eq_norm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

theorem dot_le_length (x e : Pt d) (he : eucl e = 1) : x ⬝ᵥ e ≤ eucl x := by
  have h : x ⬝ᵥ e ≤ eucl x * eucl e := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x e
  rwa [he, mul_one] at h

theorem support_direction (x : Pt d) (hx : 0 < eucl x) :
    ∃ e, eucl e = 1 ∧ x ⬝ᵥ e = eucl x := by
  refine ⟨(eucl x)⁻¹ • x, ?_, ?_⟩
  · rw [eucl_scale, abs_of_pos (inv_pos.mpr hx), inv_mul_cancel₀ hx.ne']
  · have h : x ⬝ᵥ x = eucl x ^ 2 := by
      rw [eucl, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i))]
      simp [dotProduct, pow_two]
    rw [dotProduct_smul, h, smul_eq_mul, pow_two, ← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul]

/-- The displacement integral is unchanged by an orthogonal change of
coordinates, even for profiles of infinite energy. -/
theorem profile_radial (hr : M.radial) (e f : Pt d) (h : eucl e = eucl f)
    (g : ℝ → ℝ) : M.profileEnergy e g = M.profileEnergy f g := by
  let R := (ℝ ∙ (liftPt e - liftPt f))ᗮ.reflection
  have hR : R (liftPt e) = liftPt f := Submodule.reflection_sub
    (by simpa only [eucl_eq_norm] using h)
  let U := MeasurableEquiv.toLp 2 (Pt d)
  let σ := (U.trans R.toHomeomorph.toMeasurableEquiv).trans U.symm
  have preserve : MeasurePreserving σ volume volume :=
    (PiLp.volume_preserving_ofLp (Fin d)).comp
      (R.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin d)))
  have hj (x : Pt d) : M.J (σ x) = M.J x := by
    unfold J
    rw [hr (σ x) x (by
      rw [eucl_eq_norm, eucl_eq_norm]
      exact R.norm_map (liftPt x))]
  have hd (x : Pt d) : σ x ⬝ᵥ f = x ⬝ᵥ e := by
    have eq := R.inner_map_map (liftPt e) (liftPt x)
    rw [hR, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at eq
    change (R (liftPt x)).ofLp ⬝ᵥ f = x ⬝ᵥ e
    simpa only [star_trivial] using eq
  unfold profileEnergy
  congr 2
  apply lintegral_congr
  intro s
  rw [← preserve.lintegral_comp_emb σ.measurableEmbedding
    (fun x => ENNReal.ofReal (M.J x * (g s - g (s - x ⬝ᵥ f))^2))]
  simp only [hj, hd]

theorem tension_radial (hr : M.radial) (e f : Pt d) (h : eucl e = eucl f) :
    M.tension e = M.tension f := by
  unfold tension
  simp only [profile_radial hr e f h]

/-- Bounds for the tension on the entire unit sphere. -/
def TensionBounds (M : Model d) : Prop :=
  ∃ a > 0, ∃ b > 0, ∀ e : Pt d, eucl e = 1 →
    ENNReal.ofReal a ≤ M.tension e ∧ M.tension e ≤ ENNReal.ofReal b

theorem volume_pos (bounds : M.TensionBounds) : 0 < volume.real M.wulff := by
  obtain ⟨a, ha, b, hb, h⟩ := bounds
  have hd : (0:ℝ) < d := by exact_mod_cast (show 0 < d by have := M.gas.dim; omega)
  have hsub : Metric.ball (0 : Pt d) (a/d) ⊆ M.wulff := by
    intro x hx e he
    rw [Metric.mem_ball, dist_zero_right] at hx
    have h₁ : eucl x < a :=
      (Packing.eucl_le x).trans_lt (by linarith [(lt_div_iff₀ hd).mp hx])
    exact ((ENNReal.ofReal_lt_ofReal_iff ha).mpr
      ((dot_le_length _ _ he).trans_lt h₁)).trans_le (h e he).1
  have hsup : M.wulff ⊆ Metric.ball (0 : Pt d) b := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    apply (norm_le_eucl x).trans_lt
    by_contra! hle
    obtain ⟨e, he, eq⟩ := support_direction x (hb.trans_le hle)
    have h' := (hx e he).trans_le (h e he).2
    rw [eq, ENNReal.ofReal_lt_ofReal_iff hb] at h'
    exact h'.not_ge hle
  exact ENNReal.toReal_pos
    (((Metric.measure_ball_pos volume _ (div_pos ha hd)).trans_le (measure_mono hsub)).ne')
    ((measure_mono hsup).trans_lt measure_ball_lt_top).ne

theorem coefficient_of_bounds (hM : M.Conditions) (bounds : M.TensionBounds) :
    0 < M.coefficient := by
  have hd : 0 < d := by have := M.gas.dim; omega
  have := hM.positive
  have := volume_pos bounds
  unfold coefficient κ
  positivity

theorem round_wulff (bounds : M.TensionBounds) (hr : M.radial) :
    ∃ r > 0, M.wulff = {x | eucl x < r} := by
  obtain ⟨a, ha, b, _, h⟩ := bounds
  let i : Fin d := ⟨0, by have := M.gas.dim; omega⟩
  let e : Pt d := Pi.single i 1
  have he : eucl e = 1 := by simp [eucl, e, Pi.single_apply, ite_pow]
  have htop := ((h e he).2.trans_lt ENNReal.ofReal_lt_top).ne
  have hpos : 0 < (M.tension e).toReal :=
    ENNReal.toReal_pos (((ENNReal.ofReal_pos.mpr ha).trans_le (h e he).1).ne') htop
  refine ⟨_, hpos, ?_⟩
  ext x
  change (∀ f, eucl f = 1 → ENNReal.ofReal (x ⬝ᵥ f) < M.tension f) ↔ eucl x < _
  constructor
  · intro hx
    by_contra! hn
    obtain ⟨f, hf, hxf⟩ := support_direction x (hpos.trans_le hn)
    have hh := hx f hf
    rw [hxf, tension_radial hr f e (hf.trans he.symm)] at hh
    exact hn.not_gt ((ENNReal.ofReal_lt_ofReal_iff hpos).mp (by rwa [ENNReal.ofReal_toReal htop]))
  · intro hx f hf
    rw [tension_radial hr f e (hf.trans he.symm), ← ENNReal.ofReal_toReal htop]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr ((dot_le_length _ _ hf).trans_lt hx)

theorem round_drop (hM : M.Conditions) (bounds : M.TensionBounds) (hr : M.radial)
    (V : ℝ) (hv : 0 < V) (z : Pt d) :
    ∃ r > 0, M.drop V z = {x | eucl (x-z) < r} := by
  obtain ⟨r, hr', he⟩ := round_wulff bounds hr
  let t := (V / M.ρ)^((d:ℝ)⁻¹) * volume.real M.wulff ^ (-(d:ℝ)⁻¹)
  have ht : 0 < t := mul_pos (Real.rpow_pos_of_pos (div_pos hv hM.positive) _)
    (Real.rpow_pos_of_pos (volume_pos bounds) _)
  refine ⟨t*r, mul_pos ht hr', ?_⟩
  change (fun x => z + t • x) '' M.wulff = _
  rw [he]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change eucl (z + t • y - z) < t*r
    rw [add_sub_cancel_left, eucl_scale, abs_of_pos ht]
    exact mul_lt_mul_of_pos_left hy ht
  · intro hx
    change eucl (x-z) < t*r at hx
    refine ⟨t⁻¹ • (x-z), ?_, ?_⟩
    · change eucl (t⁻¹ • (x-z)) < r
      rw [eucl_scale, abs_of_pos (inv_pos.mpr ht), inv_mul_lt_iff₀ ht]
      exact hx
    · change z + t • t⁻¹ • (x - z) = x
      rw [smul_inv_smul₀ ht.ne', add_sub_cancel]

end RoundDrops.Model
