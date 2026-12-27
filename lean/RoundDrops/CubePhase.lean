-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RestrictedEnergy
public import RoundDrops.LocalPerimeter

/-!
# From the negative phase in the larger cube to a set on the whole space
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW RoundDrops.Interface
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d} {R : ℝ} {E : Set (Pt d)} {w : Pt d → ℝ}

theorem exterior_null (he : MeasurableSet E) (hE : E ⊆ unitCube (R+1))
    {v : ℕ → Pt d → ℝ} (hs : ∀ i, supported R (v i))
    (lim : Tendsto (fun i => gapOn (unitCube (R+1)) (M.encode ∘ v i) E) atTop (𝓝 0)) :
    volume (E \ Metric.closedBall 0 R) = 0 := by
  classical
  let S := E \ Metric.closedBall 0 R
  have hsub : S ⊆ unitCube (R+1) := fun x hx => hE hx.1
  have bound (i : ℕ) : volume S ≤ gapOn (unitCube (R+1)) (M.encode ∘ v i) E := by
    have heq : volume S = ∫⁻ x in unitCube (R+1), S.indicator (fun _ => (1:ℝ≥0∞)) x := by
      have hmeas : MeasurableSet S := he.diff Metric.isClosed_closedBall.measurableSet
      rw [lintegral_indicator hmeas, Measure.restrict_restrict hmeas,
        inter_eq_self_of_subset_left hsub,setLIntegral_const,one_mul]
    rw [heq]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ S
    · have hn := hx.2
      rw [Metric.mem_closedBall,dist_zero_right,not_le] at hn
      rw [indicator_of_mem hx]
      norm_num [twoPhase,hx.1,encode,hs i x hn]
    · rw [indicator_of_notMem hx]
      exact bot_le
  exact le_bot_iff.mp (ge_of_tendsto lim (Eventually.of_forall bound))

theorem clip_perimeter {K : Set (Pt d)} (hK : Convex ℝ K) (h₀ : (0 : Pt d) ∈ K)
    (hr : 1 ≤ R) (he : MeasurableSet E) (hE : E ⊆ unitCube (R+1))
    (hz : volume (E \ Metric.closedBall 0 R) = 0) :
    perimeter K (E ∩ Metric.closedBall 0 R) ≤ perimeterOn K (unitCube (R+1)) E := by
  have hsub : E ∩ Metric.closedBall 0 R ⊆ unitCube (R+1) := inter_subset_left.trans hE
  have h := perimeter_local (E := E ∩ Metric.closedBall 0 R) hK h₀ hr (he.inter Metric.isClosed_closedBall.measurableSet)
    (fun x hx => by simpa [Metric.mem_closedBall] using hx.2)
  have heq : E ∩ Metric.closedBall 0 R =ᵐ[volume] E := by
    have hy : ∀ᵐ x ∂volume, x ∉ E \ Metric.closedBall 0 R := by
      simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hz
    filter_upwards [hy] with x hx
    exact ⟨fun h => h.1,fun h => ⟨h,by_contra fun hn => hx ⟨h,hn⟩⟩⟩
  unfold perimeterOn at h ⊢
  rw [inter_eq_self_of_subset_left hE]
  rw [inter_eq_self_of_subset_left hsub, Measure.restrict_congr_set heq] at h
  exact h

theorem error_on_cube (hM : M.Conditions) (hs : supported R w) (E : Set (Pt d)) :
    discrepancy w (M.saturated (E ∩ Metric.closedBall 0 R)) ≤
      ENNReal.ofReal (M.ρ/2) * gapOn (unitCube (R+1)) (M.encode ∘ w) E := by
  classical
  have hρ := hM.positive
  unfold discrepancy gapOn
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator (show MeasurableSet (unitCube (R+1) : Set (Pt d)) from
      Metric.isOpen_ball.measurableSet)]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ Metric.closedBall (0 : Pt d) R
  · have h := (Metric.closedBall_subset_ball (by linarith : R < R+1)) hx
    rw [indicator_of_mem (show x ∈ unitCube (R+1) from h),
      ← ENNReal.ofReal_mul (half_pos hρ).le, Function.comp_apply]
    apply ENNReal.ofReal_le_ofReal
    have eq : M.ρ/2 * (M.encode (w x) - twoPhase E x) =
        M.saturated (E ∩ Metric.closedBall 0 R) x - w x := by
      by_cases he : x ∈ E <;> simp [saturated,hx,he,twoPhase,encode] <;> field_simp
      ring
    have hh := congrArg abs eq
    rw [abs_mul, abs_of_pos (half_pos hρ), abs_sub_comm (M.saturated _ _)] at hh
    exact hh.ge
  · have h := hx
    rw [Metric.mem_closedBall,dist_zero_right,not_le] at h
    simp [saturated,hx,hs x h]

theorem limit_on_cube (hM : M.Conditions)
    {v : ℕ → Pt d → ℝ} (hs : ∀ i, supported R (v i))
    (lim : Tendsto (fun i => gapOn (unitCube (R+1)) (M.encode ∘ v i) E) atTop (𝓝 0)) :
    Tendsto (fun i => discrepancy (v i) (M.saturated (E ∩ Metric.closedBall 0 R))) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (M.ρ/2)) lim
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun i => error_on_cube hM (hs i) E)

end RoundDrops.Model
