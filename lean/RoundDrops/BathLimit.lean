-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.Bath

/-!
# Positive pressure selects the dense phase

Use inequality (7.5) of the companion paper without its nonnegative
wall term, and the dense-side variance bound from Lemma 7.9(c).
The threshold in the period can depend on the chemical potential.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
noncomputable section
namespace RoundDrops

variable {d : ℕ} {M : Model d} {δ γ μ q t : ℝ}

namespace Published

end Published

namespace Published.Baths
variable (X : Baths M δ γ μ q t)

theorem active : ∀ᶠ i in atTop, 0 < X.p i ∧ 0 < X.u i := by
  filter_upwards [X.pressure.eventually (lt_mem_nhds X.pos)] with i hi
  refine ⟨hi, lt_of_le_of_ne (X.frac i).1 ?_⟩
  intro h
  have h' := X.relative i
  rw [← h,mul_zero] at h'
  linarith

theorem dense : Tendsto X.θ atTop (𝓝 1) := by
  refine Cut.dense_limit X.pos X.pressure X.decay (Eventually.of_forall X.cap) ?_
  filter_upwards [X.active] with i hi
  have hc := X.compare i hi.2 (by linarith [hi.1])
  have hp := X.positivePrice
  linarith [mul_le_of_le_one_right (X.nonneg i) (X.frac i).2,
    mul_nonneg (show 0 ≤ X.wallPrice/4 by positivity) (X.nonnegWall i)]

theorem bulk_moment (hM : M.Conditions) (hq : 0 < q) :
    ∀ᶠ i in atTop, 0 < X.p i ∧ ∀ j, (X.state i).var j ≤ q := by
  let C := (closePacking d)^2
  have hlim : Tendsto (fun i => q/2+C*(1-X.θ i)) atTop (𝓝 (q/2)) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub X.dense).const_mul C).const_add (q/2)
  filter_upwards [X.active, hlim.eventually (gt_mem_nhds (half_lt_self hq))] with i hi hc
  refine ⟨hi.1, fun j => ?_⟩
  obtain ⟨A,hA,ha,hv⟩ := X.variance i hi.2 (by linarith [hi.1]) j
  rw [← ha] at hv
  have bound (ω) : ((X.state i).n j ω-M.ρ)^2 ≤ C := by
    have hn : (X.state i).n j ω ∈ Icc 0 (closePacking d) := (X.state i).packed j ω
    apply sq_le_sq.mpr
    rw [abs_of_pos (hM.positive.trans_le hM.packed), abs_le]
    constructor <;> linarith [hn.1,hn.2,hM.packed,hM.positive]
  have h := complement_variance hA ((X.state i).var_int j) (half_pos hq).le hv
    (Eventually.of_forall bound)
  rw [ha] at h
  exact h.trans hc.le

theorem select (hM : M.Conditions) (hq : 0 < q) (hd : 0 < δ)
    (P : Faces d) {r : ℝ} (hr : 0 < r) :
    ∃ i, 0 < X.p i ∧ (∀ j, (X.state i).var j ≤ q) ∧
      ∀ x ∈ P.body r, ‖x‖ + 2 ≤ δ*(3*(X.G i).chart.w) := by
  obtain ⟨A,ha,hA⟩ := P.bounded_scale
  obtain ⟨n, hn⟩ := exists_nat_gt ((A*r+2)/(3*δ))
  rw [div_lt_iff₀ (by positivity)] at hn
  obtain ⟨i,hi,hp,hv⟩ := ((eventually_ge_atTop n).and (X.bulk_moment hM hq)).exists
  refine ⟨i,hp,hv,fun x hx => ?_⟩
  have hg : (n:ℝ) ≤ (X.G i).chart.w := by exact_mod_cast hi.trans (X.growing i)
  linarith [hA r hr x hx, mul_le_mul_of_nonneg_left hg hd.le]

end Published.Baths
end RoundDrops
