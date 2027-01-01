-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Slabs

/-!
# The choice of radius in a thin relative shell

Its width in the radius variable is t. Margins of size t² at the
two ends and a total overlap error of t² preserve the leading factor d.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops

theorem shell_choice {d : ℕ} {b K ε : ℝ} (h : b*d < K) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < 1/2 ∧ 1-ε < (1-t^2)^d ∧ (1+t+t^2)^d < 1+ε ∧
      b * ((1+t+t^2)^d - (1-t^2)^d + t^2) < K*t := by
  let A := fun t : ℝ => 1-t^2
  let B := fun t : ℝ => 1+t+t^2
  let f := fun t : ℝ => ∑ i ∈ Finset.range d, (B t)^i * (A t)^(d-1-i)
  let r := fun t => b * (f t * (1+2*t) + t)
  have ra : Continuous A := by unfold A; fun_prop
  have rb : Continuous B := by unfold B; fun_prop
  have rc : Continuous r := by unfold r f; fun_prop
  have r0 : r 0 < K := by simpa [r, f, A, B] using h
  have ha : 1-ε < A 0 ^ d := by simp [A, he]
  have hb : B 0 ^ d < 1+ε := by simp [B, he]
  have hit : ∀ᶠ t : ℝ in 𝓝 0, t < 1/2 ∧ 1-ε < A t ^ d ∧ B t ^ d < 1+ε ∧ r t < K :=
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2) : ∀ᶠ t in 𝓝 (0:ℝ), t < 1/2).and
      (((ra.pow d).continuousAt.eventually (lt_mem_nhds ha)).and
        (((rb.pow d).continuousAt.eventually (gt_mem_nhds hb)).and
        (rc.continuousAt.eventually (gt_mem_nhds r0))))
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht', ha', hb', hr⟩ := (hpos.and (hit.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t, ht, ht', ha', hb', ?_⟩
  apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_right hr ht)
  change b * (B t ^ d - A t ^ d + t^2) = r t * t
  have eq : f t * (B t-A t) = B t ^ d-A t ^ d := geom_sum₂_mul _ _ _
  rw [← eq, show B t-A t = (1+2*t)*t by unfold A B; ring]
  unfold r
  ring

namespace Model.ProfileFamily
variable {d : ℕ} {M : Model d} {P : Faces d} {b η : ℝ}

theorem pick (U : M.ProfileFamily P b η) (hM : M.Conditions)
    {H δ R t a z K C : ℝ} (hR : 0 < R) (ht : 0 < t) (hz : 0 < z)
    (hK : 0 < K) (hC : 0 ≤ C)
    (low : a*R ≤ R-H) (high : (1+t)*R+H ≤ z*R)
    (dom : ∀ r : ℝ, ∀ x : Pt d,
       localEnergy M (U.trial δ r) x ≤
       ∑ i : P.I, (P.shell (r-H) (r+H) ∩ P.near i (2*H)).indicator
         (localEnergy M (U.face i δ r)) x)
    (cost : ∀ i x, (∫⁻ r, localEnergy M (U.face i δ r) x) ≤ ENNReal.ofReal C)
    (size : (∑ i : P.I, volume.real (P.shell (a*R) (z*R) ∩ P.near i (2*H))) ≤
      (z^d-a^d+t^2)*R^d)
    (budget : C*(z^d-a^d+t^2) < K*t) :
    ∃ r ∈ Icc R ((1+t)*R), M.functional (U.trial δ r) ≤ ENNReal.ofReal (K*R^(d-1)) := by
  let A := fun i : P.I => P.shell (a*R) (z*R) ∩ P.near i (2*H)
  have hm (i) : MeasurableSet (A i) := (P.shell_meas _ _).inter (P.near_meas _ _)
  have hfin (i) : volume (A i) ≠ ∞ :=
    measure_ne_top_of_subset (show A i ⊆ P.body (z*R) from fun _ h => h.1.1)
      (by rw [P.body_volume (mul_pos hz hR)]; finiteness)
  have hl (r) (hr : r ∈ Icc R ((1+t)*R)) (x : Pt d) :
      localEnergy M (U.trial δ r) x ≤ ∑ i, (A i).indicator (localEnergy M (U.face i δ r)) x := by
    refine (dom r x).trans (Finset.sum_le_sum fun i _ => ?_)
    by_cases hw : x ∈ P.shell (r-H) (r+H) ∩ P.near i (2*H)
    · rw [indicator_of_mem hw, indicator_of_mem (show x ∈ A i from
        P.enlarged hr low high le_rfl i hw)]
    · rw [indicator_of_notMem hw]; exact bot_le
  have hv (r) : Measurable (U.trial δ r) :=
    U.measurable_at δ r
  have mean := slab_sum measurableSet_Icc (U.trial δ) (fun i => U.face i δ) A
    hM hv (fun i => U.face_measurable i δ) hm hl cost
  refine select_radius (r := R) (R := (1+t)*R) (C := K*R^(d-1)) (by nlinarith)
    (by positivity) (fun r => M.functional (U.trial δ r)) ?_
  refine mean.trans_lt ?_
  have hs : (∑ i, volume (A i)) = ENNReal.ofReal (∑ i, volume.real (A i)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)]
    exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (hfin i)).symm
  have hpos : 0 < K*R^(d-1) * ((1+t)*R-R) := mul_pos (by positivity) (by nlinarith)
  rw [hs, ← ENNReal.ofReal_mul hC, ENNReal.ofReal_lt_ofReal_iff hpos]
  have hd : d ≠ 0 := by have := M.gas.dim; omega
  have hp : R^(d-1)*R = R^d := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  exact (mul_le_mul_of_nonneg_left size hC).trans_lt
    (by
      rw [← mul_assoc]
      exact (mul_lt_mul_of_pos_right budget (pow_pos hR d)).trans_eq (by rw [← hp]; ring))

end Model.ProfileFamily
end RoundDrops
