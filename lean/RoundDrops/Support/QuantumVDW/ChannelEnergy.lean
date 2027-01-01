-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Channels
public import RoundDrops.Support.QuantumVDW.ChannelBound
public import RoundDrops.Support.QuantumVDW.InternalBottom

/-!
# Separated channel energies
A localized state in an outer channel retains symmetry within each group of its division.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Channels
open Sphere Truncate

variable {d n : ℕ} {g : Gas d} {v : Pt d → ℝ} {R q D δ : ℝ}

def penalty (L δ : ℝ) : Position d n → ℝ :=
  (Metric.closedBall 0 L).indicator (fun _ => 2 * δ)

lemma inner_mass (hq : 0 < q) (hδ : 0 ≤ δ) (ψ : Sector g (n+1))
    (hw : Multiplier (mask q (none : Channel (n+1)) (d := d)) 1 D) :
    2 * δ * (mulSmooth ψ hw).mass ≤
      Slice.meanPotential ψ (fun x => penalty (4*q) δ (relative x)) := by
  classical
  have hm : Measurable (fun x : Position d (n+1) => penalty (4*q) δ (relative x)) :=
    (measurable_const.indicator measurableSet_closedBall).comp (Center.coords d n).continuous.measurable.fst
  have hh : 0 ≤ 2 * δ := by positivity
  have hb (x : Position d (n+1)) : |penalty (4*q) δ (relative x)| ≤ 2 * δ := by
    unfold penalty
    rw [Set.indicator_apply]
    split <;> simp [abs_of_nonneg hh,hh]
  rw [Wave.mass, Finset.mul_sum,Slice.meanPotential]
  refine Finset.sum_le_sum fun σ _ => ?_
  have hi := Packing.integrable_norm_sq ψ σ
  have hd : Integrable (fun x => penalty (4*q) δ (relative x) * ‖ψ.val σ x‖ ^ 2) := by
    refine (hi.const_mul (2*δ)).mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖ψ.val σ x‖)]
    exact mul_le_mul_of_nonneg_right (hb x) (sq_nonneg _)
  rw [← integral_const_mul]
  refine integral_mono ((Packing.integrable_norm_sq (mulSmooth ψ hw) σ).const_mul _) hd fun x => ?_
  change 2 * δ * ‖(mask q none x : ℂ) * ψ.val σ x‖ ^ 2 ≤ _
  rw [norm_sq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  by_cases h : relative x ∈ Metric.closedBall (0 : Position d n) (4*q)
  · rw [penalty,Set.indicator_of_mem h]
    exact mul_le_of_le_one_right hh (Localization.sq_le_one (squares hq) none x)
  · have hz : mask q none x = 0 := by
      by_contra hn
      exact h (mem_closedBall_zero_iff.mpr (inner_support hq hn))
    simp [penalty,h,hz]

lemma outer_bound (hv : IsShortForce v R) (hq : 0 < q) (hR : R * (↑(n+1) : ℝ) ^ 2 ≤ q)
    {ψ : Sector g (n+1)} (hp : Slice.Physical g ψ)
    (A : {A // A ∈ divisions (n+1)})
    (hw : Multiplier (mask (d := d) q (some A)) 1 D) :
    Slice.sumBottom g v (label A.val) * (mulSmooth ψ hw).mass ≤ g.energy v (mulSmooth ψ hw) := by
  refine Slice.split_energy_exact hv ⟨fun σ => ?_,fun π hπ σ => ?_⟩ (fun σ => ?_)
  · filter_upwards [hp.1 σ] with x hx h
    exact hx (right_ne_zero_of_mul h)
  · filter_upwards [hp.2 π σ] with x hx
    have he : mask q (some A) (x ∘ π) = mask q (some A) x := by
      rw [mask,project_perm]
      exact (w_perm π (project d n x) q).2 A (label_perm A.val π hπ)
    simp only [mulSmooth,he,hx]
    ring
  · refine .of_forall fun x hx i j hij => ?_
    have hn : mask q (some A) x ≠ 0 :=
      fun he => hx (by simp [mulSmooth,he])
    by_cases hi : i ∈ A.val
    · have hj : j ∉ A.val := fun hh => hij (by simp [label,hi,hh])
      exact outer_separated hq hR hn hi hj
    · have hj : j ∈ A.val := by
        by_contra hh
        exact hij (by simp [label,hi,hh])
      rw [eucl_sub_comm]
      exact outer_separated hq hR hn hj hi

theorem channel_estimate (hv : IsShortForce v R) (hq : 0 < q)
    (hR : R * (↑(n+1) : ℝ) ^ 2 ≤ q) (hδ : 0 < δ)
    (hgap : ∀ A : {A // A ∈ divisions (n+1)},
      g.bottom v (n+1) + 2 * δ ≤ Slice.sumBottom g v (label A.val))
    (hw : ∀ z : Channel (n+1), Multiplier (mask (d := d) q z) 1 D)
    {ψ : Sector g (n+1)} (hp : Slice.Physical g ψ) :
    (g.bottom v (n+1) + 2 * δ) * ψ.mass ≤
      g.energy v ψ + g.K * Localization.cost (mask q) ψ +
      Slice.meanPotential ψ (fun x => penalty (4*q) δ (relative x)) := by
  obtain ⟨B,hB⟩ := hv.bounded
  have hr : Packing.FiniteRange v B R := ⟨hB,hv.range⟩
  have hi := Localization.pairIntegrable_of_finiteRange hr hv.measurable ψ hp.1
  have h0 : Slice.Physical g (mulSmooth ψ (hw none)) := by
    refine ⟨fun σ => ?_,fun π σ => ?_⟩
    · filter_upwards [hp.1 σ] with x hx h
      exact hx (right_ne_zero_of_mul h)
    · filter_upwards [hp.2 π σ] with x hx
      have he : mask q none (x ∘ π) = mask q none x := by
        rw [mask,project_perm]
        exact (w_perm π (project d n x) q).1
      simp only [mulSmooth,he,hx]
      ring
  have he := Slice.energy_ge_mass hr h0
  have hm := inner_mass hq hδ.le ψ (hw none)
  rw [← Localization.sum_energy g v hw (squares hq) ψ hi,
    ← Localization.sum_mass hw (squares hq) ψ, Fintype.sum_option, Fintype.sum_option, mul_add,
    add_right_comm (g.energy _ _)]
  refine add_le_add (by linarith) ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun A _ =>
    (mul_le_mul_of_nonneg_right (hgap A) (Localization.mass_nonneg _)).trans
      (outer_bound hv hq hR hp A (hw (some A)))

end QuantumVDW.Channels
