-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.Wells

/-!
# Reference energy through the dense well

Convexity and lower semicontinuity suffice for continuity up to the
possibly maximal packing density. No differentiability at either well
is required.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

def price (M : Model d) (x : ℝ) := M.a x - (M.α/2*x^2 + M.μ*x)

theorem a_zero (hM : M.Conditions) : M.a 0 = 0 := by
  simp [a, (ground_reference M.gas hM.ground).zero]

theorem a_nonneg (hM : M.Conditions) (x : ℝ) : 0 ≤ M.a x :=
  EReal.toReal_nonneg (reference_nonneg hM x)

theorem a_eq (hM : M.Conditions) {x : ℝ} (hx : x ∈ Icc 0 M.ρ) :
    (M.a x : EReal) = M.gas.reference x := by
  have h := ground_reference M.gas hM.ground
  refine EReal.coe_toReal ?_ (h.ne_bot x)
  rcases hx.2.eq_or_lt with he | hl
  · rw [he]
    intro ht
    have hh := hM.well
    rw [W, ht, EReal.top_sub_coe] at hh
    exact EReal.top_ne_zero hh
  · exact (h.finite x hx.1 (hl.trans_le hM.packed)).ne

theorem price_eq (hM : M.Conditions) {x : ℝ} (hx : x ∈ Icc 0 M.ρ) :
    (M.price x : EReal) = M.W x := by rw [price, EReal.coe_sub, a_eq hM hx, W]

theorem price_dense (hM : M.Conditions) : M.price M.ρ = 0 := by
  have h := price_eq hM (right_mem_Icc.mpr hM.positive.le)
  rw [hM.well, ← EReal.coe_zero] at h
  exact EReal.coe_eq_coe_iff.mp h

theorem price_zero (hM : M.Conditions) : M.price 0 = 0 := by simp [price, a_zero hM]

theorem price_nonneg (hM : M.Conditions) {x : ℝ} (hx : x ∈ Icc 0 M.ρ) :
    0 ≤ M.price x := by
  obtain ⟨c, hc, h⟩ := hM.lower
  rw [← EReal.coe_nonneg, price_eq hM hx]
  exact (EReal.coe_nonneg.mpr (mul_nonneg hc.le (sq_nonneg _))).trans
    (h x ⟨hx.1, hx.2.trans hM.packed⟩)

theorem a_convex (hM : M.Conditions) : ConvexOn ℝ (Icc 0 M.ρ) M.a := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy s t hs ht hst
  have hmem := (convex_Icc (𝕜 := ℝ) 0 M.ρ) hx hy hs ht hst
  have h := (ground_reference M.gas hM.ground).convex x y s t hs ht hst
  simp only [smul_eq_mul] at hmem ⊢
  rw [← EReal.coe_le_coe_iff, a_eq hM hmem, EReal.coe_add, EReal.coe_mul, EReal.coe_mul,
    a_eq hM hx, a_eq hM hy]
  exact h

theorem a_chord (hM : M.Conditions) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ M.ρ) (hp : 0 < y) : M.a x ≤ x/y * M.a y := by
  have h : x/y ≤ 1 := (div_le_one hp).mpr hxy
  have hc := (a_convex hM).2 (show y ∈ Icc 0 M.ρ from ⟨hp.le, hy⟩)
    (left_mem_Icc.mpr hM.positive.le) (div_nonneg hx hp.le) (sub_nonneg.mpr h)
    (by ring : x/y+(1-x/y) = 1)
  simpa only [smul_eq_mul, div_mul_cancel₀ _ hp.ne', mul_zero, add_zero, a_zero hM] using hc

theorem a_monotone (hM : M.Conditions) : MonotoneOn M.a (Icc 0 M.ρ) := by
  intro x hx y hy hxy
  rcases hy.1.eq_or_lt with h | h
  · rw [le_antisymm (hxy.trans h.symm.le) hx.1, ← h]
  exact (a_chord hM hx.1 hxy hy.2 h).trans
    (mul_le_of_le_one_left (a_nonneg hM y) ((div_le_one h).mpr hxy))

theorem a_continuous (hM : M.Conditions) : ContinuousOn M.a (Icc 0 M.ρ) := by
  have hr := hM.positive
  apply (a_convex hM).continuousOn_Icc
  · have hlim : Tendsto (fun x : ℝ => x/M.ρ * M.a M.ρ) (𝓝[≥] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (show Tendsto (fun x : ℝ => x/M.ρ * M.a M.ρ) (𝓝 0) (𝓝 (0/M.ρ * M.a M.ρ)) by
          exact (by fun_prop : Continuous (fun x : ℝ => x/M.ρ * M.a M.ρ)).continuousAt)
        (s := Ici 0))
    unfold ContinuousWithinAt
    rw [a_zero hM]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hlim (.of_forall (a_nonneg hM)) ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with x hx hx'
    exact a_chord hM hx (le_of_lt hx') le_rfl hr
  · apply tendsto_order.mpr
    constructor
    · intro b hb
      have he : (b:EReal) < M.gas.reference M.ρ := by
        rw [← a_eq hM (right_mem_Icc.mpr hr.le)]
        exact EReal.coe_lt_coe_iff.mpr hb
      have hl := (ground_reference M.gas hM.ground).lsc M.ρ _ he
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr),
        hl.filter_mono nhdsWithin_le_nhds] with x hx hx' hx''
      rw [← EReal.coe_lt_coe_iff, a_eq hM ⟨le_of_lt hx', hx⟩]
      exact hx''
    · intro b hb
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr)] with x hx hx'
      exact ((a_monotone hM) ⟨le_of_lt hx', hx⟩ (right_mem_Icc.mpr hr.le) hx).trans_lt hb

theorem price_continuous (hM : M.Conditions) : ContinuousOn M.price (Icc 0 M.ρ) :=
  (a_continuous hM).sub (by fun_prop)

end RoundDrops.Model
