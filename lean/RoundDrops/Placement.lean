-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.BathGrid
public import RoundDrops.CellEnergy

/-!
# Placing the trial density on a sufficiently large periodic grid
-/

@[expose] public section
open MeasureTheory Set QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops.BathGrid

variable {d : ℕ} {M : Model d} {δ H C R r gap : ℝ} {P : Faces d}
variable (G : BathGrid M δ) {v : Pt d → ℝ}

structure Placement (v : Pt d → ℝ) (C R gap : ℝ) : Prop where
  values : ∀ i, G.u v i ∈ Icc 0 M.ρ
  gapBound : ∀ i ∉ G.core v, G.u v i ≤ M.ρ-gap
  central : ∀ i ∈ G.core v ∪ G.layer v, G.chart.inner i
  edge : δ^d * (((G.fringe (G.core v)).card:ℝ) + (G.layer v).card) ≤ 4*C*R^(d-1)
  count : δ^d * (((G.core v).card:ℝ) + (G.layer v).card) ≤ (3:ℝ)^d*R^d
  mass : (∫ y, v y) = δ^d * ∑ i, G.u v i
  energy : M.functional v = ENNReal.ofReal (δ^d * Cut.energy G.K M.price (G.u v))

theorem active_iff (hM : M.Conditions) (hv : M.admissible v) (i : G.B) :
    i ∈ G.core v ∪ G.layer v ↔ 0 < G.u v i := by
  rw [Finset.mem_union,G.mem_core,G.mem_layer]
  exact ⟨fun h => h.elim (fun he => he.symm ▸ hM.positive) And.left,
    fun hi => ((hv.2.1 (G.base i)).2.eq_or_lt).imp id (fun h => ⟨hi,h⟩)⟩

theorem volume_bound (hM : M.Conditions) (hv : M.admissible v)
    (hc : Model.ConstantOnCells δ v) (_hR : 0 < R) (hr : r ≤ 2*R) (hH : H < r)
    (hH' : H ≤ R)
    (out : ∀ x ∉ P.body (r+H), v x = 0) (h₀ : 0 < H) :
    δ^d * (((G.core v).card:ℝ) + (G.layer v).card) ≤ (3:ℝ)^d*R^d := by
  have hdis : Disjoint (G.core v) (G.layer v) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (G.mem_layer.mp hj).2.ne (G.mem_core.mp hi)
  have hsub : (⋃ i ∈ G.core v ∪ G.layer v, G.Q.region i) ⊆ P.body (r+H) := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    by_contra ho
    exact ((G.active_iff hM hv i).mp hi).ne' ((G.at_site hc i hx).symm.trans (out x ho))
  have h := measure_mono (μ := volume) hsub
  have hpos : 0 < r+H := by linarith
  rw [G.Q.volume_union, Finset.card_union_of_disjoint hdis, Nat.cast_add,
    P.body_volume hpos, ENNReal.ofReal_le_ofReal_iff (pow_pos hpos d).le] at h
  rw [← mul_pow]
  exact h.trans (pow_le_pow_left₀ hpos.le (by linarith) _)

theorem fringe_bound (hM : M.Conditions) (hδ : δ ≤ 1)
    (hC : 0 ≤ C) (hR : 0 < R) (skin : Model.Skin P H C R r)
    (hc : Model.ConstantOnCells δ v)
    (inside : ∀ x ∈ P.body (r-H), v x = M.ρ)
    (outside : ∀ x ∉ P.body (r+H), v x = 0)
    (room : ∀ i, G.u v i ≠ 0 → ‖G.base i‖ + 2 ≤ δ*(3*G.chart.w)) :
    δ^d * (((G.fringe (G.core v)).card:ℝ) + (G.layer v).card) ≤ 4*C*R^(d-1) := by
  have dense (i) (hi : i ∈ G.fringe (G.core v)) (x) (hx : x ∈ G.Q.region i) :
      v x = M.ρ ∧ 0 < v x := by
    rw [G.at_site hc i hx, G.mem_core.mp (G.mem_fringe.mp hi).1]
    exact ⟨rfl,hM.positive⟩
  have edge (i) (hi : i ∈ G.fringe (G.core v)) (x) (hx : x ∈ G.Q.region i) :
      ∃ y, dist x y ≤ 3 ∧ v y ≠ M.ρ := by
    obtain ⟨ha,j,hj,ht⟩ := G.mem_fringe.mp hi
    have hne : G.u v i ≠ 0 := (G.mem_core.mp ha).trans_ne hM.positive.ne'
    refine ⟨G.base j, ?_, fun e => hj (G.mem_core.mpr e)⟩
    refine (dist_triangle x (G.base i) (G.base j)).trans ?_
    rw [dist_eq_norm,dist_eq_norm]
    have h₁ : ‖x-G.base i‖ ≤ δ := tile_distance G.hd hx (G.base_mem i)
    have h₂ : ‖G.base i-G.base j‖ ≤ 2 := G.chart.touch_distance G.hd ht (room i hne)
    linarith
  have part (i) (hi : i ∈ G.layer v) (x) (hx : x ∈ G.Q.region i) :
      0 < v x ∧ v x < M.ρ := by
    rw [G.at_site hc i hx]
    exact G.mem_layer.mp hi
  have h := G.Q.layer_size hC hR (by norm_num : (0:ℝ) ≤ 3) skin inside outside
    _ _ dense edge part (fun i => ⟨_, G.base_mem i⟩)
  exact h.trans_eq (by ring)

theorem place (hM : M.Conditions) (hδ : δ ≤ 1) (hC : 0 ≤ C) (hR : 0 < R)
    (hH : 0 < H) (hH' : H ≤ R) (hr : r ≤ 2*R) (hr' : H < r)
    (skin : Model.Skin P H C R r) (hv : M.admissible v) (hc : Model.ConstantOnCells δ v)
    (hg : ∀ x, v x = M.ρ ∨ v x ≤ M.ρ-gap)
    (inside : ∀ x ∈ P.body (r-H), v x = M.ρ)
    (outside : ∀ x ∉ P.body (r+H), v x = 0)
    (wide : ∀ x ∈ P.body (r+H), ‖x‖ + 2 ≤ δ*(3*G.chart.w)) :
    G.Placement v C R gap := by
  have room (i) (hi : G.u v i ≠ 0) : ‖G.base i‖ + 2 ≤ δ*(3*G.chart.w) :=
    wide _ (by_contra fun h => hi (outside _ h))
  have central (i) (hi : G.u v i ≠ 0) : G.chart.inner i := by
    have ht : G.chart.nearby δ 2 i (G.base i) := by
      intro a
      exact ⟨0, by simp [base,corner]⟩
    exact ht.inner_of_bound G.hd le_rfl (room i hi)
  have eq : G.Q.step (G.u v) = v := by
    funext x
    by_cases hin : ∃ i, x ∈ G.Q.region i
    · obtain ⟨i,hi⟩ := hin
      rw [G.Q.inside _ hi, G.at_site hc i hi]
    · rw [G.Q.outside _ (not_exists.mp hin)]
      by_contra h
      have hroom := wide x (by_contra fun hh => h (outside _ hh).symm)
      exact hin (G.chart.covered G.hd (by linarith))
  have hv' : ∀ i, G.u v i ∈ Icc 0 M.ρ := fun i => hv.2.1 _
  refine ⟨hv', fun i hi => (hg _).resolve_left (fun h => hi (G.mem_core.mpr h)),
    fun i hi => central i ((G.active_iff hM hv i).mp hi).ne',
    G.fringe_bound hM hδ hC hR skin hc inside outside room,
    G.volume_bound hM hv hc hR hr hr' hH' outside hH, ?_, ?_⟩
  · exact (congrArg (fun f : Pt d → ℝ => ∫ y, f y) eq.symm).trans (G.Q.step_integral _)
  · have hper : G.Q.Periodic M G.K (δ*(16*G.chart.w+1)/2) := G.periodic
    have h := hper.compatible (u := G.u v) (R := δ*(3*G.chart.w+1)) (by
      have hw : (1:ℝ) ≤ G.chart.w := by exact_mod_cast G.chart.pos
      have hd := G.hd
      linarith [mul_le_mul_of_nonneg_left hw hd.le])
      (fun i hi _ hx => Chart.inside_bound G.hd (central i hi) hx)
    exact (congrArg M.functional eq.symm).trans
      (Cells.functional_eq hM hv' G.pos G.symm G.rows h)

end RoundDrops.BathGrid
