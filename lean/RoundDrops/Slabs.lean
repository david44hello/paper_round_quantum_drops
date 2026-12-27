-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Layer

/-!
# Averaging trial energies over a range of radii

Use one radius parameter for every face. Away from ties in the gauge
only a single face is active. The proof integrates in that parameter
before integrating in space.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops
variable {d : ℕ} {M : Model d}

theorem measurable_local (hM : M.Conditions) {v : ℝ → Pt d → ℝ}
    (hv : Measurable (Function.uncurry v)) :
    Measurable (Function.uncurry (fun r x => localEnergy M (v r) x)) := by
  have hw : Measurable M.W := by
    have ha := (ground_reference M.gas hM.ground).lsc.measurable
    unfold Model.W
    exact ha.sub (measurable_coe_real_ereal.comp (by fun_prop))
  let g := fun (p : ℝ × Pt d) (z : Pt d) =>
    ENNReal.ofReal (M.J z * (v p.1 p.2 - v p.1 (p.2-z))^2)
  have hg : Measurable (Function.uncurry g) := by
    have h : Measurable (fun x : (ℝ × Pt d) × Pt d => (x.1.1, x.1.2-x.2)) := by fun_prop
    exact ((M.J_meas.comp measurable_snd).mul
      (((hv.comp measurable_fst).sub (hv.comp h)).pow_const 2)).ennreal_ofReal
  exact (measurable_ereal_toENNReal.comp (hw.comp hv)).add (hg.lintegral_prod_right.div_const _)

theorem local_eq (M : Model d) {v : Pt d → ℝ} (hv : Measurable v) :
    M.functional v = ∫⁻ x, localEnergy M v x := by
  let g (x z : Pt d) := ENNReal.ofReal (M.J z * (v x-v (x-z))^2)
  have hm : Measurable (Function.uncurry g) :=
    ((M.J_meas.comp measurable_snd).mul
      (((hv.comp measurable_fst).sub (hv.comp (measurable_fst.sub measurable_snd))).pow_const
        2)).ennreal_ofReal
  have hi (x) : (∫⁻ y, ENNReal.ofReal (M.J (x-y)*(v x-v y)^2)) = ∫⁻ z, g x z := by
    have h : (∫⁻ y, g x (x-y)) = ∫⁻ z, g x z := by
      simp only [sub_eq_add_neg]
      rw [lintegral_neg_eq_self (fun y => g x (x+y)), lintegral_add_left_eq_self]
    simpa only [g, sub_sub_cancel] using h
  unfold Model.functional localEnergy
  simp_rw [hi, ENNReal.div_eq_inv_mul]
  rw [lintegral_add_right _ (show Measurable (fun x => (4:ℝ≥0∞)⁻¹ * ∫⁻ z, g x z) from
    measurable_const.mul hm.lintegral_prod_right), lintegral_const_mul _ hm.lintegral_prod_right]

namespace Faces

variable (P : Faces d)

theorem shell_meas (a b : ℝ) : MeasurableSet (P.shell a b) :=
  (P.closed_body b).measurableSet.diff (P.closed_body a).measurableSet

theorem near_meas (i : P.I) (a : ℝ) : MeasurableSet (P.near i a) :=
  (isClosed_le (P.continuous_gauge.sub continuous_const) (P.continuous_level i)).measurableSet

theorem enlarged {u a z H R r τ : ℝ} (hr : r ∈ Icc R ((1+u)*R))
    (ha : a*R ≤ R-H) (hz : (1+u)*R+H ≤ z*R) (ht : 2*H ≤ τ) (i : P.I) :
    P.shell (r-H) (r+H) ∩ P.near i (2*H) ⊆ P.shell (a*R) (z*R) ∩ P.near i τ := by
  rintro x ⟨⟨hx, hx'⟩, hn⟩
  change P.gauge x ≤ r+H at hx
  change ¬ P.gauge x ≤ r-H at hx'
  change P.gauge x-2*H ≤ P.level i x at hn
  exact ⟨⟨le_trans hx (by linarith [hr.2]), fun h => hx'
    (le_trans (show P.gauge x ≤ a*R from h) (by linarith [hr.1]))⟩,
    (sub_le_sub le_rfl ht).trans hn⟩

end Faces

theorem integrate_face {I : Set ℝ} {A : Set (Pt d)} (hA : MeasurableSet A)
    {g : ℝ → Pt d → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) {C : ℝ≥0∞}
    (h : ∀ x, (∫⁻ r, g r x) ≤ C) :
    (∫⁻ r in I, ∫⁻ x, A.indicator (g r) x) ≤ C * volume A := by
  simp_rw [lintegral_indicator hA]
  rw [lintegral_lintegral_swap hg.aemeasurable, ← setLIntegral_const]
  exact lintegral_mono fun x => (setLIntegral_le_lintegral I _).trans (h x)

/-- A common set of possible locations is assigned to each face.
The overlap of these sets is measured just once. -/
theorem slab_sum {ι : Type*} [Fintype ι] {I : Set ℝ} (hI : MeasurableSet I)
    (v : ℝ → Pt d → ℝ) (f : ι → ℝ → Pt d → ℝ) (A : ι → Set (Pt d))
    (hM : M.Conditions) (hv : ∀ r, Measurable (v r))
    (hf : ∀ i, Measurable (Function.uncurry (f i))) (hA : ∀ i, MeasurableSet (A i))
    (dom : ∀ r ∈ I, ∀ x, localEnergy M (v r) x ≤
      ∑ i, (A i).indicator (localEnergy M (f i r)) x)
    {C : ℝ≥0∞} (cost : ∀ i x, (∫⁻ r, localEnergy M (f i r) x) ≤ C) :
    (∫⁻ r in I, M.functional (v r)) ≤ C * ∑ i, volume (A i) := by
  let g := fun i r => (A i).indicator (localEnergy M (f i r))
  have hm (i) : Measurable (Function.uncurry (g i)) := by
    have hh : Function.uncurry (g i) = (Prod.snd ⁻¹' A i).indicator
        (Function.uncurry fun r x => localEnergy M (f i r) x) := by
      ext p
      by_cases h : p.2 ∈ A i <;> simp [g, Function.uncurry, h]
    exact hh.symm ▸ (measurable_local hM (hf i)).indicator (measurable_snd (hA i))
  have hs (r : ℝ) (i) : Measurable (g i r) :=
    (hm i).comp (measurable_const.prodMk measurable_id)
  have point (r : ℝ) (hr : r ∈ I) : M.functional (v r) ≤ ∑ i, ∫⁻ x, g i r x := by
    rw [local_eq M (hv r), ← lintegral_finsetSum _ (fun i _ => hs r i)]
    exact lintegral_mono (dom r hr)
  refine (setLIntegral_mono' hI point).trans ?_
  rw [lintegral_finsetSum _ (fun i _ => (hm i).lintegral_prod_right), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => integrate_face (hA i) (measurable_local hM (hf i)) (cost i)

theorem select_radius {r R C : ℝ} (_hr : r < R) (hc : 0 < C) (f : ℝ → ℝ≥0∞)
    (h : (∫⁻ s in Icc r R, f s) < ENNReal.ofReal (C * (R-r))) :
    ∃ s ∈ Icc r R, f s ≤ ENNReal.ofReal C := by
  by_contra! he
  have hle := setLIntegral_mono' (μ := volume) (f := fun _ => ENNReal.ofReal C)
    (g := f) measurableSet_Icc (fun x hx => (he x hx).le)
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hc.le] at hle
  exact h.not_ge hle

end RoundDrops
