-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Average
public import RoundDrops.SimpleDensity

/-!
# Cube averages and the norm of a difference
-/

@[expose] public section
open MeasureTheory Set QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ}

theorem triangle (u v w : Pt d → ℝ) (hv : Measurable v) (hw : Measurable w) :
    discrepancy u w ≤ discrepancy u v + discrepancy v w := by
  unfold discrepancy
  have h : Measurable fun y => ENNReal.ofReal |v y - w y| :=
    (hv.sub hw).abs.ennreal_ofReal
  rw [← lintegral_add_right _ h]
  exact lintegral_mono fun y => (ENNReal.ofReal_le_ofReal
    (abs_sub_le (u y) (v y) (w y))).trans ENNReal.ofReal_add_le

theorem average_contract {h : ℝ} (hh : 0 < h) {v w : Pt d → ℝ}
    (hv : Measurable v) (hw : Measurable w) (iv : Integrable v) (iw : Integrable w) :
    discrepancy (averaged h v) (averaged h w) ≤ discrepancy v w := by
  let f := fun x => v x - w x
  have hsub (y) : averaged h v y - averaged h w y = averaged h f y := by
    unfold averaged f
    rw [integral_sub (iv.comp_add_left y).restrict (iw.comp_add_left y).restrict, sub_div]
  have h₀ : discrepancy (averaged h f) (fun _ => 0) ≤ discrepancy v w := by
    apply average_bound hh (hv.sub hw) (iv.sub iw) measurable_const
    intro y _
    unfold discrepancy
    simp only [sub_zero, Pi.sub_apply]
    exact (lintegral_add_right_eq_self (fun x => ENNReal.ofReal |v x - w x|) y).le
  unfold discrepancy at *
  simp_rw [hsub]
  simpa only [sub_zero] using h₀

theorem discrepancy_sum {ι : Type*} [Fintype ι] (v w : ι → Pt d → ℝ)
    (hv : ∀ i, Measurable (v i)) (hw : ∀ i, Measurable (w i)) :
    discrepancy (fun x => ∑ i, v i x) (fun x => ∑ i, w i x) ≤
      ∑ i, discrepancy (v i) (w i) := by
  have h (i : ι) : Measurable (fun x => ENNReal.ofReal |v i x-w i x|) :=
    ((hv i).sub (hw i)).abs.ennreal_ofReal
  unfold discrepancy
  rw [← lintegral_finsetSum _ (fun i _ => h i)]
  apply lintegral_mono
  intro x
  simp only [← Finset.sum_sub_distrib]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg (v i x-w i x))]
  exact ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)

theorem average_sum {ι : Type*} [Fintype ι] (v : ι → Pt d → ℝ)
    (hi : ∀ i, Integrable (v i)) (h : ℝ) :
    averaged h (fun x => ∑ i, v i x) = fun y => ∑ i, averaged h (v i) y := by
  funext y
  unfold averaged
  rw [integral_finsetSum _ (fun i _ => ((hi i).comp_add_left y).restrict), Finset.sum_div]

end RoundDrops.Model
