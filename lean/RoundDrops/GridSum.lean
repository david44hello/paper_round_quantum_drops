-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.GridEnergy

/-!
# Summing the energies of the separated densities

Tonelli's theorem turns the pointwise count into one choice of shift
for which the error is bounded by the average cut charge.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops.Grid

variable {d n : ℕ} {M : Model d} (a : ℝ)

theorem measurable_fluct {v : Pt d → ℝ} (hv : Measurable v) :
    Measurable (Function.uncurry (fluct v)) :=
  (((hv.comp measurable_fst).sub (hv.comp measurable_snd)).pow_const 2).ennreal_ofReal

theorem weighted_tsum {ι : Type*} [Countable ι] (M : Model d)
    (f : ι → Pt d → Pt d → ℝ≥0∞) (hf : ∀ i, Measurable (Function.uncurry (f i))) :
    (∑' i, M.weighted (f i)) = M.weighted (fun x y => ∑' i, f i x y) := by
  let g := fun i x y => ENNReal.ofReal (M.J (x-y)) * f i x y
  have hg (i) : Measurable (Function.uncurry (g i)) :=
    (M.J_meas.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal.mul (hf i)
  have hx (x : Pt d) (i) : Measurable (g i x) :=
    (hg i).comp (measurable_const.prodMk measurable_id)
  unfold Model.weighted
  rw [← lintegral_tsum (fun i => (hg i).lintegral_prod_right.aemeasurable)]
  apply lintegral_congr
  intro x
  rw [← lintegral_tsum (fun i => (hx x i).aemeasurable)]
  exact lintegral_congr fun _ => ENNReal.tsum_mul_left

theorem weight_sum (ha : a ∈ Icc 0 1) (hM : M.Conditions) {v : Pt d → ℝ} (hv : M.admissible v) (n : ℕ) :
    (∑ i : Fin n, ∑' j : ℕ, M.weighted (fluct (part a v i j))) ≤
      n * M.weighted (fluct v) +
      ENNReal.ofReal ((d:ℝ)*2*M.ρ) * (ENNReal.ofReal M.α * ENNReal.ofReal (∫ x, v x)) := by
  let f := fun p : Fin n × ℕ => fluct (part a v p.1 p.2)
  have hf (p : Fin n × ℕ) : Measurable (Function.uncurry (f p)) :=
    measurable_fluct (valid_part a hM hv _ _).1
  have he : (∑ i : Fin n, ∑' j : ℕ, M.weighted (fluct (part a v i j))) =
      ∑' p, M.weighted (f p) := by rw [tsum_prod', tsum_fintype]
  rw [he, weighted_tsum M f hf]
  have hm : Measurable (Function.uncurry fun (x _ : Pt d) =>
      ENNReal.ofReal ((d:ℝ)*2*M.ρ) * ENNReal.ofReal (v x)) :=
    measurable_const.mul (hv.1.comp measurable_fst).ennreal_ofReal
  rw [ofReal_integral_eq_lintegral_ofReal hv.2.2 (.of_forall fun x => (hv.2.1 x).1),
    ← Model.weighted_first hM, ← Model.weighted_const _ _ ENNReal.ofReal_ne_top,
    ← Model.weighted_const _ _ (by finiteness), ← Model.weighted_add _ _ _ hm]
  apply lintegral_mono
  intro x
  apply lintegral_mono
  intro y
  simp only [tsum_prod', tsum_fintype]
  exact all_shifts a ha hM hv n x y

theorem energy_formula (hM : M.Conditions) (v : Pt d → ℝ) :
    M.functional v = (∫⁻ x, (M.W (v x)).toENNReal) + M.weighted (fluct v) / 4 := by
  simp only [Model.functional, Model.weighted, fluct, ENNReal.ofReal_mul (Model.J_nonneg hM _)]

theorem sum_formula (hM : M.Conditions) (v : Pt d → ℝ) (i : Fin n) :
    (∑' j, M.functional (part a v i j)) =
    (∫⁻ x, (M.W (v x)).toENNReal) + (∑' j, M.weighted (fluct (part a v i j))) / 4 := by
  simp_rw [energy_formula hM, ENNReal.div_eq_inv_mul]
  rw [tsum_add, sum_well a hM, ENNReal.tsum_mul_left]

theorem exists_shift (ha : a ∈ Icc 0 1) (hM : M.Conditions) {v : Pt d → ℝ} (hv : M.admissible v)
    {n : ℕ} (hn : 0 < (n:ℝ)) :
    ∃ i : Fin n, (∑' j, M.functional (part a v i j)) ≤ M.functional v +
      ENNReal.ofReal ((d:ℝ)*2*M.ρ * (M.α*(∫ x, v x)) / 4 / n) := by
  have hn' : 0 < n := by exact_mod_cast hn
  have ht : (n:ℝ≥0∞) ≠ 0 := by positivity
  have hρ := hM.positive
  have hα := hM.strength
  have hv₀ : 0 ≤ ∫ x, v x := integral_nonneg fun x => (hv.2.1 x).1
  have ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn'⟩, Finset.mem_univ _⟩
  refine (ENNReal.exists_le_of_sum_le ne (f := fun i => ∑' j, M.functional (part a v i j))
    (g := fun _ => M.functional v +
      ENNReal.ofReal ((d:ℝ)*2*M.ρ * (M.α*(∫ x, v x)) / 4 / n)) ?_).imp fun i h => h.2
  simp_rw [sum_formula a hM, energy_formula hM v]
  rw [Finset.sum_add_distrib, ← ENNReal.sum_div, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
    ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_natCast,
    mul_add, ENNReal.mul_div_cancel ht (by finiteness), mul_add, add_assoc]
  apply add_le_add le_rfl
  refine (ENNReal.div_le_div_right (weight_sum a ha hM hv n) 4).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 4),
    ENNReal.ofReal_mul (show 0 ≤ (d:ℝ)*2*M.ρ by positivity), ENNReal.ofReal_mul hα.le,
    ENNReal.add_div]
  norm_num
  simp only [ENNReal.div_eq_inv_mul]
  ring

end RoundDrops.Grid
