-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.States

/-!
# Transfer from bounded waves to whole-space waves

After localization, the lost mass controls the change of probability
for every event, without a measurability assumption on that event.
-/

@[expose] public section

open MeasureTheory Filter Topology Set QuantumVDW QuantumVDW.Truncate
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d n m : ℕ} {M : Model d}

/-- Domination by the original law controls outer probabilities via the
complement of a measurable envelope for the new law. -/
theorem lost_mass {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {r : ℝ} (hr : 0 ≤ r)
    (dom : ENNReal.ofReal r • Q ≤ P) (A : Set Ω) :
    P.real A ≤ 1 - r * (1 - Q.real A) := by
  let B := toMeasurable Q A
  have hb : MeasurableSet B := measurableSet_toMeasurable Q A
  have h : r * Q.real Bᶜ ≤ P.real Bᶜ := by
    have he := ENNReal.toReal_mono (measure_ne_top P Bᶜ) (dom Bᶜ)
    rwa [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr] at he
  have eq : Q.real B = Q.real A := by simp [measureReal_def, B]
  rw [measureReal_compl hb, measureReal_compl hb, probReal_univ, probReal_univ, eq] at h
  exact (measureReal_mono (subset_toMeasurable Q A) (measure_ne_top P B)).trans (by linarith)

theorem wave_probability {ψ : Wave d n m} (hm : ψ.mass = 1) :
    IsProbabilityMeasure (waveLaw ψ) := ⟨by rw [waveLaw_univ, hm, ENNReal.ofReal_one]⟩

private theorem dominated_cut (ψ : Wave d n m) {C : ℝ}
    (hC : ∀ x : Position d n, ‖fderiv ℝ (bump : Position d n → ℝ) x‖ ≤ C)
    (t : ℝ) (hp : 0 < (cut hC ψ t).mass) :
    ENNReal.ofReal (cut hC ψ t).mass •
      waveLaw (Truncate.scale (Real.sqrt (cut hC ψ t).mass)⁻¹ (cut hC ψ t)) ≤ waveLaw ψ := by
  unfold waveLaw
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  filter_upwards with x
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [← ENNReal.ofReal_mul hp.le, scale_val, norm_sq_mul, inv_pow, Real.sq_sqrt hp.le,
    ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  apply ENNReal.ofReal_le_ofReal
  change ‖(cutoff t x : ℂ) * ψ.val σ x‖ ^ 2 ≤ _
  rw [norm_sq_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (le_trans (le_abs_self _) (cutoff_sq_le t x))

/-- The bounded-support case suffices for a strict energy threshold.
A strict threshold leaves room for normalization of the truncated vector. -/
theorem remove_cutoff {g : Gas d} {v : Pt d → ℝ} {B R : ℝ}
    (hv : Packing.FiniteRange v B R) (A : Set (Position d n)) {E a : ℝ}
    (localBound : ∀ L : ℝ, 0 < L → ∀ ψ : Sector g n,
      g.normalized {x | ∀ i, |x i| < L} ψ → g.energy v ψ ≤ E →
        (waveLaw ψ).real A ≤ a)
    (ψ : Sector g n) (hψ : g.normalized univ ψ) (hE : g.energy v ψ < E) :
    (waveLaw ψ).real A ≤ a := by
  obtain ⟨C, _, hC⟩ := exists_slope d n
  have hm := tendsto_mass hC ψ
  rw [hψ.1] at hm
  have he := (hm.inv₀ one_ne_zero).mul (tendsto_energy hC hv hψ)
  rw [inv_one, one_mul] at he
  have hlim : Tendsto (fun t => 1 - (cut hC ψ t).mass * (1-a)) (𝓝[>] 0) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hm.mul_const (1-a))
  refine ge_of_tendsto hlim ?_
  filter_upwards [hm.eventually (lt_mem_nhds zero_lt_one), he.eventually (gt_mem_nhds hE),
    self_mem_nhdsWithin] with t hp ht ht'
  have htp : (0:ℝ) < t := ht'
  let χ := Truncate.scale (Real.sqrt (cut hC ψ t).mass)⁻¹ (cut hC ψ t)
  have hc : g.normalized {x | ∀ i, |x i| < 2 / t} χ := by
    simpa only [univ_inter] using normalized_cut hC hψ htp hp
  have hce : g.energy v χ ≤ E := by
    unfold χ
    rw [energy_scale, inv_pow, Real.sq_sqrt hp.le]
    exact ht.le
  have hca := localBound (2/t) (by positivity) χ hc hce
  have := wave_probability hψ.1
  have := wave_probability hc.1
  exact (lost_mass hp.le (dominated_cut ψ hC t hp) A).trans
    (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hca) hp.le))

/-- Bounded waves suffice also for countable mixtures. Each component
above the threshold is charged its full probability against the energy excess. -/
theorem mixture_bound {γ a b : ℝ} (hγ : 0 < γ) (ha : 0 ≤ a) (hb : 0 < b)
    (A : Set (Position d n))
    (localBound : ∀ L : ℝ, 0 < L → ∀ ψ : Sector M.gas n,
      M.gas.normalized {x | ∀ i, |x i| < L} ψ →
      M.gas.energy (M.gas.potential M.α γ) ψ ≤ M.E γ n + b →
        (waveLaw ψ).real A ≤ a)
    (S : M.State n) {t : ℝ} (ht : S.hasEnergy γ t) :
    S.law A ≤ ENNReal.ofReal (a + (t - M.E γ n) / b) := by
  obtain ⟨_, _, hv⟩ := Packing.finiteRange_potential M.gas M.α hγ
  let E := M.E γ n
  let e := fun i => M.gas.energy (M.gas.potential M.α γ) (S.ψ i)
  have hlo (i) : E ≤ e i := bottom_le_energy hv (S.unit i)
  have h₀ (i) : 0 ≤ a + (e i - E) / b :=
    add_nonneg ha (div_nonneg (sub_nonneg.mpr (hlo i)) hb.le)
  have each (i) : waveLaw (S.ψ i) A ≤ ENNReal.ofReal (a + (e i - E)/b) := by
    have := wave_probability (S.unit i).1
    have h : (waveLaw (S.ψ i)).real A ≤ a + (e i - E) / b := by
      rcases lt_or_ge (e i) (E+b) with h | h
      · exact (remove_cutoff hv A localBound _ (S.unit i) h).trans
          (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (hlo i)) hb.le))
      · have h1 : (waveLaw (S.ψ i)).real A ≤ 1 :=
          (measureReal_mono (subset_univ _)).trans_eq probReal_univ
        exact h1.trans (le_add_of_nonneg_of_le ha ((le_div_iff₀ hb).mpr (by linarith)))
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal h)
  let f := fun i => S.weight i * (a + (e i - E) / b)
  have sum : HasSum f (a + (t-E)/b) := by
    have he : HasSum (fun i => S.weight i * e i) t := ht
    have hs := (S.trace.mul_right a).add ((he.sub (S.trace.mul_right E)).mul_right b⁻¹)
    simp only [one_mul, ← div_eq_mul_inv] at hs
    convert hs using 1
    funext i
    simp only [f]
    ring
  change Measure.sum (fun i => ENNReal.ofReal (S.weight i) • waveLaw (S.ψ i)) A ≤
    ENNReal.ofReal (a + (t-E)/b)
  rw [Measure.sum_apply_of_countable, ← sum.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (S.nonneg i) (h₀ i)) sum.summable]
  apply tsum_le_tsum
  intro i
  simp only [smul_apply, smul_eq_mul, ENNReal.ofReal_mul (S.nonneg i)]
  exact mul_le_mul_of_nonneg_left (each i) (by positivity)

end RoundDrops.Model
