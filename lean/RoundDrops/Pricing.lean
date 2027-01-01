-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.Reference

/-!
# Exact local price after the attractive quadratic term is removed

All costs are per block volume. The count per physical volume x may
exceed the count n computed using the block plus its collar.
-/

@[expose] public section
open Filter Topology Set MeasureTheory RoundDrops.Published
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

def net (M : Model d) (μ p n x e : ℝ) :=
  e - μ*x - (M.α/2*n^2 + p*n)

def charge (M : Model d) (ε c n : ℝ) :=
  (1-2*ε) * M.price (min n M.ρ) + ε*c*penalty M.ρ n

theorem dilute_cutoff (hM : M.Conditions) (dilute : Dilute M) {ε : ℝ} (he : 0 < ε) :
    ∃ N > 0, N ≤ M.ρ/2 ∧ M.α*N ≤ -M.μ/4 ∧
      ∀ n ∈ Icc 0 N, M.a n ≤ ε/4*(-M.μ)*n := by
  have hα := hM.strength
  have hρ := hM.positive
  have hμ := neg_pos.mpr hM.negative
  let b := min (M.ρ/2) ((-M.μ/4)/M.α)
  have hb : 0 < b := by unfold b; positivity
  have h0 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have h1 : ∀ᶠ t in 𝓝[>] (0:ℝ), t < b := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)
  have h2 := dilute.eventually (gt_mem_nhds (by positivity : 0 < ε/4*(-M.μ)))
  obtain ⟨N, hn, hN, hA⟩ := (h0.and (h1.and h2)).exists
  obtain ⟨hnρ, hnα⟩ := lt_min_iff.mp hN
  refine ⟨N, hn, hnρ.le, by linarith [(lt_div_iff₀ hα).mp hnα], ?_⟩
  intro n hg
  have hl := a_chord hM hg.1 hg.2 (by linarith) hn
  refine hl.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hn]
  linarith [mul_le_mul_of_nonneg_left ((div_lt_iff₀ hn).mp hA).le hg.1]

theorem few_particles (hM : M.Conditions) {ε N μ p n x e : ℝ}
    (he : 0 ≤ ε) (hn : 0 ≤ n) (hn' : n ≤ N) (hnρ : N ≤ M.ρ/2) (hnα : M.α*N ≤ -M.μ/4)
    (ha : M.a n ≤ ε/4*(-M.μ)*n) (hx : n ≤ x) (he₀ : 0 ≤ e)
    (hμ : μ ≤ 0) (hp : p + |μ-M.μ| ≤ ε/4*(-M.μ)) :
    (1-ε)*M.price (min n M.ρ) ≤ M.net μ p n x e := by
  have h1 := mul_le_mul_of_nonneg_left hn' hM.strength.le
  have h2 := mul_le_mul_of_nonneg_right (h1.trans hnα) hn
  have h3 := mul_nonneg (neg_pos.mpr hM.negative).le hn
  have h4 : -M.μ/2*n ≤ M.price n := by
    unfold price
    nlinarith [a_nonneg hM n]
  have h5 := mul_le_mul_of_nonneg_left h4 he
  have h6 := mul_le_mul_of_nonneg_right
    (show p + (μ-M.μ) ≤ ε/4*(-M.μ) by linarith [le_abs_self (μ-M.μ)]) hn
  rw [min_eq_left (by linarith : n ≤ M.ρ)]
  unfold net price at *
  linarith [mul_le_mul_of_nonpos_left hx hμ]

theorem corridor_price (hM : M.Conditions) {ε μ p n x e r : ℝ}
    (he : 0 ≤ ε) (hn : n ∈ Icc 0 M.ρ) (hx : n ≤ x)
    (hμ : μ ≤ 0) (ha : M.a n - r ≤ e) :
    (1-ε)*M.price (min n M.ρ) - (r + (|μ-M.μ| + |p|)*M.ρ) ≤ M.net μ p n x e := by
  rw [min_eq_left hn.2]
  have h1 := mul_nonneg he (price_nonneg hM hn)
  have h2 := mul_le_mul_of_nonneg_right
    (add_le_add (le_abs_self (μ-M.μ)) (le_abs_self p)) hn.1
  have h3 := mul_le_mul_of_nonneg_left hn.2 (add_nonneg (abs_nonneg (μ-M.μ)) (abs_nonneg p))
  unfold net price at *
  linarith [mul_le_mul_of_nonpos_left hx hμ]

/-- Uniform continuity transfers the reference cost through a random
corridor removal with a uniformly small change of density. -/
theorem corridor_uniform (hM : M.Conditions) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ n ∈ Icc 0 M.ρ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (f : Ω → ℝ), (∀ᵐ ω ∂P, f ω ∈ Icc 0 n ∧ n - f ω ≤ δ) →
      Integrable (fun ω => M.a (f ω)) P → M.a n - r ≤ ∫ ω, M.a (f ω) ∂P := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous (a_continuous hM)
  obtain ⟨δ, hd, h⟩ := Metric.uniformContinuousOn_iff.mp hu r hr
  refine ⟨δ/2, half_pos hd, ?_⟩
  intro n hn Ω _ P _ f hdev hi
  have hlo : ∀ᵐ ω ∂P, M.a n - r ≤ M.a (f ω) := by
    filter_upwards [hdev] with ω hω
    have hf := hω.1
    have h' := h n hn (f ω) (show f ω ∈ Icc 0 M.ρ from ⟨hf.1, hf.2.trans hn.2⟩) (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hf.2)]
      linarith [hω.2])
    rw [Real.dist_eq, abs_lt] at h'
    linarith [h'.2]
  simpa using integral_mono_ae (integrable_const (M.a n - r)) hi hlo

/-- Combining the two prices leaves a positive part of the original
payment available for the cut. The approximation error is charged only
above the density cutoff. -/
theorem one_block (hM : M.Conditions) {ε c N μ p n x e r : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1) (hc : 0 ≤ c)
    (hn : 0 ≤ n) (hnρ : N ≤ M.ρ/2) (hnα : M.α*N ≤ -M.μ/4)
    (ha : ∀ t ∈ Icc 0 N, M.a t ≤ ε/4*(-M.μ)*t) (hx : n ≤ x) (he₀ : 0 ≤ e)
    (hμ : μ ≤ 0) (hp : p + |μ-M.μ| ≤ ε/4*(-M.μ))
    (old : c*penalty M.ρ n - (if N ≤ n then r else 0) ≤ M.net μ p n x e)
    (corr : N ≤ n → n ≤ M.ρ → M.a n - (r - (|μ-M.μ|+|p|)*M.ρ) ≤ e) :
    M.charge ε c n - (if N ≤ n then r else 0) ≤ M.net μ p n x e := by
  have hs : (1-ε)*M.price (min n M.ρ) - (if N ≤ n then r else 0) ≤ M.net μ p n x e := by
    by_cases hl : N ≤ n
    · rw [ite_eq_left hl]
      rcases le_total n M.ρ with h | h
      · have heq := corridor_price (p := p) hM he.le ⟨hn,h⟩ hx hμ (corr hl h)
        linarith
      · rw [min_eq_right h, price_dense hM, mul_zero]
        rw [ite_eq_left hl] at old
        exact (sub_le_sub (mul_nonneg hc (le_min hn (sq_nonneg _))) le_rfl).trans old
    · rw [ite_eq_right hl, sub_zero]
      exact few_particles hM he.le hn (le_of_not_ge hl) hnρ hnα
        (ha _ ⟨hn, le_of_not_ge hl⟩) hx he₀ hμ hp
  have h₁ := mul_le_mul_of_nonneg_left old he.le
  have h₂ := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr he')
  have h₃ := mul_nonneg (sq_nonneg ε)
    (price_nonneg hM (show min n M.ρ ∈ Icc 0 M.ρ from
      ⟨le_min hn hM.positive.le, min_le_right _ _⟩))
  unfold charge
  linarith

end RoundDrops.Model
