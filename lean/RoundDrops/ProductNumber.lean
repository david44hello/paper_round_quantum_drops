-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Removed

/-!
# Accuracy of the random number of particles

The number pushed forward from the joint count law includes all retained
particles of the core and the rounded numbers in the inserted blocks.
-/

@[expose] public section
open MeasureTheory QuantumVDW Finset
noncomputable section
namespace RoundDrops.BathGrid

variable {d : ℕ} {M : Model d} {γ δ μ p t B R C gap : ℝ}
variable {G : BathGrid M δ} {W : G.Bath γ μ p t} {v : Pt d → ℝ}

theorem total_density (pl : G.Placement v C R gap) :
    ∑ i, G.u v i = (∑ _i ∈ G.core v, M.ρ) + ∑ i ∈ G.layer v, G.u v i := by
  have h (i) : G.u v i = (if i ∈ G.core v then M.ρ else 0) +
      (if i ∈ G.layer v then G.u v i else 0) := by
    by_cases hi : i ∈ G.core v
    · have h' := G.mem_core.mp hi
      have hj : i ∉ G.layer v := fun he => (G.mem_layer.mp he).2.ne h'
      simp [hi,hj,h']
    · have hl := lt_of_le_of_ne (pl.values i).2 (fun he => hi (G.mem_core.mpr he))
      by_cases hj : i ∈ G.layer v
      · simp [hi,hj]
      have hz := le_antisymm (not_lt.mp fun hpos => hj (G.mem_layer.mpr ⟨hpos,hl⟩))
        (pl.values i).1
      simp [hi,hj,hz]
  conv_lhs => arg 2; ext i; rw [h i]
  simp [sum_add_distrib]

theorem load_sum (ha : Accuracy M γ δ μ gap t) (pl : G.Placement v C R gap) :
    |(∑ i ∈ G.layer v, rawCount d γ δ (G.loading v γ i)) - ∑ i ∈ G.layer v, G.u v i|
      ≤ (G.layer v).card*t := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (i) (hi : i ∈ G.layer v) : |rawCount d γ δ (G.loading v γ i) - G.u v i| ≤ t := by
    simp only [loading, ite_eq_left hi]
    have h' := raw_approx ha _ (pl.values i).1 G.hd
    rw [abs_of_nonpos (sub_nonpos.mpr h'.2)]
    linarith [h'.1]
  exact (sum_le_sum h).trans_eq (by rw [sum_const, nsmul_eq_mul])

namespace Bath.Cleared
variable (Y : W.Cleared (G.core v) (G.fringe (G.core v)) B)

theorem raw_sum (ω : Y.Ω) :
    (Y.number (G.layer v) (G.loading v γ) ω:ℝ)/(δ/γ)^d =
      (∑ i ∈ G.core v, Y.raw i ω) +
      ∑ i ∈ G.layer v, rawCount d γ δ (G.loading v γ i) := by
  simp only [number, raw, rawCount, Nat.cast_add, Nat.cast_sum, add_div, sum_div]

theorem count_bound (hM : M.Conditions) (pl : G.Placement v C R gap)
    (ha : Accuracy M γ δ μ gap t) (var : ∀ i, W.var i ≤ t^2) :
    (∫ ω, |(Y.number (G.layer v) (G.loading v γ) ω:ℝ)/(δ/γ)^d - ∑ i, G.u v i| ∂Y.P)
      ≤ (((G.core v).card:ℝ)+(G.layer v).card) * ((2+2*closePacking d)*t) := by
  have h (ω) : |(Y.number (G.layer v) (G.loading v γ) ω:ℝ)/(δ/γ)^d - ∑ i, G.u v i| ≤
      (∑ i ∈ G.core v, |Y.raw i ω-M.ρ|) + (G.layer v).card*t := by
    rw [Y.raw_sum, total_density pl, add_sub_add_comm, ← sum_sub_distrib]
    exact (abs_add_le _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) (load_sum ha pl))
  have hi := integral_mono (μ := Y.P) Integrable.of_finite Integrable.of_finite h
  rw [integral_add Integrable.of_finite (integrable_const _), integral_const,
    probReal_univ, one_smul, integral_finsetSum _ (fun _ _ => Integrable.of_finite)] at hi
  have hsum := sum_le_sum (s := G.core v) fun i hi => Y.count hM ha var i hi
  rw [sum_const,nsmul_eq_mul] at hsum
  have hh : t ≤ (2+2*closePacking d)*t := by
    linarith [ha.small, mul_pos (hM.positive.trans_le hM.packed) ha.small]
  rw [add_mul]
  exact hi.trans (add_le_add hsum (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)))

namespace Product
variable {Y} (Z : Product (G.layer v) (G.loading v γ) Y)

theorem count_scaled (hM : M.Conditions) (pl : G.Placement v C R gap)
    (ha : Accuracy M γ δ μ gap t) (var : ∀ i, W.var i ≤ t^2)
    {ε : ℝ} (hR : 0 < R) (budget : (2+2*closePacking d)*t*3^d ≤ ε) :
    (∫ n : ℕ, |γ^d*n - ∫ y, v y| ∂Z.state.P) ≤ ε*R^d := by
  have hd := G.hd
  have hg := ha.pos
  rw [← Z.counts, integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  have eq (n : ℕ) : |γ^d*n - ∫ y, v y| = δ^d * |(n:ℝ)/(δ/γ)^d - ∑ i, G.u v i| := by
    rw [pl.mass, show γ^d*(n:ℝ) = δ^d*((n:ℝ)/(δ/γ)^d) by rw [div_pow]; field_simp,
      ← mul_sub, abs_mul, abs_of_pos (pow_pos hd d)]
  simp_rw [eq]
  rw [integral_const_mul]
  have h := mul_le_mul_of_nonneg_left (Y.count_bound hM pl ha var) (pow_pos hd d).le
  refine h.trans ?_
  rw [← mul_assoc]
  have ht := ha.small
  have hp := hM.positive.trans_le hM.packed
  refine (mul_le_mul_of_nonneg_right pl.count (by positivity :
    0 ≤ (2+2*closePacking d)*t)).trans ?_
  linarith [mul_le_mul_of_nonneg_right budget (pow_pos hR d).le]

end Product
end Bath.Cleared
end RoundDrops.BathGrid
