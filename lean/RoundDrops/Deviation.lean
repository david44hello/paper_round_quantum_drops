-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.Comparison

/-!
# Deviation of the filled blocks from the observed counts

Quadratic errors are converted to linear ones with a freely chosen
positive parameter. The density correction due to the collar is charged
only to the actual number of particles.
-/

@[expose] public section
open Finset
noncomputable section
namespace RoundDrops.Cut

variable {B : Type*} [Fintype B] [DecidableEq B]

def totalDiff (A : Finset B) (ρ : ℝ) (n : B → ℝ) := ∑ i, |n i - filled A ρ n i|

def variation (A Z : Finset B) (ρ : ℝ) (n : B → ℝ) (i : B) :=
  layer A ρ n i + layer Z ρ n i

omit [Fintype B] in
theorem point_deviation {t ρ : ℝ} (ht : 0 < t) (hρ : 0 ≤ ρ)
    (A Z : Finset B) (n : B → ℝ) (hn : ∀ i, 0 ≤ n i) (i : B) :
    t * |n i - filled A ρ n i| ≤ t * (if i ∈ Z then 0 else n i) +
      ((if i ∈ A then t^2 else 0) + (if i ∈ Z then t^2 else 0)) + variation A Z ρ n i := by
  have h1 : t * |n i-ρ| ≤ t^2 + (n i-ρ)^2 := by
    nlinarith [sq_nonneg (t - |n i-ρ|), sq_abs (n i-ρ), sq_nonneg t, sq_nonneg (n i-ρ)]
  have h2 : |n i-min (n i) ρ| ≤ |n i-ρ| := by
    rcases le_total (n i) ρ with h | h
    · simp [min_eq_left h]
    · rw [min_eq_right h]
  have h3 : |n i-min (n i) ρ| ≤ n i := by
    rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    exact sub_le_self _ (le_min (hn i) hρ)
  have h4 := (mul_le_mul_of_nonneg_left h2 ht.le).trans h1
  have h5 := mul_le_mul_of_nonneg_left h3 ht.le
  by_cases ha : i ∈ A <;> by_cases hz : i ∈ Z <;>
    simp only [variation, layer, filled, ha, hz, ↓reduceIte] <;>
    linarith [mul_nonneg ht.le (hn i), sq_nonneg t, sq_nonneg (n i-ρ)]

theorem deviation {t ρ : ℝ} (ht : 0 < t) (hρ : 0 ≤ ρ)
    (X : Blocks B) (Z : Finset B) (hn : ∀ i, 0 ≤ X.n i) :
    t * totalDiff X.A ρ X.n ≤ t * thin Z X.n +
      t^2 * (X.A.card + (Z.card:ℝ)) +
      ((∑ i, layer X.A ρ X.n i) + ∑ i, layer Z ρ X.n i) := by
  have h := sum_le_sum (s := univ) fun i _ => point_deviation ht hρ X.A Z X.n hn i
  have hh (U : Finset B) : (∑ i, if i ∈ U then t^2 else 0) = t^2 * U.card := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
  simp only [variation, sum_add_distrib, ← mul_sum, hh] at h
  rw [totalDiff, thin]
  linarith

theorem mean_deviation {Ω : Type*} [Fintype Ω] {ρ t U : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) (hρ : 0 ≤ ρ) (hU : 0 ≤ U)
    (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (X : Ω → Blocks B) (Z : Ω → Finset B)
    (hn : ∀ i j, 0 ≤ (X i).n j)
    (hc : mean w (fun i => ((X i).A.card:ℝ) + (Z i).card) ≤ 3*U)
    (hsmall : mean w (fun i => thin (Z i) (X i).n) ≤ t^2*U)
    (hvar : mean w (fun i => (∑ j, layer (X i).A ρ (X i).n j) +
        ∑ j, layer (Z i) ρ (X i).n j) ≤ 3*t^2*U) :
    mean w (fun i => totalDiff (X i).A ρ (X i).n) ≤ 7*t*U := by
  have h := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (deviation ht hρ (X i) (Z i) (hn i)) (hw i)
  have h₁ := mul_le_mul_of_nonneg_left hc (sq_nonneg t)
  have h₂ := mul_le_mul_of_nonneg_left hsmall ht.le
  apply le_of_mul_le_mul_left _ ht
  have h₃ := mul_le_of_le_one_left (mul_nonneg (sq_nonneg t) hU) ht'
  unfold mean at *
  simp only [mul_sum, mul_add, sum_add_distrib] at h h₁ h₂ hvar ⊢
  simp only [mul_comm, mul_left_comm, mul_assoc] at h h₁ h₂ hvar ⊢
  linarith

/-- Correcting the physical volume by the collar. -/
theorem collar_error {q V a ρ : ℝ} (hq : 0 < q)
    (A : Finset B) (x n : B → ℝ) (below : ∀ i, n i ≤ x i)
    (count : q * (∑ i, x i) = V) (mass : (1-a)*V ≤ q * ∑ i, n i) :
    q * (∑ i, |x i - filled A ρ n i|) ≤ a*V + q * totalDiff A ρ n := by
  have hh (i) : |x i - filled A ρ n i| ≤ (x i - n i) + |n i-filled A ρ n i| := by
    simpa only [abs_of_nonneg (sub_nonneg.mpr (below i))] using
      abs_sub_le (x i) (n i) (filled A ρ n i)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun i _ => hh i) hq.le).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, mul_add, mul_sub, count, totalDiff]
  linarith

end RoundDrops.Cut
