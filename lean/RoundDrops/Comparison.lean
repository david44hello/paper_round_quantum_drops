-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.Debit
public import RoundDrops.Absorb

/-!
# Comparison after measuring the block partition

The finite law may record the measured partition, the labels and every
block count. Attractions and the local energies can be conditional means
on these outcomes. All extensive energies are divided by one block volume.
-/

@[expose] public section
open Finset
noncomputable section
namespace RoundDrops.Cut

variable {d : ℕ} {M : Model d} {B : Type*} [DecidableEq B] [Fintype B]

namespace Blocks

variable (X : Blocks B)

def raw (K : B → B → ℝ) (ρ : ℝ) :=
  sparse X.A X.J X.localCost + exterior X.A K X.J X.n ρ

def body (M : Model d) (K : B → B → ℝ) :=
  energy K M.price (filled X.A M.ρ X.n)

/-- Explicit block estimates used in the finite comparison. -/
structure Estimates (M : Model d) (K : B → B → ℝ) (ε c N p r e : ℝ) : Prop where
  nn : ∀ i, 0 ≤ X.n i
  far : deep K X.A X.D
  near : crossing K X.A X.L
  one : ∀ i ∉ X.A, M.α/2 * (X.n i)^2 + p*X.n i + M.charge ε c (X.n i) -
    (if N ≤ X.n i then r else 0) ≤ X.localCost i
  pairs : ∀ i ∉ X.A, (∑ j, if j ∉ X.A then
    (X.J i j - K i j * X.n i * X.n j) / 2 else 0) ≤ p*X.n i
  crossPairs : ∀ i ∉ X.A, (∑ j, if j ∈ X.A then X.J i j - K i j*X.n i*X.n j else 0) ≤
    e * (if i ∈ X.G then 1 else 0)
  away : ∀ i ∉ X.A, i ∉ X.G → N ≤ X.n i →
    i ∈ X.D ∧ r ≤ ε/8 * payment K M.ρ c X.n i

variable {X} {K : B → B → ℝ} {ε c N p r e : ℝ}

theorem deep_nonneg (hk : ∀ i j, 0 ≤ K i j) (hc : 0 ≤ c)
    (est : X.Estimates M K ε c N p r e) : 0 ≤ X.deepSum K M.ρ c :=
  sum_nonneg fun i _ => add_nonneg
    (mul_nonneg hc (le_min (est.nn i) (sq_nonneg _)))
    (sum_nonneg fun j _ => div_nonneg (mul_nonneg (hk i j) (sq_nonneg _)) (by norm_num))

theorem net_bound (hM : M.Conditions) (symm : ∀ i j, K i j = K j i)
    (hk : ∀ i j, 0 ≤ K i j) (total : ∀ i, ∑ j, K i j = M.α)
    (he : 0 ≤ ε) (he' : ε ≤ 1/2) (hc : 0 ≤ c) (hr : 0 ≤ r) (hcut : 0 ≤ e)
    (est : X.Estimates M K ε c N p r e) :
    (1-2*ε)*X.body M K + ε*X.deepSum K M.ρ c - M.α/2*X.layerSum M.ρ -
      ε/8*X.deepSum K M.ρ c - (r+e)*X.G.card ≤ X.raw K M.ρ := by
  have h1 := budget hM symm hk total est.far est.near X.n est.nn he he' hc
  have h2 := sparse_bound symm total X.A X.localCost X.n est.one est.pairs
  have h3 := exterior_bound X.A X.G X.n M.ρ est.crossPairs hcut
  have h4 := error_count hk X.A X.G X.D M.ρ X.n est.nn hc he hr est.away
  unfold blockCost at h1
  simp only [sum_add_distrib] at h1
  unfold body deepSum layerSum raw
  linarith

end Blocks

theorem comparison {Ω : Type*} [Fintype Ω]
    (hM : M.Conditions) {K : B → B → ℝ} (symm : ∀ i j, K i j = K j i)
    (hk : ∀ i j, 0 ≤ K i j) (total : ∀ i, ∑ j, K i j = M.α)
    {ε c N p r e : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) (hc : 0 ≤ c)
    (hr : 0 ≤ r) (hcut : 0 ≤ e)
    (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (X : Ω → Blocks B)
    (est : ∀ i, 0 < w i → (X i).Estimates M K ε c N p r e)
    {C c₀ η f σ Z L G E T F m b t u : ℝ}
    (hC : 0 ≤ C)
    (support : σ = mean w (fun i => ((X i).G.card : ℝ)))
    (payment_mean : Z = mean w (fun i => (X i).deepSum K M.ρ c))
    (layer_mean : L = mean w (fun i => (X i).layerSum M.ρ))
    (functional : F = mean w (fun i => (X i).body M K))
    (measured : G + mean w (fun i => (X i).raw K M.ρ) - m*σ ≤ E)
    (cheap : M.α*L ≤ ε*Z + C*f)
    (deep : c₀*σ - C*f ≤ Z)
    (false_count : f ≤ η*σ + t*u)
    (glue : -T ≤ G + b*σ)
    (small : C*(1/2+ε/4)*η + (r+e+m) + b ≤ ε/4*c₀) :
    (1-2*ε)*F - C*(1/2+ε/4)*t*u ≤ E + T := by
  have hσ : 0 ≤ σ := by
    rw [support, mean]
    exact sum_nonneg fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _)
  have hZ : 0 ≤ Z := by
    rw [payment_mean, mean]
    apply sum_nonneg
    intro i _
    rcases (hw i).eq_or_lt with h|h
    · rw [← h,zero_mul]
    exact mul_nonneg (hw i) (Blocks.deep_nonneg hk hc (est i h))
  refine absorb he hC hσ hZ ?_ cheap deep false_count glue small
  have h (i) : w i * ((1-2*ε)*(X i).body M K + ε*(X i).deepSum K M.ρ c -
      M.α/2*(X i).layerSum M.ρ - ε/8*(X i).deepSum K M.ρ c -
      (r+e)*(X i).G.card) ≤ w i*(X i).raw K M.ρ := by
    rcases (hw i).eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left
      (Blocks.net_bound hM symm hk total he.le he' hc hr hcut (est i h)) (hw i)
  have hs := sum_le_sum (s := univ) fun i _ => h i
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] at hs
  rw [payment_mean, layer_mean, functional, support]
  rw [support] at measured
  unfold mean at *
  simp only [mul_sum, add_mul, mul_sub, mul_add] at *
  simp only [sum_add_distrib] at *
  simp only [mul_comm, mul_left_comm] at *
  linarith

end RoundDrops.Cut
