-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.DirichletPrice

/-!
# Fixed-count sector of a measured block

The old lower bound above the cutoff comes from the single-block part
of Lemma 7.2 of the companion paper. The separate corridor estimate
is the Dirichlet restriction and tiling of Lemmas 2.1 and 2.2(a).
The two corrections from the chemical potential and the pair error
are accounted for here.
-/

@[expose] public section
open MeasureTheory Filter Topology Set QuantumVDW RoundDrops.Published
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

structure Cutoff (M : Model d) (ε N : ℝ) : Prop where
  pos : 0 < N
  density : N ≤ M.ρ/2
  strength : M.α*N ≤ -M.μ/4
  small : ∀ y ∈ Icc 0 N, M.a y ≤ ε/4*(-M.μ)*y

theorem choose_cutoff (hM : M.Conditions) (dilute : Dilute M)
    {ε : ℝ} (he : 0 < ε) : ∃ N, M.Cutoff ε N := by
  obtain ⟨N, hN, hρ, hα, h⟩ := dilute_cutoff hM dilute he
  exact ⟨N, hN, hρ, hα, h⟩

theorem sector_old (hM : M.Conditions) {ε N c μ p k r n x e : ℝ}
    (cut : M.Cutoff ε N) (he : ε ≤ 1) (hc : c ≤ -M.μ/4)
    (hμ : μ ≤ 0) (hp : p + |μ-M.μ| ≤ ε/4*(-M.μ))
    (hk : k + |p| * closePacking d ≤ r) (data : M.SectorData N c μ k n x e) :
    c*penalty M.ρ n - (if N ≤ n then r else 0) ≤ M.net μ p n x e := by
  obtain ⟨hn, hcp, hx, h0, old, _⟩ := data
  unfold net
  split
  next hy =>
    have hpn := (mul_le_mul_of_nonneg_right (le_abs_self p) hn).trans
      (mul_le_mul_of_nonneg_left hcp (abs_nonneg p))
    linarith [old hy]
  next hy =>
    have ha := (mul_le_mul_of_nonneg_left (le_of_not_ge hy) hM.strength.le).trans cut.strength
    have hμ₀ := hM.negative
    have hδ : p + (μ-M.μ) ≤ -M.μ/4 := by
      nlinarith [le_abs_self (μ-M.μ)]
    have hpen : 0 ≤ penalty M.ρ n := le_min hn (sq_nonneg _)
    have hpay := (mul_le_mul_of_nonneg_right hc hpen).trans
      (mul_le_mul_of_nonneg_left (min_le_left n ((n-M.ρ)^2)) (by linarith : 0 ≤ -M.μ/4))
    linarith [mul_le_mul_of_nonneg_right hδ hn, mul_le_mul_of_nonneg_right ha hn,
      mul_le_mul_of_nonpos_left hx hμ, mul_nonpos_of_nonpos_of_nonneg hμ₀.le hn]

/-- Uniform form of the one-block estimate. The tolerance k may be chosen
after the target error r but before the state and the particle count. -/
theorem sector_price (hM : M.Conditions) {ε N r : ℝ}
    (cut : M.Cutoff ε N) (he : 0 < ε) (he' : ε ≤ 1) (hr : 0 < r) :
    ∃ k > 0, ∀ {c μ p n x e : ℝ}, 0 ≤ c → c ≤ -M.μ/4 → μ ≤ 0 →
      |p| + |μ-M.μ| ≤ k → M.SectorData N c μ k n x e →
      M.α/2*n^2 + p*n + M.charge ε c n - (if N ≤ n then r else 0) ≤ e - μ*x := by
  obtain ⟨δ, hd, hu⟩ := corridor_uniform hM (show 0 < r/2 by positivity)
  have hpck := hM.positive.trans_le hM.packed
  have hneg := neg_pos.mpr hM.negative
  let k := min δ (min (ε/4*(-M.μ)) (r/2/(1+closePacking d)))
  have hk : 0 < k := lt_min hd (lt_min (by positivity) (by positivity))
  have hsmall := (le_div_iff₀ (by positivity : 0 < 1+closePacking d)).mp
    (show k ≤ r/2/(1+closePacking d) from (min_le_right _ _).trans (min_le_right _ _))
  refine ⟨k, hk, ?_⟩
  intro c μ p n x e hc hc' hμ hδ data
  have hp : p + |μ-M.μ| ≤ ε/4*(-M.μ) :=
    (add_le_add (le_abs_self p) le_rfl).trans (hδ.trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hp' : |p| ≤ k := by linarith [abs_nonneg (μ-M.μ)]
  have hs : k + |p| * closePacking d ≤ r := by
    linarith [mul_le_mul_of_nonneg_right hp' hpck.le]
  have old := sector_old hM cut he' hc' hμ hp hs data
  obtain ⟨hn, _, hx, h0, _, corridor⟩ := data
  have chargeBound := one_block hM he he' hc hn cut.density cut.strength cut.small
    hx h0 hμ hp old
  suffices h : N ≤ n → n ≤ M.ρ → M.a n - (r - (|μ-M.μ|+|p|)*M.ρ) ≤ e by
    specialize chargeBound h
    unfold net at chargeBound
    linarith
  intro hN hρ
  have hclose := from_thinned hM (r := r/2) ⟨hn,hρ⟩ (corridor hN hρ) (by
    intro Ω m P hP f hf hi
    exact hu n ⟨hn,hρ⟩ P f (by
      filter_upwards [hf] with ω hω
      exact ⟨hω.1, hω.2.trans (min_le_left _ _)⟩) hi)
  linarith [mul_le_mul_of_nonneg_right hδ hM.positive.le,
    mul_le_mul_of_nonneg_left hM.packed hk.le]

end RoundDrops.Model
