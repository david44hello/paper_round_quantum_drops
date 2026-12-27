-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

/-!
# Paying the wall errors

All extensive quantities in the comparison are divided by the volume
of one block. Wall counts and false-label counts retain their multiplicity.
-/

@[expose] public section
open Filter Topology
namespace RoundDrops.Cut

/-- Proposition 3.3 after the cut and expectation. Each nonnegative error
is kept separate to expose which choices can absorb it. -/
theorem absorb {ε α C c η f σ Z L G E T F e b w u : ℝ}
    (he : 0 < ε) (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hZ : 0 ≤ Z)
    (balance : G + (1-2*ε)*F + ε*Z - α/2*L - ε/8*Z - e*σ ≤ E)
    (cheap : α*L ≤ ε*Z + C*f) (deep : c*σ - C*f ≤ Z)
    (false_count : f ≤ η*σ + w*u) (glue : -T ≤ G + b*σ)
    (small : C*(1/2+ε/4)*η + e + b ≤ ε/4*c) :
    (1-2*ε)*F - C*(1/2+ε/4)*w*u ≤ E + T := by
  have h₁ := mul_le_mul_of_nonneg_left deep (show 0 ≤ ε/4 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left false_count (show 0 ≤ C*(1/2+ε/4) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right small hσ
  linarith [mul_nonneg he.le hZ]

/-- The block-size error on the sparse side of a cut is charged to the
deep payment when the site is outside the active wall. -/
theorem sparse_error {r ε c z : ℝ} (he : 0 ≤ ε)
    (small : r ≤ ε/8*c) (active : c ≤ z) : r ≤ ε/8*z :=
  small.trans (mul_le_mul_of_nonneg_left active (by positivity))

/-- The energy condition required by the comparison follows for a
sufficiently small excess per particle. -/
theorem activate {N E U C t : ℝ} (hn : 0 < N) (hc : 0 < C) (ht : 0 ≤ t)
    (mass : N ≤ C*(U+E)) (small : C*E ≤ N/2) (tiny : 2*C*E ≤ t*N) :
    0 < U ∧ E ≤ t*U := by
  have h : N ≤ 2*C*U := by linarith
  constructor
  · exact pos_of_mul_pos_right (hn.trans_le h) (by positivity)
  · exact le_of_mul_le_mul_left (tiny.trans ((mul_le_mul_of_nonneg_left h ht).trans_eq
      (by ring))) (by positivity : 0 < 2*C)

/-- Passage to a sufficiently large torus when the pressure term
and the final finite-volume error both tend to zero. -/
theorem remove_pressure {p r F : ℕ → ℝ} {ε s : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1/8) (hs : 0 < s)
    (hp : Tendsto p atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, (1-2*ε)*F n - r n ≤ s + p n) :
    ∀ᶠ n in atTop, F n ≤ (1+6*ε)*s := by
  have ht : Tendsto (fun i => p i + r i) atTop (𝓝 0) := by simpa using hp.add hr
  have hpos : 0 < 1-2*ε := by linarith
  have hfactor : 1+ε ≤ (1-2*ε)*(1+6*ε) := by nlinarith
  filter_upwards [h, ht.eventually (gt_mem_nhds (mul_pos he hs))] with n hn hg
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right hfactor hs.le]) hpos

/-- The pressure of the minimizing state forces the dense fraction
to approach one. This argument allows the rate to depend on the pressure. -/
theorem dense_limit {p e θ : ℕ → ℝ} {P : ℝ}
    (hP : 0 < P) (hp : Tendsto p atTop (𝓝 P)) (he : Tendsto e atTop (𝓝 0))
    (ht : ∀ᶠ n in atTop, θ n ≤ 1)
    (cmp : ∀ᶠ n in atTop, (1-θ n)*p n ≤ e n) :
    Tendsto θ atTop (𝓝 1) := by
  have hlim : Tendsto (fun n => 1 - e n / p n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (he.div hp hP.ne')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ht
  filter_upwards [cmp, hp.eventually (lt_mem_nhds hP)] with n hn hp'
  linarith [(le_div_iff₀ hp').mpr hn]

theorem bulk_variance {θ var : ℕ → ℝ} {C q : ℝ} (hq : 0 < q)
    (ht : Tendsto θ atTop (𝓝 1))
    (hv : ∀ᶠ n in atTop, var n ≤ q/2 + C*(1-θ n)) :
    ∀ᶠ n in atTop, var n ≤ q := by
  have hlim : Tendsto (fun n => q/2 + C*(1-θ n)) atTop (𝓝 (q/2)) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub ht).const_mul C).const_add (q/2)
  filter_upwards [hv, hlim.eventually (gt_mem_nhds (half_lt_self hq))] with n h h' using h.trans h'.le

end RoundDrops.Cut
