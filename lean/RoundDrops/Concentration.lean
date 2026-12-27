-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Surface
public import RoundDrops.Resize

/-!
# From deterministic stability to concentration of a random density

Good mass and an energy below a second threshold suffice. The proof
controls the two exceptional sets by outer measure.
-/

@[expose] public section

open MeasureTheory Set QuantumVDW RoundDrops.Published
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

/-- Part (b) of Proposition 2.1. -/
def DensityShape (M : Model d) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ε > 0, ∃ V₀ > 0, ∀ v : Pt d → ℝ, M.admissible v →
    V₀ ≤ (∫ x, v x) →
    M.functional v ≤ ENNReal.ofReal ((1+ε) * M.coefficient * (∫ x, v x) ^ exponent d) →
    M.close v (∫ x, v x) η

/-- Corollary 2.5 in the normalization of Section 1. -/
def RandomShape (M : Model d) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ε > 0, ∃ V₀ > 0, ∀ V : ℝ, V₀ ≤ V →
    ∀ D : M.Ensemble, (∫ ω, D.Y ω ∂D.P) ≤ (1+ε)*M.coefficient*V ^ exponent d →
    D.P.real {ω | ε*V < |D.mass ω - V|} ≤ ε →
    D.P.real {ω | ¬M.close (D.v ω) V η} ≤ η

private theorem change_threshold {a b q V m p A : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hb' : b ≤ a/4) (hq : 0 < q)
    (hqb : q ≤ b) (hq' : q ≤ 1/4) (hv : 0 < V)
    (hm : (1-q)*V ≤ m) (hp : 0 < p) (hp' : p < 1) (hA : 0 < A) :
    (1+b)*(A*V^p) ≤ (1+a)*A*m^p := by
  have hfactor : 1+b ≤ (1+a)*(1-q) := by nlinarith
  have hpow := power_lower hp hp' hq.le (by linarith) hv hm
  calc
    _ ≤ (1+a)*(1-q)*(A*V^p) := mul_le_mul_of_nonneg_right hfactor (by positivity)
    _ = (1+a)*A*((1-q)*V^p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

theorem random_shape (hM : M.Conditions) (ab : Profiles M)
    (lower : M.DensityLower) (shape : M.DensityShape) : M.RandomShape := by
  intro η hη
  have ha := coefficient_of_bounds hM (tension_bounds ab)
  obtain ⟨hp, hp'⟩ := exponent_bounds M.gas.dim
  obtain ⟨a, ha', U, hu, det⟩ := shape (η/4) (by positivity)
  let b := min (a/4) (1/4)
  have hb : 0 < b := lt_min (by positivity) (by norm_num)
  have hba : b ≤ a/4 := min_le_left _ _
  let q := min b (min (η/4) (η*b/8))
  have hq : 0 < q := lt_min hb (lt_min (by positivity) (by positivity))
  have hqb : q ≤ b := min_le_left _ _
  have hq1 : q ≤ 1/4 := hqb.trans (min_le_right _ _)
  have hqη : q ≤ η/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hqη' : q ≤ η*b/8 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨W, hw, low⟩ := lower q hq
  refine ⟨q, hq, 2*max U W, by exact mul_pos (by norm_num) (hu.trans_le (le_max_left _ _)), ?_⟩
  intro V hV D hmean hmass
  have hv : 0 < V := by linarith [le_max_left U W]
  have hv₀ : max U W ≤ (1-q)*V := by nlinarith
  obtain ⟨hvU, hvW⟩ := max_le_iff.mp hv₀
  let S := {ω | q*V < |D.mass ω - V|}
  let C := M.coefficient * V ^ exponent d
  let T := {ω | (1+b)*C < D.Y ω}
  have hc : 0 < C := mul_pos ha (Real.rpow_pos_of_pos hv _)
  have good {ω : D.Ω} (hω : ω ∉ S) : |D.mass ω - V| ≤ q*V := le_of_not_gt hω
  have hlo {ω : D.Ω} (hω : ω ∉ S) : (1-q)*V ≤ D.mass ω := by
    linarith [(abs_le.mp (good hω)).1]
  have hlow (ω : D.Ω) (hω : ω ∉ S) : (1-2*q)*C ≤ D.Y ω := by
    have h := D.lower_on_mass hq (by linarith) hv hvW ha low ω (hlo hω)
    exact (mul_le_mul_of_nonneg_right (show 1-2*q ≤ (1-q)^2 by nlinarith) hc.le).trans h
  rw [mul_assoc] at hmean
  have ht : b * D.P.real T ≤ q + 2*q + D.P.real S :=
    le_of_mul_le_mul_right (upper_tail D.integrable D.nonneg (by positivity)
      hc.le hb hlow hmean) hc
  change D.P.real S ≤ q at hmass
  have htail : D.P.real T ≤ η/2 := (mul_le_mul_iff_right₀ hb).mp (by linarith)
  have hsub : {ω | ¬M.close (D.v ω) V η} ⊆ S ∪ T := by
    intro ω hbad
    by_contra hω
    obtain ⟨hs, ht'⟩ := not_or.mp hω
    have hm := hlo hs
    have hmv : 0 < D.mass ω := hu.trans_le (hvU.trans hm)
    have hprice := (le_of_not_gt ht').trans
      (change_threshold ha' hb hba hq hqb hq1 hv hm hp hp' ha)
    have henergy := (D.energy ω).symm.le.trans (ENNReal.ofReal_le_ofReal hprice)
    obtain ⟨z, hz⟩ := det (D.v ω) (D.valid ω) (hvU.trans hm) henergy
    apply hbad
    refine ⟨z, (resize hM ab _ hmv hv z).trans ((add_le_add_left hz _).trans ?_)⟩
    change ENNReal.ofReal (η/4 * D.mass ω) + ENNReal.ofReal |D.mass ω - V| ≤ _
    rw [← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hd := good hs
    have hbound : D.mass ω ≤ 2*V := by nlinarith [(abs_le.mp hd).2]
    nlinarith
  exact (measureReal_mono hsub).trans ((measureReal_union_le S T).trans (by linarith))

end RoundDrops.Model
