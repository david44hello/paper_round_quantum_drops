-- Copyright (C) Dave Goel 2026--now. See LICENSE and NOTICE for earlier material.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.Placement
public import RoundDrops.Bulk
public import RoundDrops.Reading
public import RoundDrops.Occupations
public import RoundDrops.BoundaryCost

/-!
# Ground-state block statistics and the dense phase

The count vector is defined on a finite probability space.
The supplied energy arrays use the block-volume convention.
The hypotheses specify row identities and pair estimates. Each
row contains half of every pair incident to that block.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
noncomputable section
namespace RoundDrops.BathGrid

variable {d : ℕ} {M : Model d} {δ γ μ p t : ℝ} {G : BathGrid M δ}

namespace Bath
variable (W : G.Bath γ μ p t)

def var (i : G.B) := ∫ ω, (W.n i ω-M.ρ)^2 ∂W.P
def mean (i : G.B) := ∫ ω, W.n i ω ∂W.P

theorem row (i : G.B) : W.localCost i + (∑ j, (W.Φ i j - W.J i j)/2) = -p := by
  have h := W.minimum
  have same := Finset.sum_congr (rfl : (Finset.univ : Finset G.B) = Finset.univ)
    (fun j _ => W.invariant j i)
  rw [same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  let _ : Nonempty G.B := ⟨i⟩
  exact mul_left_cancel₀ (show (Fintype.card G.B:ℝ) ≠ 0 by positivity) h

theorem n_meas (i : G.B) : Measurable (W.n i) :=
  (measurable_of_countable (density M γ δ)).comp (W.meas i)

theorem raw_meas (i : G.B) : Measurable (W.raw i) :=
  (measurable_of_countable (rawCount d γ δ)).comp (W.meas i)

theorem n_int (i : G.B) : Integrable (W.n i) W.P :=
  Integrable.of_finite

theorem raw_int (i : G.B) : Integrable (W.raw i) W.P :=
  Integrable.of_finite

theorem var_int (i : G.B) : Integrable (fun ω => (W.n i ω - M.ρ)^2) W.P :=
  Integrable.of_finite

theorem fluct {q : ℝ} (hq : 0 < q) (i) (h : W.var i ≤ q^2) :
    (∫ ω, |W.n i ω-M.ρ| ∂W.P) ≤ q :=
  mean_deviation_bound hq (W.n_int i) (W.var_int i) h

theorem first {q : ℝ} (hq : 0 < q) (i) (h : W.var i ≤ q^2) :
    |W.mean i - M.ρ| ≤ q := by
  have a : |∫ ω, W.n i ω - M.ρ ∂W.P| ≤ ∫ ω, |W.n i ω - M.ρ| ∂W.P :=
    abs_integral_le_integral_abs
  rw [integral_sub (W.n_int i) (integrable_const M.ρ), integral_const, probReal_univ,
    one_smul] at a
  exact a.trans (W.fluct hq i h)

theorem second (hM : M.Conditions) {q : ℝ} (hq : 0 < q) (i j)
    (hi : W.var i ≤ q^2) (hj : W.var j ≤ q^2) :
    (∫ ω, W.n i ω*W.n j ω ∂W.P) ≤ M.ρ^2 + closePacking d * (2*q) := by
  let D (k : G.B) (ω : W.Ω) := |W.n k ω - M.ρ|
  have hD (k) : Integrable (D k) W.P := ((W.n_int k).sub (integrable_const M.ρ)).abs
  have hprod : Integrable (fun ω => W.n i ω * W.n j ω) W.P :=
    Integrable.of_finite
  have h (ω) : W.n i ω*W.n j ω ≤ M.ρ^2 + closePacking d * (D i ω + D j ω) := by
    have hv : |W.n j ω| ≤ closePacking d := by
      rw [abs_of_nonneg (show 0 ≤ W.n j ω from (W.packed j ω).1)]
      exact (W.packed j ω).2
    have hr : |M.ρ| ≤ closePacking d := by rw [abs_of_pos hM.positive]; exact hM.packed
    have hh := Cut.product_error hv hr (le_refl (D i ω)) (le_refl (D j ω))
    linarith [(abs_le.mp hh).2]
  have cmp := integral_mono hprod (Integrable.of_finite) h
  have hi' : Integrable (fun ω => closePacking d * (D i ω + D j ω)) W.P :=
    Integrable.of_finite
  rw [integral_add (integrable_const _) hi',
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_add (hD i) (hD j)] at cmp
  refine cmp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    (hM.positive.le.trans hM.packed)))
  rw [two_mul]
  exact add_le_add (W.fluct hq i hi) (W.fluct hq j hj)

end Bath
end RoundDrops.BathGrid
