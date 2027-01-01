-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions
public import RoundDrops.Reading
public import RoundDrops.SplitCost

/-!
# Addition of the individual wall estimates

Each active block is assigned to its own wall on that outcome.
The cost beyond the final threshold is paid in the region beyond
the chosen cut. Nonnegativity is used only for positive-weight outcomes.
-/

@[expose] public section
open MeasureTheory Set QuantumVDW RoundDrops.Cut Finset
noncomputable section
namespace RoundDrops.Published.WallBounds

variable {d n : ℕ} {M : Model d} {ψ : Sector M.gas n} {γ δ R : ℝ}
variable {hp : M.gas.normalized {x | ∀ j, |x j| < R} ψ}
variable {T : Model.Reading hp γ δ} {ε c c₀ C η m b U E pL tail : ℝ}
variable (W : WallBounds T ε c c₀ C η m b U E pL tail)

def f := mean T.weights (fun i => ∑ w, W.defects i w)

theorem group_sum {I B : Type} [Fintype I] [DecidableEq I] (S : Finset B)
    (owner : B → I) (x : B → ℝ) :
    (∑ w, ∑ j ∈ S, if owner j = w then x j else 0) = ∑ j ∈ S, x j := by
  rw [sum_comm]
  simp

theorem add_means {I J : Type} [Fintype I] [Fintype J] (p : I → ℝ) (x : J → I → ℝ) :
    (∑ j, mean p (x j)) = mean p (fun i => ∑ j, x j i) := by
  unfold mean
  rw [sum_comm]
  simp only [mul_sum]

theorem cheap : M.α*T.edgeVariance ≤ ε*T.distantPayment c + C*W.f := by
  have h := sum_le_sum (s := univ) (fun w _ => W.oneCut w)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at h
  simp only [add_means,group_sum] at h
  exact h

theorem one_deep (hg : 0 < γ) (hc : 0 ≤ c) (i : Fin T.m) (hi : 0 < T.weights i) :
    c₀*((T.X i).G.card:ℝ) - C*(∑ w, W.defects i w) ≤ (T.X i).deepSum T.K M.ρ c := by
  have h := sum_le_sum (s := univ) (fun w _ => W.onePrice i hi w)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,group_sum,sum_const,nsmul_eq_mul,mul_one] at h
  refine h.trans ?_
  rw [sum_comm,Blocks.deepSum]
  have mask : (∑ j ∈ (T.X i).D, payment T.K M.ρ c (T.X i).n j) =
      ∑ j, if j ∈ (T.X i).D then payment T.K M.ρ c (T.X i).n j else 0 := by simp
  rw [mask]
  apply Finset.sum_le_sum
  intro j _
  rw [sum_eq_single (W.owner i j)]
  · simp only [eq_self,true_and]
    split_ifs with hfar hj
    · exact le_rfl
    · exact (hj (W.deep i hi j ((W.level _).trans_lt hfar))).elim
    · exact add_nonneg (mul_nonneg hc (le_min (T.nn hg i j) (sq_nonneg _)))
        (Finset.sum_nonneg fun k _ => div_nonneg (mul_nonneg (T.pos j k) (sq_nonneg _)) (by norm_num))
    · exact le_rfl
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

theorem price (hg : 0 < γ) (hc : 0 ≤ c) :
    c₀*T.wallCount - C*W.f ≤ T.distantPayment c := by
  unfold Model.Reading.wallCount f Model.Reading.distantPayment mean
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum ?_
  intro i _
  rcases (show 0 ≤ T.weights i from measureReal_nonneg).eq_or_lt with hi|hi
  · simp [← hi]
  · rw [mul_left_comm c₀,mul_left_comm C,← mul_sub]
    exact mul_le_mul_of_nonneg_left (W.one_deep hg hc i hi) hi.le

end RoundDrops.Published.WallBounds
