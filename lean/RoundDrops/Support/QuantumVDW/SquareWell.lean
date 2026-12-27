-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace QuantumVDW

variable {d : ℕ}

lemma eucl_eq_norm (x : Pt d) : eucl x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := by
  simp [eucl, EuclideanSpace.norm_eq]

lemma continuous_eucl : Continuous (eucl : Pt d → ℝ) := by
  unfold eucl; fun_prop

lemma eucl_neg (x : Pt d) : eucl (-x) = eucl x := by simp [eucl]

lemma eucl_sub_comm (x y : Pt d) : eucl (x - y) = eucl (y - x) := by
  rw [← eucl_neg, neg_sub]

lemma eucl_nonneg (x : Pt d) : 0 ≤ eucl x := Real.sqrt_nonneg _

lemma norm_le_eucl (x : Pt d) : ‖x‖ ≤ eucl x := by
  refine (pi_norm_le_iff_of_nonneg (eucl_nonneg x)).2 fun i => ?_
  rw [Real.norm_eq_abs, eucl]
  refine Real.abs_le_sqrt ?_
  exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

end QuantumVDW
