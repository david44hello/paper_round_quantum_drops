-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Tensor.Weak

/-! # Linearity in the direction of a weak derivative -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ContDiff
noncomputable section

namespace QuantumVDW.Tensor.IsWeak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasureSpace E] [BorelSpace E]

omit [BorelSpace E] in
lemma dir_smul {f g : E → ℂ} {w : E} (h : IsWeak f g w) (c : ℝ) :
    IsWeak f (fun x => (c : ℂ) * g x) (c • w) := by
  intro u hu hc
  simp only [map_smul, smul_eq_mul, Complex.ofReal_mul, mul_assoc, integral_const_mul,
    h u hu hc, mul_neg, mul_left_comm (f _) (c : ℂ)]

lemma dir_sum {ι : Type*} (s : Finset ι) {f : E → ℂ} {g : ι → E → ℂ} {w : ι → E}
    (h : ∀ i ∈ s, IsWeak f (g i) (w i))
    (hf : LocallyIntegrable f) (hg : ∀ i ∈ s, LocallyIntegrable (g i)) :
    IsWeak f (fun x => ∑ i ∈ s, g i x) (∑ i ∈ s, w i) := by
  intro u hu hc
  simp only [map_sum,Complex.ofReal_sum,Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ fun i hi => integrable_mul_test (hg i hi) hu.continuous hc,
    integral_finsetSum _ fun i _ => integrable_mul_test hf (continuous_dir hu (w i)) (compact_dir hc (w i)),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i hi => h i hi u hu hc

lemma dir_add {f g k : E → ℂ} {w v : E}
    (h : IsWeak f g w) (h' : IsWeak f k v)
    (hf : LocallyIntegrable f) (hg : LocallyIntegrable g) (hk : LocallyIntegrable k) :
    IsWeak f (fun x => g x + k x) (w + v) := by
  intro u hu hc
  simp only [map_add,Complex.ofReal_add,add_mul,mul_add]
  rw [integral_add (integrable_mul_test hg hu.continuous hc)
      (integrable_mul_test hk hu.continuous hc),
    integral_add (integrable_mul_test hf (continuous_dir hu w) (compact_dir hc w))
      (integrable_mul_test hf (continuous_dir hu v) (compact_dir hc v)),
    h u hu hc, h' u hu hc, neg_add]

end QuantumVDW.Tensor.IsWeak
