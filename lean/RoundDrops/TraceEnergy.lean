-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Removed

/-!
# Chemical and number terms for a tensor product

The tensor identity is stated for the Hamiltonian itself. Inserting
the chemical term uses the full distribution of the retained count.
-/

@[expose] public section
open MeasureTheory Set QuantumVDW
noncomputable section
namespace RoundDrops.BathGrid.Bath.Cleared

variable {d : ℕ} {M : Model d} {γ δ μ p t B : ℝ}
variable {G : BathGrid M δ} {W : G.Bath γ μ p t} {A D S : Finset G.B}
variable {Y : W.Cleared A D B} {n : G.B → ℕ}

theorem retained (Y : W.Cleared A D B) :
    (∑ i ∈ A, ∫ ω, Y.raw i ω ∂Y.P) =
      (∑ i ∈ A, ∫ ω, W.raw i ω ∂W.P) - Y.lost := by
  unfold lost
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Y.old_mean,show (∫ ω, Y.delta i ω ∂Y.P) =
    (∫ ω, W.raw i (Y.old ω) ∂Y.P) - ∫ ω, Y.raw i ω ∂Y.P from
    integral_sub Integrable.of_finite Integrable.of_finite]
  ring

namespace Product
variable (Z : Product S n Y)

theorem average_number :
    (∫ k : ℕ, (k:ℝ) ∂Z.state.P)/(δ/γ)^d =
      (∑ i ∈ A, ∫ ω, W.raw i ω ∂W.P) - Y.lost + ∑ i ∈ S, rawCount d γ δ (n i) := by
  rw [← Y.retained,← Z.counts, integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable,← integral_div]
  have eq (ω) : (Y.number S n ω:ℝ) / (δ/γ)^d =
      (∑ i ∈ A, Y.raw i ω) + ∑ i ∈ S, rawCount d γ δ (n i) := by
    simp only [number,raw,rawCount,Nat.cast_add,Nat.cast_sum,add_div,Finset.sum_div]
  simp_rw [eq]
  rw [integral_add Integrable.of_finite (integrable_const _),integral_const,probReal_univ,
    one_smul,integral_finsetSum _ (fun _ _ => Integrable.of_finite)]

theorem energy : Z.state.energy μ / (δ/γ)^d =
    Y.cost + isolated M γ δ μ S n - within A Z.J - between A Z.J := by
  rw [Model.Occupation.energy,integral_sub Z.state.finiteEnergy (Z.state.finiteCount.const_mul μ),
    integral_const_mul,sub_div,mul_div_assoc,Z.average_number,Z.total]
  unfold bare cost isolated
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

end Product
end RoundDrops.BathGrid.Bath.Cleared
