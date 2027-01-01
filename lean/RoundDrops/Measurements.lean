-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Deviation
public import RoundDrops.Coupling

/-!
# Finite observations of continuous configurations

A discrete label records the unwrapped counts and the partition. All
expectations of functions of this label use the same probability law.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW RoundDrops.Cut
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d n : ℕ} {M : Model d} {ψ : Sector M.gas n} {γ δ : ℝ}

structure Measurement (G : M.GridLaw ψ γ δ) where
  m : ℕ
  code : G.Ω → Fin m
  measurable : Measurable code
  X : Fin m → Blocks G.B
  Z : Fin m → Finset G.B
  raw : Fin m → G.B → ℝ
  cells : ∀ ω, G.Q.density (G.cell ω) (γ^d) = raw (code ω)
  fill : ∀ ω, G.u ω = filled (X (code ω)).A M.ρ (X (code ω)).n
  below : ∀ i j, (X i).n j ≤ raw i j
  counts : ∀ i, G.Q.q * (∑ j, raw i j) = γ^d*n

namespace Measurement

variable {G : M.GridLaw ψ γ δ} (T : Measurement G)

def w (i : Fin T.m) := (G.P.map T.code).real {i}

theorem w_nn (i : Fin T.m) : 0 ≤ T.w i := measureReal_nonneg

theorem expectation (f : Fin T.m → ℝ) :
    Integrable (fun ω => f (T.code ω)) G.P ∧
      (∫ ω, f (T.code ω) ∂G.P) = mean T.w f := by
  have hi : Integrable f (G.P.map T.code) := Integrable.of_finite
  refine ⟨hi.comp_measurable T.measurable, ?_⟩
  rw [← integral_map T.measurable.aemeasurable hi.aestronglyMeasurable,
    integral_fintype hi]
  rfl

theorem trace : ∑ i, T.w i = 1 := by
  simpa [mean] using (T.expectation (fun _ => 1)).2.symm

theorem energy_mean : Integrable G.cost G.P ∧
    (∫ ω, G.cost ω ∂G.P) = G.Q.q * mean T.w (fun i => (T.X i).body M G.K) := by
  have h : G.cost = fun ω => G.Q.q * (T.X (T.code ω)).body M G.K := by
    funext ω
    rw [GridLaw.cost, T.fill, Blocks.body]
  rw [h]
  obtain ⟨hi, he⟩ := T.expectation (fun i => (T.X i).body M G.K)
  exact ⟨hi.const_mul _, (integral_const_mul _ _).trans (congrArg (G.Q.q * ·) he)⟩

def errorAt (i : Fin T.m) :=
  G.Q.q * ∑ j, |T.raw i j - filled (T.X i).A M.ρ (T.X i).n j|

theorem mismatch_mean : Integrable G.mismatch G.P ∧
    (∫ ω, G.mismatch ω ∂G.P) = mean T.w T.errorAt := by
  have h : G.mismatch = fun ω => T.errorAt (T.code ω) := by
    funext ω
    rw [GridLaw.mismatch, T.cells, T.fill, errorAt]
  rw [h]
  exact T.expectation T.errorAt

theorem correct_counts {a : ℝ} (mass : ∀ i, (1-a)*(γ^d*n) ≤ G.Q.q * ∑ j, (T.X i).n j) :
    mean T.w T.errorAt ≤ a*(γ^d*n) +
      G.Q.q * mean T.w (fun i => totalDiff (T.X i).A M.ρ (T.X i).n) := by
  have he (i) := mul_le_mul_of_nonneg_left
    (collar_error (ρ := M.ρ) G.Q.pos (T.X i).A (T.raw i) (T.X i).n
      (T.below i) (T.counts i) (mass i)) (T.w_nn i)
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => he i
  simp only [mul_add, Finset.sum_add_distrib] at h
  rw [← Finset.sum_mul, T.trace, one_mul] at h
  unfold mean errorAt
  rw [Finset.mul_sum]
  simpa only [mul_left_comm G.Q.q] using h

/-- The mass and variance bounds for the two labels suffice for the
entire normalized mean mismatch. -/
theorem mismatch_bound (hM : M.Conditions) {t U a : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hu : 0 ≤ U) (hn : ∀ i j, 0 ≤ (T.X i).n j)
    (mass : ∀ i, (1-a)*(γ^d*n) ≤ G.Q.q * ∑ j, (T.X i).n j)
    (hc : mean T.w (fun i => ((T.X i).A.card:ℝ) + (T.Z i).card) ≤ 3*U)
    (hsmall : mean T.w (fun i => thin (T.Z i) (T.X i).n) ≤ t^2*U)
    (hvar : mean T.w (fun i => (∑ j, layer (T.X i).A M.ρ (T.X i).n j) +
        ∑ j, layer (T.Z i) M.ρ (T.X i).n j) ≤ 3*t^2*U) :
    (∫ ω, G.mismatch ω ∂G.P) ≤ a*(γ^d*n) + G.Q.q * (7*t*U) := by
  rw [T.mismatch_mean.2]
  exact (T.correct_counts mass).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mean_deviation ht ht' hM.positive.le hu T.w T.w_nn T.X T.Z hn hc hsmall hvar) G.Q.pos.le))

end Measurement
end RoundDrops.Model
