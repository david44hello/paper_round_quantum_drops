-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.GridSum
public import RoundDrops.Reference

/-!
# Densities constant on finitely many cells

The measurable cells may be arbitrary disjoint sets of the same positive
finite volume. The application takes half-open cubes of side δ.
-/

@[expose] public section
open MeasureTheory Set QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops

variable {d : ℕ} {B : Type*} [Fintype B] {M : Model d}

structure Cells (d : ℕ) (B : Type*) where
  region : B → Set (Pt d)
  meas : ∀ i, MeasurableSet (region i)
  disjoint : Pairwise (Function.onFun Disjoint region)
  q : ℝ
  pos : 0 < q
  size : ∀ i, volume (region i) = ENNReal.ofReal q

namespace Cells

variable (Q : Cells d B)

def step (u : B → ℝ) (x : Pt d) :=
  ∑ i, (Q.region i).indicator (fun _ => u i) x

theorem inside (u : B → ℝ) {i : B} {x : Pt d} (hx : x ∈ Q.region i) :
    Q.step u x = u i := by
  unfold step
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem hx _
  · intro j _ hj
    exact indicator_of_notMem (fun h => Set.disjoint_left.mp (Q.disjoint hj) h hx) _
  · simp

theorem outside (u : B → ℝ) {x : Pt d} (hx : ∀ i, x ∉ Q.region i) : Q.step u x = 0 :=
  Finset.sum_eq_zero fun i _ => indicator_of_notMem (hx i) _

theorem step_meas (u : B → ℝ) : Measurable (Q.step u) :=
  Finset.measurable_fun_sum _ (fun i _ => measurable_const.indicator (Q.meas i))

omit [Fintype B] in
theorem region_finite (i : B) : volume (Q.region i) ≠ ∞ := by
  rw [Q.size i]; finiteness

theorem integrable_step (u : B → ℝ) : Integrable (Q.step u) :=
  integrable_finsetSum _ (fun i _ =>
    (integrable_indicator_iff (Q.meas i)).mpr
      (integrableOn_const (Q.region_finite i) (hC := by finiteness)))

theorem step_integral (u : B → ℝ) : (∫ x, Q.step u x) = Q.q * ∑ i, u i := by
  unfold step
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_indicator_const _ (Q.meas i), measureReal_def, Q.size,
      ENNReal.toReal_ofReal Q.pos.le, smul_eq_mul]
  · intro i _
    exact (integrable_indicator_iff (Q.meas i)).mpr
      (integrableOn_const (Q.region_finite i) (hC := by finiteness))

theorem valid (hM : M.Conditions) {u : B → ℝ} (hu : ∀ i, u i ∈ Icc 0 M.ρ) :
    M.admissible (Q.step u) := by
  refine ⟨Q.step_meas u, fun x => ?_, Q.integrable_step u⟩
  by_cases h : ∃ i, x ∈ Q.region i
  · obtain ⟨i, hi⟩ := h
    rw [Q.inside u hi]; exact hu i
  · rw [Q.outside u (not_exists.mp h)]
    exact ⟨le_rfl, hM.positive.le⟩

theorem step_map {R : Type*} [AddCommMonoid R] (u : B → ℝ) (x : Pt d)
    (f : ℝ → R) (hf : f 0 = 0) :
    f (Q.step u x) = ∑ i, (Q.region i).indicator (fun _ => f (u i)) x := by
  by_cases h : ∃ i, x ∈ Q.region i
  · obtain ⟨i, hi⟩ := h
    rw [Q.inside u hi, Finset.sum_eq_single i]
    · rw [indicator_of_mem hi]
    · exact fun j _ hj => indicator_of_notMem
        (fun h => Set.disjoint_left.mp (Q.disjoint hj) h hi) _
    · simp
  · rw [Q.outside u (not_exists.mp h), hf]
    exact (Finset.sum_eq_zero fun i _ => indicator_of_notMem (not_exists.mp h i) _).symm

theorem step_L1 (u w : B → ℝ) :
    Model.discrepancy (Q.step u) (Q.step w) = ENNReal.ofReal (Q.q * ∑ i, |u i-w i|) := by
  let v := fun i => |u i-w i|
  have h (x) : |Q.step u x - Q.step w x| = Q.step v x := by
    by_cases hx : ∃ i, x ∈ Q.region i
    · obtain ⟨i, hi⟩ := hx
      rw [Q.inside u hi, Q.inside w hi, Q.inside v hi]
    · simp [Q.outside _ (not_exists.mp hx)]
  have nn : ∀ᵐ x, 0 ≤ Q.step v x := .of_forall fun x => by rw [← h]; positivity
  unfold Model.discrepancy
  simp_rw [h]
  rw [← ofReal_integral_eq_lintegral_ofReal (Q.integrable_step v) nn, Q.step_integral]

theorem step_en (u : B → ℝ) (f : ℝ → ℝ≥0∞) (hf : f 0 = 0) :
    (∫⁻ x, f (Q.step u x)) = ENNReal.ofReal Q.q * ∑ i, f (u i) := by
  simp_rw [Q.step_map u _ f hf]
  rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (Q.meas i)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [lintegral_indicator (Q.meas i), setLIntegral_const, Q.size i, mul_comm]

theorem well_integral (hM : M.Conditions) {u : B → ℝ} (hu : ∀ i, u i ∈ Icc 0 M.ρ) :
    (∫⁻ x, (M.W (Q.step u x)).toENNReal) = ENNReal.ofReal (Q.q * ∑ i, M.price (u i)) := by
  have h0 : M.W 0 = 0 := by simp [Model.W, (ground_reference M.gas hM.ground).zero]
  rw [Q.step_en u (fun x => (M.W x).toENNReal) (by simp [h0]), ENNReal.ofReal_mul Q.pos.le,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => Model.price_nonneg hM (hu i))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Model.price_eq hM (hu i), EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
    EReal.toReal_coe]

end Cells
end RoundDrops
