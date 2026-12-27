-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Results

/-!
# The normalized three-dimensional square well

Adapted from the companion paper's hard-sphere examples. The extra
packing estimates are unnecessary for this instance.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace QuantumVDW

variable {d : ℕ}

/-- The Euclidean unit ball. -/
def euclBall (d : ℕ) : Set (Pt d) := {x | eucl x ≤ 1}

open Classical in
/-- The square well: constant on the Euclidean unit ball, zero outside, with integral `1`. -/
noncomputable def squareWell (d : ℕ) (x : Pt d) : ℝ := if x ∈ euclBall d then (volume.real (euclBall d))⁻¹ else 0

lemma isClosed_euclBall : IsClosed (euclBall d) := isClosed_le continuous_eucl continuous_const

lemma convex_euclBall : Convex ℝ (euclBall d) := by
  intro x hx y hy a b ha hb hab
  simp only [euclBall, mem_ofPred_eq, eucl_eq_norm] at *
  have e : (WithLp.toLp 2 (a • x + b • y) : EuclideanSpace ℝ (Fin d)) = a • WithLp.toLp 2 x + b • WithLp.toLp 2 y := rfl
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  nlinarith

lemma euclBall_subset : euclBall d ⊆ Set.univ.pi fun _ : Fin d => Icc (-1 : ℝ) 1 := by
  intro x hx i _
  have h1 := (norm_le_pi_norm x i).trans ((norm_le_eucl x).trans hx)
  rw [Real.norm_eq_abs, abs_le] at h1
  exact h1

lemma ball_subset_euclBall : Metric.ball (0 : Pt d) (1 / ((d : ℝ) + 1)) ⊆ euclBall d := by
  intro x hx
  rw [mem_ball_zero_iff] at hx
  refine (Packing.eucl_le x).trans ?_
  have h1 : (0:ℝ) < d + 1 := by positivity
  rw [lt_div_iff₀ h1] at hx
  nlinarith [norm_nonneg x]

lemma volume_euclBall_pos : 0 < volume.real (euclBall d) := by
  have h1 : volume (euclBall d) ≠ ∞ := by
    refine measure_ne_top_of_subset euclBall_subset ?_
    rw [volume_pi_pi]; exact ENNReal.prod_ne_top fun k _ => by simp
  refine ENNReal.toReal_pos ?_ h1
  exact ((Metric.measure_ball_pos volume _ (by positivity)).trans_le (measure_mono ball_subset_euclBall)).ne'

lemma integral_squareWell : ∫ x, squareWell d x = 1 := by
  classical
  have h1 : squareWell d = (euclBall d).indicator fun _ => (volume.real (euclBall d))⁻¹ := by
    funext x; simp [squareWell, indicator_apply]
  rw [h1, integral_indicator_const _ isClosed_euclBall.measurableSet, smul_eq_mul, mul_inv_cancel₀ volume_euclBall_pos.ne']

/-- The hard spheres are a short force with range `1`. -/
lemma isShortForce_zero : IsShortForce (0 : Pt d → ℝ) 1 :=
  ⟨le_rfl, fun _ => rfl, measurable_const, ⟨0, fun _ _ => by simp⟩, fun _ _ => rfl⟩

/-- The square well is a long force. -/
lemma isLongForce_squareWell : IsLongForce (squareWell d) := by
  classical
  have h0 : 0 ≤ (volume.real (euclBall d))⁻¹ := inv_nonneg.2 volume_euclBall_pos.le
  refine ⟨fun x => ?_, fun x => ?_, ?_, ⟨(volume.real (euclBall d))⁻¹, fun x => ?_⟩, ?_, fun x hx => ?_, ?_⟩
  · unfold squareWell; split_ifs <;> [exact h0; exact le_rfl]
  · unfold squareWell
    split_ifs with hx hy hy
    · rfl
    · exact (hy (by simpa [euclBall, eucl_neg] using hx)).elim
    · exact (hx (by simpa [euclBall, eucl_neg] using hy)).elim
    · rfl
  · exact Measurable.ite isClosed_euclBall.measurableSet measurable_const measurable_const
  · unfold squareWell; split_ifs <;> [exact le_rfl; exact h0]
  · have h1 : volume (frontier (euclBall d)) = 0 := convex_euclBall.addHaar_frontier volume
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with x hx
    by_cases hxB : x ∈ euclBall d
    · have hxi : x ∈ interior (euclBall d) := by
        by_contra h; exact hx ⟨subset_closure hxB, h⟩
      refine (continuousAt_const (y := (volume.real (euclBall d))⁻¹)).congr ?_
      filter_upwards [mem_interior_iff_mem_nhds.1 hxi] with y hy
      rw [squareWell, ite_eq_left hy]
    · refine (continuousAt_const (y := (0:ℝ))).congr ?_
      filter_upwards [isClosed_euclBall.isOpen_compl.mem_nhds hxB] with y hy
      rw [squareWell, ite_eq_right hy]
  · rw [squareWell, ite_eq_right fun h => hx (euclBall_subset h)]
  · rw [integral_squareWell]; exact one_pos



/-- Unit kinetic coefficient, two spin values and the normalized square well. -/
def hardSpheres (s : Statistics) (T : ℝ) (hT : 0 ≤ T) : Gas 3 where
  dim := by decide
  spin := 2
  spin_pos := by decide
  statistics := s
  K := 1
  kinetic_pos := one_pos
  T := T
  temp_nonneg := hT
  φ := 0
  r := 1
  short := isShortForce_zero
  J := squareWell 3
  long := isLongForce_squareWell
  unit_mass := integral_squareWell

theorem attractive_example (s : Statistics) (T : ℝ) (hT : 0 ≤ T) :
    ∃ x : Pt 3, 1 ≤ eucl x ∧ (hardSpheres s T hT).potential 1 (1/4) x < 0 := by
  let x : Pt 3 := ![2, 0, 0]
  have hx : eucl x = 2 := by
    norm_num [x, eucl, Fin.sum_univ_succ]
  have hy : (1/4 : ℝ) • x ∈ euclBall 3 := by
    change Real.sqrt _ ≤ 1
    refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
    norm_num [x, Fin.sum_univ_succ, Pi.smul_apply]
  refine ⟨x, by rw [hx]; norm_num, ?_⟩
  change (0 : ℝ) - 1 * (1/4)^3 * squareWell 3 ((1/4 : ℝ) • x) < 0
  rw [squareWell, ite_eq_left hy, sub_neg]
  have := volume_euclBall_pos (d := 3)
  positivity

end QuantumVDW
