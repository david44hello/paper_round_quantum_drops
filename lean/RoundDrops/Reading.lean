-- Copyright (C) Dave Goel 2026--now. See LICENSE and NOTICE for earlier material.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.Recenter
public import RoundDrops.Measurements

/-!
# Opening the measured torus

Reindex the torus using the whole-block part of the given
translation as the origin. Its law is unspecified. The translation left in the chart has scaled length
at most δ. The observations are finite, while the auxiliary probability
space can contain both the continuous translation and the label uniforms.
-/

@[expose] public section
open MeasureTheory Set QuantumVDW RoundDrops.Cut
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d n : ℕ} {M : Model d} {ψ : Sector M.gas n} {γ δ R : ℝ}

theorem collar_bounds (hg : 0 < γ) (hd : 0 < δ) :
    0 ≤ M.collar γ δ ∧ M.collar γ δ ≤ 1 := by
  have hr := (show (0:ℝ) < 1 by norm_num).trans_le M.gas.short.one_le
  have hl : 0 < δ/(δ+γ*M.gas.r) := by positivity
  exact ⟨(pow_pos hl d).le, pow_le_one₀ hl.le ((div_le_one (by positivity)).mpr
    (le_add_of_nonneg_right (by positivity)))⟩

namespace Reading
variable {hp : M.gas.normalized {x | ∀ j, |x j| < R} ψ} (T : Reading hp γ δ)

def shift (ω : Position d n × T.Ω) := recenter γ δ (T.translate ω.2)
def Q := tiles T.hd T.chart.injective
def raw (i : Fin T.m) := T.Q.density (T.cell i) (γ^d)
def u (i : Fin T.m) := filled (T.X i).A M.ρ (T.X i).n
def wide := γ*R + δ + (2+δ) ≤ δ*(3*T.chart.w)

theorem remainder (hg : 0 < γ) (ω : Position d n × T.Ω) : ‖γ • T.shift ω‖ ≤ δ :=
  recenter_bound hg T.hd _

theorem assignment (hR : 0 < R) (hg : 0 < γ) (hw : T.wide)
    (ω : Position d n × T.Ω) (i : Fin n) :
    γ • shifted (draw hp ω.1) (T.shift ω) i ∈ T.Q.region (T.cell (T.code ω) i) :=
  (T.membership ω i).opened T.hd
    (Chart.shifted_bound hp hR hg ω.1 (T.remainder hg ω) i) hw

theorem smoothing (ω : Position d n × T.Ω) (j : T.B) (h : ¬(T.wall (T.code ω)).zero j) :
    ∃ i, T.chart.nearby δ (2+δ) j (γ • shifted (draw hp ω.1) (T.shift ω) i) :=
  Chart.smoothing_near T.hd T.test T.support
    (fun i => γ • shifted (draw hp ω.1) (T.shift ω) i) (T.image ω j) (T.label ω j h)

theorem raw_nn (hg : 0 < γ) (i j) : 0 ≤ T.raw i j := by
  have hq := T.Q.pos
  unfold raw Cells.density
  exact Finset.sum_nonneg fun _ _ => by split <;> positivity

theorem nn (hg : 0 < γ) (i j) : 0 ≤ (T.X i).n j := by
  rw [T.counts]
  exact mul_nonneg (collar_bounds hg T.hd).1 (T.raw_nn hg i j)

theorem below (hg : 0 < γ) (i j) : (T.X i).n j ≤ T.raw i j := by
  rw [T.counts]
  exact mul_le_of_le_one_left (T.raw_nn hg i j) (collar_bounds hg T.hd).2

theorem raw_mass (i) : T.Q.q * ∑ j, T.raw i j = γ^d*n := by
  rw [← T.Q.step_integral]
  exact T.Q.step_mass (T.cell i) _

theorem collared_mass {b : ℝ} (hg : 0 < γ) (hb : 1-b ≤ M.collar γ δ) (i) :
    (1-b)*(γ^d*n) ≤ T.Q.q * ∑ j, (T.X i).n j := by
  have eq (j) : (T.X i).n j = M.collar γ δ * T.raw i j := T.counts i j
  simp_rw [eq, ← Finset.mul_sum]
  rw [mul_left_comm T.Q.q, T.raw_mass]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem values (hM : M.Conditions) (hg : 0 < γ) (i j) : T.u i j ∈ Icc 0 M.ρ := by
  unfold u filled
  split
  · exact ⟨hM.positive.le, le_rfl⟩
  · exact ⟨le_min (T.nn hg _ _) hM.positive.le, min_le_right _ _⟩

theorem inside (hM : M.Conditions) (hR : 0 < R) (hg : 0 < γ) (hw : T.wide)
    (ω : Position d n × T.Ω) (j : T.B) (hj : T.u (T.code ω) j ≠ 0) :
    T.chart.inner j := by
  have near (i : Fin n) (k : T.B)
      (h : T.chart.nearby δ (2+δ) k (γ • shifted (draw hp ω.1) (T.shift ω) i)) :
      T.chart.inner k :=
    h.inner_of_bound T.hd (Chart.shifted_bound hp hR hg ω.1 (T.remainder hg ω) i) hw
  have quiet (k : T.B) (hk : ¬T.chart.inner k) : (T.wall (T.code ω)).zero k := by
    by_contra h
    obtain ⟨i, hi⟩ := T.smoothing ω k h
    exact hk (near i k hi)
  by_contra h
  have ha := Chart.outside_sparse M.gas.dim (T.wall (T.code ω)) quiet j h
  have hempty (i : Fin n) : T.cell (T.code ω) i ≠ j := by
    intro eq
    subst j
    exact h (near i _ (Chart.near_of_mem T.hd (T.assignment hR hg hw ω i)))
  have hr : T.raw (T.code ω) j = 0 := by
    unfold raw Cells.density
    apply Finset.sum_eq_zero
    exact fun i _ => ite_eq_right (hempty i)
  have hz : (T.X (T.code ω)).n j = 0 :=
    (T.counts _ _).trans ((congrArg (M.collar γ δ * ·) hr).trans (mul_zero _))
  simp [u, filled, ha, hz, min_eq_left hM.positive.le] at hj

theorem compatible (hM : M.Conditions) (hR : 0 < R) (hg : 0 < γ) (hw : T.wide)
    (ω : Position d n × T.Ω) : T.Q.Compatible M T.K (T.u (T.code ω)) := by
  have hper : T.Q.Periodic M T.K (δ*(16*T.chart.w+1)/2) := T.periodic
  apply hper.compatible (R := δ*(3*T.chart.w+1))
  · have h := T.hd
    have hw' : (1:ℝ) ≤ T.chart.w := by exact_mod_cast T.chart.pos
    linarith [mul_le_mul_of_nonneg_left hw' h.le]
  · exact fun i hi _ hx => Chart.inside_bound T.hd (T.inside hM hR hg hw ω i hi) hx

def grid (hM : M.Conditions) (hR : 0 < R) (hg : 0 < γ) (hw : T.wide) :
    M.GridLaw ψ γ δ where
  Ω := Position d n × T.Ω
  P := T.law
  prob := by
    let _ := wave_probability hp.1
    unfold law
    infer_instance
  B := T.B
  Q := T.Q
  K := T.K
  nonneg := T.pos
  symm := T.symm
  rows := T.rows
  X := fun ω => draw hp ω.1
  law := draw_law hp T.P
  shift := T.shift
  cell := fun ω => T.cell (T.code ω)
  fits := fun ω i _ hx => tile_distance T.hd (T.assignment hR hg hw ω i) hx
  u := fun ω => T.u (T.code ω)
  values := fun _ => T.values hM hg _
  measurable := fun i => (measurable_of_finite (fun j => T.u j i)).comp T.meas
  agrees := T.compatible hM hR hg hw

def record (hM : M.Conditions) (hR : 0 < R) (hg : 0 < γ) (hw : T.wide) :
    Measurement (T.grid hM hR hg hw) where
  m := T.m
  code := T.code
  measurable := T.meas
  X := T.X
  Z := T.Z
  raw := T.raw
  cells := fun _ => rfl
  fill := fun _ => rfl
  below := T.below hg
  counts := T.raw_mass

end Reading
end RoundDrops.Model
