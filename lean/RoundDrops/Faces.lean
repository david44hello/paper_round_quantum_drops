-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Body
public import RoundDrops.Reference

/-!
# Finite support planes and trial profiles

The gauge is the maximum of the normalized linear forms. A polytope
of gauge radius one has unit volume. The profile displacement is measured
in Euclidean length along the outward unit normal.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
open scoped ENNReal Pointwise
noncomputable section
namespace RoundDrops

variable {d : ℕ}

structure Faces (d : ℕ) where
  k : ℕ
  e : Fin (k+1) → Pt d
  unit : ∀ i, eucl (e i) = 1
  h : Fin (k+1) → ℝ
  pos : ∀ i, 0 < h i
  different : Function.Injective (fun i => (h i)⁻¹ • e i)
  bounded : ∃ C > 0, ∀ x : Pt d, (∀ i, x ⬝ᵥ e i ≤ h i) → ‖x‖ ≤ C
  normalized : volume {x : Pt d | ∀ i, x ⬝ᵥ e i ≤ h i} = 1

namespace Faces
variable (P : Faces d)

abbrev I := Fin (P.k+1)

def level (i : P.I) (x : Pt d) := x ⬝ᵥ P.e i / P.h i
def gauge (x : Pt d) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i => P.level i x
def body (r : ℝ) := {x | P.gauge x ≤ r}
def shell (a b : ℝ) := P.body b \ P.body a
def near (i : P.I) (δ : ℝ) := {x | P.gauge x - δ ≤ P.level i x}

theorem level_le (i : P.I) (x : Pt d) : P.level i x ≤ P.gauge x :=
  Finset.le_sup' (fun j => P.level j x) (Finset.mem_univ i)

theorem maximizing (x : Pt d) : ∃ i, P.level i x = P.gauge x := by
  obtain ⟨i, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i => P.level i x)
  exact ⟨i, h.symm⟩

theorem continuous_level (i : P.I) : Continuous (P.level i) :=
  (continuous_id.dotProduct continuous_const).div_const _

theorem continuous_gauge : Continuous P.gauge := by
  unfold gauge
  exact Continuous.finset_sup'_apply Finset.univ_nonempty (fun i _ => P.continuous_level i)

theorem mem_body {x : Pt d} {r : ℝ} : x ∈ P.body r ↔ ∀ i, x ⬝ᵥ P.e i ≤ r * P.h i := by
  change P.gauge x ≤ r ↔ _
  simp only [gauge, Finset.sup'_le_iff, Finset.mem_univ, forall_const, level, div_le_iff₀ (P.pos _)]

theorem gauge_smul {r : ℝ} (hr : 0 ≤ r) (x : Pt d) : P.gauge (r • x) = r * P.gauge x := by
  have h (i) : P.level i (r • x) = r * P.level i x := by
    rw [level, level, smul_dotProduct, smul_eq_mul, mul_div_assoc]
  obtain ⟨i, hi⟩ := P.maximizing (r • x)
  obtain ⟨j, hj⟩ := P.maximizing x
  exact le_antisymm
    (hi.symm.le.trans ((h i).le.trans (mul_le_mul_of_nonneg_left (P.level_le i x) hr)))
    (by rw [← hj, ← h]; exact P.level_le j _)

theorem body_scale {r : ℝ} (hr : 0 < r) : P.body r = r • P.body 1 := by
  ext x
  rw [← Set.image_smul]
  constructor
  · intro hx
    refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' x⟩
    change P.gauge (r⁻¹ • x) ≤ 1
    rw [P.gauge_smul (inv_pos.mpr hr).le, inv_mul_le_iff₀ hr, mul_one]
    exact hx
  · rintro ⟨y, hy, rfl⟩
    change P.gauge (r • y) ≤ r
    rw [P.gauge_smul hr.le]
    exact mul_le_of_le_one_right hr.le hy

theorem body_volume {r : ℝ} (hr : 0 < r) :
    volume (P.body r) = ENNReal.ofReal (r^d) := by
  have h : P.body 1 = {x | ∀ i, x ⬝ᵥ P.e i ≤ P.h i} := by
    ext x
    simp [P.mem_body]
  rw [P.body_scale hr, Measure.addHaar_smul, h, P.normalized, mul_one,
    show Module.finrank ℝ (Pt d) = d by simp [Pt], abs_of_pos (pow_pos hr _)]

theorem closed_body (r : ℝ) : IsClosed (P.body r) := isClosed_le P.continuous_gauge continuous_const

theorem bounded_scale : ∃ C > 0, ∀ r : ℝ, 0 < r → ∀ x ∈ P.body r, ‖x‖ ≤ C*r := by
  obtain ⟨C, hc, H⟩ := P.bounded
  refine ⟨C,hc,fun r hr x hx => ?_⟩
  rw [P.body_scale hr, ← image_smul] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  rw [norm_smul, Real.norm_of_nonneg hr.le, mul_comm C]
  exact mul_le_mul_of_nonneg_left (H y (by simpa using P.mem_body.mp hy)) hr.le

def plane (P : Faces d) (i : P.I) (r : ℝ) (x : Pt d) :=
  x ⬝ᵥ P.e i - r * P.h i

def fitted (P : Faces d) (M : Model d) (b : ℝ) :=
  ∀ i, M.tension (P.e i) = ENNReal.ofReal (b * P.h i)

def layerProfile (P : Faces d) (g : P.I → ℝ → ℝ) (r : ℝ) (x : Pt d) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => g i (P.plane i r x))

end Faces

namespace Model

structure ProfileFamily (M : Model d) (P : Faces d) (b η : ℝ) where
  g : P.I → ℝ → ℝ
  width : ℝ
  large : 0 < width
  gap : ℝ
  gap_pos : 0 < gap
  gap_small : gap < M.ρ
  values : ∀ i, M.profile (g i)
  monotone : ∀ i, Antitone (g i)
  left : ∀ i s, s ≤ -width → g i s = M.ρ
  right : ∀ i s, width ≤ s → g i s = 0
  jump : ∀ i s, -width < s → g i s ≤ M.ρ-gap
  energy : ∀ i, M.profileEnergy (P.e i) (g i) ≤ ENNReal.ofReal ((b+η)*P.h i)

end Model
end RoundDrops
