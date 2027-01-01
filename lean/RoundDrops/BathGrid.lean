-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.Central
public import RoundDrops.LayerSize

/-!
# A finite array of blocks for the upper bound

The representative origin is fixed before choosing the density. The
width of this array can depend on the entire support of the trial.
The estimates on the number of sites are independent of the period.
-/

@[expose] public section
open MeasureTheory Set QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops

variable {d : ℕ} {B : Type} {δ : ℝ} {M : Model d}

namespace Chart
variable (C : Chart d B)

theorem covered (hδ : 0 < δ) {x : Pt d} (hx : ‖x‖ + δ ≤ δ*(3*C.w)) :
    ∃ i, x ∈ tile δ (C.loc i) := by
  let k (j : Fin d) := ⌊x j / δ⌋
  have hk : x ∈ tile δ k := by
    intro j _
    refine ⟨?_, ?_⟩
    · rw [mul_comm]
      exact (le_div_iff₀ hδ).mp (Int.floor_le (x j / δ))
    · rw [mul_comm]
      exact (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (x j / δ))
  obtain ⟨i,hi⟩ := C.covers k (by
    intro a
    have h := (norm_le_pi_norm (corner δ k) a).trans
      ((norm_le_norm_sub_add (corner δ k) x).trans
        (add_le_add (tile_distance hδ (tile_corner hδ k) hk) le_rfl))
    rw [Real.norm_eq_abs, corner, abs_mul, abs_of_pos hδ] at h
    have hh : |(k a : ℝ)| ≤ 8*C.w := by
      apply le_of_mul_le_mul_left _ hδ
      linarith [mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) C.w)]
    exact_mod_cast hh)
  exact ⟨i, by rw [hi]; exact hk⟩

theorem touch_distance (hδ : 0 < δ) {i j : B} (ht : C.touches δ i j)
    (hi : ‖corner δ (C.loc i)‖ + 2 ≤ δ*(3*C.w)) :
    ‖corner δ (C.loc i) - corner δ (C.loc j)‖ ≤ 2 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
  intro a
  obtain ⟨z,hz⟩ := ht a
  have h := norm_le_pi_norm (corner δ (C.loc i)) a
  rw [Real.norm_eq_abs] at h
  have hj : |(C.loc j a : ℝ)| ≤ 8*C.w := by exact_mod_cast C.valid j a
  have h₁ := abs_le.mp h
  have h₂ := abs_le.mp hj
  have h₃ := abs_le.mp hz
  have hpos : 0 < δ*(16*C.w+1) := by positivity
  have hzero : z = 0 := by
    rcases lt_trichotomy z 0 with hneg|h0|hpos'
    · have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      exfalso
      linarith [mul_le_mul_of_nonneg_left hz' hpos.le, mul_le_mul_of_nonneg_left h₂.2 hδ.le,
        mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) C.w)]
    · exact h0
    · have hz' : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
      exfalso
      linarith [mul_le_mul_of_nonneg_left hz' hpos.le, mul_le_mul_of_nonneg_left h₂.1 hδ.le,
        mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) C.w)]
  subst z
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
  simpa [corner] using hz

end Chart

namespace BathGrid
variable (G : BathGrid M δ)

def Q := tiles G.hd G.chart.injective
def base (i : G.B) := corner δ (G.chart.loc i)
def u (v : Pt d → ℝ) (i : G.B) := v (G.base i)

theorem base_mem (i : G.B) : G.base i ∈ G.Q.region i := tile_corner G.hd _

theorem at_site {v : Pt d → ℝ} (h : Model.ConstantOnCells δ v) (i : G.B)
    {x : Pt d} (hx : x ∈ G.Q.region i) : v x = G.u v i := by
  obtain ⟨a,ha⟩ := h (G.chart.loc i)
  exact (ha x (fun j => hx j (mem_univ _))).trans
    (ha (G.base i) (fun j => G.base_mem i j (mem_univ _))).symm

open scoped Classical in
def core (v : Pt d → ℝ) := Finset.univ.filter fun i => G.u v i = M.ρ

open scoped Classical in
def fringe (A : Finset G.B) := A.filter fun i => ∃ j ∉ A, G.chart.touches δ i j

open scoped Classical in
def layer (v : Pt d → ℝ) :=
  Finset.univ.filter fun i => 0 < G.u v i ∧ G.u v i < M.ρ

theorem mem_core {v : Pt d → ℝ} {i} : i ∈ G.core v ↔ G.u v i = M.ρ := by simp [core]

theorem mem_layer {v : Pt d → ℝ} {i} :
    i ∈ G.layer v ↔ 0 < G.u v i ∧ G.u v i < M.ρ := by simp [layer]

theorem mem_fringe {A : Finset G.B} {i} :
    i ∈ G.fringe A ↔ i ∈ A ∧ ∃ j ∉ A, G.chart.touches δ i j := by simp [fringe]

end BathGrid
end RoundDrops
