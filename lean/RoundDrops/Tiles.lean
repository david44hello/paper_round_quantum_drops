-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.BlockPairs
public import RoundDrops.TrialDensity

/-!
# Half-open representatives of periodic blocks

All coordinates are measured after scaling by the inverse range. A
periodic interaction is evaluated on a representative of the difference.
For occupied sites far from the seam this gives the full-space integral.
-/

@[expose] public section
open MeasureTheory Set QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops

variable {d : ℕ} {B : Type*} {δ : ℝ} {M : Model d}

theorem tile_corner (hδ : 0 < δ) (k : Fin d → ℤ) : corner δ k ∈ tile δ k := by
  intro j _
  exact ⟨le_rfl, by unfold corner; linarith⟩

theorem tile_distance (hδ : 0 < δ) {k : Fin d → ℤ} {x y : Pt d}
    (hx : x ∈ tile δ k) (hy : y ∈ tile δ k) : ‖x-y‖ ≤ δ := by
  apply (pi_norm_le_iff_of_nonneg hδ.le).mpr
  intro j
  obtain ⟨h₁,h₂⟩ := hx j (mem_univ _)
  obtain ⟨h₃,h₄⟩ := hy j (mem_univ _)
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem tile_disjoint (hδ : 0 < δ) {k k' : Fin d → ℤ} (h : k ≠ k') :
    Disjoint (tile δ k) (tile δ k') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  apply h
  ext j
  have h₁ := hx j (mem_univ _)
  have h₂ := hx' j (mem_univ _)
  have f : (k j : ℝ) < (k' j : ℝ)+1 := lt_of_mul_lt_mul_left (h₁.1.trans_lt h₂.2) hδ.le
  have g : (k' j : ℝ) < (k j : ℝ)+1 := lt_of_mul_lt_mul_left (h₂.1.trans_lt h₁.2) hδ.le
  have f' : k j < k' j+1 := by exact_mod_cast f
  have g' : k' j < k j+1 := by exact_mod_cast g
  omega

theorem tile_volume (hδ : 0 < δ) (k : Fin d → ℤ) :
    volume (tile δ k) = ENNReal.ofReal (δ^d) := by
  unfold tile
  rw [Real.volume_pi_Ico (a := fun j => δ*k j) (b := fun j => δ*((k j : ℝ)+1))]
  simp [show ∀ a : ℝ, δ*(a+1)-δ*a = δ by intro a; ring, ENNReal.ofReal_pow hδ.le]

def tiles (hδ : 0 < δ) {loc : B → Fin d → ℤ} (hinj : Function.Injective loc) : Cells d B where
  region := fun i => tile δ (loc i)
  meas := fun _ => MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ico)
  disjoint := fun _ _ hij => tile_disjoint hδ (hinj.ne hij)
  q := δ^d
  pos := pow_pos hδ d
  size := fun i => tile_volume hδ (loc i)

namespace Cells

variable {Q : Cells d B} {K : B → B → ℝ} {L R : ℝ}

/-- The periodic block kernel integrated over the two cells, before
rescaling them to unit cubes. L is half of the period in scaled units. -/
def Periodic (Q : Cells d B) (M : Model d) (K : B → B → ℝ) (L : ℝ) : Prop :=
  ∃ wrap : Pt d → Pt d, (∀ z, ‖z‖ < L → wrap z = z) ∧
    ∀ i j, (∫⁻ x, ∫⁻ y, ENNReal.ofReal (M.J (wrap (x-y))) * (Q.mark i x * Q.mark j y))
      = ENNReal.ofReal (Q.q * K i j)

theorem Periodic.compatible (hk : Q.Periodic M K L) {u : B → ℝ} (hL : 2*R < L)
    (h : ∀ i, u i ≠ 0 → ∀ x ∈ Q.region i, ‖x‖ ≤ R) : Q.Compatible M K u := by
  obtain ⟨wrap, hw, hK⟩ := hk
  intro i j hi hj
  rw [← hK i j]
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro y
  by_cases hx : x ∈ Q.region i
  · by_cases hy : y ∈ Q.region j
    · have hsmall : ‖x-y‖ < L := lt_of_le_of_lt (norm_sub_le _ _)
        (by linarith [h i hi x hx, h j hj y hy])
      rw [hw _ hsmall]
    · simp [mark, hy]
  · simp [mark, hx]

end Cells
end RoundDrops
