-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Removed

/-!
# Attractions of the inserted canonical blocks

Every comparison is made at the layer endpoint. Consequently the total
error is proportional to the number of layer blocks even when the core
has many more blocks.
-/

@[expose] public section
open MeasureTheory QuantumVDW Finset
noncomputable section
namespace RoundDrops.BathGrid

variable {d : ℕ} {M : Model d} {γ δ μ p t B R C gap : ℝ}
variable {G : BathGrid M δ} {W : G.Bath γ μ p t} {v : Pt d → ℝ}

def pairFactor (d : ℕ) := closePacking d*(3+2*closePacking d)

theorem product_close (d : ℕ) {t : ℝ}
    {x y a b : ℝ} (hy : |y| ≤ closePacking d) (ha : |a| ≤ closePacking d)
    (hx : |x-a| ≤ (2+closePacking d)*t) (hz : |y-b| ≤ (1+closePacking d)*t) :
    |x*y-a*b| ≤ pairFactor d*t := by
  have h := Cut.product_error hy ha hx hz
  unfold pairFactor
  linarith

namespace Bath.Cleared.Product
variable {Y : W.Cleared (G.core v) (G.fringe (G.core v)) B}
variable (Z : Product (G.layer v) (G.loading v γ) Y)

theorem inside_layer (hM : M.Conditions) (pl : G.Placement v C R gap)
    (ha : Accuracy M γ δ μ gap t) :
    (∑ i, ∑ j, if i ∉ G.core v ∧ j ∉ G.core v then G.K i j * G.u v i * G.u v j / 2
      else 0) ≤ within (G.core v) Z.J + (G.layer v).card*(pairFactor d*t*M.α+t) := by
  have hcp := hM.positive.trans_le hM.packed
  have ht := ha.small
  unfold within
  refine Cut.row_error (x := fun i j => G.K i j*G.u v i*G.u v j/2)
    (y := fun i j => Z.J i j/2) G.pos G.rows Z.nonneg Z.small
    (show 0 ≤ pairFactor d*t by unfold pairFactor; positivity) (G.layer v)
    (fun i j => i ∉ G.core v ∧ j ∉ G.core v) ?_ ?_
  · intro i hi j h
    have hu : G.u v i = 0 := le_antisymm (not_lt.mp fun hpos =>
      hi (G.mem_layer.mpr ⟨hpos, lt_of_le_of_ne (pl.values i).2
        (fun e => h.1 (G.mem_core.mpr e))⟩)) (pl.values i).1
    simp [hu, Z.zero i h.1 hi j]
  · intro i _ j h
    obtain ⟨_, hx⟩ := layer_close hM pl ha i h.1
    obtain ⟨hy, hz⟩ := layer_close hM pl ha j h.2
    have hv := product_close d (t := t)
      (by rw [abs_of_nonneg hy.1]; exact hy.2 :
        |density M γ δ (G.loading v γ j)| ≤ closePacking d)
      (by rw [abs_of_nonneg (pl.values i).1]; exact (pl.values i).2.trans hM.packed :
        |G.u v i| ≤ closePacking d)
      (hx.trans (by linarith)) hz
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hv).1 (G.pos i j)
    have h2 := (abs_le.mp (Z.pair i h.1 j h.2)).1
    have h3 := mul_nonneg (G.pos i j) (show 0 ≤ pairFactor d*t by unfold pairFactor; positivity)
    linarith [Z.nonneg i j]

theorem across_layer (hM : M.Conditions) (pl : G.Placement v C R gap)
    (ha : Accuracy M γ δ μ gap t) (var : ∀ i, W.var i ≤ t^2) :
    (∑ i, ∑ j, if i ∉ G.core v ∧ j ∈ G.core v then G.K i j * (M.ρ * G.u v i)
      else 0) ≤ between (G.core v) Z.J + (G.layer v).card*(pairFactor d*t*M.α+t) := by
  have hcp := hM.positive.trans_le hM.packed
  have ht := ha.small
  unfold between
  refine Cut.row_error (x := fun i j => G.K i j*(M.ρ*G.u v i)) (y := Z.J)
    G.pos G.rows Z.nonneg Z.small (show 0 ≤ pairFactor d*t by unfold pairFactor; positivity)
    (G.layer v) (fun i j => i ∉ G.core v ∧ j ∈ G.core v) ?_ ?_
  · intro i hi j h
    have hu : G.u v i = 0 := le_antisymm (not_lt.mp fun hpos =>
      hi (G.mem_layer.mpr ⟨hpos, lt_of_le_of_ne (pl.values i).2
        (fun e => h.1 (G.mem_core.mpr e))⟩)) (pl.values i).1
    simp [hu, Z.zero i h.1 hi j]
  · intro i _ j h
    obtain ⟨hy,hz⟩ := layer_close hM pl ha i h.1
    have hv := product_close d (t := t)
      (by rw [abs_of_nonneg hy.1]; exact hy.2 :
        |density M γ δ (G.loading v γ i)| ≤ closePacking d)
      (by rw [abs_of_pos hM.positive]; exact hM.packed : |M.ρ| ≤ closePacking d)
      ((Y.first ha var j h.2).trans (by linarith [mul_pos hcp ht])) hz
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hv).1 (G.pos i j)
    have h2 := (abs_le.mp (Z.mixed i h.1 j h.2)).1
    linarith

end Bath.Cleared.Product
end RoundDrops.BathGrid
