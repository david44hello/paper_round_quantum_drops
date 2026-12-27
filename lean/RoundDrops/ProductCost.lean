-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.AddedPairs
public import RoundDrops.TraceEnergy

/-!
# Total energy of the product state

The bound for the bulk is used only on its fringe. The layer costs
are converted to the double-integral functional with the exact
factor one quarter for ordered pairs.
-/

@[expose] public section
open MeasureTheory QuantumVDW Finset
open scoped ENNReal
noncomputable section
namespace RoundDrops.BathGrid

variable {d : ℕ} {M : Model d} {γ δ μ p t B R C gap : ℝ}
variable {G : BathGrid M δ} {W : G.Bath γ μ p t} {v : Pt d → ℝ}

def bulkFactor (M : Model d) (B : ℝ) := closePacking d*M.α+1+2*B
def layerFactor (M : Model d) := (1+M.ρ) + 2*(pairFactor d*M.α+1)
def costFactor (M : Model d) (B : ℝ) := bulkFactor M B + layerFactor M

theorem factor_nn (hM : M.Conditions) (hb : 0 ≤ B) :
    0 ≤ bulkFactor M B ∧ 0 ≤ layerFactor M := by
  have hcp := hM.positive.trans_le hM.packed
  have hr := hM.positive
  have hα := hM.strength
  unfold bulkFactor layerFactor pairFactor
  constructor <;> positivity

namespace Bath.Cleared.Product
variable {Y : W.Cleared (G.core v) (G.fringe (G.core v)) B}
variable (Z : Product (G.layer v) (G.loading v γ) Y)

theorem energy_bound (hM : M.Conditions) (hb : 0 ≤ B)
    (pl : G.Placement v C R gap) (ha : Accuracy M γ δ μ gap t) (hp : 0 < p)
    (var : ∀ i, W.var i ≤ t^2) :
    Z.state.energy μ / (δ/γ)^d ≤ Cut.energy G.K M.price (G.u v) +
      (((G.fringe (G.core v)).card:ℝ)+(G.layer v).card) * (costFactor M B*t) := by
  let A := G.core v
  let f := ((G.fringe A).card:ℝ)
  let s := ((G.layer v).card:ℝ)
  have core : Y.cost ≤
      (∑ i, ∑ j, if i ∉ A ∧ j ∈ A then G.K i j * (M.ρ^2/2) else 0) +
        f * (bulkFactor M B*t) := by
    have h₁ := W.price hM hp.le ha.small var A
    have h₂ := Y.cost_le hM ha hb
    unfold f A bulkFactor at *
    linarith
  have h := Cut.layer_upper hM G.symm G.rows A (G.u v) (fun i hi => G.mem_core.mp hi)
    core (layer_cost hM pl ha) (Z.inside_layer hM pl ha) (Z.across_layer hM pl ha var)
  have eq : isolated M γ δ μ (G.layer v) (G.loading v γ) = G.layerCost v γ μ := rfl
  rw [Z.energy,eq]
  refine h.trans (add_le_add le_rfl ?_)
  obtain ⟨hu,hv⟩ := factor_nn hM hb
  have hf : 0 ≤ f := Nat.cast_nonneg _
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have h₁ := mul_nonneg (mul_nonneg hf hv) ha.small.le
  have h₂ := mul_nonneg (mul_nonneg hs hu) ha.small.le
  unfold costFactor
  unfold layerFactor at *
  unfold s f A at *
  linarith

theorem scaled_energy (hM : M.Conditions) (hb : 0 ≤ B)
    (pl : G.Placement v C R gap) (ha : Accuracy M γ δ μ gap t) (hp : 0 < p)
    (var : ∀ i, W.var i ≤ t^2) (hR : 0 < R) {ε : ℝ}
    (budget : costFactor M B*t*(4*C) ≤ ε*M.κ) :
    γ^d * Z.state.energy μ ≤ (M.functional v).toReal + ε*M.κ*R^(d-1) := by
  have hδ := G.hd
  have hγ := ha.pos
  have h := mul_le_mul_of_nonneg_left (Z.energy_bound hM hb pl ha hp var) (pow_pos hδ d).le
  rw [show δ^d * (Z.state.energy μ / (δ/γ)^d) = γ^d * Z.state.energy μ by
    rw [div_pow]; field_simp, mul_add, ← mul_assoc, ← mul_assoc] at h
  refine h.trans (add_le_add ?_ ?_)
  · rw [pl.energy]
    rw [ENNReal.toReal_ofReal']
    exact le_max_left _ _
  · have hf := factor_nn hM hb
    have hnn := mul_nonneg (add_nonneg hf.1 hf.2) ha.small.le
    have hsum := mul_le_mul_of_nonneg_right pl.edge hnn
    unfold costFactor at *
    linarith [mul_le_mul_of_nonneg_right budget (pow_pos hR (d-1)).le]

end Bath.Cleared.Product
end RoundDrops.BathGrid
