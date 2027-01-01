-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.ProductCost
public import RoundDrops.ProductNumber
public import RoundDrops.Filling
public import RoundDrops.BinaryLayer

/-!
# Inserting the canonical layer into the cleared complement
-/

@[expose] public section
open MeasureTheory Set QuantumVDW RoundDrops.Published
noncomputable section
namespace RoundDrops

variable {d : ℕ} {M : Model d} {γ δ μ p t B R C gap ε : ℝ}

theorem Model.Occupation.mean_bound (T : M.Occupation γ) {V r : ℝ}
    (hg : 0 < γ) (h : (∫ n : ℕ, |γ^d*n-V| ∂T.P) ≤ r) :
    T.meanCount ≤ (|V|+r)/γ^d := by
  have hi := T.finiteCount.const_mul (γ^d)
  have he := (hi.sub (integrable_const V)).abs
  have cmp : ∀ n : ℕ, γ^d*n ≤ |V| + |γ^d*n-V| :=
    fun n => by linarith [le_abs_self V, le_abs_self (γ^d*(n:ℝ)-V)]
  have h' := integral_mono hi ((integrable_const |V|).add he) cmp
  simp only [Pi.add_apply, Pi.sub_apply] at h'
  rw [integral_const_mul, integral_add (integrable_const _)
    (show Integrable (fun n : ℕ => |γ^d*n-V|) T.P from he),
    integral_const, probReal_univ, one_smul] at h'
  rw [le_div_iff₀ (pow_pos hg d),mul_comm,Model.Occupation.meanCount]
  exact h'.trans (add_le_add le_rfl h)

namespace BathGrid

variable {G : BathGrid M δ} {W : G.Bath γ μ p t} {v : Pt d → ℝ}

theorem insert_layer (pl : G.Placement v C R gap)
    (ha : Accuracy M γ δ μ gap t) (op : FockOperations W B) :
    ∃ Y : W.Cleared (G.core v) (G.fringe (G.core v)) B,
      Nonempty (Bath.Cleared.Product (G.layer v) (G.loading v γ) Y) := by
  obtain ⟨F,join,restrict⟩ := op
  obtain ⟨Y,X,hX,hs,hr,hl,hb⟩ := restrict (G.core v) (G.fringe (G.core v))
    (fun i hi => pl.central i (Finset.mem_union_left _ hi))
    (fun i hi j hj ht => G.mem_fringe.mpr ⟨hi,j,hj,ht⟩)
  have hd : Disjoint (G.core v) (G.layer v) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (G.mem_layer.mp hj).2.ne (G.mem_core.mp hi)
  refine ⟨Y,Y.tensor join hX hs hr hl hb hd (fun i hi => pl.central i (Finset.mem_union_right _ hi))
    (G.loading v γ) (fun i hi => ite_eq_right hi) (G.inset γ)
    (G.isolated_insets ha.pos _ _ hd) (fun i => M.canonical (δ/γ) (G.loading v γ i)) ?_⟩
  intro i hi
  have hnc : i ∉ G.core v := fun he => Finset.disjoint_left.mp hd he hi
  rw [loading, ite_eq_left hi]
  exact G.place_wave (i := i) (ha.layer (G.u v i) ⟨(pl.values i).1,pl.gapBound i hnc⟩).1

theorem make_product (hM : M.Conditions) (hb : 0 ≤ B) (hR : 0 < R)
    (pl : G.Placement v C R gap) (ha : Accuracy M γ δ μ gap t)
    (hp : 0 < p) (var : ∀ i, W.var i ≤ t^2) (op : FockOperations W B)
    (energy : costFactor M B*t*(4*C) ≤ ε*M.κ)
    (mass : (2+2*closePacking d)*t*3^d ≤ ε) :
    ∃ T : M.Occupation γ,
      T.meanCount ≤ (|∫ y, v y| + ε*R^d)/γ^d ∧
      γ^d * T.energy μ ≤ (M.functional v).toReal + ε*M.κ*R^(d-1) ∧
      (∫ n : ℕ, |γ^d*n - ∫ y, v y| ∂T.P) ≤ ε*R^d := by
  obtain ⟨Y,⟨Z⟩⟩ := insert_layer pl ha op
  have hn := Z.count_scaled hM pl ha var hR mass
  exact ⟨Z.state,Z.state.mean_bound ha.pos hn,Z.scaled_energy hM hb pl ha hp var hR energy,hn⟩

end BathGrid
end RoundDrops
