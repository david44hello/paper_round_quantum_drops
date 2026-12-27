-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.TrialDensity
public import RoundDrops.SimpleDensity

/-!
# The number of cells that can contribute a boundary error
-/

@[expose] public section
open MeasureTheory Set QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops.Cells

variable {d : ℕ} {B : Type*} [DecidableEq B] [Fintype B]

omit [DecidableEq B] [Fintype B] in
theorem volume_union (Q : Cells d B) (S : Finset B) :
    volume (⋃ i ∈ S, Q.region i) = ENNReal.ofReal (Q.q*S.card) := by
  rw [measure_biUnion_finset (fun i _ j _ hij => Q.disjoint hij) (fun i _ => Q.meas i)]
  simp [Q.size, ENNReal.ofReal_mul Q.pos.le, mul_comm]

omit [Fintype B] in
theorem layer_size (Q : Cells d B) {P : Faces d}
    {H C R r w ρ : ℝ} {v : Pt d → ℝ}
    (hC : 0 ≤ C) (hR : 0 < R) (hw : 0 ≤ w) (hskin : Model.Skin P H C R r)
    (inside : ∀ x ∈ P.body (r-H), v x = ρ)
    (outside : ∀ x ∉ P.body (r+H), v x = 0)
    (A S : Finset B) (dense : ∀ i ∈ A, ∀ x ∈ Q.region i, v x = ρ ∧ 0 < v x)
    (boundary : ∀ i ∈ A, ∀ x ∈ Q.region i, ∃ y, dist x y ≤ w ∧ v y ≠ ρ)
    (layer : ∀ i ∈ S, ∀ x ∈ Q.region i, 0 < v x ∧ v x < ρ)
    (nonempty : ∀ i, (Q.region i).Nonempty) :
    Q.q * (A.card + (S.card : ℝ)) ≤ C * (1+w) * R^(d-1) := by
  let T := {x ∈ P.body (r-H) | Metric.infDist x (P.body (r-H))ᶜ ≤ w}
  have had : Disjoint A S := by
    apply Finset.disjoint_left.mpr
    intro i ha hs
    obtain ⟨x,hx⟩ := nonempty i
    exact (layer i hs x hx).2.ne (dense i ha x hx).1
  have hsub : (⋃ i ∈ A ∪ S, Q.region i) ⊆ P.shell (r-H) (r+H) ∪ T := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
    have hpos : 0 < v x := (Finset.mem_union.mp hi).elim
      (fun h => (dense i h x hx).2) (fun h => (layer i h x hx).1)
    have hout : x ∈ P.body (r+H) := by_contra fun h => hpos.ne' (outside x h)
    by_cases hin : x ∈ P.body (r-H)
    · have ha : i ∈ A := (Finset.mem_union.mp hi).resolve_right
        fun h => (layer i h x hx).2.ne (inside x hin)
      obtain ⟨y, hy, hy'⟩ := boundary i ha x hx
      have he : y ∈ (P.body (r-H))ᶜ := fun h => hy' (inside y h)
      exact Or.inr ⟨hin, (Metric.infDist_le_dist_of_mem he).trans hy⟩
    exact Or.inl ⟨hout,hin⟩
  have hh := (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add hskin.1 (hskin.2 w hw)))
  rw [Q.volume_union, Finset.card_union_of_disjoint had, Nat.cast_add,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff
      (by positivity)] at hh
  linarith

end RoundDrops.Cells
