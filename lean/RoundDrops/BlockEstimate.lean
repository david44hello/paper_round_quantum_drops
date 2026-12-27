-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.SectorPrice
public import RoundDrops.Comparison

/-!
# Measured sectors, block attraction, and the active wall

The sector cost of a sparse block can be conditioned just on its
partition and its own count. The interaction entries can be conditioned
on all the block counts. All entries are divided by one block volume.
-/

@[expose] public section
open Finset
noncomputable section
namespace RoundDrops.Cut.Blocks

variable {B : Type*} [Fintype B] [DecidableEq B] {d : ℕ} {M : Model d}
variable {X : Blocks B} {K : B → B → ℝ} {c a N μ k p e : ℝ}

omit [DecidableEq B] in
/-- A distant site cannot meet the dense side, since every crossing
has both its ends in the two layers omitted from the distant part. -/
theorem Wall.far {Z : Finset B} (wall : X.Wall M K Z c a N) : deep K X.A X.D := by
  intro i hi
  refine ⟨wall.outside i hi,fun j hj => ?_⟩
  by_contra hk
  have hl := (wall.near i j (wall.outside i hi) hj hk).1
  exact Finset.disjoint_left.mp wall.disjoint hi hl

omit [DecidableEq B] in
/-- On the sparse side, inactivity forces a low smoothed average
and a distance greater than the full wall radius. -/
theorem Wall.distant {Z : Finset B} (wall : X.Wall M K Z c a N)
    (i) (hi : i ∉ X.A) (hg : i ∉ X.G) : i ∈ X.D ∧ i ∉ Z := by
  obtain ⟨T,dist,cut,R,ξ,z,hle,high,active,near,hξ,cap,behind⟩ := wall.thresholds
  have ht : T i < ξ := lt_of_not_ge fun h => hg (active i hi h)
  have hd : R < dist i := lt_of_not_ge fun h => by linarith [near i hi h]
  exact ⟨behind i hi ((cap i hi).trans_lt hd), fun hz => by linarith [high i hz]⟩

theorem Attraction.inside (h : X.Attraction K p e) (i : B) (hn : 0 ≤ X.n i) :
    (∑ j, if j ∉ X.A then (X.J i j - K i j * X.n i * X.n j)/2 else 0) ≤ p*X.n i := by
  obtain ⟨β, hb, hs, hp⟩ := h.relative
  have cmp (j : B) : (if j ∉ X.A then (X.J i j - K i j * X.n i * X.n j)/2 else 0)
      ≤ β i j * X.n i / 2 := by
    split
    · exact div_le_div_of_nonneg_right (hp i j) (by norm_num)
    · exact div_nonneg (mul_nonneg (hb i j) hn) (by norm_num)
  refine (sum_le_sum (s := univ) (fun j _ => cmp j)).trans ?_
  rw [← sum_div, ← sum_mul]
  linarith [mul_le_mul_of_nonneg_right (hs i) hn]

theorem Attraction.across (h : X.Attraction K p e) {Z : Finset B}
    (wall : X.Wall M K Z c a N) (i : B) (hi : i ∉ X.A) :
    (∑ j, if j ∈ X.A then X.J i j - K i j * X.n i * X.n j else 0) ≤
      e * (if i ∈ X.G then 1 else 0) := by
  obtain ⟨β, hb, hs, hp⟩ := h.absolute
  by_cases hg : i ∈ X.G
  · rw [ite_eq_left hg, mul_one]
    exact (sum_le_sum (s := univ) fun j _ => by split; exact hp i j; exact hb i j).trans (hs i)
  rw [ite_eq_right hg, mul_zero]
  apply sum_nonpos
  intro j _
  split
  next hj =>
    have h₁ : K i j = 0 := by
      by_contra hne
      exact hg (wall.active (wall.near i j hi hj hne).1)
    have h₂ : X.J i j = 0 := by
      by_contra hne
      exact hg (wall.active (wall.range i hi j hj hne))
    simp [h₁, h₂]
  next => exact le_rfl

/-- Supply the exact sector price uniformly for all measured outcomes.
The distant blocks use Lemma 7.3(c) in addition to the cut geometry. -/
theorem measured_estimates (hM : M.Conditions) {ε r : ℝ}
    (cut : M.Cutoff ε N) (he : 0 < ε) (he' : ε ≤ 1) (hr : 0 < r) :
    ∃ k > 0, ∀ {B : Type} [Fintype B] [DecidableEq B] {X : Blocks B}
      {K : B → B → ℝ} {Z : Finset B} {c a μ p e : ℝ},
      0 ≤ c → c ≤ -M.μ/4 → μ ≤ 0 → |p| + |μ-M.μ| ≤ k → r ≤ ε/8*a →
      (∀ i, 0 ≤ X.n i) → X.Attraction K p e → X.Wall M K Z c a N →
      (∀ i ∉ X.A, ∃ x E, M.SectorData N c μ k (X.n i) x E ∧ X.localCost i = E - μ*x) →
      X.Estimates M K ε c N p r e := by
  obtain ⟨u, hu, price⟩ := Model.sector_price hM cut he he' hr
  refine ⟨u, hu, ?_⟩
  intro I _ _ Y J Z c₁ a₁ μ₁ p₁ e₁ hc hc' hμ hp hs hn attr wall localData
  refine ⟨hn, wall.far, wall.near, ?_, fun i _ => attr.inside i (hn i),
    fun i hi => attr.across wall i hi, ?_⟩
  · intro i hi
    obtain ⟨x, E, hd, eq⟩ := localData i hi
    rw [eq]
    exact price hc hc' hμ hp hd
  · intro i hi hg hN
    obtain ⟨hd, hz⟩ := wall.distant i hi hg
    exact ⟨hd, sparse_error he.le hs (wall.payment i hz hN)⟩

end RoundDrops.Cut.Blocks
