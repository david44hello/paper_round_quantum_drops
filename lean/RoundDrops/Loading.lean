-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.CanonicalLayer
public import RoundDrops.StripCount

/-!
# Counts and energies for the canonical layer

The uncollared density is obtained by rounding down. The density
used in the interaction includes the collar. The two errors are
bounded separately.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
noncomputable section
namespace RoundDrops.BathGrid

variable {d : ℕ} {M : Model d} {γ δ μ gap t R C : ℝ} {G : BathGrid M δ}
variable {v : Pt d → ℝ}

def amount (d : ℕ) (γ δ x : ℝ) := ⌊x*(δ/γ)^d⌋₊

def loading (G : BathGrid M δ) (v : Pt d → ℝ) (γ : ℝ) (i : G.B) : ℕ :=
  if i ∈ G.layer v then amount d γ δ (G.u v i) else 0

/-- Control used at each inverse range. -/
structure Accuracy (M : Model d) (γ δ μ gap t : ℝ) : Prop where
  pos : 0 < γ
  small : 0 < t
  collar : 1-t ≤ M.collar γ δ
  half : 1/2 ≤ M.collar γ δ
  unit : ((δ/γ)^d)⁻¹ ≤ t
  size : 1 ≤ δ/γ
  thin : Strip.factor d (M.gas.r+1) ≤ t*(δ/γ)
  cubes : (2:ℝ)^d*Strip.factor d (M.gas.r+3) ≤ t*(δ/γ)
  chemical : μ ≤ 0
  near : |μ-M.μ| ≤ t
  layer : ∀ x ∈ Icc 0 (M.ρ-gap), M.fits (δ/γ) (amount d γ δ x) ∧
    M.canonical (δ/γ) (amount d γ δ x) / (δ/γ)^d ≤ M.a x + t

theorem raw_approx (ha : Accuracy M γ δ μ gap t) (x : ℝ) (hx : 0 ≤ x)
    (hd : 0 < δ) :
    rawCount d γ δ (amount d γ δ x) ∈ Icc (x-t) x := by
  obtain ⟨h,h'⟩ := Model.rounded (d := d) hx (div_pos hd ha.pos)
  exact ⟨(sub_le_sub_left ha.unit x).trans h',h⟩

theorem raw_nonneg (hg : 0 < γ) (hd : 0 < δ) (n : ℕ) : 0 ≤ rawCount d γ δ n := by
  unfold rawCount
  positivity

theorem loading_eq (_hM : M.Conditions) (pl : G.Placement v C R gap) (γ : ℝ)
    (i) (hi : i ∉ G.core v) : G.loading v γ i = amount d γ δ (G.u v i) := by
  unfold loading
  split
  · rfl
  next h =>
    have h0 : G.u v i = 0 := by
      have hu := pl.values i
      by_contra hn
      exact h (G.mem_layer.mpr ⟨lt_of_le_of_ne hu.1 (Ne.symm hn),
        lt_of_le_of_ne hu.2 (fun he => hi (G.mem_core.mpr he))⟩)
    simp [amount,h0]

theorem layer_close (hM : M.Conditions) (pl : G.Placement v C R gap)
    (ha : Accuracy M γ δ μ gap t) (i) (hi : i ∉ G.core v) :
    density M γ δ (G.loading v γ i) ∈ Icc 0 (closePacking d) ∧
    |density M γ δ (G.loading v γ i) - G.u v i| ≤ (1+closePacking d)*t := by
  rw [loading_eq hM pl γ i hi]
  have h := raw_approx ha _ (pl.values i).1 G.hd
  have hn := raw_nonneg (d := d) ha.pos G.hd (amount d γ δ (G.u v i))
  obtain ⟨hc,hc'⟩ := Model.collar_bounds (M := M) ha.pos G.hd
  have hcp := (pl.values i).2.trans hM.packed
  have ht := ha.small
  have hu := (mul_le_of_le_one_left hn hc').trans h.2
  unfold density
  refine ⟨⟨mul_nonneg hc hn,hu.trans hcp⟩, ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  linarith [mul_le_mul_of_nonneg_right ha.collar hn,
    mul_le_mul_of_nonneg_left (h.2.trans hcp) ht.le, h.1]

def layerCost (G : BathGrid M δ) (v : Pt d → ℝ) (γ μ : ℝ) :=
  ∑ i, if i ∈ G.layer v then
    M.canonical (δ/γ) (G.loading v γ i)/(δ/γ)^d - μ*rawCount d γ δ (G.loading v γ i)
    else 0

theorem layer_cost (hM : M.Conditions) (pl : G.Placement v C R gap)
    (ha : Accuracy M γ δ μ gap t) :
    G.layerCost v γ μ ≤
      (∑ i, if i ∈ G.core v then 0 else M.price (G.u v i) + M.α/2*(G.u v i)^2)
        + (G.layer v).card*((1+M.ρ)*t) := by
  have cost (i : G.B) (hi : i ∈ G.layer v) :
      M.canonical (δ/γ) (G.loading v γ i)/(δ/γ)^d - μ*rawCount d γ δ (G.loading v γ i) ≤
        M.price (G.u v i) + M.α/2*(G.u v i)^2 + (1+M.ρ)*t := by
    have h := G.mem_layer.mp hi
    have hnc : i ∉ G.core v := fun he => h.2.ne (G.mem_core.mp he)
    rw [loading_eq hM pl γ i hnc, Model.price]
    have hc := (ha.layer _ ⟨h.1.le,pl.gapBound i hnc⟩).2
    have hn := (raw_approx ha _ h.1.le G.hd).2
    have hd := (abs_le.mp ha.near).1
    linarith [mul_le_mul_of_nonpos_left hn ha.chemical,
      mul_le_mul_of_nonneg_right hd h.1.le, mul_le_mul_of_nonneg_left h.2.le ha.small.le]
  have count : (G.layer v).card*((1+M.ρ)*t) =
      ∑ i, if i ∈ G.layer v then (1+M.ρ)*t else 0 := by
    simp
  rw [layerCost, count, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ G.layer v
  · have hnc : i ∉ G.core v := fun h => (G.mem_layer.mp hi).2.ne (G.mem_core.mp h)
    simpa [hi,hnc] using cost i hi
  rw [ite_eq_right hi, ite_eq_right hi, add_zero]
  split
  · exact le_rfl
  · exact add_nonneg (Model.price_nonneg hM (pl.values i))
      (mul_nonneg (half_pos hM.strength).le (sq_nonneg _))

end RoundDrops.BathGrid
