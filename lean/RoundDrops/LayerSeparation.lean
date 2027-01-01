-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.CanonicalLayer
public import RoundDrops.Support.QuantumVDW.Translate

/-!
# Separation of the Dirichlet pieces in physical coordinates

A layer cube has side l-r. Its translation leaves r/2 on each side.
The cleared region of the core has distance at least r from every
point outside the union of the original blocks.
-/

@[expose] public section
open MeasureTheory Set QuantumVDW
noncomputable section
namespace RoundDrops.BathGrid

variable {d : ℕ} {M : Model d} {γ δ : ℝ} (G : BathGrid M δ)

def isolatedRegions (γ : ℝ) (A S : Finset G.B) (D : G.B → Set (Pt d)) : Prop :=
  (∀ i ∈ S, D i ⊆ G.block γ i) ∧
  (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j, 1 ≤ eucl (x-y) ∧ M.gas.φ (x-y) = 0) ∧
  (∀ i ∈ S, ∀ x ∈ G.clearedRegion γ A, ∀ y ∈ D i, 1 ≤ eucl (x-y) ∧ M.gas.φ (x-y) = 0)

def offset (γ : ℝ) (i : G.B) : Pt d :=
  fun j => (δ/γ) * G.chart.loc i j + M.gas.r/2

def inset (γ : ℝ) (i : G.B) :=
  translated (cube d (δ/γ-M.gas.r)) (G.offset γ i)

theorem inset_coord {i : G.B} {x : Pt d} (hx : x ∈ G.inset γ i) (j : Fin d) :
    δ/γ * G.chart.loc i j + M.gas.r/2 < x j ∧
    x j < δ/γ * ((G.chart.loc i j:ℝ)+1) - M.gas.r/2 := by
  obtain ⟨hl,hu⟩ := hx j (mem_univ _)
  simp only [Pi.sub_apply,offset] at hl hu
  constructor <;> linarith

theorem inset_sub (γ) (i) : G.inset γ i ⊆ G.block γ i := by
  intro x hx j _
  obtain ⟨hl,hu⟩ := G.inset_coord hx j
  constructor <;> linarith [M.gas.short.one_le]

theorem apart_insets (hg : 0 < γ) {i j : G.B} (hne : i ≠ j)
    {x y : Pt d} (hx : x ∈ G.inset γ i) (hy : y ∈ G.inset γ j) :
    M.gas.r ≤ eucl (x-y) := by
  have h := G.chart.injective.ne hne
  obtain ⟨a,ha⟩ : ∃ a, G.chart.loc i a ≠ G.chart.loc j a :=
    by_contra fun hc => h (funext fun a => by_contra fun hh => hc ⟨a,hh⟩)
  refine le_trans ?_ (Packing.abs_le_eucl (x-y) a)
  have hl := div_pos G.hd hg
  obtain ⟨h₁,h₂⟩ := G.inset_coord hx a
  obtain ⟨h₃,h₄⟩ := G.inset_coord hy a
  rw [Pi.sub_apply,le_abs]
  rcases lt_or_gt_of_ne ha with hm|hm
  · have hf : (G.chart.loc i a:ℝ)+1 ≤ G.chart.loc j a := by
      exact_mod_cast (show G.chart.loc i a+1 ≤ G.chart.loc j a by omega)
    right
    linarith [mul_le_mul_of_nonneg_left hf hl.le]
  · have hf : (G.chart.loc j a:ℝ)+1 ≤ G.chart.loc i a := by
      exact_mod_cast (show G.chart.loc j a+1 ≤ G.chart.loc i a by omega)
    left
    linarith [mul_le_mul_of_nonneg_left hf hl.le]

theorem isolated_insets (hg : 0 < γ) (A S : Finset G.B) (hd : Disjoint A S) :
    G.isolatedRegions γ A S (G.inset γ) := by
  refine ⟨fun i _ => G.inset_sub γ i,?_,?_⟩
  · intro i _ j _ hne x hx y hy
    have h := G.apart_insets hg hne hx hy
    exact ⟨M.gas.short.one_le.trans h, M.gas.short.range _ h⟩
  · intro i hi x hx y hy
    have h := hx.2 y (by
      intro j hj
      have hne : j ≠ i := fun e => Finset.disjoint_left.mp hd (e ▸ hj) hi
      exact fun h => Set.disjoint_left.mp
        (tile_disjoint (div_pos G.hd hg) (G.chart.injective.ne hne)) h (G.inset_sub γ i hy))
    exact ⟨M.gas.short.one_le.trans h,M.gas.short.range _ h⟩

theorem place_wave {i : G.B} {n : ℕ} (hf : M.fits (δ/γ) n) :
    ∃ ψ : Sector M.gas n, M.gas.normalized (G.inset γ i) ψ ∧
      M.gas.energy M.gas.φ ψ = M.canonical (δ/γ) n := by
  obtain ⟨ψ,hψ,he⟩ := hf
  exact ⟨_, normalized_shift hψ (G.offset γ i), (energy_shift ψ _ _).trans he.symm⟩

end RoundDrops.BathGrid
