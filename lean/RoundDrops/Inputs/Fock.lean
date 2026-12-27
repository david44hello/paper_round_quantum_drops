-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.BathLimit
public import RoundDrops.Loading
public import RoundDrops.LayerSeparation

/-!
# Restriction, corridor and product identities for the reference blocks

These are the operations from Sections 2.1 and 2.2 of the companion
paper, at zero temperature. The only site sets here are arbitrary
finite families. The energy entries are expectations per block volume.
For the corridor the old and new counts occur on the same space.
-/

@[expose] public section
open MeasureTheory Set QuantumVDW RoundDrops.BathGrid
noncomputable section
namespace RoundDrops

variable {d : ℕ} {M : Model d} {δ γ μ p t : ℝ} {G : BathGrid M δ}

namespace BathGrid.Bath

namespace Cleared

variable {W : G.Bath γ μ p t} {A D : Finset G.B} {B : ℝ} (Y : W.Cleared A D B)

def raw (i : G.B) (ω : Y.Ω) := rawCount d γ δ (Y.N i ω)

def delta (i : G.B) (ω : Y.Ω) := W.raw i (Y.old ω) - Y.raw i ω

def lost := ∑ i ∈ A, ∫ ω, Y.delta i ω ∂Y.P

def cost := W.cost A + Y.kineticChange + Y.shortChange + Y.attractionLost + μ*Y.lost

def mean (i : G.B) := ∫ ω, density M γ δ (Y.N i ω) ∂Y.P

def number (S : Finset G.B) (n : G.B → ℕ) (ω : Y.Ω) :=
  (∑ i ∈ A, Y.N i ω) + ∑ i ∈ S, n i

def isolated (M : Model d) (γ δ μ : ℝ) {I : Type} [Fintype I] [DecidableEq I]
    (S : Finset I) (n : I → ℕ) :=
  ∑ i, if i ∈ S then M.canonical (δ/γ) (n i)/(δ/γ)^d - μ*rawCount d γ δ (n i) else 0

def within (A : Finset G.B) (J : G.B → G.B → ℝ) :=
  ∑ i, ∑ j, if i ∉ A ∧ j ∉ A then J i j/2 else 0

def between (A : Finset G.B) (J : G.B → G.B → ℝ) :=
  ∑ i, ∑ j, if i ∉ A ∧ j ∈ A then J i j else 0

/-- Exact disjoint tensor-product identities and the block bound
(2.3), with zero occupation outside the added cubes. The matrix J
includes both within-layer and mixed pairs, with the added block first.
All interactions within the restriction are already in its cost. -/
structure Tensor (S : Finset G.B) (n : G.B → ℕ) (e : G.B → ℝ) (Y : W.Cleared A D B) where
  state : M.Occupation γ
  counts : Y.P.map (Y.number S n) = state.P
  J : G.B → G.B → ℝ
  total : (∫ k, state.value k ∂state.P) / (δ/γ)^d =
    Y.bare + (∑ i ∈ S, e i / (δ/γ)^d) - within A J - between A J
  β : G.B → G.B → ℝ
  zero : ∀ i ∉ A, i ∉ S → ∀ j, J i j = 0
  nonneg : ∀ i j, 0 ≤ β i j
  small : ∀ i, ∑ j, β i j ≤ t
  pair : ∀ i ∉ A, ∀ j ∉ A,
    |J i j - G.K i j * density M γ δ (n i) * density M γ δ (n j)| ≤ β i j
  mixed : ∀ i ∉ A, ∀ j ∈ A,
    |J i j - G.K i j * density M γ δ (n i) * Y.mean j| ≤ β i j

abbrev Product (S : Finset G.B) (n : G.B → ℕ) (Y : W.Cleared A D B) :=
  Tensor S n (fun i => M.canonical (δ/γ) (n i)) Y

end Cleared

end BathGrid.Bath
end RoundDrops
