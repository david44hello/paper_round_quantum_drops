-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Copies
public import RoundDrops.Support.QuantumVDW.PackingPressure
public import RoundDrops.Support.QuantumVDW.Scalar
public import RoundDrops.RegistryDefinitions
public import RoundDrops.Support.QuantumVDW.Relative

/-! # The whole-space infimum and disjoint trials -/

@[expose] public section

open MeasureTheory Filter Set Topology
noncomputable section
namespace QuantumVDW

open Packing

variable {d n : ℕ} {g : Gas d} {v : Pt d → ℝ} {B R : ℝ}

/-- A finite number of particles always fits in a sufficiently large cube. -/
lemma line_trial (trials : StrictTrials g) (n : ℕ) :
    ∃ ψ : Sector g n, g.normalized univ ψ := by
  let x : Position d n := fun i _ => 2 * (i.val : ℝ) + 1
  have hc : ∀ i, x i ∈ cube d (2 * n + 1) := by
    intro i j _
    have : (i.val : ℝ) < n := by exact_mod_cast i.isLt
    exact ⟨by unfold x; positivity, by unfold x; linarith⟩
  have hs : ∀ i j, i ≠ j → 1 < eucl (x i - x j) := by
    intro i j hij
    let k : Fin d := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) g.dim⟩
    refine lt_of_lt_of_le ?_ (Packing.abs_le_eucl (x i - x j) k)
    simp only [Pi.sub_apply, x]
    rcases lt_or_gt_of_ne hij with h|h
    · have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
      exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    · have : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val + 1 ≤ i.val from h)
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  obtain ⟨ψ, hψ⟩ := trials _ (by positivity : 0 < 2 * (n : ℝ) + 1) n x hc hs
  exact ⟨ψ, normalized_mono hψ (subset_univ _)⟩

def BoundedApproximation (g : Gas d) (v : Pt d → ℝ) : Prop :=
  ∀ n : ℕ, ∀ ψ : Sector g n, g.normalized univ ψ → ∀ ε > 0, ∃ L > 0, ∃ χ : Sector g n,
    g.normalized {x | ∀ j, |x j| < L} χ ∧ g.energy v χ < g.energy v ψ + ε

theorem cube_core (trials : StrictTrials g) (approximation : BoundedApproximation g v) :
    CubeCore g v := by
  intro n ε hε
  obtain ⟨ζ, hζ⟩ := line_trial trials n
  have hn : {e | ∃ ψ : Sector g n, g.normalized univ ψ ∧ e = g.energy v ψ}.Nonempty :=
    ⟨_, ζ, hζ, rfl⟩
  have hh : 0 < ε / 2 := by positivity
  obtain ⟨_, ⟨ψ, hψ, rfl⟩, hval⟩ := exists_lt_of_csInf_lt hn
    (lt_add_of_pos_right (g.bottom v n) hh)
  obtain ⟨L, hL, χ, hχ, he⟩ := approximation n ψ hψ _ hh
  let a : Pt d := fun _ => L
  refine ⟨2*L, by positivity, χ.shift (shiftAll n a), normalized_mono (normalized_shift hχ a) ?_, ?_⟩
  · intro x hx j _
    have h : |x j - L| < L := hx j
    rw [abs_lt] at h
    exact ⟨by linarith, by linarith⟩
  · rw [energy_shift]
    linarith

/-- Trial energies in disjoint cubes give subadditivity even when the
whole-space infimum is not attained. -/
theorem subadditive_bottom (hv : FiniteRange v B R) (join : SeparatedProduct g v R)
    (core : CubeCore g v) : Subadditive (g.bottom v) := by
  intro n m
  by_contra! h
  let ε := (g.bottom v (n+m) - (g.bottom v n + g.bottom v m)) / 2
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨L, _, ψ, hψ, heψ⟩ := core n ε he
  obtain ⟨M, _, χ, hχ, heχ⟩ := core m ε he
  let a : Pt d := fun _ => L+R
  have ho : IsOpen (translated (cube d M) a) :=
    (Tiling.open_cube d M).preimage (continuous_id.sub continuous_const)
  have hs : ∀ x ∈ cube d L, ∀ y ∈ translated (cube d M) a, R ≤ eucl (x - y) := by
    intro x hx y hy
    let k : Fin d := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) g.dim⟩
    have h1 : x k < L := (hx k (mem_univ _)).2
    have h2 : 0 < y k - (L+R) := (hy k (mem_univ _)).1
    refine le_trans ?_ (Packing.abs_le_eucl (x-y) k)
    rw [Pi.sub_apply]
    linarith [neg_le_abs (x k - y k)]
  obtain ⟨ζ, hζ, hz⟩ := join n m _ _ (Tiling.open_cube d L) ho hs ψ _ hψ (normalized_shift hχ a)
  rw [energy_shift] at hz
  have hlow := bottom_le_energy hv hζ
  unfold ε at heψ heχ
  linarith

/-- Identification of the vacuum edge for fixed strength and range. -/
theorem edge_law (hv : FiniteRange v B R) (hR : 1 ≤ R)
    (hT : g.T = 0) (trials : StrictTrials g) (join : SeparatedProduct g v R)
    (approximation : BoundedApproximation g v) :
    Subadditive (g.bottom v) ∧ (∀ μ, g.pressure v μ = 0 ↔ ∀ n : ℕ, μ * n ≤ g.bottom v n) :=
  ⟨subadditive_bottom hv join (cube_core trials approximation),
    zero_iff_energy hv hR hT (Tiling.cube_copies (zero_le_one.trans hR) join)
      (cube_core trials approximation)⟩

end QuantumVDW
