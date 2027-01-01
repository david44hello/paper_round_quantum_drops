-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Translate

/-! # Tiling an open cube by separated subcubes -/

@[expose] public section
open Set
noncomputable section

namespace QuantumVDW

variable {d n m k : ℕ} {g : Gas d} {v : Pt d → ℝ} {L R : ℝ}

/-- Product construction for two regions separated by the interaction range. -/
def SeparatedProduct (g : Gas d) (v : Pt d → ℝ) (R : ℝ) : Prop :=
  ∀ (n m : ℕ) (A B : Set (Pt d)), IsOpen A → IsOpen B →
    (∀ x ∈ A, ∀ y ∈ B, R ≤ eucl (x - y)) →
    ∀ ψ : Sector g n, ∀ χ : Sector g m, g.normalized A ψ → g.normalized B χ →
      ∃ ζ : Sector g (n+m), g.normalized (A ∪ B) ζ ∧ g.energy v ζ = g.energy v ψ + g.energy v χ

namespace Tiling

abbrev Tile (d k : ℕ) := Fin d → Fin k

def offset (L R : ℝ) (b : Tile d k) : Pt d := fun i => (b i).val * (L + R)

def region (L R : ℝ) (b : Tile d k) : Set (Pt d) :=
  translated (cube d L) (offset L R b)

theorem open_cube (d : ℕ) (L : ℝ) : IsOpen (cube d L) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

theorem open_region (b : Tile d k) : IsOpen (region L R b) :=
  (open_cube d L).preimage (continuous_id.sub continuous_const)

lemma inside (hL : 0 < L) (hR : 0 ≤ R) {M : ℝ} (hM : k * (L + R) ≤ M)
    (b : Tile d k) : region L R b ⊆ cube d M := by
  intro x hx i _
  have h : x i - (b i).val * (L+R) ∈ Ioo 0 L := hx i (mem_univ _)
  have hi : ((b i).val : ℝ) + 1 ≤ k := by exact_mod_cast (b i).isLt
  have hn : 0 ≤ ((b i).val : ℝ) * (L+R) := by positivity
  have hm := mul_le_mul_of_nonneg_right hi (show 0 ≤ L+R by positivity)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma axis_gap (hL : 0 < L) (hR : 0 ≤ R) {b c : Tile d k}
    {x y : Pt d} (hx : x ∈ region L R b) (hy : y ∈ region L R c)
    (i : Fin d) (hi : b i < c i) : R ≤ eucl (x - y) := by
  have h1 : x i - (b i).val * (L+R) ∈ Ioo 0 L := hx i (mem_univ _)
  have h2 : y i - (c i).val * (L+R) ∈ Ioo 0 L := hy i (mem_univ _)
  have h3 : ((b i).val : ℝ) + 1 ≤ (c i).val := by
    exact_mod_cast (show (b i).val + 1 ≤ (c i).val from hi)
  have hm := mul_le_mul_of_nonneg_right h3 (show 0 ≤ L+R by positivity)
  refine le_trans ?_ (Packing.abs_le_eucl (x-y) i)
  rw [Pi.sub_apply]
  linarith [h1.2, h2.1, neg_le_abs (x i - y i)]

lemma tiles_apart (hL : 0 < L) (hR : 0 ≤ R) {b c : Tile d k} (hne : b ≠ c)
    {x y : Pt d} (hx : x ∈ region L R b) (hy : y ∈ region L R c) : R ≤ eucl (x-y) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  rcases lt_or_gt_of_ne hi with h | h
  · exact axis_gap hL hR hx hy i h
  · rw [eucl_sub_comm]
    exact axis_gap hL hR hy hx i h

theorem tile_family (hL : 0 < L) (hR : 0 ≤ R) (join : SeparatedProduct g v R)
    {ψ : Sector g n} (hψ : g.normalized (cube d L) ψ) (s : Finset (Tile d k)) :
    ∃ χ : Sector g (s.card * n), g.normalized (⋃ b ∈ s, region L R b) χ ∧
      g.energy v χ = (s.card : ℝ) * g.energy v ψ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, zero_mul]
    exact ⟨vacuum g, vacuum_unit g _, by simp [vacuum_energy]⟩
  | insert b s hb ih =>
    obtain ⟨χ, hχ, he⟩ := ih
    have ho : IsOpen (⋃ c ∈ s, region L R c) := isOpen_biUnion fun _ _ => open_region _
    have sep : ∀ x ∈ ⋃ c ∈ s, region L R c, ∀ y ∈ region L R b, R ≤ eucl (x-y) := by
      intro x hx y hy
      obtain ⟨c, hc, hcx⟩ := mem_iUnion₂.mp hx
      exact tiles_apart hL hR (show c ≠ b from fun heq => hb (heq ▸ hc)) hcx hy
    obtain ⟨ζ, hζ, heζ⟩ := join _ _ _ _ ho (open_region b) sep χ _
      hχ (normalized_shift hψ (offset L R b))
    rw [Finset.card_insert_of_notMem hb, Nat.succ_mul]
    refine ⟨ζ, normalized_mono hζ ?_, ?_⟩
    · rintro x (hx | hx)
      · obtain ⟨c, hc, hcx⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion₂.mpr ⟨c, Finset.mem_insert_of_mem hc, hcx⟩
      · exact mem_iUnion₂.mpr ⟨b, Finset.mem_insert_self _ _, hx⟩
    · rw [heζ, he, energy_shift]
      push_cast
      ring

theorem cube_copies (hR : 0 ≤ R) (join : SeparatedProduct g v R) : CubeCopies g v R := by
  intro L hL n ψ hψ k _ M hM
  have h := tile_family hL hR join hψ (Finset.univ : Finset (Tile d k))
  have hc : (Finset.univ : Finset (Tile d k)).card = k^d := by simp [Tile]
  rw [hc, Nat.cast_pow] at h
  obtain ⟨χ, hχ, hE⟩ := h
  exact ⟨χ, normalized_mono hχ (iUnion₂_subset fun b _ => inside hL hR hM b), hE.le⟩

end Tiling
end QuantumVDW
