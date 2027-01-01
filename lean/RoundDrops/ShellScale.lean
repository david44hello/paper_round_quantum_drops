-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Faces

/-!
# Scaling the volume bound for near ties between faces
-/

@[expose] public section
open MeasureTheory Filter Topology Set QuantumVDW RoundDrops.Published
open scoped ENNReal Pointwise
noncomputable section
namespace RoundDrops
variable {d : ℕ} {M : Model d}

private theorem level_smul (P : Faces d) (i : P.I) (r : ℝ) (x : Pt d) :
    P.level i (r • x) = r * P.level i x := by
  dsimp only [Faces.level]
  rw [smul_dotProduct, smul_eq_mul, mul_div_assoc]

private theorem shell_near_subset_smul (P : Faces d) {a b τ H r : ℝ}
    (hr : 0 < r) (hHr : H ≤ r * τ) (i : P.I) :
    P.shell (a * r) (b * r) ∩ P.near i H ⊆ r • (P.shell a b ∩ P.near i τ) := by
  intro x hx
  change (P.gauge x ≤ b * r ∧ ¬ P.gauge x ≤ a * r) ∧ P.gauge x - H ≤ P.level i x at hx
  rcases hx with ⟨⟨hxb, hxa⟩, hxn⟩
  let y : Pt d := r⁻¹ • x
  have hxy : r • y = x := by
    dsimp only [y]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hg : P.gauge x = r * P.gauge y := by
    have h0 : P.gauge (r • y) = r * P.gauge y := P.gauge_smul hr.le y
    rwa [hxy] at h0
  have hl : P.level i x = r * P.level i y := by
    have h0 : P.level i (r • y) = r * P.level i y := level_smul P i r y
    rwa [hxy] at h0
  refine ⟨y, ?_, hxy⟩
  change (P.gauge y ≤ b ∧ ¬ P.gauge y ≤ a) ∧ P.gauge y - τ ≤ P.level i y
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h1 : r * P.gauge y ≤ r * b := by
      rw [← hg, mul_comm r b]
      exact hxb
    exact le_of_mul_le_mul_left h1 hr
  · intro hle
    apply hxa
    rw [hg, mul_comm a r]
    exact mul_le_mul_of_nonneg_left hle hr.le
  · have h3 : r * (P.gauge y - τ) ≤ r * P.level i y := by
      calc
        r * (P.gauge y - τ) = r * P.gauge y - r * τ := mul_sub r (P.gauge y) τ
        _ ≤ r * P.gauge y - H := sub_le_sub_left hHr (r * P.gauge y)
        _ = P.gauge x - H := by rw [hg]
        _ ≤ P.level i x := hxn
        _ = r * P.level i y := hl
    exact le_of_mul_le_mul_left h3 hr

private theorem volume_smul_pt {r : ℝ} (hr : 0 ≤ r) (s : Set (Pt d)) :
    volume (r • s) = ENNReal.ofReal (r ^ d) * volume s := by
  have hdim : Module.finrank ℝ (Pt d) = d := Module.finrank_fin_fun ℝ
  rw [Measure.addHaar_smul_of_nonneg (volume : Measure (Pt d)) hr s, hdim]

private theorem volume_real_shell_near_le (P : Faces d) {a b τ H r : ℝ}
    (hb : 0 < b) (hr : 0 < r) (hHr : H ≤ r * τ) (i : P.I) :
    volume.real (P.shell (a * r) (b * r) ∩ P.near i H) ≤
      volume.real (P.shell a b ∩ P.near i τ) * r ^ d := by
  let S : Set (Pt d) := P.shell a b ∩ P.near i τ
  let T : Set (Pt d) := P.shell (a * r) (b * r) ∩ P.near i H
  have hS_sub : S ⊆ P.body b := by
    intro x hx
    change (P.gauge x ≤ b ∧ ¬ P.gauge x ≤ a) ∧ P.gauge x - τ ≤ P.level i x at hx
    exact hx.1.1
  have hbody_fin : volume (P.body b) ≠ ∞ := by
    rw [P.body_volume hb]
    exact ENNReal.ofReal_ne_top
  have hS_le : volume S ≤ volume (P.body b) := measure_mono hS_sub
  have hS_fin : volume S ≠ ∞ := ne_top_of_le_ne_top hbody_fin hS_le
  have hT_sub : T ⊆ r • S := shell_near_subset_smul P hr hHr i
  have hT_le : volume T ≤ volume (r • S) := measure_mono hT_sub
  have hrS_vol : volume (r • S) = ENNReal.ofReal (r ^ d) * volume S :=
    volume_smul_pt hr.le S
  have hrS_fin : volume (r • S) ≠ ∞ := by
    rw [hrS_vol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS_fin
  have hle : volume.real T ≤ volume.real (r • S) := by
    simp only [measureReal_def]
    exact ENNReal.toReal_mono hrS_fin hT_le
  have hrS_real : volume.real (r • S) = volume.real S * r ^ d := by
    simp only [measureReal_def]
    rw [hrS_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le d), mul_comm]
  calc
    volume.real T ≤ volume.real (r • S) := hle
    _ = volume.real S * r ^ d := hrS_real

theorem scaled_shell (P : Faces d) {a b ε : ℝ} (ha : 0 < a) (hab : a < b)
    (_he : 0 < ε) (nearBound : ∃ τ > 0,
      (∑ i : P.I, volume.real (P.shell a b ∩ P.near i τ)) ≤ b^d-a^d+ε)
    (H : ℝ) :
    ∃ R > 0, ∀ r ≥ R, (∑ i : P.I, volume.real (P.shell (a*r) (b*r) ∩ P.near i H)) ≤
      (b^d-a^d+ε)*r^d := by
  rcases nearBound with ⟨τ, hτ, hsum⟩
  have hb : 0 < b := lt_trans ha hab
  refine ⟨max 1 (H / τ), ?_, ?_⟩
  · exact lt_of_lt_of_le (zero_lt_one : (0 : ℝ) < 1) (le_max_left 1 (H / τ))
  · intro r hrR
    have hr1 : (1 : ℝ) ≤ r := le_trans (le_max_left 1 (H / τ)) hrR
    have hr : 0 < r := lt_of_lt_of_le (zero_lt_one : (0 : ℝ) < 1) hr1
    have hHr0 : H / τ ≤ r := le_trans (le_max_right 1 (H / τ)) hrR
    have hHr : H ≤ r * τ := (div_le_iff₀ hτ).mp hHr0
    calc
      (∑ i : P.I, volume.real (P.shell (a * r) (b * r) ∩ P.near i H))
          ≤ ∑ i : P.I, volume.real (P.shell a b ∩ P.near i τ) * r ^ d :=
        Finset.sum_le_sum fun i _ => volume_real_shell_near_le P hb hr hHr i
      _ = (∑ i : P.I, volume.real (P.shell a b ∩ P.near i τ)) * r ^ d := by
        rw [Finset.sum_mul]
      _ ≤ (b ^ d - a ^ d + ε) * r ^ d :=
        mul_le_mul_of_nonneg_right hsum (pow_nonneg hr.le d)

end RoundDrops
