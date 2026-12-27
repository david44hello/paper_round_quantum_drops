-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

/-! # Pressure per volume from separated copies -/

@[expose] public section
open _root_.MeasureTheory Set Filter Topology

namespace QuantumVDW

/-- The supremum is taken over boxes with a corridor included in the volume. -/
noncomputable def separatedDensities (F : ℝ → ℝ) (d : ℕ) (R : ℝ) : Set ℝ :=
  (fun L : ℝ => F L / (L + R) ^ d) '' Ioi 0

/-- A real version of the replication argument with no regularity assumption on F.
The upper bound is uniform in the enlarged volume, including small cubes. -/
theorem replication_limit {F : ℝ → ℝ} {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (bounded : BddAbove (separatedDensities F d R))
    (copies : ∀ L > 0, ∀ n : ℕ, 1 ≤ n → ∀ M : ℝ, n * (L + R) ≤ M →
      (n : ℝ) ^ d * F L ≤ F M) :
    Tendsto (fun M : ℝ => F M / M ^ d) atTop (𝓝 (sSup (separatedDensities F d R))) := by
  let S := sSup (separatedDensities F d R)
  have ne : (separatedDensities F d R).Nonempty := ⟨_, 1, one_pos, rfl⟩
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨_, ⟨L, hL, rfl⟩, hbL⟩ := exists_lt_of_lt_csSup ne hb
    change 0 < L at hL
    have hLR : 0 < L + R := by positivity
    have h1 : Tendsto (fun M : ℝ => ((⌊M / (L + R)⌋₊ : ℝ) / M) ^ d) atTop
        (𝓝 ((1 / (L + R)) ^ d)) := by
      refine Tendsto.pow ?_ d
      have h2 := (tendsto_nat_floor_div_atTop (R := ℝ)).comp (tendsto_id.atTop_div_const hLR)
      have h3 := h2.mul_const (1 / (L + R))
      rw [one_mul] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with M hM
      simp only [Function.comp, id]
      field_simp
    have h2 : b < (1 / (L+R))^d * F L := by
      rwa [div_pow, one_pow, one_div, inv_mul_eq_div]
    filter_upwards [(h1.mul_const (F L)).eventually_const_lt h2, eventually_ge_atTop (L+R)]
      with M hMb hM
    have hM0 := hLR.trans_le hM
    have hn : (⌊M / (L + R)⌋₊ : ℝ) * (L + R) ≤ M :=
      (le_div_iff₀ hLR).mp (Nat.floor_le (div_nonneg hM0.le hLR.le))
    have hn1 : 1 ≤ ⌊M / (L + R)⌋₊ := by
      rwa [Nat.one_le_floor_iff, le_div_iff₀ hLR, one_mul]
    refine hMb.trans_le ?_
    rw [div_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (copies L hL _ hn1 M hn) (by positivity)
  · have h1 : Tendsto (fun M : ℝ => ((M + R) / M) ^ d) atTop (𝓝 1) := by
      have h2 : Tendsto (fun M : ℝ => 1 + R / M) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      have h3 := h2.pow d
      rw [add_zero, one_pow] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with M hM
      congr 1
      field_simp
    have h2 := h1.const_mul S
    rw [mul_one] at h2
    filter_upwards [h2.eventually_lt_const hb, eventually_gt_atTop 0] with M hMb hM
    have hu : F M / (M + R) ^ d ≤ S := le_csSup bounded ⟨M, hM, rfl⟩
    have hpos : 0 < M + R := by positivity
    calc F M / M ^ d = (F M / (M + R) ^ d) * ((M + R) / M) ^ d := by
            rw [div_pow]
            field_simp
         _ ≤ S * ((M + R) / M) ^ d := mul_le_mul_of_nonneg_right hu (by positivity)
         _ < b := hMb

end QuantumVDW
