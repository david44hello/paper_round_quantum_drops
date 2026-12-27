-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Definitions

/-!
# The arithmetic of binding

Subadditivity lets us regroup any two pieces. We therefore only need to
exclude balanced splits and can dispense with the estimate for small clusters.
-/

@[expose] public section

open Set QuantumVDW
noncomputable section
namespace RoundDrops

theorem exponent_bounds {d : ℕ} (hd : 2 ≤ d) :
    0 < exponent d ∧ exponent d < 1 := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d : ℝ) := by linarith
  exact ⟨div_pos (by linarith) hp, (div_lt_iff₀ hp).2 (by linarith)⟩

/-- The gain over a single power survives a fixed positive relative error. -/
theorem power_gap {p a : ℝ} (hp : 0 < p) (hp' : p < 1)
    (ha : 0 < a) (ha' : a < 1/2) :
    ∃ ε > 0, ∃ b > 0, ∀ x ∈ Icc a (1-a),
      b ≤ (1-ε) * (x ^ p + (1-x) ^ p) - (1+ε) := by
  let f : ℝ → ℝ := fun x => x ^ p + (1-x) ^ p
  have hc : Continuous f :=
    (Real.continuous_rpow_const hp.le).add
      ((Real.continuous_rpow_const hp.le).comp (continuous_const.sub continuous_id))
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show a ≤ 1-a by linarith)) hc.continuousOn
  have hq : 1 < f y := by
    have h₁ := Real.self_lt_rpow_of_lt_one (ha.trans_le hy.1) (by linarith [hy.2]) hp'
    have h₂ := Real.self_lt_rpow_of_lt_one (show 0 < 1-y by linarith [hy.2])
      (by linarith [hy.1]) hp'
    dsimp [f]
    linarith
  let ε := (f y - 1) / (2 * (f y + 1))
  have hpos : 0 < 2 * (f y + 1) := by linarith
  have he : 0 < ε := div_pos (by linarith) hpos
  have he' : ε < 1 := (div_lt_iff₀ hpos).mpr (by linarith)
  have heq : ε * (2 * (f y + 1)) = f y - 1 := div_mul_cancel₀ _ hpos.ne'
  refine ⟨ε, he, (1-ε) * f y - (1+ε), by nlinarith, fun x hx => ?_⟩
  have hxy : f y ≤ f x := hmin hx
  exact sub_le_sub (mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr he'.le)) le_rfl

private theorem scale_fraction (p γ : ℝ) {k N : ℕ} (hN : 0 < (N : ℝ)) :
    ((k : ℝ) / N) ^ p * scale p γ N = scale p γ k := by
  unfold scale
  rw [Real.div_rpow (Nat.cast_nonneg k) hN.le, ← mul_div_assoc,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hN p).ne']

/-- Splitting cost at one particle count, using just the three bounds at the
two daughters and at their parent. -/
theorem split_cost {p γ a ε b A μ : ℝ} {E : ℕ → ℝ} {N k : ℕ}
    (hγ : 0 < γ) (hA : 0 < A) (hN : 0 < (N : ℝ))
    (ha : 0 < a) (hk : a * N ≤ k) (hk' : (k : ℝ) ≤ (1-a) * N)
    (gap : ∀ x ∈ Icc a (1-a), b ≤ (1-ε) * (x ^ p + (1-x) ^ p) - (1+ε))
    (lo : (1-ε) * A * scale p γ k ≤ E k - μ * k)
    (lo' : (1-ε) * A * scale p γ (N-k) ≤ E (N-k) - μ * ↑(N-k))
    (hi : E N - μ * N ≤ (1+ε) * A * scale p γ N) :
    (b * A) * scale p γ N ≤ E k + E (N-k) - E N := by
  have hkn : k ≤ N := by
    have : (k : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  have h := gap (k / (N : ℝ)) ⟨(le_div_iff₀ hN).mpr hk, (div_le_iff₀ hN).mpr hk'⟩
  have hx : 1 - k / (N : ℝ) = (↑(N - k) : ℝ) / N := by
    rw [Nat.cast_sub hkn, sub_div, div_self hN.ne']
  rw [hx] at h
  have hs : 0 < scale p γ N := by unfold scale; positivity
  have h1 := scale_fraction p γ (k := k) hN
  have h2 := scale_fraction p γ (k := N-k) hN
  have ht := mul_le_mul_of_nonneg_right h (mul_pos hA hs).le
  calc
    _ ≤ ((1-ε) * ((k / (N : ℝ)) ^ p + (↑(N-k) / (N : ℝ)) ^ p) - (1+ε)) *
          (A * scale p γ N) := by rw [mul_assoc b]; exact ht
    _ = (1-ε) * A * scale p γ k + (1-ε) * A * scale p γ (N-k) -
          (1+ε) * A * scale p γ N := by rw [← h1, ← h2]; ring
    _ ≤ _ := by rw [Nat.cast_sub hkn] at lo'; linarith

/-- At fixed N, a gap on the middle interval implies a large strictly
bound part. No lower bound on energies of tiny fragments is needed. -/
theorem strict_piece {E : ℕ → ℝ} (sub : Subadditive E)
    {η : ℝ} (hη : 0 < η) (hη' : η < 1/2) {N : ℕ} (hN : 4 ≤ (N : ℝ))
    (gap : ∀ j : ℕ, η/2 * N ≤ j → (j : ℝ) ≤ (1-η/2) * N →
      E N < E j + E (N-j)) :
    ∃ k : ℕ, (1-η) * N ≤ k ∧ k ≤ N ∧ 1 < k ∧ StrictSplit E k := by
  classical
  let P : ℕ → Prop := fun k => (1-η) * N ≤ k ∧ k ≤ N ∧
    (k = N ∨ E k + E (N-k) ≤ E N)
  have ex : ∃ k, P k := ⟨N, by nlinarith, le_rfl, Or.inl rfl⟩
  let k := Nat.find ex
  obtain ⟨hk, hkn, hek⟩ : P k := Nat.find_spec ex
  have hk1 : (1 : ℝ) < k := by nlinarith
  refine ⟨k, hk, hkn, by exact_mod_cast hk1, ?_⟩
  have child (j : ℕ) (hj : j < k) (hhalf : (k : ℝ) ≤ 2 * j)
      (hcost : E j + E (k-j) ≤ E k) : False := by
    have free : E j + E (N-j) ≤ E N := by
      rcases hek with h | h
      · exact h ▸ hcost
      · have hsub := sub (k-j) (N-k)
        rw [show k-j + (N-k) = N-j by omega] at hsub
        linarith
    have large : (1-η) * N ≤ j := by
      by_contra! small
      exact (gap j (by nlinarith) (by nlinarith)).not_ge free
    exact Nat.find_min ex hj ⟨large, hj.le.trans hkn, Or.inr free⟩
  intro j hj hjk
  by_contra! h
  have hcast := Nat.cast_sub (R := ℝ) hjk.le
  rcases le_total (k : ℝ) (2 * j) with h₁ | h₁
  · exact child j hjk h₁ h
  · apply child (k-j) (by omega) (by linarith)
    rw [show k - (k-j) = j by omega, add_comm]
    exact h

end RoundDrops
