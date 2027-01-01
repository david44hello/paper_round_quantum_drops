-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Model

/-!
# The packing number of the open cube and the closest packing density

The number of separated points in the open cube with side `L` is bounded, the bound is attained, and it is at most
`((d+3) L)^d` for `L ≥ 1`. The densities converge, and the limit `closePacking d` is positive.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace QuantumVDW.Packing

variable {d n : ℕ}

/-! ## The Euclidean length -/

lemma eucl_nonneg (x : Pt d) : 0 ≤ eucl x := Real.sqrt_nonneg _

lemma norm_le_eucl (x : Pt d) : ‖x‖ ≤ eucl x := by
  refine (pi_norm_le_iff_of_nonneg (eucl_nonneg x)).2 fun i => ?_
  rw [Real.norm_eq_abs, eucl]
  refine Real.abs_le_sqrt ?_
  exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma abs_le_eucl (x : Pt d) (k : Fin d) : |x k| ≤ eucl x := (norm_le_pi_norm x k).trans (norm_le_eucl x)

lemma eucl_le (x : Pt d) : eucl x ≤ d * ‖x‖ := by
  rw [eucl]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) 2
    _ = d * ‖x‖ ^ 2 := by simp
    _ ≤ (d * ‖x‖) ^ 2 := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rcases Nat.eq_zero_or_pos d with h | h
        · simp [h]
        · have : (1:ℝ) ≤ d := by exact_mod_cast h
          nlinarith

/-! ## Counting with small cells -/

/-- The small cell that contains a point. Its side is `1 / (d+1)`, so its Euclidean diameter is below `1`. -/
noncomputable def cell (x : Pt d) : Fin d → ℤ := fun k => ⌊((d : ℝ) + 1) * x k⌋

lemma eucl_lt_one_of_cell_eq {x y : Pt d} (h : cell x = cell y) : eucl (x - y) < 1 := by
  have hd : (0:ℝ) < (d:ℝ) + 1 := by positivity
  have h1 : ‖x - y‖ ≤ 1 / ((d:ℝ) + 1) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    have hk : ⌊((d : ℝ) + 1) * x k⌋ = ⌊((d : ℝ) + 1) * y k⌋ := congrFun h k
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor hk
    rw [← mul_sub, abs_mul, abs_of_pos hd] at h2
    rw [Pi.sub_apply, Real.norm_eq_abs, le_div_iff₀ hd, mul_comm]
    exact h2.le
  calc eucl (x - y) ≤ d * ‖x - y‖ := eucl_le _
    _ ≤ d * (1 / ((d:ℝ) + 1)) := by gcongr
    _ < 1 := by rw [mul_one_div, div_lt_one hd]; linarith

lemma cell_injective {x : Position d n} (hx : separated x) : Function.Injective fun i => cell (x i) := by
  intro i j h
  by_contra hne
  exact absurd (hx i j hne) (not_le.2 (eucl_lt_one_of_cell_eq h))

/-- The number of cells that can meet a cube with side `s`. -/
noncomputable def cellCount (d : ℕ) (s : ℝ) : ℝ := (((d : ℝ) + 1) * s + 2) ^ d

lemma cellCount_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ cellCount d s := by rw [cellCount]; positivity

/-- At most `cellCount d s` of the points of a separated configuration lie in a cube with side `s`. -/
lemma card_le_cellCount {x : Position d n} (hx : separated x) (t : Finset (Fin n)) (v : Pt d) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ i ∈ t, ∀ k, v k ≤ x i k ∧ x i k ≤ v k + s) : (t.card : ℝ) ≤ cellCount d s := by
  let F : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun k => Finset.Icc ⌊((d : ℝ) + 1) * v k⌋ ⌊((d : ℝ) + 1) * (v k + s)⌋
  have h1 : t.card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun i => cell (x i)) ?_ (cell_injective hx).injOn
    intro i hi
    simp only [F, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro k
    have hk := h i hi k
    exact ⟨Int.floor_le_floor (by have := hk.1; gcongr), Int.floor_le_floor (by have := hk.2; gcongr)⟩
  calc (t.card : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast h1
    _ = ∏ k, ((Finset.Icc ⌊((d : ℝ) + 1) * v k⌋ ⌊((d : ℝ) + 1) * (v k + s)⌋).card : ℝ) := by
        simp only [F, Fintype.card_piFinset, Nat.cast_prod]
    _ ≤ ∏ _k : Fin d, (((d : ℝ) + 1) * s + 2) := by
        refine Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => ?_
        rw [Int.card_Icc]
        have h2 : ⌊((d : ℝ) + 1) * v k⌋ ≤ ⌊((d : ℝ) + 1) * (v k + s)⌋ :=
          Int.floor_le_floor (by gcongr; linarith)
        have h3 : ((⌊((d : ℝ) + 1) * (v k + s)⌋ + 1 - ⌊((d : ℝ) + 1) * v k⌋).toNat : ℝ)
            = ((⌊((d : ℝ) + 1) * (v k + s)⌋ + 1 - ⌊((d : ℝ) + 1) * v k⌋ : ℤ) : ℝ) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (by linarith)]
        rw [h3]
        push_cast
        have h4 := Int.floor_le (((d : ℝ) + 1) * (v k + s))
        have h5 := Int.lt_floor_add_one (((d : ℝ) + 1) * v k)
        nlinarith
    _ = cellCount d s := by simp [cellCount]

/-! ## The packing number -/

/-- The numbers of particles of the packings in the open cube with side `L`. -/
def packs (d : ℕ) (L : ℝ) : Set ℕ := {n : ℕ | ∃ x : Position d n, separated x ∧ ∀ i, x i ∈ cube d L}

lemma packs_le {L : ℝ} (hn : n ∈ packs d L) : (n : ℝ) ≤ cellCount d (max L 0) := by
  obtain ⟨x, hx, hL⟩ := hn
  have := card_le_cellCount hx Finset.univ 0 (le_max_right L 0) fun i _ k => by
    have hk := hL i k (mem_univ k)
    simp only [mem_Ioo] at hk
    simp only [Pi.zero_apply, zero_add]
    exact ⟨hk.1.le, hk.2.le.trans (le_max_left _ _)⟩
  simpa using this

/-- The set of the particle numbers of the packings is bounded, for all `d` and `L`. -/
theorem packs_bddAbove (d : ℕ) (L : ℝ) : BddAbove (packs d L) :=
  ⟨⌈cellCount d (max L 0)⌉₊, fun _ hn => by exact_mod_cast (packs_le hn).trans (Nat.le_ceil _)⟩

lemma zero_mem_packs (d : ℕ) (L : ℝ) : 0 ∈ packs d L := ⟨0, fun i => i.elim0, fun i => i.elim0⟩

/-- The packing number is attained. -/
theorem packingCount_attained (d : ℕ) (L : ℝ) :
    ∃ x : Position d (packingCount d L), separated x ∧ ∀ i, x i ∈ cube d L :=
  Nat.sSup_mem ⟨0, zero_mem_packs d L⟩ (packs_bddAbove d L)

lemma le_packingCount {L : ℝ} {x : Position d n} (hx : separated x) (hL : ∀ i, x i ∈ cube d L) :
    n ≤ packingCount d L := le_csSup (packs_bddAbove d L) ⟨x, hx, hL⟩

/-- The same with an arbitrary finite index type. -/
lemma card_le_packingCount {ι : Type*} [Fintype ι] {L : ℝ} (x : ι → Pt d)
    (hx : ∀ i j, i ≠ j → 1 ≤ eucl (x i - x j)) (hL : ∀ i, x i ∈ cube d L) :
    Fintype.card ι ≤ packingCount d L :=
  le_packingCount (x := fun i => x ((Fintype.equivFin ι).symm i))
    (fun _ _ hij => hx _ _ fun h => hij ((Fintype.equivFin ι).symm.injective h)) fun _ => hL _

/-- The packing number is `O(L^d)`, with an explicit constant. -/
theorem packingCount_le {L : ℝ} (hL : 1 ≤ L) : (packingCount d L : ℝ) ≤ ((d:ℝ) + 3) ^ d * L ^ d := by
  refine (packs_le (packingCount_attained d L)).trans ?_
  rw [max_eq_left (by linarith), cellCount, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) d

lemma cube_mono {L L' : ℝ} (h : L ≤ L') : cube d L ⊆ cube d L' :=
  fun _ hx k hk => ⟨(hx k hk).1, (hx k hk).2.trans_le h⟩

lemma packingCount_mono {L L' : ℝ} (h : L ≤ L') : packingCount d L ≤ packingCount d L' := by
  obtain ⟨x, hx, hL⟩ := packingCount_attained d L
  exact le_packingCount hx fun i => cube_mono h (hL i)

lemma one_le_packingCount {L : ℝ} (hL : 0 < L) : 1 ≤ packingCount d L := by
  refine le_packingCount (x := fun _ _ => L / 2) ?_ ?_
  · intro i j hij; exact absurd (Subsingleton.elim i j) hij
  · intro i k _; constructor <;> simp only <;> linarith

/-- `m^d` copies of a packing with corridors of width `1`. -/
lemma packingCount_super {L : ℝ} (hL : 0 < L) (m : ℕ) :
    m ^ d * packingCount d L ≤ packingCount d (m * (L + 1)) := by
  obtain ⟨x, hx, hxL⟩ := packingCount_attained d L
  have hcoord : ∀ i k, 0 < x i k ∧ x i k < L := fun i k => hxL i k (mem_univ k)
  let f : (Fin d → Fin m) × Fin (packingCount d L) → Pt d := fun p k => x p.2 k + (L + 1) * ((p.1 k : ℕ) : ℝ)
  have hsep : ∀ p q, p ≠ q → 1 ≤ eucl (f p - f q) := by
    rintro ⟨b, i⟩ ⟨b', j⟩ hne
    by_cases hbb : b = b'
    · subst hbb
      have hij : i ≠ j := fun h => hne (by rw [h])
      have e : f (b, i) - f (b, j) = x i - x j := by ext k; simp [f]
      rw [e]; exact hx i j hij
    · obtain ⟨k, hk⟩ := Function.ne_iff.1 hbb
      refine le_trans ?_ (abs_le_eucl _ k)
      have hi := hcoord i k
      have hj := hcoord j k
      have hk' : ((b k : ℕ)) ≠ (b' k : ℕ) := fun h => hk (Fin.ext h)
      simp only [f, Pi.sub_apply]
      rcases lt_or_gt_of_ne hk' with h | h
      · have h1 : ((b k : ℕ) : ℝ) + 1 ≤ ((b' k : ℕ) : ℝ) := by exact_mod_cast h
        rw [abs_sub_comm]
        refine le_trans ?_ (le_abs_self _)
        nlinarith
      · have h1 : ((b' k : ℕ) : ℝ) + 1 ≤ ((b k : ℕ) : ℝ) := by exact_mod_cast h
        refine le_trans ?_ (le_abs_self _)
        nlinarith
  have hin : ∀ p, f p ∈ cube d (m * (L + 1)) := by
    rintro ⟨b, i⟩ k _
    have hi := hcoord i k
    have h1 : ((b k : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (b k).isLt
    have h2 : (0:ℝ) ≤ ((b k : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [f, mem_Ioo]
    constructor <;> nlinarith
  have := card_le_packingCount f hsep hin
  simpa using this

/-! ## The density limit -/

/-- If `m^d` copies of the cube with side `L`, with corridors of width `R`, fit into the cube with side `m (L+R)`, then
`g(L) / L^d` converges to `sup_L g(L) / (L+R)^d`. -/
theorem tendsto_div_pow_of_superadd {R : ℝ} (hR : 0 ≤ R) {g : ℝ → ℝ≥0∞}
    (hmono : ∀ L L' : ℝ, 0 < L → L ≤ L' → g L ≤ g L')
    (hsup : ∀ (L : ℝ) (n : ℕ), 0 < L → (n : ℝ≥0∞) ^ d * g L ≤ g (n * (L + R))) :
    Tendsto (fun L : ℝ => g L / ENNReal.ofReal (L ^ d)) atTop
      (𝓝 (⨆ (L : ℝ) (_ : 0 < L), g L / ENNReal.ofReal ((L + R) ^ d))) := by
  set S := ⨆ (L : ℝ) (_ : 0 < L), g L / ENNReal.ofReal ((L + R) ^ d) with hS
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · refine iSup₂_le fun L hL => ?_
    have hLR : 0 < L + R := by linarith
    -- the ratio of the volumes converges
    have h1 : Tendsto (fun M : ℝ => ((⌊M / (L + R)⌋₊ : ℝ) / M) ^ d) atTop (𝓝 ((1 / (L + R)) ^ d)) := by
      refine Tendsto.pow ?_ d
      have h2 := (tendsto_nat_floor_div_atTop (R := ℝ)).comp (tendsto_id.atTop_div_const hLR)
      have h3 := h2.mul_const (1 / (L + R))
      rw [one_mul] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with M hM
      simp only [Function.comp, id]
      field_simp
    have h4 : Tendsto (fun M : ℝ => ENNReal.ofReal (((⌊M / (L + R)⌋₊ : ℝ) / M) ^ d) * g L) atTop
        (𝓝 (ENNReal.ofReal ((1 / (L + R)) ^ d) * g L)) := by
      refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inl ?_)
      have : (0:ℝ) < (1 / (L + R)) ^ d := by positivity
      simpa using this
    have h5 : g L / ENNReal.ofReal ((L + R) ^ d) = ENNReal.ofReal ((1 / (L + R)) ^ d) * g L := by
      rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (by positivity)]
      congr 2; rw [one_div, inv_pow]
    rw [h5, ← h4.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [eventually_ge_atTop (L + R)] with M hM
    have hM0 : 0 < M := lt_of_lt_of_le hLR hM
    have hn : (⌊M / (L + R)⌋₊ : ℝ) * (L + R) ≤ M := by
      have := Nat.floor_le (div_nonneg hM0.le hLR.le)
      rwa [le_div_iff₀ hLR] at this
    have hn1 : 1 ≤ ⌊M / (L + R)⌋₊ := by
      rw [Nat.one_le_floor_iff, le_div_iff₀ hLR, one_mul]; exact hM
    have h6 := (hsup L ⌊M / (L + R)⌋₊ hL).trans (hmono _ M (by positivity) hn)
    rw [div_pow, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast]
    calc (⌊M / (L + R)⌋₊ : ℝ≥0∞) ^ d / ENNReal.ofReal (M ^ d) * g L
        = ((⌊M / (L + R)⌋₊ : ℝ≥0∞) ^ d * g L) / ENNReal.ofReal (M ^ d) := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_assoc]
      _ ≤ g M / ENNReal.ofReal (M ^ d) := by gcongr
  · rcases eq_or_ne S ∞ with h | h
    · rw [h]; exact le_top
    have h1 : Tendsto (fun L : ℝ => ((L + R) / L) ^ d) atTop (𝓝 1) := by
      have h2 : Tendsto (fun L : ℝ => 1 + R / L) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      have h3 := h2.pow d
      rw [add_zero, one_pow] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with L hL
      congr 1; field_simp
    have h4 : Tendsto (fun L : ℝ => S * ENNReal.ofReal (((L + R) / L) ^ d)) atTop (𝓝 (S * 1)) := by
      refine ENNReal.Tendsto.const_mul ?_ (Or.inr h)
      have := ENNReal.tendsto_ofReal h1
      rwa [ENNReal.ofReal_one] at this
    rw [mul_one] at h4
    rw [← h4.limsup_eq]
    refine limsup_le_limsup ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have hLR : 0 < L + R := by linarith
    have h5 : g L / ENNReal.ofReal ((L + R) ^ d) ≤ S := le_iSup₂ (f := fun (L : ℝ) (_ : 0 < L) =>
      g L / ENNReal.ofReal ((L + R) ^ d)) L hL
    calc g L / ENNReal.ofReal (L ^ d)
        = g L / ENNReal.ofReal ((L + R) ^ d) * ENNReal.ofReal (((L + R) / L) ^ d) := by
          rw [div_pow, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.div_eq_inv_mul,
            ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
          have h6 : ENNReal.ofReal ((L + R) ^ d) ≠ 0 := by
            have : 0 < (L + R) ^ d := by positivity
            simpa using this
          calc (ENNReal.ofReal (L ^ d))⁻¹ * g L
              = ((ENNReal.ofReal ((L + R) ^ d))⁻¹ * ENNReal.ofReal ((L + R) ^ d)) *
                  ((ENNReal.ofReal (L ^ d))⁻¹ * g L) := by
                rw [ENNReal.inv_mul_cancel h6 ENNReal.ofReal_ne_top, one_mul]
            _ = _ := by ring
      _ ≤ S * ENNReal.ofReal (((L + R) / L) ^ d) := by gcongr

/-- The supremum of `N(L) / (L+1)^d`. -/
noncomputable def supDensity (d : ℕ) : ℝ≥0∞ :=
  ⨆ (L : ℝ) (_ : 0 < L), (packingCount d L : ℝ≥0∞) / ENNReal.ofReal ((L + 1) ^ d)

lemma tendsto_supDensity (d : ℕ) :
    Tendsto (fun L : ℝ => (packingCount d L : ℝ≥0∞) / ENNReal.ofReal (L ^ d)) atTop (𝓝 (supDensity d)) :=
  tendsto_div_pow_of_superadd (d := d) (R := 1) zero_le_one (g := fun L => (packingCount d L : ℝ≥0∞))
    (fun L L' _ h => by exact_mod_cast packingCount_mono h)
    (fun L n hL => by exact_mod_cast packingCount_super hL n)

lemma supDensity_le (d : ℕ) : supDensity d ≤ ENNReal.ofReal (((d:ℝ) + 3) ^ d) := by
  refine le_of_tendsto (tendsto_supDensity d) ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL0 : 0 < L := by linarith
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (by positivity)]
  exact packingCount_le hL

lemma supDensity_ne_top (d : ℕ) : supDensity d ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (supDensity_le d)

lemma tendsto_toReal_supDensity (d : ℕ) :
    Tendsto (fun L : ℝ => (packingCount d L : ℝ) / L ^ d) atTop (𝓝 (supDensity d).toReal) := by
  refine ((ENNReal.tendsto_toReal (supDensity_ne_top d)).comp (tendsto_supDensity d)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  simp only [Function.comp]
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)]

lemma closePacking_eq (d : ℕ) : closePacking d = (supDensity d).toReal :=
  (tendsto_toReal_supDensity d).limUnder_eq

/-- `closePacking d` is the limit of the densities of the best packings of the cubes. -/
theorem tendsto_closePacking (d : ℕ) :
    Tendsto (fun L : ℝ => (packingCount d L : ℝ) / L ^ d) atTop (𝓝 (closePacking d)) := by
  rw [closePacking_eq]; exact tendsto_toReal_supDensity d

/-- The packing number of every cube is at most the closest packing density times the volume with a corridor. -/
theorem packingCount_le_closePacking {L : ℝ} (hL : 0 < L) :
    (packingCount d L : ℝ) ≤ closePacking d * (L + 1) ^ d := by
  have h1 : (packingCount d L : ℝ≥0∞) / ENNReal.ofReal ((L + 1) ^ d) ≤ supDensity d :=
    le_iSup₂ (f := fun (L : ℝ) (_ : 0 < L) => (packingCount d L : ℝ≥0∞) / ENNReal.ofReal ((L + 1) ^ d)) L hL
  have h2 := ENNReal.toReal_mono (supDensity_ne_top d) h1
  rwa [← closePacking_eq, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
    div_le_iff₀ (by positivity)] at h2

/-- The closest packing density is positive. -/
theorem closePacking_pos (d : ℕ) : 0 < closePacking d := by
  have h1 := packingCount_le_closePacking (d := d) one_pos
  have h2 : (1:ℝ) ≤ packingCount d 1 := by exact_mod_cast one_le_packingCount (d := d) one_pos
  by_contra h
  nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h)) (by positivity : (0:ℝ) ≤ (1 + 1) ^ d)]

end QuantumVDW.Packing
