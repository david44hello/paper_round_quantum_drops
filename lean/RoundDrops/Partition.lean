-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.CenterCells
public import RoundDrops.GridSum
public import RoundDrops.Small

/-!
# Energy-controlled partitions at every scale

The grid has an integral side in the original variables. After scaling
back, each piece fits inside the prescribed cube. The floor loses at most
a factor of two in the estimate.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

private theorem grid_price (hM : M.Conditions) {R s : ℝ} (hr : 0 < R) (hs : 0 < s)
    {n : ℕ} (hn : 0 < (n:ℝ)) (hn' : R*s ≤ 2 * n) :
    ((d:ℝ)*2*M.ρ*(M.α*(s^d*M.ρ))/4/n) / ((s^d)^exponent d) ≤
      (d:ℝ)*M.α*M.ρ^2 / R := by
  rw [scaled_power M.gas.dim hs]
  have hρ := hM.positive
  have hα := hM.strength
  calc
    _ = ((d:ℝ)*M.α*M.ρ^2) * (s / (2*n)) := by field_simp; norm_num
    _ ≤ ((d:ℝ)*M.α*M.ρ^2) * (1 / R) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (div_le_div_iff₀ (by positivity) hr).mpr (by linarith)
    _ = _ := by ring

theorem partition_estimate (hM : M.Conditions) : M.PartitionEstimate := by
  have hd : 0 < d := by have := M.gas.dim; omega
  have hρ := hM.positive
  have hα := hM.strength
  refine ⟨(d:ℝ)*M.α*M.ρ^2, by positivity, ?_⟩
  intro R hr s hs u hu hm
  have hrp := one_pos.trans_le hr
  have hsp := one_pos.trans_le hs
  let v := rescale s⁻¹ u
  have hv : M.admissible v := admissible_scale (inv_pos.mpr hsp) hu
  have hvol : (∫ x, v x) = s^d * M.ρ := by
    unfold v
    rw [scale_integral (inv_pos.mpr hsp), hm, inv_pow, inv_inv]
  let n := ⌊R*s⌋₊
  have hn1 : 1 ≤ n := Nat.le_floor (by push_cast; exact one_le_mul_of_one_le_of_one_le hr hs)
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn1)
  have hn' : R*s ≤ 2 * n := by
    have h : R*s < n + (1:ℝ) := Nat.lt_floor_add_one _
    linarith [show (1:ℝ) ≤ n by exact_mod_cast hn1]
  have hnR : (n:ℝ) ≤ R*s := Nat.floor_le (by positivity)
  obtain ⟨i, hi⟩ := Grid.exists_shift 1 ⟨zero_le_one, le_rfl⟩ hM hv hn
  choose b hb using fun j : ℕ => Grid.origin (d := d) i j
  refine ⟨fun j => Grid.moved s v i j (b j), ?_, ?_, ?_, Grid.move_mass hM hsp hv.2.2 hvol i b, ?_⟩
  · intro j
    have hpart := Grid.valid_part 1 hM hv i j
    exact admissible_scale hsp ⟨hpart.1.comp (measurable_id.add_const _),
      fun _ => hpart.2.1 _, hpart.2.2.comp_add_right _⟩
  · exact fun j => Grid.move_support hsp hnR v i j (hb j)
  · intro j
    refine ⟨s⁻¹ • b j, ?_⟩
    intro x
    have h : Grid.part 1 v i j (s • x + b j) ≤ v (s • x + b j) := by
      by_cases hx : s • x + b j ∈ Grid.cell 1 i j
      · simp [Grid.part, hx]
      · simpa only [Grid.part, indicator_of_notMem hx] using (hv.2.1 (s • x + b j)).1
    refine h.trans_eq ?_
    simp only [v, rescale, smul_add, inv_smul_smul₀ hsp.ne']
  · have hp := Real.rpow_pos_of_pos (pow_pos hsp d) (exponent d)
    rw [hvol] at hi
    have eq : (∑' j, M.rescaledEnergy s (Grid.moved s v i j (b j))) =
        (∑' j, M.functional (Grid.part 1 v i j)) / ENNReal.ofReal ((s^d)^exponent d) := by
      simp_rw [Grid.move_energy hsp, ENNReal.div_eq_inv_mul, ENNReal.tsum_mul_left]
    rw [eq]
    refine (ENNReal.div_le_div_right hi _).trans ?_
    rw [ENNReal.add_div, ← ENNReal.ofReal_div_of_pos hp]
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (grid_price hM hrp hsp hn hn'))

/-- Half-open cubes of side R translated by the diagonal vector of entries b. -/
def boxAt (R b : ℝ) (k : Fin d → ℤ) : Set (Pt d) :=
  {x | ∀ j, ⌊(x j - b)/R⌋ = k j}

theorem box_interval {R b : ℝ} (hR : 0 < R) (k : Fin d → ℤ) (x : Pt d) :
    x ∈ boxAt R b k ↔ ∀ j, x j ∈ Ico ((k j:ℝ)*R+b) (((k j:ℝ)+1)*R+b) := by
  simp only [boxAt,Set.mem_ofPred_eq,Int.floor_eq_iff,le_div_iff₀ hR,
    div_lt_iff₀ hR,le_sub_iff_add_le,sub_lt_iff_lt_add,mem_Ico]

private theorem exact_part {s R : ℝ} (hs : 0 < s) (hr : 0 < R)
    {n : ℕ} (i : Fin n) (u : Pt d → ℝ) (k : Fin d → ℤ) :
    rescale s⁻¹ ((boxAt R (i.val*R/n) k).indicator u) =
      Grid.part (n/(R*s)) (rescale s⁻¹ u) i (Encodable.encode k) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast i.pos
  funext x
  have he : x ∈ Grid.cell (n/(R*s)) i (Encodable.encode k) ↔
      s⁻¹ • x ∈ boxAt R (i.val*R/n) k := by
    change Encodable.encode (Grid.index i ((n/(R*s)) • x)) = Encodable.encode k ↔ _
    rw [Encodable.encode_injective.eq_iff, funext_iff]
    apply forall_congr'
    intro j
    simp only [Grid.index,Grid.interval,Pi.smul_apply,smul_eq_mul]
    have h : (n/(R*s)*x j-i.val)/n = (s⁻¹*x j-i.val*R/n)/R := by field_simp
    rw [h]
  by_cases hx : x ∈ Grid.cell (n/(R*s)) i (Encodable.encode k)
  · simp only [rescale,Grid.part,indicator_of_mem hx,indicator_of_mem (he.mp hx)]
  · simp only [rescale,Grid.part,indicator_of_notMem hx,indicator_of_notMem (he.not.mp hx)]

/-- Lemma 2.2 for the prescribed side R. A finite family of diagonal
shifts suffices even if sR is not an integer. -/
theorem exact_cubes (hM : M.Conditions) :
    ∃ C > 0, ∀ R : ℝ, 1 ≤ R → ∀ s : ℝ, 1 ≤ s → ∀ u : Pt d → ℝ,
      M.admissible u → (∫ x, u x) = M.ρ → ∃ b : ℝ,
        (∑' k : Fin d → ℤ, M.rescaledEnergy s ((boxAt R b k).indicator u)) ≤
          M.rescaledEnergy s u + ENNReal.ofReal (C/R) := by
  have hd : 0 < d := by have := M.gas.dim; omega
  have hρ := hM.positive
  have hα := hM.strength
  refine ⟨(d:ℝ)*M.α*M.ρ^2, by positivity, ?_⟩
  intro R hr s hs u hu hm
  have hrp := one_pos.trans_le hr
  have hsp := one_pos.trans_le hs
  let v := rescale s⁻¹ u
  have hv : M.admissible v := admissible_scale (inv_pos.mpr hsp) hu
  have hvol : (∫ x, v x) = s^d * M.ρ := by
    unfold v
    rw [scale_integral (inv_pos.mpr hsp), hm, inv_pow, inv_inv]
  let n := ⌊R*s⌋₊
  have hn1 : 1 ≤ n := Nat.le_floor (by push_cast; exact one_le_mul_of_one_le_of_one_le hr hs)
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn1)
  have hn' : R*s ≤ 2 * n := by
    have h : R*s < n + (1:ℝ) := Nat.lt_floor_add_one _
    linarith [show (1:ℝ) ≤ n by exact_mod_cast hn1]
  have ha : (n:ℝ)/(R*s) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (Nat.floor_le (by positivity))⟩
  obtain ⟨i,hi⟩ := Grid.exists_shift _ ha hM hv hn
  refine ⟨i.val*R/n,?_⟩
  have hp := Real.rpow_pos_of_pos (pow_pos hsp d) (exponent d)
  rw [hvol] at hi
  simp only [rescaledEnergy,exact_part hsp hrp,ENNReal.div_eq_inv_mul,ENNReal.tsum_mul_left]
  have le := tsum_comp_le_tsum_of_injective
    (Encodable.encode_injective (α := Fin d → ℤ))
    (fun j => M.functional (Grid.part (n/(R*s)) v i j))
  simp only [← ENNReal.div_eq_inv_mul]
  refine (ENNReal.div_le_div_right (le.trans hi) _).trans ?_
  rw [ENNReal.add_div, ← ENNReal.ofReal_div_of_pos hp]
  exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (grid_price hM hrp hsp hn hn'))

end RoundDrops.Model
