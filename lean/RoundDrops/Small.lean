-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Far

/-!
# Small pieces are expensive

An integer number of kernel steps of order one plus the mass to the
inverse dimension suffices. Constants are independent of the scale and
of the support of the density.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

theorem mass_cost (hM : M.Conditions) {B : ℝ} (hb : 0 < B) (hJ : ∀ x, M.J x ≤ B) :
    ∃ C > 0, ∀ v : Pt d → ℝ, M.admissible v → ∀ n : ℕ, 0 < (n:ℝ) →
      4*B*M.fraction v ≤ M.α * (n:ℝ)^d →
      ENNReal.ofReal (∫ x, v x) ≤ ENNReal.ofReal (C*n) * M.functional v := by
  obtain ⟨D, hd, jump⟩ := oscillation_bound hM
  obtain ⟨k, hk, decomp⟩ := mass_decomposition hM
  have hρ := hM.positive
  have hα := hM.strength
  let a := M.α/2
  have ha : 0 < a := half_pos hα
  let C := M.ρ * (a⁻¹ * D) + k⁻¹
  refine ⟨C, by unfold C a; positivity, fun v hv n hn hs => ?_⟩
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (show 0 < n by exact_mod_cast hn)
  let m := ∫⁻ x, ENNReal.ofReal (phase M.ρ (v x))
  have h : ENNReal.ofReal a * m ≤ (n : ℝ≥0∞) * (ENNReal.ofReal D * M.functional v) :=
    (mass_of_phase hM hb hJ hv hn hs).trans (mul_le_mul_of_nonneg_left (jump v hv) (by positivity))
  have hm : m ≤ ENNReal.ofReal (a⁻¹ * D * n) * M.functional v := by
    have he := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ENNReal.ofReal a⁻¹)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr ha).le, inv_mul_cancel₀ ha.ne',
      ENNReal.ofReal_one, one_mul] at he
    refine he.trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    simp only [ENNReal.ofReal_natCast]
    ring
  refine (decomp v hv).trans ((add_le_add (mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ ENNReal.ofReal M.ρ)) le_rfl).trans ?_)
  rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul hρ.le, ← ENNReal.ofReal_add
    (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
    (by unfold C; nlinarith [mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hk).le])) (by positivity)

theorem steps {B α m : ℝ} (hd : 2 ≤ d) (hb : 0 < B) (ha : 0 < α) (hm : 0 ≤ m) :
    ∃ n : ℕ, 0 < (n:ℝ) ∧ 4*B*m ≤ α * (n:ℝ)^d ∧
      (n:ℝ) ≤ 1 + (4*B/α) ^ (d:ℝ)⁻¹ * m ^ (d:ℝ)⁻¹ := by
  let x := ((4*B/α)*m) ^ (d:ℝ)⁻¹
  have hx : 0 ≤ x := by unfold x; positivity
  have hn : x < (⌊x⌋₊:ℝ) + 1 := Nat.lt_floor_add_one x
  refine ⟨⌊x⌋₊ + 1, by positivity, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one]
    have hh := pow_le_pow_left₀ hx hn.le d
    have hx' : x^d = 4*B*m / α := by
      unfold x
      rw [Real.rpow_inv_natCast_pow (by positivity) (by omega), div_mul_eq_mul_div]
    rw [hx'] at hh
    exact ((div_le_iff₀ ha).mp hh).trans_eq (mul_comm _ _)
  · rw [Nat.cast_add, Nat.cast_one, ← Real.mul_rpow (by positivity) hm]
    exact (add_le_add_left (Nat.floor_le hx) _).trans_eq (add_comm _ _)

theorem scaled_power {s : ℝ} (hd : 2 ≤ d) (hs : 0 < s) :
    (s^d)^exponent d = s^d / s := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le,
    show (d:ℝ)*exponent d = (d:ℝ)-1 from mul_div_cancel₀ _ hd'.ne',
    Real.rpow_sub_one hs.ne']

/-- Lemma 2.3. No spatial support hypothesis on w is necessary. -/
theorem small_pieces (hM : M.Conditions) : M.SmallPieces := by
  obtain ⟨B, hb, hJ⟩ := J_ceiling hM
  obtain ⟨C, hc, hc'⟩ := mass_cost hM hb hJ
  have hρ := hM.positive
  have hα := hM.strength
  have hd : 0 < d := by have := M.gas.dim; omega
  let D := (4*B/M.α) ^ (d:ℝ)⁻¹
  have hD : 0 < D := by unfold D; positivity
  refine ⟨C / M.ρ * (1+D), by positivity, ?_⟩
  intro s hs w hw hfin
  have hs' := one_pos.trans_le hs
  let v := rescale s⁻¹ w
  have hv : M.admissible v := admissible_scale (inv_pos.mpr hs') hw
  have hvol : (∫ x, v x) = s^d * (∫ x, w x) := by
    rw [show v = rescale s⁻¹ w from rfl, scale_integral (inv_pos.mpr hs'), inv_pow, inv_inv]
  have hfrac : M.fraction v = s^d * M.fraction w := by
    simp only [fraction, hvol, mul_div_assoc]
  have hm := fraction_nonneg hM hw
  obtain ⟨n, hn, hsize, hstep⟩ := steps M.gas.dim hb hα (fraction_nonneg hM hv)
  have hsPow : (s^d) ^ (d:ℝ)⁻¹ = s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs'.le, mul_inv_cancel₀ (by positivity), Real.rpow_one]
  rw [hfrac, Real.mul_rpow (pow_pos hs' d).le hm, hsPow] at hstep
  have hns : (n:ℝ) / s ≤ (1+D) * (s⁻¹ + M.fraction w ^ (d:ℝ)⁻¹) := by
    have h₁ := div_le_div_of_nonneg_right hstep hs'.le
    have h₂ : (1+D*(s*M.fraction w^(d:ℝ)⁻¹))/s = s⁻¹ + D*M.fraction w^(d:ℝ)⁻¹ := by
      field_simp
    refine h₁.trans (h₂.le.trans ?_)
    nlinarith [mul_pos hD (inv_pos.mpr hs'),
      Real.rpow_nonneg hm ((d:ℝ)⁻¹)]
  let F := M.rescaledEnergy s w
  have hF : M.functional v = F * ENNReal.ofReal (s^d / s) := by
    rw [← scaled_power M.gas.dim hs']
    exact (ENNReal.div_mul_cancel
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (pow_pos hs' d) _)).ne'
      ENNReal.ofReal_ne_top).symm
  have htop : ENNReal.ofReal (C*n) * M.functional v ≠ ∞ := by
    rw [hF]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top)
  have hmass := ENNReal.toReal_mono htop (hc' v hv n hn hsize)
  rw [hvol, ENNReal.toReal_ofReal (mul_nonneg (pow_pos hs' d).le
      (integral_nonneg fun x => (hw.2.1 x).1)), hF, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at hmass
  have hmw : M.fraction w ≤ C / M.ρ * ((n:ℝ)/s) * F.toReal := by
    unfold fraction
    apply le_of_mul_le_mul_left _ (pow_pos hs' d)
    calc
      _ = (s^d * (∫ x, w x)) / M.ρ := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hmass hρ.le
      _ = _ := by ring
  rw [mul_assoc (C / M.ρ)]
  exact hmw.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hns (by positivity)) ENNReal.toReal_nonneg)

/-- Lemma 2.3 in mass variables, including infinite energy. -/
theorem small_mass (hM : M.Conditions) :
    ∃ C > 0, ∀ s : ℝ, 1 ≤ s → ∀ u : Pt d → ℝ, M.admissible u →
      ENNReal.ofReal (∫ x, u x) ≤
        ENNReal.ofReal (C * (s⁻¹ + (∫ x, u x) ^ (d:ℝ)⁻¹)) * M.rescaledEnergy s u := by
  obtain ⟨C,hC,small⟩ := small_pieces hM
  have hρ := hM.positive
  let a := (M.ρ⁻¹) ^ (d:ℝ)⁻¹
  have ha : 0 < a := by unfold a; positivity
  refine ⟨M.ρ*C*(1+a),by positivity,?_⟩
  intro s hs u hu
  let m := ∫ x, u x
  have hm : 0 ≤ m := integral_nonneg fun x => (hu.2.1 x).1
  have hp := one_pos.trans_le hs
  change ENNReal.ofReal m ≤ ENNReal.ofReal (M.ρ*C*(1+a)*(s⁻¹+m^(d:ℝ)⁻¹)) * _
  by_cases ht : M.rescaledEnergy s u = ∞
  · rw [ht,ENNReal.mul_top (by positivity)]
    exact le_top
  have he := small s hs u hu ht
  have hf : M.fraction u = m * M.ρ⁻¹ := div_eq_mul_inv _ _
  rw [hf,Real.mul_rpow hm (inv_pos.mpr hρ).le] at he
  have h := mul_le_mul_of_nonneg_left he hρ.le
  rw [mul_left_comm, mul_inv_cancel₀ hρ.ne', mul_one] at h
  have hc : s⁻¹ + m^(d:ℝ)⁻¹*a ≤ (1+a)*(s⁻¹ + m^(d:ℝ)⁻¹) := by
    nlinarith [Real.rpow_nonneg hm ((d:ℝ)⁻¹),mul_pos ha (inv_pos.mpr hp)]
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
    (mul_pos hρ hC).le) (M.rescaledEnergy s u).toReal_nonneg
  rw [← mul_assoc,← mul_assoc] at h
  rw [← mul_assoc (M.ρ*C)] at hh
  rw [← ENNReal.ofReal_toReal ht, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (h.trans hh)

end RoundDrops.Model
