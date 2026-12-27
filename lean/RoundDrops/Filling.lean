-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.TrialDensity
public import RoundDrops.Occupations
public import RoundDrops.LayerEnergy
public import RoundDrops.Scaling
public import RoundDrops.Small

/-!
# From a trial filling to a bound on mean energies

The count bound is uniform in the chemical potential for each fixed
volume and inverse range. This permits choosing the chemical potential last.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model
variable {d : ℕ} {M : Model d}

/-- A trial filling of one step density with control of the mean number
and its deviation from the prescribed mass. -/
def Filling (M : Model d) (ε γ R : ℝ) (v : Pt d → ℝ) : Prop :=
  ∃ B > 0, ∃ t > 0, ∀ x : ℝ, 0 < x → x ≤ t → ∃ T : M.Occupation γ,
    T.meanCount ≤ B ∧
    γ^d * T.energy (M.bulk γ+x) ≤ (M.functional v).toReal + ε * M.κ * R^(d-1) ∧
    (∫ n : ℕ, |γ^d*n - ∫ y, v y| ∂T.P) ≤ ε*R^d

/-- The outstanding bulk and layer construction, uniform in the size
and in step densities with the prescribed support and gap. -/
def FillConstruction (M : Model d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/16 → ∀ P : Faces d, ∀ H > 0, ∀ gap ∈ Ioo 0 M.ρ, ∀ C > 0,
    ∀ δ₀ > 0, ∃ δ > 0, δ ≤ δ₀ ∧ ∃ g > 0, ∃ L > 0, ∀ γ : ℝ, 0 < γ → γ ≤ g →
      ∀ R : ℝ, L ≤ R → ∀ r ∈ Icc R (2*R), H < r → Skin P H C R r →
      ∀ v : Pt d → ℝ, M.admissible v → ConstantOnCells δ v →
        (∀ x, v x = M.ρ ∨ v x ≤ M.ρ-gap) →
        (∀ x ∈ P.body (r-H), v x = M.ρ) → (∀ x ∉ P.body (r+H), v x = 0) →
        M.Filling ε γ R v

theorem mean_filling (hM : M.Conditions) (hk : 0 < M.κ)
    {γ R ε : ℝ} (hg : 0 < γ) (hR : 0 < R) (he : 0 < ε) {v : Pt d → ℝ}
    (fill : M.Filling ε γ R v)
    (mass : |(∫ y, v y) - M.ρ*R^d| ≤ ε*R^d)
    (cost : M.functional v ≤ ENNReal.ofReal ((1+ε)*M.κ*R^(d-1))) :
    ∃ T : M.Occupation γ, Integrable (M.scaledCost γ) T.P ∧
      Integrable (fun n : ℕ => |γ^d*n-M.ρ*R^d|) T.P ∧
      (∫ n, M.scaledCost γ n ∂T.P) ≤ (1+3*ε)*M.κ*R^(d-1) ∧
      (∫ n : ℕ, |γ^d*n-M.ρ*R^d| ∂T.P) ≤ 2*ε*R^d := by
  obtain ⟨B, hb, t, ht, f⟩ := fill
  let x := min t (ε*M.κ*R^(d-1)/(γ^d*B))
  have hx : 0 < x := lt_min ht (by positivity)
  obtain ⟨T, hn, hc, hm⟩ := f x hx (min_le_left _ _)
  obtain ⟨hi, hie⟩ := T.lower hM hg (M.bulk γ+x)
  obtain ⟨hi', him⟩ := T.count_error hm mass
  have hcost : (M.functional v).toReal ≤ (1+ε)*M.κ*R^(d-1) :=
    (ENNReal.le_ofReal_iff_toReal_le (cost.trans_lt ENNReal.ofReal_lt_top).ne
      (by positivity)).mp cost
  have hsmall : x * (γ^d * B) ≤ ε*M.κ*R^(d-1) :=
    (le_div_iff₀ (by positivity : 0 < γ^d * B)).mp (min_le_right _ _)
  refine ⟨T, hi, hi', ?_, by linarith⟩
  rw [add_sub_cancel_left] at hie
  linarith [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ x*γ^d)]

theorem trials_of_filling (hM : M.Conditions) (hk : 0 < M.κ)
    (trial : M.TrialDensities) (builder : M.FillConstruction) : M.TrialEstimates := by
  intro a ha
  have hρ := hM.positive
  let ε := min (1/32) (min (a/3) (a*M.ρ/2))
  have he : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have he' : ε < 1/16 := (min_le_left _ _).trans_lt (by norm_num)
  have hea : 3*ε ≤ a := by
    linarith [show ε ≤ a/3 from (min_le_right _ _).trans (min_le_left _ _)]
  have her : 2*ε ≤ a*M.ρ := by
    linarith [show ε ≤ a*M.ρ/2 from (min_le_right _ _).trans (min_le_right _ _)]
  obtain ⟨P,H,hH,gap,hgap,C,hC,δ₀,hd₀,R₀,hR₀,goal⟩ := trial ε he
  obtain ⟨δ,hd,hδ,g,hg,L,hL,make⟩ := builder ε he he' P H hH gap hgap C hC δ₀ hd₀
  have hL' := hL.trans_le (le_max_left L R₀)
  refine ⟨g,hg,M.ρ*(max L R₀)^d, mul_pos hρ (pow_pos hL' d), ?_⟩
  intro γ hγ hs V hV
  have hd' : 0 < d := by have := M.gas.dim; omega
  have hv := (mul_pos hρ (pow_pos hL' d)).trans_le hV
  let R := (V/M.ρ)^((d:ℝ)⁻¹)
  have hR : 0 < R := Real.rpow_pos_of_pos (div_pos hv hρ) _
  have hpow : R^d = V/M.ρ := Real.rpow_inv_natCast_pow (div_pos hv hρ).le hd'.ne'
  have hVR : M.ρ*R^d = V := by rw [hpow, mul_div_cancel₀ _ hρ.ne']
  have hr : max L R₀ ≤ R := by
    by_contra! hlt
    have hgreater := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hR.le hd'.ne') hρ
    linarith
  obtain ⟨hl,hR'⟩ := max_le_iff.mp hr
  obtain ⟨r, hrr, hHr, skin, v, h₁,h₂,h₃,h₄,h₅,hm,hc⟩ := goal δ hd hδ R hR'
  have hf := make γ hγ hs R hl r hrr hHr skin v h₁ h₂ h₃ h₄ h₅
  obtain ⟨T, hi, hi', hE, hN⟩ := mean_filling hM hk hγ hR he hf hm hc
  rw [hVR] at hi' hN
  refine ⟨T.P, T.prob, hi, hi', hE.trans ?_, hN.trans ?_⟩
  · rw [← mul_assoc, coefficient_identity hM hv, ← hpow, scaled_power M.gas.dim hR,
      show R^d / R = R^(d-1) by
        apply (div_eq_iff hR.ne').mpr
        rw [← pow_succ, Nat.sub_add_cancel hd']]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl hea) hk.le) (by positivity)
  · rw [← hVR, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right her (pow_pos hR d).le

end RoundDrops.Model
