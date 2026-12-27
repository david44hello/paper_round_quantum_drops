-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Random
public import RoundDrops.Trials

/-!
# Reduction of the surface asymptotics

This file separates the analytic density estimate, the quantum comparison,
and the construction of trials. They are explicit hypotheses of the reduction.
-/

@[expose] public section

open MeasureTheory Filter Set Topology QuantumVDW
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} (M : Model d)

/-- Part (a) of Proposition 2.1. -/
def DensityLower : Prop :=
  ∀ η : ℝ, 0 < η → ∃ V₀ > 0, ∀ v : Pt d → ℝ, M.admissible v → V₀ ≤ ∫ x, v x →
    ENNReal.ofReal ((1-η) * M.coefficient * (∫ x, v x) ^ exponent d) ≤ M.functional v

/-- A random density, with the actual finite energy as an integrable
random variable. The identities prevent an infinite energy from being
interpreted as zero. -/
structure Ensemble where
  Ω : Type
  [space : MeasurableSpace Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  v : Ω → Pt d → ℝ
  Y : Ω → ℝ
  valid : ∀ ω, M.admissible (v ω)
  nonneg : ∀ ω, 0 ≤ Y ω
  energy : ∀ ω, ENNReal.ofReal (Y ω) = M.functional (v ω)
  integrable : Integrable Y P

attribute [instance] Ensemble.space Ensemble.prob

variable {M}

def Ensemble.mass (D : M.Ensemble) (ω : D.Ω) := ∫ x, D.v ω x

def Ensemble.estimates (D : M.Ensemble) (a V S : ℝ) : Prop :=
  (∫ ω, D.Y ω ∂D.P) ≤ (1+a) * S ∧
  Integrable (fun ω => |D.mass ω - V|) D.P ∧
  (∫ ω, |D.mass ω - V| ∂D.P) ≤ a * V

/-- The energy and mass assertions of Proposition 3.4, restricted to
normalized bounded waves. This is the part required for the lower bound. -/
def Comparison (M : Model d) : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → ∃ g > 0, ∃ V > 0, ∀ γ : ℝ, 0 < γ → γ ≤ g →
    ∀ n : ℕ, Large d V γ n → ∀ L : ℝ, 0 < L → ∀ ψ : Sector M.gas n,
      M.gas.normalized (cube d L) ψ →
      M.gas.energy (M.gas.potential M.α γ) ψ ≤ M.E γ n + scale (exponent d) γ n →
      ∃ D : M.Ensemble, D.estimates a (γ^d * n)
        (γ^d * (M.gas.energy (M.gas.potential M.α γ) ψ - M.bulk γ * n))

def Lower (M : Model d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g > 0, ∃ V > 0, ∀ γ : ℝ, 0 < γ → γ ≤ g →
    ∀ n : ℕ, Large d V γ n →
      (1-ε)*M.coefficient * scale (exponent d) γ n ≤ M.excess γ n

theorem Ensemble.lower_on_mass (D : M.Ensemble) {t V V₀ : ℝ}
    (ht : 0 < t) (ht' : t < 1) (hv : 0 < V) (hv' : V₀ ≤ (1-t)*V)
    (ha : 0 < M.coefficient)
    (det : ∀ v : Pt d → ℝ, M.admissible v → V₀ ≤ ∫ x, v x →
      ENNReal.ofReal ((1-t) * M.coefficient * (∫ x, v x) ^ exponent d) ≤ M.functional v)
    (ω : D.Ω) (hm : (1-t) * V ≤ D.mass ω) :
    (1-t)^2 * (M.coefficient * V ^ exponent d) ≤ D.Y ω := by
  obtain ⟨hp, hp'⟩ := exponent_bounds M.gas.dim
  have hl := det (D.v ω) (D.valid ω) (hv'.trans hm)
  rw [← D.energy ω, ENNReal.ofReal_le_ofReal_iff (D.nonneg ω)] at hl
  have hpw := power_lower hp hp' ht.le ht' hv hm
  have ht1 := sub_pos.mpr ht'
  calc
    _ = (1-t)*M.coefficient * ((1-t)*V ^ exponent d) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hpw (mul_pos ht1 ha).le).trans hl

theorem lower_of_comparison (ha : 0 < M.coefficient) (lower : M.DensityLower)
    (comp : M.Comparison) : M.Lower := by
  intro ε hε
  let t := min (ε/4) (1/4)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have ht' : 0 < 1-t := sub_pos.mpr ht1
  have hsmall : 3*t ≤ ε := by linarith [show t ≤ ε/4 from min_le_left _ _]
  have hfactor : (1+t^2)*(1-ε) ≤ (1-t)^2-t := by nlinarith [mul_nonneg hε.le (sq_nonneg t)]
  obtain ⟨V₀, hv, det⟩ := lower t ht
  obtain ⟨g, hg, V₁, hv₁, red⟩ := comp (t^2) (by positivity) (by nlinarith)
  refine ⟨g, hg, max V₁ (V₀/(1-t)), lt_of_lt_of_le hv₁ (le_max_left _ _), ?_⟩
  intro γ hγ hγ' n hn
  have hq := pow_pos hγ d
  let V := γ^d * n
  have hvol : max V₁ (V₀/(1-t)) ≤ V :=
    ((div_le_iff₀ hq).mp hn).trans_eq (mul_comm _ _)
  obtain ⟨hvol₁, hvol₀⟩ := max_le_iff.mp hvol
  have hv' : V₀ ≤ (1-t)*V := ((div_le_iff₀ ht').mp hvol₀).trans_eq (mul_comm _ _)
  have hvp := hv₁.trans_le hvol₁
  have hn' : Large d V₁ γ n := (div_le_iff₀ hq).mpr (hvol₁.trans_eq (mul_comm _ _))
  have hn0 : 0 < (n:ℝ) := (div_pos hv₁ hq).trans_le hn'
  have hs : 0 < scale (exponent d) γ n := by unfold scale; positivity
  obtain ⟨R, hR⟩ := M.gas.finite_potential M.α hγ
  have core := cube_core (strict_trials M.gas) (bounded_approximation M.gas hR)
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨L, hL, ψ, hψ, he⟩ := core n _ (lt_min hδ hs)
  let e := M.gas.energy (M.gas.potential M.α γ) ψ
  change e < M.E γ n + min δ (scale (exponent d) γ n) at he
  obtain ⟨D, hmean, him, hdev⟩ := red γ hγ hγ' n hn' L hL ψ hψ
    (he.le.trans (add_le_add_right (min_le_right _ _) _))
  have hc := mul_pos ha (Real.rpow_pos_of_pos hvp (exponent d))
  have hy := mean_lower ht ht1 hvp hc.le D.integrable D.nonneg him hdev
    (D.lower_on_mass ht ht1 hvp hv' ha det)
  have hscaled := (mul_le_mul_of_nonneg_right hfactor hc.le).trans (hy.trans hmean)
  have hp : 0 < 1+t^2 := by positivity
  have hfinal : (1-ε)*M.coefficient * scale (exponent d) γ n ≤ e - M.bulk γ * n := by
    apply le_of_mul_le_mul_left _ hq
    apply le_of_mul_le_mul_left _ hp
    rw [mul_left_comm (γ^d), scale_identity M.gas.dim hγ]
    change _ ≤ (1+t^2)*(γ^d * (e - M.bulk γ * n))
    convert hscaled using 1
    dsimp [V]
    ring
  unfold excess
  linarith [min_le_left δ (scale (exponent d) γ n)]

theorem surface_of_bounds (lo : M.Lower) (hi : M.Upper) : M.Surface := by
  intro ε hε
  obtain ⟨g, hg, V, hv, h⟩ := lo ε hε
  obtain ⟨r, hr, U, hu, k⟩ := hi ε hε
  refine ⟨min g r, lt_min hg hr, max V U, hv.trans_le (le_max_left _ _), ?_⟩
  intro γ hγ hs n hn
  have hq := pow_pos hγ d
  obtain ⟨hv', hu'⟩ := max_le_iff.mp ((div_le_iff₀ hq).mp hn)
  exact ⟨h γ hγ (le_min_iff.mp hs).1 n ((div_le_iff₀ hq).mpr hv'),
    k γ hγ (le_min_iff.mp hs).2 n ((div_le_iff₀ hq).mpr hu')⟩

end RoundDrops.Model
