-- Copyright (C) Dave Goel 2026--now. See LICENSE and NOTICE for earlier material.
module

public import RoundDrops.CellEnergy
public import RoundDrops.Observed
public import RoundDrops.Comparison

/-!
# From a finite cell law to a random density

Each outcome gives cell densities, the original configuration,
a translation and a cell assigned to each particle. Every point in
that cell is within δ of the translated, scaled particle. The error estimate does not require a measurable choice of
an optimizing center.
-/

@[expose] public section
open MeasureTheory Set QuantumVDW RoundDrops.Cut
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d n : ℕ} {M : Model d}

/-- An unwrapped grid, the original positions with their joint law,
and the cells selected by the translated configuration. -/
structure GridLaw (M : Model d) (ψ : Sector M.gas n) (γ δ : ℝ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  B : Type
  [finite : Fintype B]
  [decEq : DecidableEq B]
  Q : Cells d B
  K : B → B → ℝ
  nonneg : ∀ i j, 0 ≤ K i j
  symm : ∀ i j, K i j = K j i
  rows : ∀ i, ∑ j, K i j = M.α
  X : Ω → Position d n
  law : ∀ A : Set (Position d n), waveLaw ψ A = P (X ⁻¹' A)
  shift : Ω → Pt d
  cell : Ω → Fin n → B
  fits : ∀ ω i y, y ∈ Q.region (cell ω i) →
    ‖γ • shifted (X ω) (shift ω) i - y‖ ≤ δ
  u : Ω → B → ℝ
  values : ∀ ω i, u ω i ∈ Icc 0 M.ρ
  measurable : ∀ i, Measurable (fun ω => u ω i)
  agrees : ∀ ω, Q.Compatible M K (u ω)

attribute [instance] GridLaw.space GridLaw.prob GridLaw.finite GridLaw.decEq

namespace GridLaw

variable {ψ : Sector M.gas n} {γ δ : ℝ} (G : M.GridLaw ψ γ δ)

def cost (ω : G.Ω) := G.Q.q * energy G.K M.price (G.u ω)

def mismatch (ω : G.Ω) :=
  G.Q.q * ∑ j, |G.Q.density (G.cell ω) (γ^d) j - G.u ω j|

theorem mismatch_nn (ω : G.Ω) : 0 ≤ G.mismatch ω :=
  mul_nonneg G.Q.pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem cost_nn (hM : M.Conditions) (ω : G.Ω) : 0 ≤ G.cost ω := by
  apply mul_nonneg G.Q.pos.le
  rw [energy, Finset.sum_add_distrib]
  exact add_nonneg (Finset.sum_nonneg fun i _ => price_nonneg hM (G.values ω i))
    (Cells.edge_sum_nonneg G.nonneg _)

def ensemble (hM : M.Conditions) (ic : Integrable G.cost G.P) : M.Ensemble where
  Ω := G.Ω
  P := G.P
  v := fun ω => G.Q.step (G.u ω)
  Y := G.cost
  valid := fun ω => G.Q.valid hM (G.values ω)
  nonneg := G.cost_nn hM
  energy := fun ω =>
    (Cells.functional_eq hM (G.values ω) G.nonneg G.symm G.rows (G.agrees ω)).symm
  integrable := ic

theorem coupling (hM : M.Conditions) {h a s : ℝ}
    (hg : 0 < γ) (hh : 0 < h) (hd : 0 ≤ δ) (hdh : 2*δ < h)
    (shell : shellRatio d h δ ≤ a/2)
    (ic : Integrable G.cost G.P) (im : Integrable G.mismatch G.P)
    (costBound : (∫ ω, G.cost ω ∂G.P) ≤ (1+a)*s)
    (diffBound : (∫ ω, G.mismatch ω ∂G.P) ≤ a/2 * (γ^d*n)) :
    ∃ D : M.Ensemble, D.estimates a (γ^d*n) s ∧ D.transports ψ γ h a := by
  let D := G.ensemble hM ic
  let V := γ^d*n
  have hv : 0 ≤ V := by unfold V; positivity
  have ha : 0 ≤ shellRatio d h δ := div_nonneg
    (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) _)) (by positivity)
  have m (ω) : |D.mass ω - V| ≤ G.mismatch ω :=
    G.Q.mass_error (G.cell ω) (γ^d) (G.u ω)
  have hi : Integrable (fun ω => |D.mass ω - V|) G.P := by
    have hm : Measurable D.mass := by
      change Measurable (fun ω => ∫ x, G.Q.step (G.u ω) x)
      simp_rw [G.Q.step_integral]
      exact measurable_const.mul (Finset.measurable_fun_sum _ (fun i _ => G.measurable i))
    refine im.mono' (hm.sub_const V).abs.aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact m ω
  have hV : 0 ≤ a*V := mul_nonneg (by linarith) hv
  refine ⟨D, ⟨costBound, hi, (integral_mono hi im m).trans (diffBound.trans ?_)⟩,
    G.X, G.shift, fun ω => V*shellRatio d h δ + G.mismatch ω,
    G.law, fun ω => add_nonneg (mul_nonneg hv ha) (G.mismatch_nn ω),
    (integrable_const _).add im, fun ω => ?_, ?_⟩
  · change a/2 * V ≤ a*V
    linarith
  · exact G.Q.particle_bound hg hh hd hdh (G.cell ω) (G.fits ω) (G.u ω)
  · change (∫ ω, V*shellRatio d h δ + G.mismatch ω ∂G.P) ≤ a*V
    rw [integral_add (integrable_const _) im, integral_const, probReal_univ, one_smul]
    change (∫ ω, G.mismatch ω ∂G.P) ≤ a/2*V at diffBound
    linarith [mul_le_mul_of_nonneg_right shell hv]

end GridLaw

def GridComparison (M : Model d) : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → ∀ d₀ : ℝ, 0 < d₀ →
    ∃ δ > 0, δ ≤ d₀ ∧ ∃ g > 0, ∃ V > 0, ∀ γ : ℝ, 0 < γ → γ ≤ g →
      ∀ n : ℕ, Large d V γ n → ∀ L : ℝ, 0 < L → ∀ ψ : Sector M.gas n,
        M.gas.normalized {x | ∀ i, |x i| < L} ψ →
        M.gas.energy (M.gas.potential M.α γ) ψ ≤ M.E γ n + scale (exponent d) γ n →
        ∃ G : M.GridLaw ψ γ δ, Integrable G.cost G.P ∧ Integrable G.mismatch G.P ∧
          (∫ ω, G.cost ω ∂G.P) ≤ (1+a) *
            (γ^d * (M.gas.energy (M.gas.potential M.α γ) ψ - M.bulk γ * n)) ∧
          (∫ ω, G.mismatch ω ∂G.P) ≤ a/2 * (γ^d*n)

theorem cluster_of_grid (hM : M.Conditions) (grid : M.GridComparison) :
    M.ClusterComparison := by
  intro a ha ha' h hh
  obtain ⟨r, hr, hs⟩ := shell_small d h (half_pos ha)
  obtain ⟨δ, hd, hd', g, hg, V, hv, hgrid⟩ :=
    grid a ha ha' (min r (h/4)) (lt_min hr (by positivity))
  obtain ⟨hd₁, hd₂⟩ := le_min_iff.mp hd'
  refine ⟨g, hg, V, hv, ?_⟩
  intro γ hγ hγ' n hn L hl ψ hp he
  obtain ⟨G, ic, im, hc, hm⟩ := hgrid γ hγ hγ' n hn L hl ψ hp he
  exact G.coupling hM hγ hh hd.le (by linarith) (hs _ ⟨hd.le,hd₁⟩) ic im hc hm

end RoundDrops.Model
