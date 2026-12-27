-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.Concentration
public import RoundDrops.Localization

/-!
# Comparing the observed positions with a random density

A shift in particle coordinates changes the center in interaction coordinates
by that shift times the inverse range. Thus the center can be chosen after
observing the positions.
-/

@[expose] public section
open MeasureTheory Set QuantumVDW RoundDrops.Published
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d n : ℕ} {M : Model d}

theorem observed_shift (γ h : ℝ) (x : Position d n) (u y : Pt d) :
    observed γ h (shifted x u) (y + γ • u) = observed γ h x y := by
  unfold observed
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have e (a : Fin d) : γ * shifted x u i a - (y + γ • u) a = γ * x i a - y a := by
    simp only [shifted, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [e]

theorem error_shift (M : Model d) (γ h V : ℝ) (x : Position d n) (u z : Pt d) :
    M.error (observed γ h (shifted x u)) V z =
    M.error (observed γ h x) V (z - γ • u) := by
  have body (y : Pt d) : y + γ • u ∈ M.drop V z ↔ y ∈ M.drop V (z - γ • u) := by
    rw [drop_preimage, drop_preimage, mem_preimage, mem_preimage,
      show -z + (y + γ • u) = -(z - γ • u) + y by abel]
  unfold error
  rw [← lintegral_add_right_eq_self (fun y =>
    ENNReal.ofReal |observed γ h (shifted x u) y - (M.drop V z).indicator (fun _ => M.ρ) y|) (γ • u)]
  apply lintegral_congr
  intro y
  rw [observed_shift]
  by_cases hy : y ∈ M.drop V (z - γ • u)
  · rw [indicator_of_mem ((body y).mpr hy), indicator_of_mem hy]
  · rw [indicator_of_notMem (mt (body y).mp hy), indicator_of_notMem hy]

def window (d : ℕ) (h : ℝ) := Set.univ.pi (fun _ : Fin d => Ico (-(h/2)) (h/2))

def averaged (h : ℝ) (v : Pt d → ℝ) (y : Pt d) :=
  (∫ w in window d h, v (y+w)) / h^d

def discrepancy (v w : Pt d → ℝ) := ∫⁻ y, ENNReal.ofReal |v y - w y|

/-- The output needed from the coupling in Proposition 3.4. The coordinates
X have the original position law before applying the random translation u.
The law equality includes outer probabilities. -/
def Ensemble.transports (D : M.Ensemble) (ψ : Sector M.gas n) (γ h a : ℝ) : Prop :=
  ∃ X : D.Ω → Position d n, ∃ u : D.Ω → Pt d, ∃ R : D.Ω → ℝ,
    (∀ A : Set (Position d n), waveLaw ψ A = D.P (X ⁻¹' A)) ∧
    (∀ ω, 0 ≤ R ω) ∧ Integrable R D.P ∧
    (∀ ω, discrepancy (observed γ h (shifted (X ω) (u ω))) (averaged h (D.v ω)) ≤
      ENNReal.ofReal (R ω)) ∧
    (∫ ω, R ω ∂D.P) ≤ a * (γ^d * n)

/-- The bounded pure-wave comparison required for both results. -/
def ClusterComparison (M : Model d) : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → ∀ h : ℝ, 0 < h →
    ∃ g > 0, ∃ V > 0, ∀ γ : ℝ, 0 < γ → γ ≤ g → ∀ n : ℕ, Large d V γ n →
    ∀ L : ℝ, 0 < L → ∀ ψ : Sector M.gas n,
      M.gas.normalized {x | ∀ i, |x i| < L} ψ →
      M.gas.energy (M.gas.potential M.α γ) ψ ≤ M.E γ n + scale (exponent d) γ n →
      ∃ D : M.Ensemble, D.estimates a (γ^d * n)
        (γ^d * (M.gas.energy (M.gas.potential M.α γ) ψ - M.bulk γ * n)) ∧
        D.transports ψ γ h a

theorem comparison_of_cluster (h : M.ClusterComparison) : M.Comparison := by
  intro a ha ha'
  obtain ⟨g, hg, V, hv, comp⟩ := h a ha ha' 1 one_pos
  refine ⟨g, hg, V, hv, fun γ hγ hs n hn L hl ψ hψ he => ?_⟩
  have hsub : cube d L ⊆ {x : Pt d | ∀ i, |x i| < L} := by
    intro x hx i
    have hi := hx i (mem_univ i)
    rw [abs_of_pos hi.1]
    exact hi.2
  obtain ⟨D, he', _⟩ := comp γ hγ hs n hn L hl ψ (normalized_mono hψ hsub) he
  exact ⟨D, he'⟩

/-- The density averaging estimate used at the convex boundary. -/
def AverageStability (M : Model d) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ a : ℝ, 0 < a → ∃ V₀ > 0, ∀ V : ℝ, V₀ ≤ V →
    ∀ v : Pt d → ℝ, M.admissible v → ∀ z : Pt d,
    M.error (averaged h v) V z ≤ M.error v V z + ENNReal.ofReal (a*V)

theorem error_triangle (hM : M.Conditions) (ab : Profiles M) {V : ℝ} (hv : 0 < V)
    (v w : Pt d → ℝ) (hw : Measurable w) (z : Pt d) :
    M.error v V z ≤ discrepancy v w + M.error w V z := by
  have hs := (drop_open hM ab hv z).measurableSet
  have hm : Measurable fun y => ENNReal.ofReal
      |w y - (M.drop V z).indicator (fun _ => M.ρ) y| :=
    (hw.sub (measurable_const.indicator hs)).abs.ennreal_ofReal
  unfold error discrepancy
  rw [← lintegral_add_right _ hm]
  exact lintegral_mono fun y =>
    (ENNReal.ofReal_le_ofReal (abs_sub_le (v y) (w y)
      ((M.drop V z).indicator (fun _ => M.ρ) y))).trans ENNReal.ofReal_add_le

theorem measurable_average {h : ℝ} {v : Pt d → ℝ} (hv : Measurable v) :
    Measurable (averaged h v) := by
  have hf : StronglyMeasurable (fun p : Pt d × Pt d => v (p.1+p.2)) :=
    (hv.comp (measurable_fst.add measurable_snd)).stronglyMeasurable
  exact (hf.integral_prod_right' (ν := volume.restrict (window d h))).measurable.div_const _

end RoundDrops.Model
