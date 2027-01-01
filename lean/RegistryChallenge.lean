-- Copyright (C) Dave Goel 2026--now. See LICENSE and NOTICE for earlier material.
module
public import Mathlib

/-!
# Surface energy, shape, and binding for quantum drops

Theorem numbers follow version 1. The declarations specify the gas, the continuum
and finite-volume inputs, and the uniform conclusions. The inverse range is γ.
The comparison template leaves precisely the three numbered proofs open.
The library provides these proofs in RoundDrops.Paper.Statements.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate symmDiff
noncomputable section

namespace QuantumVDW
/-- Product coordinates on ℝᵈ with the supremum norm and Lebesgue measure. -/
abbrev Pt (d : ℕ) := Fin d → ℝ
/-- The Euclidean length. -/
noncomputable def eucl {d : ℕ} (x : Pt d) : ℝ := Real.sqrt (∑ i, x i ^ 2)
variable {d : ℕ}
/-- An even Borel short force, bounded outside the unit core and vanishing
from distance r ≥ 1 on. Values inside the core do not affect the energy of
normalized waves. Evenness and measurability are required everywhere. -/
structure IsShortForce (φ : Pt d → ℝ) (r : ℝ) : Prop where
  one_le : 1 ≤ r
  even : ∀ x, φ (-x) = φ x
  measurable : Measurable φ
  bounded : ∃ C, ∀ x, 1 ≤ eucl x → |φ x| ≤ C
  range : ∀ x, r ≤ eucl x → φ x = 0
/-- A nonnegative, even, bounded Borel kernel with positive integral.
It is continuous almost everywhere and zero outside the coordinate cube of radius one. -/
structure IsLongForce (J : Pt d → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ J x
  even : ∀ x, J (-x) = J x
  measurable : Measurable J
  bounded : ∃ C, ∀ x, J x ≤ C
  continuous_ae : ∀ᵐ x, ContinuousAt J x
  support : ∀ x, x ∉ Set.univ.pi (fun _ : Fin d => Icc (-1 : ℝ) 1) → J x = 0
  integral_pos : 0 < ∫ x, J x
end QuantumVDW

namespace QuantumVDW
open scoped ContDiff
inductive Statistics where
  | boson
  | fermion
  deriving DecidableEq
structure Gas (d : ℕ) where
  dim : 2 ≤ d
  spin : ℕ
  spin_pos : 0 < spin
  statistics : Statistics
  K : ℝ
  kinetic_pos : 0 < K
  T : ℝ
  temp_nonneg : 0 ≤ T
  φ : Pt d → ℝ
  r : ℝ
  short : IsShortForce φ r
  J : Pt d → ℝ
  long : IsLongForce J
  unit_mass : ∫ x, J x = 1
variable {d n m : ℕ}
def Statistics.character (s : Statistics) (π : Equiv.Perm (Fin n)) : ℂ :=
  match s with
  | .boson => 1
  | .fermion => ((Equiv.Perm.sign π : ℤ) : ℂ)
abbrev Position (d n : ℕ) := Fin n → Pt d
abbrev Spins (m n : ℕ) := Fin n → Fin m
def separated (x : Position d n) : Prop :=
  ∀ i j, i ≠ j → 1 ≤ eucl (x i - x j)
def interaction (v : Pt d → ℝ) (x : Position d n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then v (x i - x j) else 0
def Gas.potential (g : Gas d) (α γ : ℝ) (x : Pt d) : ℝ :=
  g.φ x - α * γ ^ d * g.J (γ • x)
/-- Representatives of first Sobolev functions with weak derivatives recorded. -/
structure Wave (d n m : ℕ) where
  val : Fin m → Position d n → ℂ
  grad : Fin m → Fin n → Fin d → Position d n → ℂ
  square : ∀ σ, MemLp (val σ) 2 volume
  gradSquare : ∀ σ i a, MemLp (grad σ i a) 2 volume
  weak : ∀ σ i a, ∀ u : Position d n → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
    (∫ x, grad σ i a x * (u x : ℂ)) =
      -(∫ x, val σ x * (↑(fderiv ℝ u x (Pi.single i (Pi.single a 1))) : ℂ))
def Wave.mass (ψ : Wave d n m) : ℝ := ∑ σ, ∫ x, ‖ψ.val σ x‖ ^ 2
def Wave.overlap (ψ χ : Wave d n m) : ℂ :=
  ∑ σ, ∫ x, conj (ψ.val σ x) * χ.val σ x
def Wave.kinetic (ψ : Wave d n m) : ℝ :=
  ∑ σ, ∑ i, ∑ a, ∫ x, ‖ψ.grad σ i a x‖ ^ 2
def Wave.pair (ψ : Wave d n m) (v : Pt d → ℝ) : ℝ :=
  ∑ σ, ∫ x, interaction v x * ‖ψ.val σ x‖ ^ 2
/-- Every spin configuration has its own wave component. -/
abbrev Sector (g : Gas d) (n : ℕ) := Wave d n (g.spin ^ n)
def spinIndex (g : Gas d) (n : ℕ) : Spins g.spin n ≃ Fin (g.spin ^ n) :=
  Fintype.equivFinOfCardEq (by simp [Spins])
def Gas.normalized (g : Gas d) (D : Set (Pt d)) (ψ : Sector g n) : Prop :=
  ψ.mass = 1 ∧
  (∀ σ, ∀ᵐ x ∂volume, ψ.val σ x ≠ 0 → separated x ∧ ∀ i, x i ∈ D) ∧
  (∀ π : Equiv.Perm (Fin n), ∀ σ : Spins g.spin n, ∀ᵐ x : Position d n,
    ψ.val (spinIndex g n (σ ∘ π)) (x ∘ π) =
      g.statistics.character π * ψ.val (spinIndex g n σ) x)
def Gas.energy (g : Gas d) (v : Pt d → ℝ) (ψ : Sector g n) : ℝ :=
  g.K * ψ.kinetic + ψ.pair v
def Gas.bottom (g : Gas d) (v : Pt d → ℝ) (n : ℕ) : ℝ :=
  sInf {e | ∃ ψ : Sector g n, g.normalized univ ψ ∧ e = g.energy v ψ}
def cube (d : ℕ) (L : ℝ) : Set (Pt d) := Set.univ.pi fun _ => Ioo 0 L
/-- Finite trial mixtures on a Dirichlet cube. Within each sector the
selected vectors are normalized and pairwise orthogonal. -/
structure Mixture (g : Gas d) (L : ℝ) where
  cutoff : ℕ
  family : ∀ n : Fin (cutoff + 1), Finset (Sector g n.val)
  weight : ∀ n : Fin (cutoff + 1), Sector g n.val → ℝ
  nonneg : ∀ n, ∀ ψ ∈ family n, 0 ≤ weight n ψ
  trace : ∑ n, ∑ ψ ∈ family n, weight n ψ = 1
  vectors : ∀ n, ∀ ψ ∈ family n, g.normalized (cube d L) ψ
  orthogonal : ∀ n, ∀ ψ ∈ family n, ∀ χ ∈ family n, ψ ≠ χ → ψ.overlap χ = 0
def Mixture.payoff {g : Gas d} {L : ℝ} (mix : Mixture g L) (v : Pt d → ℝ) (μ : ℝ) : ℝ :=
  ∑ n, ∑ ψ ∈ mix.family n,
    (mix.weight n ψ * (μ * (n.val : ℝ) - g.energy v ψ) + g.T * Real.negMulLog (mix.weight n ψ))
/-- For L > 0 this gives the Dirichlet box pressure using finite trial mixtures. -/
def Gas.boxPressure (g : Gas d) (v : Pt d → ℝ) (μ L : ℝ) : ℝ :=
  sSup (Set.range fun mix : Mixture g L => mix.payoff v μ) / L ^ d
def Gas.pressure (g : Gas d) (v : Pt d → ℝ) (μ : ℝ) : ℝ :=
  limUnder atTop (g.boxPressure v μ)
def dual (p : ℝ → ℝ) (ρ : ℝ) : EReal := ⨆ μ, ((μ * ρ - p μ : ℝ) : EReal)
def Gas.reference (g : Gas d) := dual (g.pressure g.φ)
def Gas.E (g : Gas d) (α γ : ℝ) := g.bottom (g.potential α γ)
def packingCount (d : ℕ) (L : ℝ) : ℕ :=
  sSup {n : ℕ | ∃ x : Position d n, separated x ∧ ∀ i, x i ∈ cube d L}
def closePacking (d : ℕ) : ℝ :=
  limUnder atTop fun L : ℝ => (packingCount d L : ℝ) / L ^ d
end QuantumVDW

namespace QuantumVDW
variable {d n : ℕ}
def anchored (y : Position d n) : Position d (n + 1) := Fin.cons 0 y
def relative (x : Position d (n + 1)) : Position d n :=
  fun i => x i.succ - x 0
abbrev Internal (g : Gas d) (n : ℕ) := Wave d n (g.spin ^ (n + 1))
def Gas.internalUnit (g : Gas d) (ψ : Internal g n) : Prop :=
  ψ.mass = 1 ∧
  (∀ σ, ∀ᵐ y ∂volume, ψ.val σ y ≠ 0 → separated (anchored y)) ∧
  (∀ π : Equiv.Perm (Fin (n + 1)), ∀ σ : Spins g.spin (n + 1), ∀ᵐ y : Position d n,
    ψ.val (spinIndex g (n+1) (σ ∘ π)) (relative (anchored y ∘ π)) =
      g.statistics.character π * ψ.val (spinIndex g (n+1) σ) y)
def Gas.internalEnergy (g : Gas d) (v : Pt d → ℝ) (ψ : Internal g n) : ℝ :=
  g.K * (ψ.kinetic + ∑ σ, ∑ a, ∫ y, ‖∑ i, ψ.grad σ i a y‖ ^ 2) +
    ∑ σ, ∫ y, interaction v (anchored y) * ‖ψ.val σ y‖ ^ 2
/-- A normalized minimizer of the internal form with value equal to the
whole-space energy infimum. This is the variational bound-state condition. -/
def Gas.boundCluster (g : Gas d) (v : Pt d → ℝ) (N : ℕ) : Prop :=
  ∃ n : ℕ, N = n + 1 ∧ ∃ ψ : Internal g n,
    g.internalUnit ψ ∧ g.internalEnergy v ψ = g.bottom v N ∧
    ∀ χ : Internal g n, g.internalUnit χ → g.bottom v N ≤ g.internalEnergy v χ
end QuantumVDW

namespace QuantumVDW
variable {d : ℕ}
def StrictSplit (E : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k < n → E n < E k + E (n - k)
end QuantumVDW

namespace QuantumVDW.Published
/-- Local Rellich–Kondrachov compactness, used in the proof of the last
part of the companion paper’s Theorem 1.4. The H¹ bound is on the whole space. On any one
bounded cube the subsequence is Cauchy in L², here written out for a
finite list of complex-valued components. The maximum norm on the two
finite products makes its closed balls cubes. -/
def Rellich : Prop :=
  ∀ (d n m : ℕ) (ψ : ℕ → Wave d n m), (∃ C, ∀ k, (ψ k).mass + (ψ k).kinetic ≤ C) →
    ∀ L : ℝ, 0 < L → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun p : ℕ × ℕ => ∑ σ, ∫ y in Metric.closedBall 0 L,
        ‖(ψ (φ p.1)).val σ y - (ψ (φ p.2)).val σ y‖ ^ 2) atTop (𝓝 0)
end QuantumVDW.Published

open QuantumVDW
namespace RoundDrops
variable {d n : ℕ}
def exponent (d : ℕ) : ℝ := ((d : ℝ) - 1) / d
def scale (p γ : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ p / γ
/-- For γ > 0 the scaled number γᵈn is at least V. -/
def Large (d : ℕ) (V γ : ℝ) (n : ℕ) : Prop := V / γ^d ≤ (n : ℝ)
/-- Relative upper and lower surface bounds for small positive γ and large γᵈn. -/
def Sharp (d : ℕ) (E : ℝ → ℕ → ℝ) (μ : ℝ → ℝ) (A : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ γ₀ > 0, ∃ V₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ n : ℕ, Large d V₀ γ n →
      (1 - ε) * A * scale (exponent d) γ n ≤ E γ n - μ γ * n ∧
      E γ n - μ γ * n ≤ (1 + ε) * A * scale (exponent d) γ n
def BalancedCost (E : ℕ → ℝ) (p γ η c : ℝ) (N : ℕ) : Prop :=
  ∀ k : ℕ, η * N ≤ k → (k : ℝ) ≤ (1 - η) * N →
    c * scale p γ N ≤ E k + E (N-k) - E N
/-- Model parameters. The well conditions are imposed in Conditions. -/
structure Model (d : ℕ) where
  gas : Gas d
  α : ℝ
  μ : ℝ
  ρ : ℝ
namespace Model
variable (M : Model d)
def W (s : ℝ) : EReal :=
  M.gas.reference s - ((M.α / 2 * s^2 + M.μ * s : ℝ) : EReal)
def J (x : Pt d) : ℝ := M.α * M.gas.J x
/-- The positive density well has zero excess and both wells satisfy (1.4).
These conditions give a unique positive minimizer on the finite physical domain. -/
structure Conditions : Prop where
  ground : M.gas.T = 0
  short : ∀ x, 1 ≤ eucl x → 0 ≤ M.gas.φ x
  strength : 0 < M.α
  negative : M.μ < 0
  positive : 0 < M.ρ
  packed : M.ρ ≤ closePacking d
  well : M.W M.ρ = 0
  lower : ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc 0 (closePacking d),
    ((c * min s |s - M.ρ| ^ 2 : ℝ) : EReal) ≤ M.W s
def E (γ : ℝ) := M.gas.E M.α γ
def bulk (γ : ℝ) := limUnder atTop (fun n : ℕ => M.E γ n / n)
def profile (g : ℝ → ℝ) : Prop :=
  Measurable g ∧ (∀ s, g s ∈ Icc 0 M.ρ) ∧
    Tendsto g atBot (𝓝 M.ρ) ∧ Tendsto g atTop (𝓝 0)
def profileEnergy (e : Pt d) (g : ℝ → ℝ) : ℝ≥0∞ :=
  (∫⁻ s, (M.W (g s)).toENNReal) +
    (∫⁻ s, ∫⁻ x, ENNReal.ofReal (M.J x * (g s - g (s - x ⬝ᵥ e)) ^ 2)) / 4
def tension (e : Pt d) : ℝ≥0∞ :=
  ⨅ g : ℝ → ℝ, ⨅ _ : M.profile g, M.profileEnergy e g
def wulff : Set (Pt d) :=
  {x | ∀ e : Pt d, eucl e = 1 → ENNReal.ofReal (x ⬝ᵥ e) < M.tension e}
def κ : ℝ := d * volume.real M.wulff ^ ((d : ℝ)⁻¹)
def coefficient : ℝ := M.κ * M.ρ ^ (-exponent d)
def drop (V : ℝ) (z : Pt d) : Set (Pt d) :=
  (fun x => z + ((V / M.ρ) ^ ((d : ℝ)⁻¹) * volume.real M.wulff ^ (-(d : ℝ)⁻¹)) • x)
    '' M.wulff
def radial : Prop := ∀ x y, eucl x = eucl y → M.gas.J x = M.gas.J y
def error (v : Pt d → ℝ) (V : ℝ) (z : Pt d) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal |v x - (M.drop V z).indicator (fun _ => M.ρ) x|
def close (v : Pt d → ℝ) (V η : ℝ) : Prop :=
  ∃ z : Pt d, M.error v V z ≤ ENNReal.ofReal (η * V)
/-- A countable mixture of unit vectors in the prescribed sector. No
orthogonality is required. The mean energy is used only for summable series. -/
structure State (n : ℕ) where
  ψ : ℕ → Sector M.gas n
  weight : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  trace : HasSum weight 1
  unit : ∀ i, M.gas.normalized univ (ψ i)
def State.hasEnergy {M : Model d} (S : M.State n) (γ t : ℝ) : Prop :=
  HasSum (fun i => S.weight i * M.gas.energy (M.gas.potential M.α γ) (S.ψ i)) t
def State.law {M : Model d} (S : M.State n) : Measure (Position d n) :=
  Measure.sum fun i : ℕ => ENNReal.ofReal (S.weight i) •
    (volume.withDensity fun x => ∑ σ, ENNReal.ofReal (‖(S.ψ i).val σ x‖ ^ 2))
open scoped Classical in
def observed (γ h : ℝ) (x : Position d n) (y : Pt d) : ℝ :=
  (γ / h)^d * ∑ i : Fin n,
    if (∀ a : Fin d, γ * x i a - y a ∈ Ico (-(h/2)) (h/2)) then (1 : ℝ) else 0
/-- Theorem 1.1. -/
def Surface : Prop := Sharp d M.E M.bulk M.coefficient
/-- Theorem 1.2. The exceptional event is bounded in outer probability.
The ball clause concerns the Euclidean norm even though points use product coordinates. -/
def Shape : Prop :=
  (∀ h : ℝ, 0 < h → ∀ η : ℝ, 0 < η → ∃ ε > 0, ∃ γ₀ > 0, ∃ V₀ > 0,
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ N : ℕ, Large d V₀ γ N →
      ∀ S : M.State N, ∀ t : ℝ, S.hasEnergy γ t →
        t ≤ M.E γ N + ε * scale (exponent d) γ N →
        S.law {x | ¬M.close (observed γ h x) (γ^d * N) η} ≤ ENNReal.ofReal η) ∧
  (M.radial → ∀ V : ℝ, 0 < V → ∀ z : Pt d, ∃ r > 0,
    M.drop V z = {x | eucl (x-z) < r})
/-- Corollary 1.3. The last condition is an attained minimum of the
internal energy on normalized states with the center of mass removed. -/
def Cluster : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/2 → ∃ c > 0, ∃ γ₀ > 0, ∃ V₀ > 0,
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ N : ℕ, Large d V₀ γ N →
      BalancedCost (M.E γ) (exponent d) γ η c N ∧
      ∃ k : ℕ, (1-η) * N ≤ k ∧ k ≤ N ∧ StrictSplit (M.E γ) k ∧
        M.gas.boundCluster (M.gas.potential M.α γ) k
end Model
end RoundDrops

namespace RoundDrops
variable {d : ℕ}
def divergence (f : Pt d → Pt d) (x : Pt d) : ℝ :=
  ∑ i, fderiv ℝ f x (Pi.single i 1) i
def perimeterOn (K U E : Set (Pt d)) : ℝ≥0∞ :=
  ⨆ f : Pt d → Pt d, ⨆ _ : ContDiff ℝ 1 f, ⨆ _ : HasCompactSupport f,
    ⨆ _ : tsupport f ⊆ U, ⨆ _ : ∀ x, f x ∈ K,
      ENNReal.ofReal (∫ x in E ∩ U, divergence f x)
def perimeter (K E : Set (Pt d)) := perimeterOn K univ E
def unitCube (R : ℝ) : Set (Pt d) := Metric.ball 0 R
def supports (K : Set (Pt d)) (τ : Pt d → ℝ≥0∞) : Prop :=
  ∀ e : Pt d, eucl e = 1 →
    IsLUB ((fun x : Pt d => x ⬝ᵥ e) '' K) (τ e).toReal
end RoundDrops

namespace RoundDrops
variable {d : ℕ}
structure Interface (d : ℕ) where
  J : Pt d → ℝ
  W : ℝ → ℝ
namespace Interface
variable (F : Interface d)
structure Regular : Prop where
  dim : 2 ≤ d
  positive : ∀ x, 0 ≤ F.J x
  even : ∀ x, F.J (-x) = F.J x
  measurable : Measurable F.J
  integrable : Integrable F.J
  mass : 0 < ∫ x, F.J x
  moment : Integrable (fun x => F.J x * eucl x)
  continuous : Continuous F.W
  nonneg : ∀ t, 0 ≤ F.W t
  wells : ∀ t, F.W t = 0 ↔ t = -1 ∨ t = 1
  growth : ∀ t : ℝ, 3 ≤ |t| → |t| ≤ F.W t
def projected (e : Pt d) : Measure ℝ :=
  (volume.withDensity fun x => ENNReal.ofReal (F.J x)).map fun x => x ⬝ᵥ e
def transition (u : ℝ → ℝ) : Prop :=
  Measurable u ∧ (∀ s, u s ∈ Icc (-1) 1) ∧
    Tendsto u atBot (𝓝 (-1)) ∧ Tendsto u atTop (𝓝 1)
def action (e : Pt d) (u : ℝ → ℝ) : ℝ≥0∞ :=
  (∫⁻ s, ENNReal.ofReal (F.W (u s))) +
    (∫⁻ s, ∫⁻ r, ENNReal.ofReal ((u s-u (s-r))^2) ∂F.projected e) / 4
def σ (e : Pt d) : ℝ≥0∞ :=
  ⨅ u : ℝ → ℝ, ⨅ _ : transition u, F.action e u
def extension (x : Pt d) := eucl x * (F.σ ((eucl x)⁻¹ • x)).toReal
/-- The energy in Part II (1.1) on a bounded region, with s > 0 the reciprocal thickness. -/
def energy (U : Set (Pt d)) (s : ℝ) (u : Pt d → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal s * (∫⁻ x in U, ENNReal.ofReal (F.W (u x))) +
  ENNReal.ofReal s * ENNReal.ofReal (s^d) *
    (∫⁻ x in U, ∫⁻ y in U, ENNReal.ofReal (F.J (s • (x-y)) * (u x-u y)^2)) / 4
open scoped Classical in
def twoPhase (E : Set (Pt d)) (x : Pt d) : ℝ := if x ∈ E then -1 else 1
def gapOn (U : Set (Pt d)) (u : Pt d → ℝ) (E : Set (Pt d)) :=
  ∫⁻ x in U, ENNReal.ofReal |u x - twoPhase E x|
end Interface
namespace Published
/-- Profile attainment, a positive lower bound and convexity for regular
two-phase data, using Part I, Theorems 2.4 and 3.3 and Part II, Remark 1.6. -/
def ProfileTheorems (d : ℕ) : Prop :=
  ∀ F : Interface d, F.Regular →
    (∀ e : Pt d, eucl e = 1 → ∃ u, Interface.transition u ∧ Monotone u ∧ F.action e u = F.σ e) ∧
    (∃ a > 0, ∀ e : Pt d, eucl e = 1 → ENNReal.ofReal a ≤ F.σ e) ∧
    ConvexOn ℝ univ F.extension
/-- The subsequential compactness and lower-bound parts of Part II, Theorem 1.4,
on open cubes, in the variational convention for the relative perimeter.
The hypotheses on K identify its support function with the tension. -/
def CubeLimit (d : ℕ) : Prop :=
  ∀ F : Interface d, F.Regular → ∀ K : Set (Pt d), IsOpen K → Bornology.IsBounded K →
    Convex ℝ K → (0 : Pt d) ∈ K → supports K F.σ →
    ∀ R : ℝ, 0 < R → ∀ s : ℕ → ℝ, (∀ i, 1 ≤ s i) → Tendsto s atTop atTop →
    ∀ u : ℕ → Pt d → ℝ, (∀ i, Measurable (u i)) → (∀ i x, u i x ∈ Icc (-1) 1) →
    (∃ B : ℝ, ∀ i, F.energy (unitCube R) (s i) (u i) ≤ ENNReal.ofReal B) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ E : Set (Pt d), MeasurableSet E ∧ E ⊆ unitCube R ∧
        perimeterOn K (unitCube R) E ≠ ∞ ∧
        Tendsto (fun i => Interface.gapOn (unitCube R) (u (φ i)) E) atTop (𝓝 0) ∧
        perimeterOn K (unitCube R) E ≤
          liminf (fun i => F.energy (unitCube R) (s (φ i)) (u (φ i))) atTop
end Published
end RoundDrops

namespace RoundDrops.Published
variable {d : ℕ}
def targetBody (K : Set (Pt d)) (m : ℝ) (z : Pt d) :=
  (fun x => z + (m^((d:ℝ)⁻¹) * volume.real K ^ (-(d:ℝ)⁻¹)) • x) '' K
def optimal (K : Set (Pt d)) (m : ℝ) :=
  ((d:ℝ) * volume.real K ^ ((d:ℝ)⁻¹)) * m ^ exponent d
def QuantitativeWulff (d : ℕ) : Prop :=
  2 ≤ d → ∀ K : Set (Pt d), IsOpen K → Bornology.IsBounded K → Convex ℝ K →
  (0 : Pt d) ∈ K → ∃ C > 0, ∀ E : Set (Pt d), MeasurableSet E →
    volume E ≠ ∞ → perimeter K E ≠ ∞ → 0 < volume.real E →
    optimal K (volume.real E) ≤ (perimeter K E).toReal ∧
    ((perimeter K E).toReal = optimal K (volume.real E) →
      ∃ z, volume (E ∆ targetBody K (volume.real E) z) = 0) ∧
    (⨅ z, volume.real (E ∆ targetBody K (volume.real E) z) / volume.real E) ≤
      C * Real.sqrt ((perimeter K E).toReal / optimal K (volume.real E) - 1)
end RoundDrops.Published

namespace RoundDrops.Published
def Coarse {d : ℕ} (M : Model d) : Prop :=
  ∃ c > 0, ∃ C > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ n : ℕ, 1 ≤ n →
      c * min (n : ℝ) (scale (exponent d) γ n) ≤ M.E γ n - M.bulk γ * n ∧
      M.E γ n - M.bulk γ * n ≤ C * min (n : ℝ) (scale (exponent d) γ n)
end RoundDrops.Published

namespace RoundDrops.Model
variable {d : ℕ} {M : Model d}
def a (M : Model d) (x : ℝ) := (M.gas.reference x).toReal
end RoundDrops.Model

namespace RoundDrops.Published
def Dilute {d : ℕ} (M : Model d) : Prop :=
  Tendsto (fun t : ℝ => M.a t / t) (𝓝[>] 0) (𝓝 0)
end RoundDrops.Published

namespace RoundDrops.Model
variable {d n m : ℕ} {M : Model d}
def waveLaw (ψ : Wave d n m) : Measure (Position d n) :=
  volume.withDensity fun x => ∑ σ, ENNReal.ofReal (‖ψ.val σ x‖ ^ 2)
end RoundDrops.Model

namespace RoundDrops.Model
variable {d n : ℕ} {M : Model d} {γ : ℝ}
structure Occupation (M : Model d) (γ : ℝ) where
  P : Measure ℕ
  [prob : IsProbabilityMeasure P]
  value : ℕ → ℝ
  realized : ∀ᵐ n ∂P, ∃ S : M.State n, S.hasEnergy γ (value n)
  finiteEnergy : Integrable value P
  finiteCount : Integrable (fun n : ℕ => (n:ℝ)) P
attribute [instance] Occupation.prob
end RoundDrops.Model

namespace RoundDrops.Model
variable {d n : ℕ} {M : Model d}
def shifted (x : Position d n) (u : Pt d) : Position d n := fun i => x i + u
end RoundDrops.Model

namespace RoundDrops.Cut
variable {B : Type*} [Fintype B] [DecidableEq B]
def edge (K : B → B → ℝ) (v : B → ℝ) (b c : B) : ℝ :=
  K b c * (v b - v c)^2 / 4
end RoundDrops.Cut

namespace RoundDrops.Cut
variable {B : Type*} [DecidableEq B]
def layer (L : Finset B) (ρ : ℝ) (n : B → ℝ) (i : B) : ℝ :=
  if i ∈ L then (n i - ρ)^2 else 0
def crossing (K : B → B → ℝ) (A L : Finset B) : Prop :=
  ∀ i j, i ∉ A → j ∈ A → K i j ≠ 0 → i ∈ L ∧ j ∈ L
end RoundDrops.Cut

namespace RoundDrops.Model
variable {d : ℕ} {M : Model d}
def penalty (ρ n : ℝ) := min n ((n-ρ)^2)
end RoundDrops.Model

namespace RoundDrops.Cut
variable {d : ℕ} {M : Model d} {B : Type*} [DecidableEq B] [Fintype B]
def payment (K : B → B → ℝ) (ρ c : ℝ) (n : B → ℝ) (i : B) :=
  c * Model.penalty ρ (n i) + ∑ j, edge K n i j
end RoundDrops.Cut

namespace RoundDrops.Cut
variable {d : ℕ} {M : Model d} {B : Type*} [DecidableEq B] [Fintype B]
structure Blocks (B : Type*) where
  n : B → ℝ
  A : Finset B
  D : Finset B
  L : Finset B
  G : Finset B
  J : B → B → ℝ
  localCost : B → ℝ
namespace Blocks
variable (X : Blocks B)
def layerSum (ρ : ℝ) := ∑ i, layer X.L ρ X.n i
def deepSum (K : B → B → ℝ) (ρ c : ℝ) :=
  ∑ i ∈ X.D, payment K ρ c X.n i
end Blocks
/-- A finite weighted sum. The caller supplies the weights. -/
def mean {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ) : ℝ := ∑ i, w i * f i
end RoundDrops.Cut

namespace RoundDrops.Cut
variable {B : Type*} [Fintype B] [DecidableEq B]
def thin (Z : Finset B) (n : B → ℝ) := ∑ i, if i ∈ Z then 0 else n i
end RoundDrops.Cut

namespace RoundDrops.Cut.Blocks
variable {B : Type*} [DecidableEq B] [Fintype B] (X : Blocks B)
def full (Φ : B → B → ℝ) :=
  (∑ i, X.localCost i) + ∑ i, ∑ j, (Φ i j - X.J i j)/2
def coreCost (Φ K : B → B → ℝ) (ρ : ℝ) :=
  (∑ i, if i ∈ X.A then X.localCost i else 0) +
    (∑ i, ∑ j, if i ∈ X.A ∧ j ∈ X.A then (Φ i j - X.J i j)/2 else 0) -
    ∑ i, ∑ j, if i ∈ X.A ∧ j ∉ X.A then K i j * (ρ*X.n i - ρ^2/2) else 0
end RoundDrops.Cut.Blocks

namespace RoundDrops.Model
variable {d : ℕ} {M : Model d}
/-- A one-block thinning estimate for some l > 0. Almost every outcome
has a residual count and a normalized Dirichlet wave of that count. -/
def Thinned (M : Model d) (n e k : ℝ) : Prop :=
  ∃ l > 0, ∃ P : Measure ℕ, IsProbabilityMeasure P ∧ ∃ (m : ℕ → ℕ) (u : ℕ → ℝ),
    Integrable u P ∧ (∫ i, u i ∂P) ≤ e+k ∧
    ∀ᵐ i ∂P, (m i : ℝ)/(l+M.gas.r)^d ∈ Icc (n-k) n ∧
      ∃ ψ : Sector M.gas (m i), M.gas.normalized (cube d l) ψ ∧
        u i = M.gas.energy M.gas.φ ψ/l^d
end RoundDrops.Model

namespace RoundDrops.Model
variable {d : ℕ} {M : Model d}
/-- In the application e is the cost per uncollared block volume, and n
uses the collared volume. Here they need only satisfy the stated estimates. -/
def SectorData (M : Model d) (N c μ k n x e : ℝ) : Prop :=
  0 ≤ n ∧ n ≤ closePacking d ∧ n ≤ x ∧ 0 ≤ e ∧
  (N ≤ n → M.α/2*n^2 + c*penalty M.ρ n - k ≤ e - μ*x) ∧
  (N ≤ n → n ≤ M.ρ → M.Thinned n e k)
end RoundDrops.Model

namespace RoundDrops.Cut.Blocks
variable {B : Type*} [Fintype B] [DecidableEq B] {d : ℕ} {M : Model d}
variable {X : Blocks B} {K : B → B → ℝ} {c a N μ k p e : ℝ}
/-- Two upper bounds for the pair error. The second bound contains
a factor of the collared density at its first endpoint. -/
structure Attraction (X : Blocks B) (K : B → B → ℝ) (p e : ℝ) : Prop where
  absolute : ∃ β : B → B → ℝ, (∀ i j, 0 ≤ β i j) ∧ (∀ i, ∑ j, β i j ≤ e) ∧
    ∀ i j, X.J i j - K i j * X.n i * X.n j ≤ β i j
  relative : ∃ β : B → B → ℝ, (∀ i j, 0 ≤ β i j) ∧ (∀ i, ∑ j, β i j ≤ 2*p) ∧
    ∀ i j, X.J i j - K i j * X.n i * X.n j ≤ β i j * X.n i
/-- Incidence and payment inequalities for sets of blocks. The cut
and distance functions need only satisfy the displayed bounds. -/
structure Wall (X : Blocks B) (M : Model d) (K : B → B → ℝ)
    (Z : Finset B) (c a N : ℝ) : Prop where
  outside : ∀ i ∈ X.D, i ∉ X.A
  disjoint : Disjoint X.D X.L
  near : crossing K X.A X.L
  active : X.L ⊆ X.G
  range : ∀ i ∉ X.A, ∀ j ∈ X.A, X.J i j ≠ 0 → i ∈ X.L
  thresholds : ∃ (T dist cut : B → ℝ) (R ξ z : ℝ), ξ ≤ z ∧
    (∀ i ∈ Z, z < T i) ∧ (∀ i ∉ X.A, ξ ≤ T i → i ∈ X.G) ∧
    (∀ i ∉ X.A, dist i ≤ R → 3*ξ < T i) ∧ 0 ≤ ξ ∧
    (∀ i ∉ X.A, cut i ≤ R) ∧ (∀ i ∉ X.A, cut i < dist i → i ∈ X.D)
  payment : ∀ i ∉ Z, N ≤ X.n i → a ≤ Cut.payment K M.ρ c X.n i
end RoundDrops.Cut.Blocks

namespace RoundDrops
variable {B : Type*} {d : ℕ}
/-- Integer representatives of the blocks relative to a chosen block. -/
structure Chart (d : ℕ) (B : Type*) where
  w : ℕ
  pos : 0 < w
  loc : B → Fin d → ℤ
  injective : Function.Injective loc
  valid : ∀ i j, |loc i j| ≤ 8*(w : ℤ)
  covers : ∀ k : Fin d → ℤ, (∀ j, |k j| ≤ 8*(w : ℤ)) → ∃ i, loc i = k
namespace Chart
variable (C : Chart d B)
def inner (i : B) : Prop := ∀ j, |C.loc i j| ≤ 3*(C.w : ℤ)
def closeStep (i j : B) : Prop := ∀ a, |C.loc i a - C.loc j a| ≤ 1
def distant (i j : B) : Prop :=
  ∃ a, 2*(C.w : ℤ) < |C.loc i a - C.loc j a| ∧ |C.loc i a - C.loc j a| ≤ 8*(C.w : ℤ)
/-- Abstract components contain their zero labels and are closed under zero steps.
A zero label is visible if its component contains a site distant from
that label in the sense of distant. The last clause uses the companion's Lemma 7.5(a). -/
structure Labels (A : Finset B) where
  zero : B → Prop
  component : B → Set B
  visible : Set B
  start : ∀ i, zero i → i ∈ component i
  step : ∀ i j k, j ∈ component i → C.closeStep j k → zero k → k ∈ component i
  large : ∀ i j, zero i → j ∈ component i → C.distant i j → i ∈ visible
  near : ∀ i ∈ visible, i ∈ A → ¬zero i
end Chart
end RoundDrops

namespace RoundDrops
variable {d : ℕ} {B : Type*} {δ : ℝ} {M : Model d}
def tile (δ : ℝ) (k : Fin d → ℤ) : Set (Pt d) :=
  univ.pi fun j => Ico (δ*k j) (δ*((k j : ℝ)+1))
def corner (δ : ℝ) (k : Fin d → ℤ) : Pt d := fun j => δ*k j
/-- For δ,L > 0, averages with a displacement map fixing the open cube of radius L. -/
def periodicAverage (M : Model d) (δ : ℝ) (loc : B → Fin d → ℤ)
    (K : B → B → ℝ) (L : ℝ) : Prop :=
  ∃ wrap : Pt d → Pt d, (∀ z, ‖z‖ < L → wrap z = z) ∧
    ∀ i j, (∫⁻ x, ∫⁻ y, ENNReal.ofReal (M.J (wrap (x-y))) *
      ((tile δ (loc i)).indicator (fun _ => (1 : ℝ≥0∞)) x *
       (tile δ (loc j)).indicator (fun _ => (1 : ℝ≥0∞)) y)) =
       ENNReal.ofReal (δ^d * K i j)
end RoundDrops

namespace RoundDrops.Chart
variable {d n : ℕ} {B : Type*} {C : Chart d B} {δ : ℝ}
/-- For δ > 0, closeness modulo the period. -/
def nearby (C : Chart d B) (δ r : ℝ) (i : B) (x : Pt d) : Prop :=
  ∀ a, ∃ z : ℤ, |δ*(C.loc i a) - x a + δ*(16*C.w+1)*z| ≤ r
end RoundDrops.Chart

namespace RoundDrops
variable {B : Type} {d n : ℕ} {δ γ t : ℝ} {C : Chart d B}
def recenter (γ δ : ℝ) (v : Pt d) : Pt d :=
  fun a => (v a - δ*⌊v a/δ⌋)/γ
def Chart.imageMember (C : Chart d B) (δ : ℝ) (i : B) (x : Pt d) : Prop :=
  ∀ a, ∃ z : ℤ, x a + δ*(16*C.w+1)*z ∈
    Ico (δ*C.loc i a) (δ*((C.loc i a:ℝ)+1))
def Chart.testVector (C : Chart d B) (δ : ℝ) (i : B) (x : Pt d) (z : Fin d → ℤ) :
    Pt d := fun a => x a - δ*((C.loc i a:ℝ)+1/2) + δ*(16*C.w+1)*z a
end RoundDrops

namespace RoundDrops.Model
variable {d n : ℕ} {M : Model d} {R : ℝ} {ψ : Sector M.gas n}
def good (R : ℝ) (x : Position d n) : Prop := separated x ∧ ∀ i j, |x i j| < R
open scoped Classical in
def draw (_hp : M.gas.normalized {x | ∀ j, |x j| < R} ψ) (x : Position d n) :=
  if good R x then x else Classical.epsilon (good R)
end RoundDrops.Model

open RoundDrops.Cut
namespace RoundDrops.Model
variable {d n : ℕ} {M : Model d} {ψ : Sector M.gas n} {γ δ R : ℝ}
def collar (M : Model d) (γ δ : ℝ) := (δ/(δ+γ*M.gas.r))^d
/-- Observation record with particle assignments and block data.
The membership and test conditions use periodic representatives after
removing the whole-block part of the translation. -/
structure Reading (hp : M.gas.normalized {x | ∀ j, |x j| < R} ψ) (γ δ : ℝ) where
  hd : 0 < δ
  B : Type
  [finite : Fintype B]
  [dec : DecidableEq B]
  chart : Chart d B
  K : B → B → ℝ
  pos : ∀ i j, 0 ≤ K i j
  symm : ∀ i j, K i j = K j i
  rows : ∀ i, ∑ j, K i j = M.α
  periodic : periodicAverage M δ chart.loc K (δ*(16*chart.w+1)/2)
  Ω : Type
  [space : MeasurableSpace Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  m : ℕ
  code : Position d n × Ω → Fin m
  meas : Measurable code
  X : Fin m → Blocks B
  Z : Fin m → Finset B
  wall : ∀ i, chart.Labels (X i).A
  cell : Fin m → Fin n → B
  translate : Ω → Pt d
  membership : ∀ ω i, chart.imageMember δ (cell (code ω) i)
    (γ • shifted (draw hp ω.1) (recenter γ δ (translate ω.2)) i)
  test : Pt d → ℝ
  support : ∀ x, x ∉ univ.pi (fun _ => Icc (-2:ℝ) 2) → test x = 0
  image : Position d n × Ω → B → Fin n → Fin d → ℤ
  label : ∀ ω j, ¬(wall (code ω)).zero j →
    0 < γ^d * ∑ i, test (chart.testVector δ j
      (γ • shifted (draw hp ω.1) (recenter γ δ (translate ω.2)) i) (image ω j i))
  counts : ∀ i j, (X i).n j = M.collar γ δ *
    ∑ k, if cell i k = j then γ^d/δ^d else 0
attribute [instance] Reading.finite Reading.dec Reading.space Reading.prob
namespace Reading
variable {hp : M.gas.normalized {x | ∀ j, |x j| < R} ψ} (T : Reading hp γ δ)
def law := (waveLaw ψ).prod T.P
def weights (i : Fin T.m) := (T.law.map T.code).real {i}
end Reading
end RoundDrops.Model

namespace RoundDrops
variable {d n : ℕ} {M : Model d} {ψ : Sector M.gas n} {γ δ R : ℝ}
variable {hp : M.gas.normalized {x | ∀ j, |x j| < R} ψ}
namespace Model.Reading
variable (T : Reading hp γ δ)
def denseCount := mean T.weights (fun i => ((T.X i).A.card : ℝ))
def wallCount := mean T.weights (fun i => ((T.X i).G.card : ℝ))
def highCount := mean T.weights (fun i => ((T.Z i).card : ℝ))
def distantPayment (c : ℝ) := mean T.weights (fun i => (T.X i).deepSum T.K M.ρ c)
def edgeVariance := mean T.weights (fun i => (T.X i).layerSum M.ρ)
def denseVariance := mean T.weights (fun i => ∑ j, layer (T.X i).A M.ρ (T.X i).n j)
def highVariance := mean T.weights (fun i => ∑ j, layer (T.Z i) M.ρ (T.X i).n j)
end Model.Reading
namespace Published
/-- Companion (2.3), Lemmas 2.1, 2.2(a), 7.2, 7.3(c), 7.5(a), 7.9(a)
and geometry used in Proposition 7.11. For each positive-weight code,
the blocks outside A have the specified sector estimates. -/
structure MeasuredBlocks (T : Model.Reading hp γ δ) (N c a k p e : ℝ) : Prop where
  pairs : ∀ i, 0 < T.weights i → (T.X i).Attraction T.K p e
  symmetry : ∀ i j l, (T.X i).J j l = (T.X i).J l j
  geometry : ∀ i, 0 < T.weights i → (T.X i).Wall M T.K (T.Z i) c a N
  sectors : ∀ i, 0 < T.weights i → ∀ j, j ∉ (T.X i).A → ∃ x E,
    M.SectorData N c (M.bulk γ) k ((T.X i).n j) x E ∧
    (T.X i).localCost j = E - M.bulk γ*x
/-- Extensive moment estimates from companion Lemmas 7.4 and 7.9. -/
structure DenseMoments (T : Model.Reading hp γ δ) (U t : ℝ) : Prop where
  high : T.highCount = U
  dense : T.denseCount ≤ 2*U
  thin : mean T.weights (fun i => Cut.thin (T.Z i) (T.X i).n) ≤ t*U
  momentZ : T.highVariance ≤ t*U
  momentA : T.denseVariance ≤ t*T.denseCount
/-- Companion Lemmas 7.6, 7.7, 7.8 and 7.10 and Proposition 7.12.
The owner map assigns each relevant site to one wall per outcome.
The nonnegative Φ array enters the pair sums including the diagonal. -/
structure WallBounds (T : Model.Reading hp γ δ) (ε c c₀ C η m b U E pL tail : ℝ) where
  Φ : Fin T.m → T.B → T.B → ℝ
  repulsive : ∀ i j l, 0 ≤ Φ i j l
  q : ℕ
  owner : Fin T.m → T.B → Fin q
  dist : Fin T.m → T.B → ℝ
  cut : Fin q → ℝ
  limit : ℝ
  level : ∀ w, cut w ≤ limit
  deep : ∀ i, 0 < T.weights i → ∀ j, cut (owner i j) < dist i j → j ∈ (T.X i).D
  defects : Fin T.m → Fin q → ℝ
  oneCut : ∀ w, M.α * mean T.weights (fun i =>
      ∑ j, if owner i j = w then layer (T.X i).L M.ρ (T.X i).n j else 0) ≤
    ε * mean T.weights (fun i => ∑ j ∈ (T.X i).D, if owner i j = w then
      payment T.K M.ρ c (T.X i).n j else 0) + C * mean T.weights (fun i => defects i w)
  onePrice : ∀ i, 0 < T.weights i → ∀ w, c₀ * (∑ j ∈ (T.X i).G,
      if owner i j = w then (1:ℝ) else 0) - C*defects i w ≤
    ∑ j, if owner i j = w ∧ limit < dist i j then payment T.K M.ρ c (T.X i).n j else 0
  falseLabels : mean T.weights (fun i => ∑ w, defects i w) ≤ η*T.wallCount + tail*U
  measurement : mean T.weights (fun i => (T.X i).full (Φ i)) ≤ E + m*T.wallCount
  gluing : -(T.denseCount*pL) ≤
    mean T.weights (fun i => (T.X i).coreCost (Φ i) T.K M.ρ) + b*T.wallCount
/-- Companion Lemmas 7.3(c) and 7.4 before activation.
The relative energy bound uses a tolerance at most one half. -/
structure Initial (T : Model.Reading hp γ δ) (c D U E : ℝ) : Prop where
  high : T.highCount = U
  packed : ∀ i, 0 < T.weights i → ∀ j, (T.X i).n j ≤ closePacking d
  outside : ∀ i, 0 < T.weights i → ∀ j ∉ T.Z i,
    (T.X i).n j ≤ D * Cut.payment T.K M.ρ c (T.X i).n j
  relative : mean T.weights (fun i => ∑ j, Cut.payment T.K M.ρ c (T.X i).n j)/2 - U/2 ≤ E

/-- Translated experiment in companion §7.7. E is excess energy per
uncollared block volume. The extra observations require positive U
and the stated upper bound on E. -/
structure Translated (hp : M.gas.normalized {x | ∀ j, |x j| < R} ψ)
    (γ δ ε N c a c₀ k p e C η m b s D t E : ℝ) where
  U : ℕ → ℝ
  pL : ℕ → ℝ
  tail : ℕ → ℝ
  pressure : Tendsto pL atTop (𝓝 0)
  falseTail : Tendsto tail atTop (𝓝 0)
  observe : ∀ i, ∃ T : Model.Reading hp γ δ, i ≤ T.chart.w ∧ Initial T c D (U i) E ∧
    (0 < U i → E ≤ s*U i → MeasuredBlocks T N c a k p e ∧ DenseMoments T (U i) t ∧
      Nonempty (WallBounds T ε c c₀ C η m b (U i) E (pL i) (tail i)))
/-- Joint input for the lower bound from companion Section 7 and Remark 7.15.
The tolerances t, k, e₀ and δ₀ are arbitrary positive reals. The limiting
pressure and location of the threshold use companion Theorem 1.3. -/
def TranslatedPartition (M : Model d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/8 → ∀ N > 0, N ≤ M.ρ/2 → M.α*N ≤ -M.μ/4 →
    ∃ c ∈ Icc 0 (-M.μ/4), ∃ a > 0, ∃ c₀ > 0,
    ∀ t > 0, ∀ k > 0, ∀ e₀ > 0, ∀ δ₀ > 0, ∃ δ > 0, δ ≤ δ₀ ∧
      ∃ C ≥ 0, ∃ η > 0, C*η ≤ e₀ ∧ ∃ s > 0, s ≤ 1 ∧ ∃ D > 0, ∃ g > 0,
      ∀ γ : ℝ, 0 < γ → γ ≤ g → M.bulk γ ≤ 0 ∧
        ∃ p : ℝ, |p| + |M.bulk γ-M.μ| ≤ k ∧ ∃ e ∈ Icc 0 e₀,
          ∃ m ≤ e₀, ∃ b ≤ e₀, ∀ n : ℕ, 1 ≤ n → ∀ R : ℝ, 0 < R →
            ∀ ψ : Sector M.gas n, ∀ hp : M.gas.normalized {x | ∀ j, |x j| < R} ψ,
              Nonempty (Translated hp γ δ ε N c a c₀ k p e C η m b s D t
                (γ^d * (M.gas.energy (M.gas.potential M.α γ) ψ -
                  M.bulk γ * n) / δ^d))
end Published
end RoundDrops

namespace RoundDrops
variable {d : ℕ} {B : Type} {δ : ℝ} {M : Model d}
namespace Chart
variable (C : Chart d B)
def touches (δ : ℝ) (i j : B) := C.nearby δ 2 j (corner δ (C.loc i))
end Chart
structure BathGrid (M : Model d) (δ : ℝ) where
  hd : 0 < δ
  B : Type
  [finite : Fintype B]
  [dec : DecidableEq B]
  chart : Chart d B
  K : B → B → ℝ
  pos : ∀ i j, 0 ≤ K i j
  symm : ∀ i j, K i j = K j i
  rows : ∀ i, ∑ j, K i j = M.α
  periodic : periodicAverage M δ chart.loc K (δ*(16*chart.w+1)/2)
  range : ∀ i j, K i j ≠ 0 → chart.touches δ i j
attribute [instance] BathGrid.finite BathGrid.dec
end RoundDrops

namespace RoundDrops.BathGrid
variable {d : ℕ} {M : Model d} {δ γ μ p t : ℝ} {G : BathGrid M δ}
def rawCount (d : ℕ) (γ δ : ℝ) (n : ℕ) := (n:ℝ)/(δ/γ)^d
def density (M : Model d) (γ δ : ℝ) (n : ℕ) :=
  M.collar γ δ * rawCount d γ δ n
/-- Observable data for the application to ground states. Labels are allowed.
The grand-canonical contribution per block volume is invariant. -/
structure Bath (G : BathGrid M δ) (γ μ p t : ℝ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  [finite : Finite Ω]
  [singleton : MeasurableSingletonClass Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  N : G.B → Ω → ℕ
  meas : ∀ i, Measurable (N i)
  packed : ∀ i ω, density M γ δ (N i ω) ∈ Icc 0 (closePacking d)
  kinetic : G.B → ℝ
  Φ : G.B → G.B → ℝ
  J : G.B → G.B → ℝ
  repulsive : ∀ i j, 0 ≤ Φ i j
  shortSymm : ∀ i j, Φ i j = Φ j i
  symm : ∀ i j, J i j = J j i
  range : ∀ i j, J i j ≠ 0 → G.chart.touches δ i j
  invariant : ∀ i k,
    kinetic i - μ*(∫ ω, rawCount d γ δ (N i ω) ∂P) + (∑ j, (Φ i j - J i j)/2) =
    kinetic k - μ*(∫ ω, rawCount d γ δ (N k ω) ∂P) + (∑ j, (Φ k j - J k j)/2)
  minimum : (∑ i, (kinetic i - μ*(∫ ω, rawCount d γ δ (N i ω) ∂P) +
    (∑ j, (Φ i j - J i j)/2))) = Fintype.card G.B * (-p)
  β : G.B → G.B → ℝ
  nonneg : ∀ i j, 0 ≤ β i j
  small : ∀ i, ∑ j, β i j ≤ t
  pairs : ∀ i j, |J i j - G.K i j *
    (∫ ω, density M γ δ (N i ω)*density M γ δ (N j ω) ∂P)| ≤ β i j
attribute [instance] Bath.space Bath.finite Bath.singleton Bath.prob
namespace Bath
variable (W : G.Bath γ μ p t)
def n (i : G.B) (ω : W.Ω) := density M γ δ (W.N i ω)
def raw (i : G.B) (ω : W.Ω) := rawCount d γ δ (W.N i ω)
def localCost (i : G.B) := W.kinetic i - μ * ∫ ω, W.raw i ω ∂W.P
def cost (A : Finset G.B) :=
  ∑ i, if i ∈ A then W.localCost i +
    ∑ j, if j ∈ A then (W.Φ i j - W.J i j)/2 else 0 else 0
end Bath
end RoundDrops.BathGrid

namespace RoundDrops
variable {d : ℕ} {M : Model d} {δ γ μ q t : ℝ}
namespace Published
/-- Data at positive limiting pressure. The comparison and variance
estimates require activation. The upper bound on θ holds at every index. -/
structure Baths (M : Model d) (δ γ μ q t : ℝ) where
  G : ℕ → BathGrid M δ
  growing : ∀ i, i ≤ (G i).chart.w
  p : ℕ → ℝ
  P : ℝ
  pos : 0 < P
  pressure : Tendsto p atTop (𝓝 P)
  state : ∀ i, (G i).Bath γ μ (p i) t
  u : ℕ → ℝ
  θ : ℕ → ℝ
  frac : ∀ i, u i ∈ Icc 0 1
  cap : ∀ i, θ i ≤ 1
  relative : ∀ i, -p i ≥ -t*u i
  r : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ r i
  decay : Tendsto r atTop (𝓝 0)
  wallPrice : ℝ
  positivePrice : 0 < wallPrice
  wallFraction : ℕ → ℝ
  nonnegWall : ∀ i, 0 ≤ wallFraction i
  compare : ∀ i, 0 < u i → -p i ≤ 0 →
    wallPrice/4*wallFraction i - r i*u i ≤ -p i + θ i*p i
  variance : ∀ i, 0 < u i → -p i ≤ 0 → ∀ j : (G i).B, ∃ A : Set (state i).Ω,
    MeasurableSet A ∧ (state i).P.real A = θ i ∧
      (∫ ω in A, ((state i).n j ω-M.ρ)^2 ∂(state i).P) ≤ q/2 * θ i
end Published
end RoundDrops

namespace RoundDrops.BathGrid
variable {d : ℕ} {M : Model d} {γ δ : ℝ} (G : BathGrid M δ)
def block (γ : ℝ) (i : G.B) := tile (δ/γ) (G.chart.loc i)
def clearedRegion (γ : ℝ) (A : Finset G.B) : Set (Pt d) :=
  {x | (∃ i ∈ A, x ∈ G.block γ i) ∧
    ∀ y, (∀ i ∈ A, y ∉ G.block γ i) → M.gas.r ≤ eucl (x-y)}
end RoundDrops.BathGrid

namespace RoundDrops
variable {d : ℕ} {M : Model d}
namespace Model
def costs (M : Model d) (l : ℝ) (n : ℕ) : Set ℝ :=
  {e | ∃ ψ : Sector M.gas n, M.gas.normalized (cube d (l - M.gas.r)) ψ ∧
    e = M.gas.energy M.gas.φ ψ}
def infCost (M : Model d) (l : ℝ) (n : ℕ) := sInf (M.costs l n)
end Model
/-- Companion §1.1. Along sequences with side tending to infinity and
density converging below close packing, assume eventual feasibility
and convergence of the scaled Dirichlet infima. -/
def Published.CanonicalLimit (M : Model d) : Prop :=
  ∀ (l : ℕ → ℝ) (n : ℕ → ℕ), Tendsto l atTop atTop →
    ∀ x ∈ Ico 0 (closePacking d), Tendsto (fun i => (n i : ℝ)/(l i)^d) atTop (𝓝 x) →
      (∀ᶠ i in atTop, (M.costs (l i) (n i)).Nonempty) ∧
      Tendsto (fun i => M.infCost (l i) (n i)/(l i)^d) atTop (𝓝 (M.a x))
end RoundDrops

namespace RoundDrops.Strip
variable {d n : ℕ} {x : Position d n} {a l : ℝ}
def band (d : ℕ) (a l : ℝ) (n : ℕ) : Prop :=
  ∃ x : Position d n, separated x ∧ (∀ i k, x i k ∈ Icc 0 l) ∧
    ∀ i, ∃ j, x i j ≤ a ∨ l-a ≤ x i j
end RoundDrops.Strip

open RoundDrops.BathGrid
namespace RoundDrops
variable {d : ℕ} {M : Model d} {δ γ μ p t : ℝ} {G : BathGrid M δ}
namespace BathGrid.Bath
/-- Corridor data from companion Lemma 2.1. The auxiliary law recovers
the old outcome and records new counts. Additional labels are allowed. -/
structure Cleared (W : G.Bath γ μ p t) (A D : Finset G.B) (B : ℝ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  [finite : Finite Ω]
  [singleton : MeasurableSingletonClass Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  old : Ω → W.Ω
  law : P.map old = W.P
  N : G.B → Ω → ℕ
  keep : ∀ i ∈ A, ∀ ω, N i ω ≤ W.N i (old ω)
  unchanged : ∀ i ∈ A, i ∉ D → ∀ ω, N i ω = W.N i (old ω)
  strip : ∀ i ∈ A, i ∈ D → ∀ ω, Strip.band d (M.gas.r+1) (δ/γ) (W.N i (old ω) - N i ω)
  kineticChange : ℝ
  shortChange : ℝ
  attractionLost : ℝ
  cubes : G.B → ℕ
  centers : ∀ i ∈ D, Strip.band d (M.gas.r+3) (δ/γ) (cubes i)
  volume : G.B → ℝ
  cover : ∀ i ∈ D, volume i ≤ (2:ℝ)^d*cubes i
  kinetic : kineticChange ≤ B * (∑ i ∈ D, volume i)/(δ/γ)^d
  shortPairs : G.B → Ω → Measure (Pt d)
  separation : ∀ i ∈ A, ∀ ω, ∀ᵐ y ∂shortPairs i ω, 1 ≤ eucl y
  finiteShort : ∀ i ∈ A, ∀ ω, Integrable M.gas.φ (shortPairs i ω)
  shortEq : shortChange = -(∑ i ∈ A, ∫ ω,
    (∫ y, M.gas.φ y ∂shortPairs i ω)/(δ/γ)^d ∂P)
  debit : G.B → Ω → ℕ → ℝ
  perParticle : ∀ i ∈ A, ∀ ω, ∀ k < W.N i (old ω) - N i ω, debit i ω k ≤ B
  attractionEq : attractionLost = ∑ i ∈ A, ∫ ω,
    (∑ k ∈ Finset.range (W.N i (old ω) - N i ω), debit i ω k)/(δ/γ)^d ∂P
attribute [instance] Cleared.space Cleared.finite Cleared.singleton Cleared.prob
namespace Cleared
variable {W : G.Bath γ μ p t} {A D : Finset G.B} {B : ℝ} (Y : W.Cleared A D B)
def bare :=
  W.cost A + Y.kineticChange + Y.shortChange + Y.attractionLost +
    μ * (∑ i ∈ A, ∫ ω, W.raw i ω ∂W.P)
end Cleared
/-- An occupation law with almost surely realized sector energies and an array of
pair observables. Its bound uses the count moments as in companion (2.3). -/
structure Ensemble (W : G.Bath γ μ p t) where
  state : M.Occupation γ
  sites : Finset G.B
  region : Set (Pt d)
  law : Measure (G.B → ℕ)
  count : law.map (fun v => ∑ i, v i) = state.P
  J : G.B → G.B → ℝ
  symm : ∀ i j, J i j = J j i
  vacant : ∀ i ∉ sites, ∀ j, J i j = 0
  finitePairs : ∀ i j, Integrable (fun v => density M γ δ (v i)*density M γ δ (v j)) law
  pair : ∀ i j, |J i j - G.K i j *
    (∫ v, density M γ δ (v i)*density M γ δ (v j) ∂law)| ≤ W.β i j
namespace Ensemble
variable {W : G.Bath γ μ p t} (X : Ensemble W)
def free := (∫ k, X.state.value k ∂X.state.P) / (δ/γ)^d + ∑ i, ∑ j, X.J i j/2
/-- Binary product rule on separated recorded regions. One fixed-number wave
updates one count. Old coordinates and the old J entries are preserved. -/
def Binary (F : Ensemble W → Prop) : Prop :=
  ∀ X, F X → ∀ i ∉ X.sites, G.chart.inner i → ∀ V ⊆ G.block γ i,
    (∀ x ∈ X.region, ∀ y ∈ V, 1 ≤ eucl (x-y) ∧ M.gas.φ (x-y) = 0) →
    ∀ n, ∀ ψ : Sector M.gas n, M.gas.normalized V ψ →
    ∃ Z, F Z ∧ Z.sites = insert i X.sites ∧ Z.region = X.region ∪ V ∧
      Z.law = X.law.map (fun v => Function.update v i n) ∧
      Z.free = X.free + M.gas.energy M.gas.φ ψ / (δ/γ)^d ∧
      ∀ j, j ≠ i → ∀ k, k ≠ i → Z.J j k = X.J j k
end Ensemble
end BathGrid.Bath
namespace Published
/-- A family of observable records satisfying the binary product rule
and the restriction and corridor conditions of companion Section 2.
D can overcount the boundary. B bounds each attraction debit from above. -/
def FockOperations (W : G.Bath γ μ p t) (B : ℝ) : Prop :=
  ∃ F : Bath.Ensemble W → Prop, Bath.Ensemble.Binary F ∧
    ∀ A D : Finset G.B, (∀ i ∈ A, G.chart.inner i) →
      (∀ i ∈ A, ∀ j ∉ A, G.chart.touches δ i j → i ∈ D) →
      ∃ (Y : W.Cleared A D B) (X : Bath.Ensemble W), F X ∧
        X.sites = A ∧ X.region = G.clearedRegion γ A ∧
        X.law = Y.P.map (fun ω i => if i ∈ A then Y.N i ω else 0) ∧
        (∫ k, X.state.value k ∂X.state.P) / (δ/γ)^d = Y.bare
/-- Positive-pressure input from companion Theorem 1.3 and Sections 2 and 7.
When the variance clause applies, each block has an event of probability θ
on which the integral of (n − ρ)² is at most (t²/2) θ. -/
def GroundProjections (M : Model d) : Prop :=
  ∃ B ≥ 0, ∀ t > 0, ∀ δ₀ > 0, ∃ δ > 0, δ ≤ δ₀ ∧ ∃ g > 0, ∃ u > 0,
    ∀ γ : ℝ, 0 < γ → γ ≤ g → ∀ x : ℝ, 0 < x → x ≤ u →
      M.bulk γ+x ≤ 0 ∧ |M.bulk γ+x-M.μ| ≤ t ∧
      ∃ X : Baths M δ γ (M.bulk γ+x) (t^2) t, ∀ i, FockOperations (X.state i) B
end Published
end RoundDrops

open RoundDrops.Published
namespace RoundDrops.Model
variable {d : ℕ} {M : Model d}
/-- Theorem 1.1 given the model conditions, profile, cube limit, quantitative Wulff,
coarse, dilute, translated partition, canonical and ground projection inputs. For
each ε > 0 there are γ₀,V₀ > 0 giving both bounds for 0 < γ ≤ γ₀ and γᵈN ≥ V₀. -/
theorem theorem_1_1 (model : M.Conditions)
    (profiles : ProfileTheorems d) (compact : CubeLimit d) (wulff : QuantitativeWulff d)
    (coarse : Coarse M) (dilute : Dilute M) (partition : TranslatedPartition M)
    (canonical : CanonicalLimit M) (ground : GroundProjections M) : M.Surface := by sorry
/-- Theorem 1.2 given the inputs of Theorem 1.1. For each h,η > 0 choose ε,γ₀,V₀ > 0.
For 0 < γ ≤ γ₀ and γᵈN ≥ V₀ the shape estimate applies to states with convergent
mean energy at most E(N) + ε N^((d−1)/d)/γ. For radial attraction every drop
with V > 0 is a Euclidean ball. -/
theorem theorem_1_2 (model : M.Conditions)
    (profiles : ProfileTheorems d) (compact : CubeLimit d) (wulff : QuantitativeWulff d)
    (coarse : Coarse M) (dilute : Dilute M) (partition : TranslatedPartition M)
    (canonical : CanonicalLimit M) (ground : GroundProjections M) : M.Shape := by sorry
/-- Corollary 1.3 given the inputs of Theorem 1.1 and local Rellich compactness.
For 0 < η < 1/2, sufficiently small γ > 0 and sufficiently large γᵈN, every split
with both parts at least ηN has positive surface-scale cost. Some k in [(1−η)N,N]
has strict binding against all nontrivial splits and attained internal ground energy. -/
theorem corollary_1_3 (model : M.Conditions)
    (profiles : ProfileTheorems d) (compact : CubeLimit d) (wulff : QuantitativeWulff d)
    (coarse : Coarse M) (dilute : Dilute M) (partition : TranslatedPartition M)
    (canonical : CanonicalLimit M) (ground : GroundProjections M)
    (rellich : QuantumVDW.Published.Rellich) : M.Cluster := by sorry
end RoundDrops.Model
