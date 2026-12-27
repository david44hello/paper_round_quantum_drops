-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Measurements

/-!
# Passage from finite translated configurations to one useful box

All scalar units are specified in terms of the cell volume q in the
interaction coordinates. For example, S is the total excess multiplied
by γ^d and E is the excess per physical block volume.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW RoundDrops.Cut
noncomputable section
namespace RoundDrops.Model

variable {d n : ℕ} {M : Model d} {ψ : Sector M.gas n} {γ δ : ℝ}

namespace Measurement

variable {G : M.GridLaw ψ γ δ} (T : Measurement G)

def active := mean T.w (fun i => ((T.X i).G.card:ℝ))
def paid (c : ℝ) := mean T.w (fun i => (T.X i).deepSum G.K M.ρ c)
def cutVariance := mean T.w (fun i => (T.X i).layerSum M.ρ)
def remainder := mean T.w (fun i => (T.X i).raw G.K M.ρ)

/-- Finite-volume estimates needed for a fixed partition law. The local
charge and smallness inequalities still require proofs for the chosen
state. They are kept separate from the published inputs. -/
structure Account (ε S : ℝ) where
  c : ℝ
  N : ℝ
  p : ℝ
  r : ℝ
  e : ℝ
  C : ℝ
  c₀ : ℝ
  η : ℝ
  f : ℝ
  core : ℝ
  E : ℝ
  pressure : ℝ
  measurement : ℝ
  boundary : ℝ
  tail : ℝ
  U : ℝ
  hc : 0 ≤ c
  hr : 0 ≤ r
  he : 0 ≤ e
  hC : 0 ≤ C
  U_nn : 0 ≤ U
  nn : ∀ i j, 0 ≤ (T.X i).n j
  localBounds : ∀ i, 0 < T.w i → (T.X i).Estimates M G.K ε c N p r e
  scale : G.Q.q * E = S
  measured : core + T.remainder - measurement*T.active ≤ E
  cheap : M.α*T.cutVariance ≤ ε*T.paid c + C*f
  deep : c₀*T.active - C*f ≤ T.paid c
  falseCount : f ≤ η*T.active + tail*U
  glue : -pressure ≤ core + boundary*T.active
  small : C*(1/2+ε/4)*η + (r+e+measurement) + boundary ≤ ε/4*c₀

variable {T} {ε S : ℝ}

def Account.loss (A : T.Account ε S) :=
  G.Q.q * (A.C*(1/2+ε/4)*A.tail*A.U)

theorem Account.lower (A : T.Account ε S) (hM : M.Conditions)
    (he : 0 < ε) (he' : ε ≤ 1/2) :
    (1-2*ε)*(∫ ω, G.cost ω ∂G.P) - A.loss ≤ S + G.Q.q*A.pressure := by
  have h := comparison hM G.symm G.nonneg G.rows he he' A.hc A.hr A.he
    T.w T.w_nn T.X A.localBounds A.hC
    (show T.active = _ from rfl) (show T.paid A.c = _ from rfl)
    (show T.cutVariance = _ from rfl) rfl A.measured A.cheap A.deep A.falseCount A.glue A.small
  rw [T.energy_mean.2]
  unfold loss
  linarith [A.scale, mul_le_mul_of_nonneg_left h G.Q.pos.le]

/-- The first and second moment estimates on the two dense sets,
together with the volume correction and the mass bound on active sites. -/
structure Account.Density (A : T.Account ε S) (b t L : ℝ) : Prop where
  mass : ∀ i, (1-b)*(γ^d*n) ≤ G.Q.q * ∑ j, (T.X i).n j
  count : mean T.w (fun i => ((T.X i).A.card:ℝ) + (T.Z i).card) ≤ 3*A.U
  volume : G.Q.q * A.U ≤ L * (γ^d*n)
  thinMean : mean T.w (fun i => thin (T.Z i) (T.X i).n) ≤ t^2*A.U
  variance : mean T.w (fun i => (∑ j, layer (T.X i).A M.ρ (T.X i).n j) +
        ∑ j, layer (T.Z i) M.ρ (T.X i).n j) ≤ 3*t^2*A.U

theorem Account.density_bound (A : T.Account ε S) (hM : M.Conditions)
    {b t L : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (den : A.Density b t L) :
    (∫ ω, G.mismatch ω ∂G.P) ≤ (b+7*t*L) * (γ^d*n) := by
  have h := T.mismatch_bound hM ht ht' A.U_nn A.nn
    den.mass den.count den.thinMean den.variance
  exact h.trans (by linarith [mul_le_mul_of_nonneg_left den.volume (by positivity : 0 ≤ 7*t)])

end Measurement

/-- Data still to construct on expanding tori for a fixed bounded wave. -/
structure Boxes (M : Model d) (ψ : Sector M.gas n) (γ δ ε S : ℝ) where
  G : ℕ → M.GridLaw ψ γ δ
  T : ∀ ν, Measurement (G ν)
  A : ∀ ν, (T ν).Account ε S
  pressure : Tendsto (fun ν => (G ν).Q.q * (A ν).pressure) atTop (𝓝 0)
  loss : Tendsto (fun ν => (A ν).loss) atTop (𝓝 0)

theorem Boxes.select {ε a b t L S : ℝ} (X : M.Boxes ψ γ δ ε S)
    (hM : M.Conditions) (hγ : 0 < γ) (hS : 0 < S)
    (he : 0 < ε) (he' : ε ≤ 1/8) (hea : 6*ε ≤ a) (ht : 0 < t) (ht' : t ≤ 1)
    (ha : b+7*t*L ≤ a/2) (den : ∀ᶠ ν in atTop, (X.A ν).Density b t L) :
    ∃ G : M.GridLaw ψ γ δ, Integrable G.cost G.P ∧ Integrable G.mismatch G.P ∧
      (∫ ω, G.cost ω ∂G.P) ≤ (1+a)*S ∧ (∫ ω, G.mismatch ω ∂G.P) ≤ a/2*(γ^d*n) := by
  have cmp : ∀ᶠ ν in atTop, (1-2*ε)*(∫ ω, (X.G ν).cost ω ∂(X.G ν).P) -
      (X.A ν).loss ≤ S + (X.G ν).Q.q * (X.A ν).pressure :=
    .of_forall fun ν => (X.A ν).lower hM he (by linarith)
  obtain ⟨ν, hv, hc⟩ := (den.and (remove_pressure he he' hS X.pressure X.loss cmp)).exists
  refine ⟨X.G ν, (X.T ν).energy_mean.1, (X.T ν).mismatch_mean.1, ?_, ?_⟩
  · exact hc.trans (mul_le_mul_of_nonneg_right (by linarith) hS.le)
  · exact ((X.A ν).density_bound hM ht ht' hv).trans
      (mul_le_mul_of_nonneg_right ha (by positivity))

end RoundDrops.Model
