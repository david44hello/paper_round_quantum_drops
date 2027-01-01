-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.WallSum
public import RoundDrops.LargeBox

/-!
# The comparison for one measured torus

Match the normalized Hamiltonian with the filled-density comparison.
The two second moments are taken on different sets, whose expected
sizes need not agree.
-/

@[expose] public section
open MeasureTheory QuantumVDW RoundDrops.Cut RoundDrops.Published
noncomputable section
namespace RoundDrops.Model.Reading

variable {d n : ℕ} {M : Model d} {ψ : Sector M.gas n} {γ δ R : ℝ}
variable {hp : M.gas.normalized {x | ∀ j, |x j| < R} ψ}
variable {T : Reading hp γ δ} {ε N c c₀ C η m b U E pL tail p r e S t L : ℝ}

theorem denseCount_nn (T : Reading hp γ δ) : 0 ≤ T.denseCount := by
  unfold denseCount mean weights
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg measureReal_nonneg (Nat.cast_nonneg _)

theorem split_measured (W : WallBounds T ε c c₀ C η m b U E pL tail)
    (sym : ∀ i j l, (T.X i).J j l = (T.X i).J l j) :
    mean T.weights (fun i => (T.X i).coreCost (W.Φ i) T.K M.ρ) +
      mean T.weights (fun i => (T.X i).raw T.K M.ρ) - m*T.wallCount ≤ E := by
  have h := Blocks.mean_split T.weights (fun _ => measureReal_nonneg) T.X W.Φ
    M.ρ W.repulsive sym T.symm
  exact sub_le_iff_le_add.mpr (h.trans W.measurement)

def account (hM : M.Conditions) (hR : 0 < R) (hg : 0 < γ) (hw : T.wide)
    (W : WallBounds T ε c c₀ C η m b U E pL tail)
    (sym : ∀ i j l, (T.X i).J j l = (T.X i).J l j)
    (hc : 0 ≤ c) (hr : 0 ≤ r) (he : 0 ≤ e) (hC : 0 ≤ C) (hu : 0 ≤ U)
    (scale : δ^d*E = S) (small : C*(1/2+ε/4)*η + (r+e+m) + b ≤ ε/4*c₀)
    (est : ∀ i, 0 < T.weights i → (T.X i).Estimates M T.K ε c N p r e) :
    (T.record hM hR hg hw).Account ε S where
  c := c
  N := N
  p := p
  r := r
  e := e
  C := C
  c₀ := c₀
  η := η
  f := W.f
  core := mean T.weights (fun i => (T.X i).coreCost (W.Φ i) T.K M.ρ)
  E := E
  pressure := T.denseCount*pL
  measurement := m
  boundary := b
  tail := tail
  U := U
  hc := hc
  hr := hr
  he := he
  hC := hC
  U_nn := hu
  nn := T.nn hg
  localBounds := est
  scale := scale
  measured := split_measured W sym
  cheap := W.cheap
  deep := W.price hg hc
  falseCount := W.falseLabels
  glue := W.gluing
  small := small

theorem record_density (hM : M.Conditions) (hR : 0 < R) (hg : 0 < γ) (hw : T.wide)
    (A : (T.record hM hR hg hw).Account ε S)
    {z : ℝ} (hz : 1-z ≤ M.collar γ δ) (mass : δ^d * A.U ≤ L * (γ^d*n))
    (stats : DenseMoments T A.U (t^2)) :
    A.Density z t L := by
  refine ⟨T.collared_mass hg hz, ?_, mass, stats.thin, ?_⟩
  · change mean T.weights (fun i => ((T.X i).A.card:ℝ) + (T.Z i).card) ≤ 3*A.U
    simp only [mean, mul_add, Finset.sum_add_distrib]
    change T.denseCount + T.highCount ≤ 3*A.U
    linarith [stats.dense, stats.high]
  · change mean T.weights (fun i => (∑ j, layer (T.X i).A M.ρ (T.X i).n j) +
      ∑ j, layer (T.Z i) M.ρ (T.X i).n j) ≤ 3*t^2*A.U
    simp only [mean, mul_add, Finset.sum_add_distrib]
    change T.denseVariance + T.highVariance ≤ 3*t^2*A.U
    linarith [stats.momentA, stats.momentZ, mul_le_mul_of_nonneg_left stats.dense (sq_nonneg t)]

theorem charge_small (hε : ε ≤ 1/8) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hη' : C*η ≤ r) (he : e ≤ r) (hm : m ≤ r) (hb : b ≤ r) (hr : 20*r ≤ ε*c₀) :
    C*(1/2+ε/4)*η + (r+e+m) + b ≤ ε/4*c₀ := by
  have h := mul_le_mul_of_nonneg_right (show 1/2+ε/4 ≤ 1 by linarith)
    (mul_nonneg hC hη)
  linarith

end RoundDrops.Model.Reading
