-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.Bath

/-!
# Canonical blocks with a density gap

The companion paper states the Dirichlet thermodynamic limit along
all sequences of counts and side lengths. Use it along converging
subsequences of the target density. This gives uniformity without an
assumption on the rate of convergence.
-/

@[expose] public section
open QuantumVDW MeasureTheory Filter Set Topology
noncomputable section
namespace RoundDrops

variable {d : ℕ} {M : Model d}

namespace Model

/-- Select a realized cost within one energy unit of the infimum.
Only used when the cube admits a normalized wave. -/
def canonical (M : Model d) (l : ℝ) (n : ℕ) : ℝ :=
  Classical.epsilon fun e => e ∈ M.costs l n ∧ e < M.infCost l n + 1

def fits (M : Model d) (l : ℝ) (n : ℕ) : Prop :=
  ∃ ψ : Sector M.gas n, M.gas.normalized (cube d (l - M.gas.r)) ψ ∧
    M.canonical l n = M.gas.energy M.gas.φ ψ

theorem approximate {l : ℝ} {n : ℕ} (h : (M.costs l n).Nonempty) :
    M.fits l n ∧ M.canonical l n < M.infCost l n + 1 := by
  obtain ⟨e,he,hle⟩ := exists_lt_of_csInf_lt h
    (show sInf (M.costs l n) < M.infCost l n + 1 by unfold infCost; linarith)
  exact Classical.epsilon_spec (p := fun x => x ∈ M.costs l n ∧ x < M.infCost l n + 1)
    ⟨e,he,hle⟩

end Model

namespace Model
open Published

theorem rounded {x l : ℝ} (hx : 0 ≤ x) (hl : 0 < l) :
    (⌊x*l^d⌋₊ : ℝ)/l^d ≤ x ∧ x - (l^d)⁻¹ ≤ (⌊x*l^d⌋₊ : ℝ)/l^d := by
  have h := pow_pos hl d
  constructor
  · exact (div_le_iff₀ h).mpr (Nat.floor_le (mul_nonneg hx h.le))
  rw [le_div_iff₀ h, sub_mul, inv_mul_cancel₀ h.ne']
  linarith [Nat.lt_floor_add_one (x*l^d)]

theorem rounded_limit {l z : ℕ → ℝ} {x : ℝ} (hd : 0 < d)
    (hl : Tendsto l atTop atTop) (hz : Tendsto z atTop (𝓝 x)) (hn : ∀ i, 0 ≤ z i) :
    Tendsto (fun i => (⌊z i*(l i)^d⌋₊:ℝ)/(l i)^d) atTop (𝓝 x) := by
  have h : Tendsto (fun i => ((l i)^d)⁻¹) atTop (𝓝 0) :=
    by simpa only [Function.comp_def, Real.rpow_natCast, Pi.inv_def] using
      ((tendsto_rpow_atTop (show (0:ℝ) < d by exact_mod_cast hd)).comp hl).inv_tendsto_atTop
  have hlim : Tendsto (fun i => z i - ((l i)^d)⁻¹) atTop (𝓝 x) := by simpa using hz.sub h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim hz ?_ ?_
  · filter_upwards [hl.eventually (eventually_gt_atTop 0)] with i hi using
      (rounded (d := d) (hn i) hi).2
  · filter_upwards [hl.eventually (eventually_gt_atTop 0)] with i hi using
      (rounded (d := d) (hn i) hi).1

theorem layer_uniform (hM : M.Conditions) (canonicalLimit : CanonicalLimit M)
    {a t : ℝ} (ha : a < M.ρ) (ht : 0 < t) :
    ∀ᶠ l : ℝ in atTop, ∀ x ∈ Icc 0 a, M.fits l ⌊x*l^d⌋₊ ∧
      M.canonical l ⌊x*l^d⌋₊ / l^d ≤ M.a x + t := by
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose l hl z hz bad using fun i : ℕ => h (i:ℝ)
  have htop : Tendsto l atTop atTop := tendsto_atTop_mono hl tendsto_natCast_atTop_atTop
  obtain ⟨x,hx,φ,hm,hφ⟩ := isCompact_Icc.tendsto_subseq hz
  have hd : 0 < d := by have := M.gas.dim; omega
  have hv := htop.comp hm.tendsto_atTop
  have hcount := rounded_limit hd hv hφ (fun i => (hz (φ i)).1)
  obtain ⟨fits', lim⟩ := canonicalLimit (l ∘ φ) _ hv x
    ⟨hx.1,hx.2.trans_lt (ha.trans_le hM.packed)⟩ hcount
  have hlim := (a_continuous hM x ⟨hx.1,hx.2.trans ha.le⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hφ, Eventually.of_forall fun i =>
      show (z ∘ φ) i ∈ Icc 0 M.ρ from ⟨(hz _).1,(hz _).2.trans ha.le⟩⟩)
  have hinv : Tendsto (fun i => ((l (φ i))^d)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast, Pi.inv_def] using
      ((tendsto_rpow_atTop (show (0:ℝ) < d by exact_mod_cast hd)).comp hv).inv_tendsto_atTop
  obtain ⟨i, hf,hl', hi⟩ := (fits'.and ((hv.eventually (eventually_gt_atTop 0)).and
    (((lim.add hinv).sub hlim).eventually
      (gt_mem_nhds (show M.a x + 0 - M.a x < t by linarith))))).exists
  simp only [Function.comp_apply] at hi hf hl'
  have hbad := bad (φ i) (approximate hf).1
  have hnear := div_lt_div_of_pos_right (approximate hf).2 (pow_pos hl' d)
  rw [add_div,one_div] at hnear
  linarith

end Model
end RoundDrops
