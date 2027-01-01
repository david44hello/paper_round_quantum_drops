-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.GroundBounds
public import RoundDrops.Support.QuantumVDW.Scalar
public import RoundDrops.RegistryDefinitions
public import RoundDrops.Support.QuantumVDW.Relative

/-! # Large chemical potential and density below closest packing -/

@[expose] public section

open MeasureTheory Filter Set Topology
noncomputable section

namespace QuantumVDW
open Packing

variable {d : ℕ} {g : Gas d} {v : Pt d → ℝ} {B R : ℝ}

def StrictTrials (g : Gas d) : Prop :=
  ∀ L > 0, ∀ n : ℕ, ∀ x : Position d n,
    (∀ i, x i ∈ cube d L) → (∀ i j, i ≠ j → 1 < eucl (x i - x j)) →
    ∃ ψ : Sector g n, g.normalized (cube d L) ψ

lemma stretch_norm {c : ℝ} (hc : 0 ≤ c) (x : Pt d) : eucl (c • x) = c * eucl x := by
  simp only [eucl_eq_norm]
  have := norm_smul c (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))
  rw [Real.norm_of_nonneg hc] at this
  exact this

/-- The extra unit of side length lets us make all hard-core inequalities strict. -/
theorem packing_trial (trials : StrictTrials g) {L : ℝ} (hL : 0 < L) :
    ∃ ψ : Sector g (packingCount d L), g.normalized (cube d (L+1)) ψ := by
  obtain ⟨x, hsep, hcube⟩ := packingCount_attained d L
  let c := (L+1) / L
  have hc : 1 < c := by unfold c; rw [lt_div_iff₀ hL]; linarith
  have hc0 := zero_lt_one.trans hc
  refine trials (L+1) (by positivity) _ (fun i => c • x i) ?_ ?_
  · intro i j _
    obtain ⟨ha, hb⟩ := hcube i j (mem_univ _)
    change c * x i j ∈ Ioo 0 (L+1)
    have h : c * L = L+1 := div_mul_cancel₀ _ hL.ne'
    exact ⟨mul_pos hc0 ha, (mul_lt_mul_of_pos_left hb hc0).trans_eq h⟩
  · intro i j hij
    rw [← smul_sub, stretch_norm hc0.le]
    exact hc.trans_le (le_mul_of_one_le_right hc0.le (hsep i j hij))

theorem packing_ratio (d : ℕ) (a : ℝ) :
    Tendsto (fun L : ℝ => (packingCount d L : ℝ) / (L+a)^d) atTop (𝓝 (closePacking d)) := by
  have h : Tendsto (fun L : ℝ => 1 + a / L) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have h' := (tendsto_closePacking d).div (h.pow d) (by simp)
  rw [add_zero, one_pow, div_one] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have e : L + a = L * (1 + a / L) := by field_simp
  simp only [Pi.div_apply]
  rw [e, mul_pow, div_div]

theorem pressure_lower_ground (hv : FiniteRange v B R) (hR : 1 ≤ R) (hT : g.T = 0)
    (copies : CubeCopies g v R) (trials : StrictTrials g) {ρ : ℝ} (hρ : ρ < closePacking d) :
    ∃ ρ' > ρ, ∃ c : ℝ, ∀ μ : ℝ, μ * ρ' - c ≤ g.pressure v μ := by
  obtain ⟨L, h1, hL⟩ := (((packing_ratio d (1+R)).eventually_const_lt hρ).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨ψ, hψ⟩ := packing_trial trials hL
  have hr := zero_le_one.trans hR
  refine ⟨_, h1, g.energy v ψ / (L+(1+R))^d, fun μ => ?_⟩
  have h := cube_trial_bound hT hr (stable_cubes hv hR g) copies μ (by positivity) hψ
  rw [← mul_div_assoc, ← sub_div, div_le_iff₀ (by positivity : 0 < (L+(1+R))^d)]
  rwa [← add_assoc]

theorem ground_admissible (hv : FiniteRange v B R) (hR : 1 ≤ R) (hT : g.T = 0)
    (copies : CubeCopies g v R) (trials : StrictTrials g) :
    Admissible (dual (g.pressure v)) (closePacking d) := by
  have hr := zero_le_one.trans hR
  have reg := (ground_regular hT hr (stable_cubes hv hR g) copies).1
  refine dual_admissible (closePacking_pos d) reg.nonneg reg.mono ?_ ?_
    (fun _ => pressure_lower_ground hv hR hT copies trials)
  · intro ε hε
    refine ⟨-siteBound d B R, (ground_upper hv hR hT copies _).trans_lt ?_⟩
    simpa using hε
  · refine ⟨siteBound d B R * closePacking d, fun μ hμ => (ground_upper hv hR hT copies μ).trans ?_⟩
    rw [max_eq_left (add_nonneg hμ (siteBound_nonneg _ _ _)), add_mul]

end QuantumVDW
