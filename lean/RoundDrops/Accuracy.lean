-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Loading
public import RoundDrops.BoxLimits

/-!
# Choosing the range for a prescribed layer accuracy
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
noncomputable section
namespace RoundDrops.BathGrid

variable {d : ℕ} {M : Model d} {δ t gap : ℝ}

theorem choose_accuracy (hM : M.Conditions) (canonical : Published.CanonicalLimit M)
    (hd : 0 < δ) (ht : 0 < t) (hgap : 0 < gap) :
    ∃ g > 0, ∀ γ : ℝ, 0 < γ → γ ≤ g → ∀ μ : ℝ, μ ≤ 0 → |μ-M.μ| ≤ t →
      Accuracy M γ δ μ gap t := by
  have hd' : 0 < d := by have := M.gas.dim; omega
  have hl := Model.layer_uniform hM canonical (show M.ρ-gap < M.ρ by linarith) ht
  have hlim : Tendsto (fun l : ℝ => (l^d)⁻¹) atTop (𝓝 0) := by
    simpa only [Pi.inv_def, Real.rpow_natCast] using
      (tendsto_rpow_atTop (show (0:ℝ) < d by exact_mod_cast hd')).inv_tendsto_atTop
  obtain ⟨l,hl'⟩ := eventually_atTop.mp (hl.and (hlim.eventually (gt_mem_nhds ht)))
  obtain ⟨g,hg,hcol⟩ := Model.small_collar M (lt_min ht (by norm_num : (0:ℝ) < 1/2)) hd
  let D := max (Strip.factor d (M.gas.r+1)) ((2:ℝ)^d*Strip.factor d (M.gas.r+3))
  let L := max (max 1 l) (D/t)
  have hL : max 1 l ≤ L := le_max_left _ _
  have hL' : 0 < L := one_pos.trans_le ((le_max_left _ _).trans hL)
  refine ⟨min g (δ/L), lt_min hg (div_pos hd hL'), ?_⟩
  intro γ hγ hγ' μ hμ hμ'
  obtain ⟨hs,hm⟩ := le_min_iff.mp hγ'
  have he := (le_div_iff₀ hL').mp hm
  have hroom : L ≤ δ/γ := (le_div_iff₀ hγ).mpr ((mul_comm _ _).trans_le he)
  have h₀ := hL.trans hroom
  have hstrip := (div_le_iff₀ ht).mp ((le_max_right _ _).trans hroom)
  obtain ⟨hc,hn⟩ := hl' (δ/γ) ((le_max_right _ _).trans h₀)
  have hcollar := hcol γ hγ hs
  refine ⟨hγ,ht,?_,?_,hn.le,(le_max_left _ _).trans h₀,(le_max_left _ _).trans (hstrip.trans_eq (mul_comm _ _)),
    (le_max_right _ _).trans (hstrip.trans_eq (mul_comm _ _)),hμ,hμ',hc⟩
  · linarith [min_le_left t (1/2)]
  · linarith [min_le_right t (1/2)]

theorem select_tolerance {a b D E : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ t > 0, D*t ≤ a ∧ E*t ≤ b := by
  have hD : D * (0:ℝ) < a := by simpa
  have hE : E * (0:ℝ) < b := by simpa
  have hd : Tendsto (fun t => D*t) (𝓝[>] (0:ℝ)) (𝓝 (D*0)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  have he : Tendsto (fun t => E*t) (𝓝[>] (0:ℝ)) (𝓝 (E*0)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  have h₀ : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hd',he'⟩ := (h₀.and
    ((hd.eventually (gt_mem_nhds hD)).and (he.eventually (gt_mem_nhds hE)))).exists
  exact ⟨t,ht,hd'.le,he'.le⟩

end RoundDrops.BathGrid
