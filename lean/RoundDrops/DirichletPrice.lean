-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions

public import RoundDrops.Pricing

/-!
# Reference energy from replication of Dirichlet states

The thinning operation supplies the count distribution and the mean
cost of its normalized components. We prove the lower bound in terms
of the thermodynamic reference energy using copies in separated cubes.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

theorem reference_trial (hM : M.Conditions) {l : ℝ} (hl : 0 < l)
    {n : ℕ} {ψ : Sector M.gas n} (hp : M.gas.normalized (cube d l) ψ)
    (hn : (n:ℝ)/(l+M.gas.r)^d ≤ M.ρ) :
    M.a (n/(l+M.gas.r)^d) ≤ M.gas.energy M.gas.φ ψ/l^d := by
  have hr := zero_le_one.trans M.gas.short.one_le
  have hV : 0 < (l+M.gas.r)^d := by positivity
  have hnon := a_nonneg hM (n/(l+M.gas.r)^d)
  suffices h : M.a (n/(l+M.gas.r)^d) ≤ M.gas.energy M.gas.φ ψ/(l+M.gas.r)^d by
    rw [le_div_iff₀ (pow_pos hl d)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le
      (le_add_of_nonneg_right hr) d) hnon).trans ((le_div_iff₀ hV).mp h)
  rw [← EReal.coe_le_coe_iff, a_eq hM ⟨by positivity,hn⟩, Gas.reference, dual]
  apply iSup_le
  intro μ
  rw [EReal.coe_le_coe_iff,← mul_div_assoc]
  obtain ⟨B,hB⟩ := M.gas.short.finiteRange
  have h := cube_trial_bound hM.ground hr (stable_cubes hB M.gas.short.one_le M.gas)
    (Tiling.cube_copies hr (join_waves M.gas M.gas.short)) μ hl hp
  rw [sub_le_iff_le_add,div_le_iff₀ hV,add_mul,div_mul_cancel₀ _ hV.ne']
  linarith

theorem from_thinned (hM : M.Conditions) {n e k r : ℝ}
    (hn : n ∈ Icc 0 M.ρ) (thin : M.Thinned n e k)
    (close : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (f : Ω → ℝ), (∀ᵐ ω ∂P, f ω ∈ Icc 0 n ∧ n - f ω ≤ k) →
      Integrable (fun ω => M.a (f ω)) P → M.a n - r ≤ ∫ ω, M.a (f ω) ∂P) :
    M.a n - r ≤ e+k := by
  obtain ⟨l,hl,P,hP,m,u,hi,hm,hψ⟩ := thin
  let f := fun i => (m i:ℝ)/(l+M.gas.r)^d
  have hle : ∀ᵐ i ∂P, M.a (f i) ≤ u i := by
    filter_upwards [hψ] with i h
    obtain ⟨hr,ψ,hp,eq⟩ := h
    rw [eq]
    exact reference_trial hM hl hp (hr.2.trans hn.2)
  have hdev : ∀ᵐ i ∂P, f i ∈ Icc 0 n ∧ n - f i ≤ k := by
    have hr := zero_le_one.trans M.gas.short.one_le
    filter_upwards [hψ] with i h
    refine ⟨⟨by unfold f; positivity,h.1.2⟩,?_⟩
    unfold f
    linarith [h.1.1]
  have hint : Integrable (fun i => M.a (f i)) P := by
    refine hi.mono' (measurable_of_countable _).aestronglyMeasurable ?_
    filter_upwards [hle] with i h
    rwa [Real.norm_of_nonneg (a_nonneg hM _)]
  exact (close P f hdev hint).trans ((integral_mono_ae hint hi hle).trans hm)

end RoundDrops.Model
