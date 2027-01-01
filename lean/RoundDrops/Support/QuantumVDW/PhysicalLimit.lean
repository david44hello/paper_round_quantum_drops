-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.SobolevLimit

/-!
# Closedness of the hard core and the permutation symmetry
The relative permutation action preserves null sets by lifting to absolute positions.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Center
variable {d n m : ℕ} {g : Gas d}

theorem ae_relabel (π : Equiv.Perm (Fin (n+1))) {p : Position d n → Prop} (h : ∀ᵐ y, p y) :
    ∀ᵐ y, p (relative (anchored y ∘ π)) := by
  obtain ⟨q,hq⟩ := (ae_assemble (Tensor.ae_perm π (ae_relative h))).exists
  simpa only [relative_perm (assemble _ _),relative_assemble] using hq

lemma subseq (ψ : ℕ → Wave d n m) (χ : Wave d n m) (σ : Fin m)
    (h : Tendsto (fun k => value (ψ k) σ) atTop (𝓝 (value χ σ))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ y, Tendsto (fun k => (ψ (φ k)).val σ y) atTop (𝓝 (χ.val σ y)) := by
  obtain ⟨φ,hφ,hc⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  refine ⟨φ,hφ,?_⟩
  have he := ae_all_iff.mpr fun k => ((ψ (φ k)).square σ).coeFn_toLp
  filter_upwards [hc,he,(χ.square σ).coeFn_toLp] with y hy hy' hχ
  simp only [value,hy',hχ] at hy
  exact hy

lemma physical_limit {ψ : ℕ → Internal g n} {χ : Internal g n}
    (hp : ∀ k, Physical g (ψ k))
    (hf : ∀ σ, Tendsto (fun k => value (ψ k) σ) atTop (𝓝 (value χ σ))) :
    Physical g χ := by
  refine ⟨fun σ => ?_,fun π σ => ?_⟩
  · obtain ⟨φ,-,hφ⟩ := subseq ψ χ σ (hf σ)
    filter_upwards [hφ,ae_all_iff.mpr fun k => (hp k).1 σ] with y hy h hne
    by_contra hs
    have hz : ∀ k, (ψ (φ k)).val σ y = 0 := fun k => by
      by_contra hh
      exact hs (h (φ k) hh)
    exact hne (tendsto_nhds_unique (hy.congr hz) tendsto_const_nhds)
  · let i := spinIndex g (n+1) σ
    let j := spinIndex g (n+1) (σ ∘ π)
    obtain ⟨φ,hφ,hv⟩ := subseq ψ χ i (hf i)
    obtain ⟨θ,hθ,hu⟩ := subseq (ψ ∘ φ) χ j ((hf j).comp hφ.tendsto_atTop)
    filter_upwards [hv,ae_relabel π hu,ae_all_iff.mpr fun k => (hp k).2 π σ] with y hi hj he
    have h := (hi.comp hθ.tendsto_atTop).const_mul (g.statistics.character π)
    exact tendsto_nhds_unique (hj.congr (fun k => he (φ (θ k)))) h

theorem unit_limit {ψ : ℕ → Internal g n} {χ : Internal g n}
    (hp : ∀ k, g.internalUnit (ψ k))
    (hf : ∀ σ, Tendsto (fun k => value (ψ k) σ) atTop (𝓝 (value χ σ))) :
    g.internalUnit χ := by
  apply unit_of_mass (physical_limit (fun k => physical_of_unit (hp k)) hf)
  have h : Tendsto (fun k => (ψ k).mass) atTop (𝓝 χ.mass) := by
    simp only [mass_eq]
    exact tendsto_finsetSum _ fun σ _ => (hf σ).norm.pow 2
  exact tendsto_nhds_unique (h.congr (fun k => (hp k).1)) tendsto_const_nhds

lemma mass_limit {ψ : ℕ → Wave d n m} {χ : Wave d n m}
    (hf : ∀ σ, Tendsto (fun k => value (ψ k) σ) atTop (𝓝 (value χ σ))) :
    Tendsto (fun k => (diff χ (ψ k)).mass) atTop (𝓝 0) := by
  simp only [diff_mass]
  have h (σ) : Tendsto (fun k => dist (value χ σ) (value (ψ k) σ) ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := value χ σ)).dist (hf σ)).pow 2
  simpa using tendsto_finsetSum Finset.univ (fun σ _ => h σ)

lemma kinetic_limit {ψ : ℕ → Wave d n m} {χ : Wave d n m}
    (hk : ∀ σ i a, Tendsto (fun k => gradient (ψ k) σ i a) atTop (𝓝 (gradient χ σ i a))) :
    Tendsto (fun k => (diff χ (ψ k)).kinetic) atTop (𝓝 0) := by
  simp only [diff_kin]
  have h (σ i a) : Tendsto (fun k =>
      dist (gradient χ σ i a) (gradient (ψ k) σ i a) ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := gradient χ σ i a)).dist (hk σ i a)).pow 2
  simpa using tendsto_finsetSum Finset.univ (fun σ _ => tendsto_finsetSum Finset.univ
    (fun i _ => tendsto_finsetSum Finset.univ fun a _ => h σ i a))

end QuantumVDW.Center
