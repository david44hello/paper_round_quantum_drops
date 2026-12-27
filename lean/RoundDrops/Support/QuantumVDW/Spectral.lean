-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Cauchy
public import RoundDrops.Support.QuantumVDW.PhysicalLimit

/-!
# Binding below all dissociation thresholds
A direct compactness proof yields a normalized internal ground state for any strict split.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW
namespace Center

variable {d n : ℕ} {g : Gas d} {v : Pt d → ℝ} {R : ℝ}

lemma reverse_diff (χ ψ : Internal g n) (hv : IsShortForce v R)
    (hχ : Physical g χ) (hψ : Physical g ψ) :
    excess g v χ ≤ 2 * (excess g v ψ + excess g v (diff ψ χ)) := by
  have he : diff ψ (diff ψ χ) = χ := by
    have h1 : (diff ψ (diff ψ χ)).val = χ.val := by
      funext σ y
      rw [diff_val,diff_val,sub_sub_cancel]
    have h2 : (diff ψ (diff ψ χ)).grad = χ.grad := by
      funext σ i a y
      rw [diff_grad,diff_grad,sub_sub_cancel]
    exact Wave.mk.injEq _ _ _ _ _ _ _ _ _ _ |>.mpr ⟨h1,h2⟩
  simpa only [he] using excess_diff hv hψ (hψ.diff hχ)

theorem attain (hv : IsShortForce v R) (hs : StrictSplit (g.bottom v) (n+1))
    (rellich : Published.Rellich) :
    ∃ χ : Internal g n, g.internalUnit χ ∧ g.internalEnergy v χ = g.bottom v (n+1) := by
  obtain ⟨ψ,hp,he,hm,hk⟩ := global_cauchy hv hs rellich
  obtain ⟨χ,hf,hg⟩ := wave_limit ψ hm hk
  have hu := unit_limit hp hf
  have hχ := physical_of_unit hu
  have hd (k) := (physical_of_unit (hp k)).diff hχ
  have hdm : Tendsto (fun k => (diff (ψ k) χ).mass) atTop (𝓝 0) := by
    simpa only [diff_mass,dist_comm (value χ _)] using mass_limit hf
  have hdk : Tendsto (fun k => (diff (ψ k) χ).kinetic) atTop (𝓝 0) := by
    simpa only [diff_kin,dist_comm (gradient χ _ _ _)] using kinetic_limit hg
  obtain ⟨C,hC⟩ := excess_bounds g n hv
  have hde : Tendsto (fun k => excess g v (diff (ψ k) χ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => excess_nonneg hv (hd k)) (fun k => (hC _ (hd k)).2) ?_
    simpa only [mul_zero, add_zero] using
      (hdk.const_mul (g.K * (1 + (n:ℝ)))).add (hdm.const_mul C)
  have hh : Tendsto (fun k => 2 * (excess g v (ψ k) + excess g v (diff (ψ k) χ))) atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using (he.add hde).const_mul 2
  have hz : excess g v χ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hh
    (.of_forall fun k => reverse_diff χ (ψ k) hv hχ (physical_of_unit (hp k)))
  rw [excess, hu.1,mul_one] at hz
  exact ⟨χ,hu,le_antisymm (sub_nonpos.mp hz) (internal_min hv hu)⟩

theorem bound_cluster (hv : IsShortForce v R) (hs : StrictSplit (g.bottom v) (n+1))
    (rellich : Published.Rellich) : g.boundCluster v (n+1) := by
  obtain ⟨χ,hu,he⟩ := attain hv hs rellich
  exact ⟨n,rfl,χ,hu,he,fun _ => internal_min hv⟩

end Center

/-- The bound-state conclusion in companion Theorem 1.4 under the strict splitting
inequality. The only outside input is local compactness. -/
theorem spectral_binding {d : ℕ} (g : Gas d) (α : ℝ) (rellich : Published.Rellich) :
    SpectralBinding g α := by
  intro γ hγ n hn hs
  obtain ⟨R,hv⟩ := g.finite_potential α hγ
  cases n with
  | zero => omega
  | succ n => exact Center.bound_cluster hv hs rellich

end QuantumVDW
