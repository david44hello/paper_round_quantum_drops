-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Excess

/-!
# Compactness at a strict binding gap
A single bounded cube suffices for the Rellich step by applying the gap to differences.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Center
variable {d n m : ℕ} {g : Gas d} {v : Pt d → ℝ} {R : ℝ}

def apart (ψ : ℕ → Wave d n m) (p : ℕ × ℕ) := diff (ψ p.1) (ψ p.2)

lemma small_difference (hv : IsShortForce v R) {ψ : ℕ → Internal g n}
    (hp : ∀ k, Physical g (ψ k)) (he : Tendsto (fun k => excess g v (ψ k)) atTop (𝓝 0)) :
    Tendsto (fun p => excess g v (apart ψ p)) atTop (𝓝 0) := by
  have h1 : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have h2 : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  refine squeeze_zero (fun p => excess_nonneg hv ((hp p.1).diff (hp p.2)))
    (fun p => excess_diff hv (hp p.1) (hp p.2)) ?_
  simpa only [add_zero,mul_zero,Function.comp_def] using
    (((he.comp h1).add (he.comp h2)).const_mul 2)

theorem global_cauchy (hv : IsShortForce v R) (hs : StrictSplit (g.bottom v) (n+1))
    (rellich : Published.Rellich) :
    ∃ ψ : ℕ → Internal g n, (∀ k, g.internalUnit (ψ k)) ∧
      Tendsto (fun k => excess g v (ψ k)) atTop (𝓝 0) ∧
      Tendsto (fun p => (apart ψ p).mass) atTop (𝓝 0) ∧
      Tendsto (fun p => (apart ψ p).kinetic) atTop (𝓝 0) := by
  obtain ⟨ξ,hξ,hb,he⟩ := minimizing_seq g n hv
  obtain ⟨L,hL,δ,hδ,hgap⟩ := local_gap hv hs
  obtain ⟨φ,hφ,hc⟩ := rellich _ _ _ ξ hb L hL
  let ψ := ξ ∘ φ
  have hp (k) : Physical g (ψ k) := physical_of_unit (hξ _)
  have hd (p) : Physical g (apart ψ p) := (hp _).diff (hp _)
  have hmin : Tendsto (fun k => excess g v (ψ k)) atTop (𝓝 0) := he.comp hφ.tendsto_atTop
  have hde := small_difference hv hp hmin
  have hball : Tendsto (fun p => ballMass L (apart ψ p)) atTop (𝓝 0) := by
    simpa only [ballMass, apart, diff_val, ψ, Function.comp_apply] using hc
  have hm : Tendsto (fun p => (apart ψ p).mass) atTop (𝓝 0) := by
    refine squeeze_zero (fun p => Localization.mass_nonneg _)
      (fun p => (le_div_iff₀' hδ).mpr (hgap _ (hd p))) ?_
    simpa only [mul_zero,add_zero,zero_div] using
      (hde.add (hball.const_mul (2*δ))).div_const δ
  obtain ⟨C,hC⟩ := excess_bounds g n hv
  refine ⟨ψ,fun k => hξ _,hmin,hm,?_⟩
  refine squeeze_zero (fun p => Packing.kinetic_nonneg _)
    (fun p => (le_div_iff₀' g.kinetic_pos).mpr (hC _ (hd p)).1) ?_
  simpa only [mul_zero,add_zero,zero_div] using (hde.add (hm.const_mul C)).div_const g.K

end QuantumVDW.Center
