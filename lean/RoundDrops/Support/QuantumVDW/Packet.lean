-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Direction

/-!
# Center of mass trial functions
A smooth function spread by dilation has arbitrarily small kinetic energy per unit mass.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
namespace QuantumVDW.Center
open Tensor

structure Packet (d : ℕ) where
  f : Pt d → ℝ
  smooth : ContDiff ℝ ∞ f
  support : HasCompactSupport f
  origin : f 0 = 1

namespace Packet
variable {d : ℕ}

def seed (d : ℕ) : Packet d := Classical.choice (by
  obtain ⟨F, -, hc, hf, -, h0⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
    (x := (0 : Pt d)) (s := univ) univ_mem
  exact ⟨⟨F,hf,hc,h0⟩⟩)

def spread (b : Packet d) {t : ℝ} (ht : 0 < t) : Packet d where
  f x := b.f (t • x)
  smooth := b.smooth.comp (contDiff_const_smul t)
  support := by
    refine HasCompactSupport.intro (b.support.isCompact.image (continuous_const_smul t⁻¹)) ?_
    intro x hx
    exact image_eq_zero_of_notMem_tsupport fun h =>
      hx ⟨t • x, h, inv_smul_smul₀ ht.ne' x⟩
  origin := by simp [b.origin]

def df (b : Packet d) (a : Fin d) (q : Pt d) : ℝ := fderiv ℝ b.f q (Pi.single a 1)
def mass (b : Packet d) : ℝ := ∫ q, b.f q ^ 2
def kin (b : Packet d) : ℝ := ∑ a, ∫ q, b.df a q ^ 2

lemma mass_pos (b : Packet d) : 0 < b.mass := by
  refine (b.smooth.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (x := 0) ?_ (fun _ => sq_nonneg _) (by simp [b.origin])
  exact b.support.comp_left (g := fun t : ℝ => t ^ 2) (by simp)

lemma mass_spread (b : Packet d) {t : ℝ} (ht : 0 < t) :
    (b.spread ht).mass = (t ^ Module.finrank ℝ (Pt d))⁻¹ * b.mass :=
  Measure.integral_comp_smul_of_nonneg volume (fun q => b.f q ^ 2) t (hR := ht.le)

lemma df_spread (b : Packet d) {t : ℝ} (ht : 0 < t) (a : Fin d) (x : Pt d) :
    (b.spread ht).df a x = t * b.df a (t • x) := by
  have he : fderiv ℝ (b.spread ht).f x = t • fderiv ℝ b.f (t • x) := fderiv_comp_smul t
  rw [df,he]
  rfl

lemma kin_spread (b : Packet d) {t : ℝ} (ht : 0 < t) :
    (b.spread ht).kin = (t ^ Module.finrank ℝ (Pt d))⁻¹ * (t ^ 2 * b.kin) := by
  simp only [kin, df_spread, mul_pow, integral_const_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Measure.integral_comp_smul_of_nonneg volume (fun q => b.df a q ^ 2) t (hR := ht.le),
    smul_eq_mul,mul_left_comm]

theorem arbitrarily_slow (d : ℕ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Packet d, C * b.kin < ε * b.mass := by
  let b := seed d
  have h : Tendsto (fun t : ℝ => C * (t ^ 2 * b.kin)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Continuous (fun t : ℝ => C * (t ^ 2 * b.kin)) := by fun_prop
    simpa using (ht.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hlt⟩ := (pos.and
    (h.eventually (gt_mem_nhds (mul_pos hε b.mass_pos)))).exists
  refine ⟨b.spread ht, ?_⟩
  rw [mass_spread,kin_spread,mul_left_comm C,mul_left_comm ε]
  exact mul_lt_mul_of_pos_left hlt (by have : 0 < t := ht; positivity)

lemma square (b : Packet d) : MemLp (fun q => (b.f q : ℂ)) 2 volume :=
  (b.smooth.continuous.memLp_of_hasCompactSupport b.support).ofReal

lemma gradSquare (b : Packet d) (a : Fin d) :
    MemLp (fun q => (b.df a q : ℂ)) 2 volume :=
  ((continuous_dir b.smooth _).memLp_of_hasCompactSupport (compact_dir b.support _)).ofReal

lemma weak (b : Packet d) (a : Fin d) :
    IsWeak (fun q => (b.f q : ℂ)) (fun q => (b.df a q : ℂ)) (Pi.single a 1) := by
  intro u hu hc
  let w : Pt d := Pi.single a 1
  have h : (∫ q, b.df a q * u q) = -∫ q, b.f q * fderiv ℝ u q w := by
    symm
    rw [neg_eq_iff_eq_neg]
    change (∫ q, b.f q * fderiv ℝ u q w) = -∫ q, fderiv ℝ b.f q w * u q
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
      (fun x _ => b.smooth.differentiable (by simp) x) (fun x _ => hu.differentiable (by simp) x)
    · exact ((continuous_dir b.smooth w).mul hu.continuous).integrable_of_hasCompactSupport hc.mul_left
    · exact (b.smooth.continuous.mul (continuous_dir hu w)).integrable_of_hasCompactSupport b.support.mul_right
    · exact (b.smooth.continuous.mul hu.continuous).integrable_of_hasCompactSupport hc.mul_left
  simpa only [w, ← Complex.ofReal_mul, ← integral_complex_ofReal, Complex.ofReal_neg] using
    congrArg Complex.ofReal h

end Packet
end QuantumVDW.Center
