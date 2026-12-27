-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.WaveDiff

/-!
# A strong limit within the space of waves
Each weak derivative passes to the limit by the L² pairing with compactly supported tests.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace
noncomputable section
namespace QuantumVDW.Center
open Slice Tensor

variable {d n m : ℕ}

abbrev H (d n : ℕ) := Slice.Two (Position d n)

def value (ψ : Wave d n m) (σ : Fin m) : H d n := (ψ.square σ).toLp _
def gradient (ψ : Wave d n m) (σ : Fin m) (i : Fin n) (a : Fin d) : H d n :=
  (ψ.gradSquare σ i a).toLp _

lemma norm2 {f : Position d n → ℂ} (h : MemLp f 2 volume) :
    ‖h.toLp f‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with y hy
  rw [hy,real_inner_self_eq_norm_sq]

lemma dist2 {f k : Position d n → ℂ} (hf : MemLp f 2 volume) (hk : MemLp k 2 volume) :
    dist (hf.toLp _) (hk.toLp _) ^ 2 = ∫ y, ‖f y - k y‖ ^ 2 := by
  rw [dist_eq_norm, ← MemLp.toLp_sub, norm2]
  rfl

lemma mass_eq (ψ : Wave d n m) :
    ψ.mass = ∑ σ, ‖value ψ σ‖ ^ 2 := by simp only [Wave.mass,value,norm2]

lemma diff_mass (ψ χ : Wave d n m) :
    (diff ψ χ).mass = ∑ σ, dist (value ψ σ) (value χ σ) ^ 2 := by
  simp only [Wave.mass,diff_val,value,dist2]

lemma diff_kin (ψ χ : Wave d n m) :
    (diff ψ χ).kinetic = ∑ σ, ∑ i, ∑ a, dist (gradient ψ σ i a) (gradient χ σ i a) ^ 2 := by
  simp only [Wave.kinetic,diff_grad,gradient,dist2]

lemma cauchy_component {u : ℕ → H d n} {f : ℕ × ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (hle : ∀ p : ℕ × ℕ, dist (u p.1) (u p.2) ^ 2 ≤ f p) :
    CauchySeq u := by
  have h := squeeze_zero (fun p => sq_nonneg _) hle hf
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  simpa only [Real.sqrt_sq (dist_nonneg),Real.sqrt_zero] using h.sqrt

lemma weak_limit (ψ : ℕ → Wave d n m) (σ : Fin m) (i : Fin n) (a : Fin d)
    {f k : H d n} (hf : Tendsto (fun j => value (ψ j) σ) atTop (𝓝 f))
    (hk : Tendsto (fun j => gradient (ψ j) σ i a) atTop (𝓝 k)) :
    IsWeak f k (Pi.single i (Pi.single a 1)) := by
  intro u hu hc
  let w : Position d n := Pi.single i (Pi.single a 1)
  let u₀ := testVec hu.continuous hc
  let u₁ := testVec (continuous_dir hu w) (compact_dir hc w)
  have h1 : Tendsto (fun j => ⟪u₀, gradient (ψ j) σ i a⟫_ℂ) atTop (𝓝 ⟪u₀,k⟫_ℂ) :=
    tendsto_const_nhds.inner hk
  have h2 : Tendsto (fun j => -⟪u₁, value (ψ j) σ⟫_ℂ) atTop (𝓝 (-⟪u₁,f⟫_ℂ)) :=
    (tendsto_const_nhds.inner hf).neg
  have he (j) : ⟪u₀,gradient (ψ j) σ i a⟫_ℂ = -⟪u₁,value (ψ j) σ⟫_ℂ := by
    unfold u₀ u₁ gradient value
    rw [inner_test,inner_test]
    exact (ψ j).weak σ i a u hu hc
  have hh := tendsto_nhds_unique (h1.congr he) h2
  have h3 := inner_test hu.continuous hc (Lp.memLp k)
  have h4 := inner_test (continuous_dir hu w) (compact_dir hc w) (Lp.memLp f)
  rw [Lp.toLp_coeFn] at h3 h4
  rw [← h3]
  exact hh.trans (congrArg Neg.neg h4)

theorem wave_limit (ψ : ℕ → Wave d n m)
    (hm : Tendsto (fun p : ℕ × ℕ => (diff (ψ p.1) (ψ p.2)).mass) atTop (𝓝 0))
    (hk : Tendsto (fun p : ℕ × ℕ => (diff (ψ p.1) (ψ p.2)).kinetic) atTop (𝓝 0)) :
    ∃ χ : Wave d n m,
      (∀ σ, Tendsto (fun j => value (ψ j) σ) atTop (𝓝 (value χ σ))) ∧
      (∀ σ i a, Tendsto (fun j => gradient (ψ j) σ i a) atTop (𝓝 (gradient χ σ i a))) := by
  have hv (σ) : CauchySeq (fun j => value (ψ j) σ) := by
    refine cauchy_component hm fun p => ?_
    rw [diff_mass]
    exact Finset.single_le_sum (f := fun t => dist (value (ψ p.1) t) (value (ψ p.2) t) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ σ)
  have hg (σ i a) : CauchySeq (fun j => gradient (ψ j) σ i a) := by
    refine cauchy_component hk fun p => ?_
    rw [diff_kin]
    let B := fun t k b => dist (gradient (ψ p.1) t k b) (gradient (ψ p.2) t k b) ^ 2
    have hb (t k b) : 0 ≤ B t k b := sq_nonneg _
    exact (Finset.single_le_sum (f := B σ i) (fun b _ => hb _ _ b) (Finset.mem_univ a)).trans
      ((Finset.single_le_sum (f := fun k => ∑ b, B σ k b)
        (fun _ _ => Finset.sum_nonneg fun _ _ => hb _ _ _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun t => ∑ k, ∑ b, B t k b)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hb _ _ _)
        (Finset.mem_univ σ)))
  choose f hf using fun σ => cauchySeq_tendsto_of_complete (hv σ)
  choose k hk' using fun σ i a => cauchySeq_tendsto_of_complete (hg σ i a)
  let χ : Wave d n m := {
    val := fun σ => f σ
    grad := fun σ i a => k σ i a
    square := fun _ => Lp.memLp _
    gradSquare := fun _ _ _ => Lp.memLp _
    weak := fun σ i a => weak_limit ψ σ i a (hf σ) (hk' σ i a) }
  refine ⟨χ, fun σ => ?_,fun σ i a => ?_⟩
  · simpa only [value,χ,Lp.toLp_coeFn] using hf σ
  · simpa only [gradient,χ,Lp.toLp_coeFn] using hk' σ i a

end QuantumVDW.Center
