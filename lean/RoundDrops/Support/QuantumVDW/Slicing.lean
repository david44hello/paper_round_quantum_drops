-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.SliceTests

/-!
# Weak derivatives on almost every section

The exceptional null set from Fubini may depend on the test function.
We take a countable dense subset of the pairs consisting of a test and
its directional derivative in the product of two L² spaces.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal InnerProductSpace
noncomputable section

namespace QuantumVDW.Slice
open Tensor

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [SigmaFinite (volume : Measure E)]
  [IsLocallyFiniteMeasure (volume : Measure E)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasureSpace F] [BorelSpace F] [SigmaFinite (volume : Measure F)]
  [IsLocallyFiniteMeasure (volume : Measure F)]

abbrev Two (E : Type*) [MeasureSpace E] := Lp ℂ 2 (volume : Measure E)

def testVec {u : E → ℝ} (hu : Continuous u) (hs : HasCompactSupport u) : Two E :=
  (complex_test hu hs).toLp _

omit [SigmaFinite (volume : Measure E)] in
lemma inner_test {u : E → ℝ} (hu : Continuous u) (hs : HasCompactSupport u)
    {f : E → ℂ} (hf : MemLp f 2 volume) :
    ⟪testVec hu hs, hf.toLp f⟫_ℂ = ∫ x, f x * (u x : ℂ) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(complex_test hu hs).coeFn_toLp, hf.coeFn_toLp] with x h1 h2
  rw [testVec, h1,h2, RCLike.inner_apply]
  simp

def tests (w : E) : Set (Two E × Two E) :=
  {t | ∃ (u : E → ℝ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u),
    t = (testVec hu.continuous hc, testVec (continuous_dir hu w) (compact_dir hc w))}

theorem ae_weak_section {f g : E × F → ℂ} {w : E}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (h : IsWeak f g (w,0)) :
    ∀ᵐ y : F, IsWeak (fun x => f (x,y)) (fun x => g (x,y)) w := by
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have hsc : SecondCountableTopology (Two E) := inferInstance
  obtain ⟨S,hc,hs,hd⟩ := TopologicalSpace.exists_countable_dense_subset (tests w)
  have hall : ∀ᵐ y : F, ∀ t ∈ S,
      ∀ (hf' : MemLp (fun x => f (x,y)) 2 volume) (hg' : MemLp (fun x => g (x,y)) 2 volume),
        ⟪t.1, hg'.toLp _⟫_ℂ = -⟪t.2, hf'.toLp _⟫_ℂ := by
    rw [ae_ball_iff hc]
    intro t ht
    obtain ⟨u,hu,hcu,rfl⟩ := hs ht
    filter_upwards [section_test hf hg h u hu hcu] with y hy
    intro hf' hg'
    rw [inner_test _ _ hg',inner_test _ _ hf']
    exact hy
  filter_upwards [square_sections hf, square_sections hg, hall] with y hf' hg' hy
  let C := {t : Two E × Two E | ⟪t.1, hg'.toLp _⟫_ℂ = -⟪t.2, hf'.toLp _⟫_ℂ}
  have hC : IsClosed C := isClosed_eq (continuous_fst.inner continuous_const)
    (continuous_snd.inner continuous_const).neg
  have hsub : tests w ⊆ C := hd.trans (closure_minimal (fun t ht => hy t ht hf' hg') hC)
  intro u hu hcu
  have hh := hsub (show (testVec hu.continuous hcu,
    testVec (continuous_dir hu w) (compact_dir hcu w)) ∈ tests w from ⟨u,hu,hcu,rfl⟩)
  change ⟪testVec hu.continuous hcu, hg'.toLp _⟫_ℂ =
    -⟪testVec (continuous_dir hu w) (compact_dir hcu w), hf'.toLp _⟫_ℂ at hh
  rw [inner_test _ _ hg',inner_test _ _ hf'] at hh
  exact hh

end QuantumVDW.Slice
