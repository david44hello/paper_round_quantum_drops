-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions
public import RoundDrops.Pieces

/-!
# Locality of the variational perimeter

Cut off each test field in the annulus between two concentric cubes.
Both the field and its derivative stay unchanged near the inner cube.
-/

@[expose] public section
open MeasureTheory Filter Set Topology QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops
variable {d : ℕ}

theorem perimeter_local {K E : Set (Pt d)} (hK : Convex ℝ K) (h₀ : (0 : Pt d) ∈ K)
    {R : ℝ} (_hr : 1 ≤ R) (he : MeasurableSet E) (hs : ∀ x ∈ E, ‖x‖ ≤ R) :
    perimeter K E ≤ perimeterOn K (unitCube (R+1)) E := by
  have small : Metric.closedBall (0 : Pt d) (R+1/4) ⊆ Metric.ball 0 (R+1/2) :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨χ,hχ,rangeχ,suppχ,oneχ⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    Metric.isOpen_ball Metric.isClosed_closedBall small
  have esub : E ⊆ unitCube (R+1) := by
    intro x hx
    rw [unitCube,Metric.mem_ball,dist_zero_right]
    linarith [hs x hx]
  unfold perimeter perimeterOn
  refine iSup_le fun f => iSup_le fun hf => iSup_le fun _ => iSup_le fun _ => iSup_le fun hk => ?_
  let g := fun x => χ x • f x
  have hg : ContDiff ℝ 1 g := hχ.smul hf
  have hsup : Function.support g ⊆ Metric.ball 0 (R+1/2) := by
    rw [← suppχ]
    exact fun x hx h => hx (by simp [g, show χ x = 0 from h])
  have hcl : tsupport g ⊆ Metric.closedBall 0 (R+1/2) :=
    (closure_mono hsup).trans Metric.closure_ball_subset_closedBall
  have hc : HasCompactSupport g :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hcl
  have ht : tsupport g ⊆ unitCube (R+1) := hcl.trans (Metric.closedBall_subset_ball (by linarith))
  have hv (x) : g x ∈ K := by
    have h := rangeχ (mem_range_self x)
    simpa [g] using hK (hk x) h₀ h.1 (sub_nonneg.mpr h.2) (by ring)
  refine le_iSup_of_le g (le_iSup_of_le hg (le_iSup_of_le hc
    (le_iSup_of_le ht (le_iSup_of_le hv ?_))))
  rw [inter_univ,inter_eq_self_of_subset_left esub]
  have hdiv : ∀ x ∈ E, divergence f x = divergence g x := by
    intro x hx
    have hnear : g =ᶠ[𝓝 x] f := by
      have hb : x ∈ Metric.ball (0 : Pt d) (R+1/4) := by
        rw [Metric.mem_ball,dist_zero_right]
        linarith [hs x hx]
      filter_upwards [Metric.isOpen_ball.mem_nhds hb] with y hy
      simp [g,(oneχ y).mp (Metric.ball_subset_closedBall hy)]
    unfold divergence
    rw [hnear.fderiv_eq]
  exact (congrArg ENNReal.ofReal (setIntegral_congr_fun he hdiv)).le

end RoundDrops
