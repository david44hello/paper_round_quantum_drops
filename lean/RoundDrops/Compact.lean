-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.CubePhase
public import RoundDrops.SupportDual
public import RoundDrops.FiniteTension

/-!
# Compactness of a single piece

Apply the open-cube theorem on a cube one unit larger. The limit
is intersected with the closed support cube. Its local perimeter
therefore controls its whole-space perimeter by a cutoff argument.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW RoundDrops.Published
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

theorem compact_piece (hM : M.Conditions) (ab : Profiles M)
    (compact : CubeLimit d) : M.PieceLimit (perimeter M.wulff) := by
  intro R hr s hs hs' w hw hsup bound
  obtain ⟨B,hB⟩ := bound
  have hk := support_wulff ab
  have heq : M.interfaceData.σ = M.tension := funext (tension_change hM)
  rw [← heq] at hk
  have hcost (i) := restricted_energy hM (one_pos.trans_le (hs i)) (hw i) (unitCube (R+1))
  have hm : Measurable M.encode := by unfold encode; fun_prop
  obtain ⟨φ,hφ,E,he,he',hf,lim,hP⟩ := compact M.interfaceData (regular_interface hM)
    M.wulff (wulff_open ab) (wulff_bounded ab) (wulff_convex ab) (wulff_origin ab) hk
    (R+1) (by linarith) s hs hs' (fun i => M.encode ∘ w i)
    (fun i => hm.comp (hw i).1) (fun i x => encode_mem hM ((hw i).2.1 x))
    ⟨B,fun i => (hcost i).trans (hB i)⟩
  have hz := exterior_null (M := M) (v := fun i => w (φ i)) he he'
    (fun i => hsup _) lim
  have hlocal := clip_perimeter (wulff_convex ab) (wulff_origin ab) hr he he' hz
  refine ⟨φ,hφ,E ∩ Metric.closedBall 0 R,he.inter Metric.isClosed_closedBall.measurableSet,
    inter_subset_right,
    ?_, (hlocal.trans_lt hf.lt_top).ne, ?_, ?_⟩
  · exact (lt_of_le_of_lt (measure_mono inter_subset_right)
      (measure_closedBall_lt_top (μ := volume))).ne
  · exact limit_on_cube (v := fun i => w (φ i)) hM (fun i => hsup _) lim
  · exact hlocal.trans (hP.trans (liminf_le_liminf (Eventually.of_forall fun i => hcost (φ i))))

end RoundDrops.Model
