-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions
public import RoundDrops.Pieces
public import RoundDrops.SupportDual

/-!
# A single translate with controlled symmetric difference
-/

@[expose] public section
open MeasureTheory Set QuantumVDW RoundDrops.Published
open scoped ENNReal symmDiff
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

theorem quantitative (hM : M.Conditions) (ab : Profiles M) (fmp : QuantitativeWulff d) :
    M.WulffEstimate (perimeter M.wulff) := by
  obtain ⟨C,hC,h⟩ := fmp M.gas.dim M.wulff (wulff_open ab)
    (wulff_bounded ab) (wulff_convex ab) (wulff_origin ab)
  refine ⟨2*C,by positivity,?_⟩
  intro E he hv hp hm
  obtain ⟨lo,eq,est⟩ := h E he hv hp hm
  refine ⟨lo,?_⟩
  have target : M.drop (M.ρ * volume.real E) = targetBody M.wulff (volume.real E) := by
    funext z
    unfold drop targetBody
    rw [mul_div_cancel_left₀ _ hM.positive.ne']
  rw [target]
  rcases lo.eq_or_lt with hEq|hlt
  · obtain ⟨z,hz⟩ := eq hEq.symm
    refine ⟨z,?_⟩
    rw [measureReal_def,hz,ENNReal.toReal_zero]
    positivity
  have hopt : 0 < optimal M.wulff (volume.real E) :=
    mul_pos (kappa_pos ab) (Real.rpow_pos_of_pos hm _)
  have pos := Real.sqrt_pos.mpr (sub_pos.mpr ((one_lt_div hopt).mpr hlt))
  have hlt' := est.trans_lt (lt_mul_of_one_lt_left (mul_pos hC pos) (by norm_num : (1:ℝ) < 2))
  obtain ⟨z,hz⟩ := exists_lt_of_ciInf_lt hlt'
  refine ⟨z,?_⟩
  apply ((div_lt_iff₀ hm).mp hz).le.trans_eq
  change 2*(C*Real.sqrt ((perimeter M.wulff E).toReal /
    (M.κ*volume.real E^exponent d) - 1))*volume.real E = _
  ring

end RoundDrops.Model
