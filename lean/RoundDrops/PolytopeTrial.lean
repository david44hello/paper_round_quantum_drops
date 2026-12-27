-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.TrialGeometry
public import RoundDrops.FaceBand
public import RoundDrops.FaceTies
public import RoundDrops.ShellScale
public import RoundDrops.MonoShift
public import RoundDrops.OffsetEnergy
public import RoundDrops.SlabIntegral

/-!
# Trial densities with a thin layer

Use finitely many distinct support planes. At a fixed position each
single-face energy is integrated in the radius. The sum over the faces
can then be estimated by the volume of a shell, up to near ties.
-/

@[expose] public section
open QuantumVDW RoundDrops.Published
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

theorem face_bounds (hM : M.Conditions) : M.PlanarBounds := by
  intro P b η hb hη U
  refine ⟨active_faces hM U, ?_⟩
  refine slab_integral hM hb hη U ?_
  intro i a ha B hB hclose
  exact offset_energy hM (P.unit i) (U.values i)
    (fun _ => translated_monotone_L1 hM.positive U.large (U.monotone i) (U.left i) (U.right i))
    ha hB hclose

theorem overlap (P : Faces d) : Overlap P := by
  intro a z ε H ha haz he
  exact scaled_shell P ha haz he (near_face_measure P ha haz he) H

theorem polytope_trial (hM : M.Conditions) (ab : Profiles M) : M.TrialDensities :=
  trial_densities hM ab (planes hM ab) (trim hM ab) (face_bounds hM) overlap (skin M.gas.dim)

end RoundDrops.Model
