-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.SupportPlanes
public import RoundDrops.TrimProfiles
public import RoundDrops.BoundaryLayer
public import RoundDrops.TrialDensity

/-!
# Polytope, profile approximation and shell bounds for the trial
-/

@[expose] public section
open QuantumVDW RoundDrops.Published
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

theorem planes (hM : M.Conditions) (ab : Profiles M) : M.PlaneApprox := by
  intro ε he
  obtain ⟨P,b,hb,hp,hε⟩ := support_planes hM ab he
  exact ⟨P,b,hb,hp,hε⟩

theorem trim (hM : M.Conditions) (ab : Profiles M) : M.Trimmed :=
  fun P _ _ hb hf hη => trimmed_profiles hM ab P hb hf hη

theorem skin (hd : 2 ≤ d) (P : Faces d) : SkinBound P := by
  intro H hH
  obtain ⟨C,hC,L,hL,h⟩ := polytope_skin hd P hH
  exact ⟨C,hC,L,hL,h⟩

end RoundDrops.Model
