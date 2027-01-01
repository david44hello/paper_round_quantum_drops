-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Insertion
public import RoundDrops.Accuracy
public import RoundDrops.PolytopeTrial
public import RoundDrops.Lower

/-!
# Filling a trial profile and recovering the three conclusions

The mesh is chosen before the inverse range and the volume threshold.
The final period is allowed to depend on the whole support, the inverse
range and the positive distance above the vacuum threshold.
-/

@[expose] public section
open MeasureTheory Set QuantumVDW RoundDrops.Published RoundDrops.BathGrid
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

theorem fill_from_projections (hM : M.Conditions) (hκ : 0 < M.κ)
    (canonical : CanonicalLimit M) (ground : GroundProjections M) : M.FillConstruction := by
  obtain ⟨B,hb,baths⟩ := ground
  intro ε he _ P H hH gap hgap C hC δ₀ hd₀
  obtain ⟨t,ht,hE,hN⟩ := select_tolerance
    (D := costFactor M B*(4*C)) (E := (2+2*closePacking d)*3^d) (mul_pos he hκ) he
  have hE' : costFactor M B*t*(4*C) ≤ ε*M.κ := by linarith
  have hN' : (2+2*closePacking d)*t*3^d ≤ ε := by linarith
  obtain ⟨δ,hd,hδ,g,hg,u,hu,choose⟩ := baths t ht (min 1 δ₀) (lt_min one_pos hd₀)
  obtain ⟨hd₁,hd'⟩ := le_min_iff.mp hδ
  obtain ⟨g',hg',accuracy⟩ := choose_accuracy hM canonical hd ht hgap.1
  refine ⟨δ,hd,hd',min g g',lt_min hg hg',H,hH,?_⟩
  intro γ hγ hγ' R hR r hrr hr' hskin v hv hc hgap' hin hout
  have hR' := hH.trans_le hR
  refine ⟨(|∫ y, v y|+ε*R^d)/γ^d,by positivity,u,hu,?_⟩
  intro x hx hx'
  obtain ⟨hμ,hμ',X,op⟩ := choose γ hγ (le_min_iff.mp hγ').1 x hx hx'
  have ha := accuracy γ hγ (le_min_iff.mp hγ').2 _ hμ hμ'
  obtain ⟨i,hp,var,wide⟩ := X.select hM (pow_pos ht 2) hd P
    (show 0 < r+H by linarith)
  have pl := (X.G i).place hM hd₁ hC.le hR' hH hR hrr.2 hr' hskin hv hc hgap' hin hout wide
  exact make_product hM hb hR' pl ha hp var (op i) hE' hN'

theorem surface_upper (model : M.Conditions) (profiles : Profiles M)
    (coarse : Coarse M) (canonical : CanonicalLimit M) (ground : GroundProjections M) :
    M.Upper :=
  upper_of_trials model coarse (coefficient_of_bounds model (tension_bounds profiles))
    (trials_of_filling model (kappa_pos profiles) (polytope_trial model profiles)
      (fill_from_projections model (kappa_pos profiles) canonical ground))

theorem from_continuum (model : M.Conditions) (profiles : Profiles M)
    (coarse : Coarse M) (dilute : Dilute M) (partition : TranslatedPartition M)
    (canonical : CanonicalLimit M) (ground : GroundProjections M)
    (rellich : QuantumVDW.Published.Rellich)
    {P : Set (Pt d) → ENNReal} (compact : M.PieceLimit P) (fmp : M.WulffEstimate P) :
    M.Surface ∧ M.Shape ∧ M.Cluster :=
  from_upper model profiles coarse dilute partition rellich compact fmp
    (surface_upper model profiles coarse canonical ground)

end RoundDrops.Model
