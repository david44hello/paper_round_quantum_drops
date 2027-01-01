-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.TrialLayer

/-!
# Trial densities in a polytope

Use a fixed family of normals throughout. Both the gap and the mesh
threshold are independent of the target size.
-/

@[expose] public section
open MeasureTheory Set QuantumVDW RoundDrops.Published
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model
variable {d : ℕ} {M : Model d}

def ConstantOnCells (δ : ℝ) (v : Pt d → ℝ) : Prop :=
  ∀ k : Fin d → ℤ, ∃ u : ℝ, ∀ x : Pt d,
    (∀ j, x j ∈ Ico (δ*k j) (δ*((k j : ℝ)+1))) → v x = u

def Skin (P : Faces d) (H C R r : ℝ) : Prop :=
  volume (P.shell (r-H) (r+H)) ≤ ENNReal.ofReal (C*R^(d-1)) ∧
  ∀ w : ℝ, 0 ≤ w →
    volume {x ∈ P.body (r-H) | Metric.infDist x (P.body (r-H))ᶜ ≤ w} ≤
      ENNReal.ofReal (C*w*R^(d-1))

def TrialDensities (M : Model d) : Prop :=
  ∀ ε > 0, ∃ P : Faces d, ∃ H > 0, ∃ gap ∈ Ioo 0 M.ρ, ∃ C > 0,
    ∃ δ₀ > 0, ∃ R₀ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ R ≥ R₀,
      ∃ r ∈ Icc R (2*R), H < r ∧ Skin P H C R r ∧
      ∃ v : Pt d → ℝ, M.admissible v ∧ ConstantOnCells δ v ∧
        (∀ x, v x = M.ρ ∨ v x ≤ M.ρ-gap) ∧
        (∀ x ∈ P.body (r-H), v x = M.ρ) ∧ (∀ x ∉ P.body (r+H), v x = 0) ∧
        |(∫ x, v x) - M.ρ*R^d| ≤ ε*R^d ∧
        M.functional v ≤ ENNReal.ofReal ((1+ε)*M.κ*R^(d-1))

def PlaneApprox (M : Model d) : Prop :=
  ∀ ε > 0, ∃ P : Faces d, ∃ b > 0, P.fitted M b ∧ (d:ℝ)*b ≤ (1+ε)*M.κ

def Trimmed (M : Model d) : Prop :=
  ∀ P : Faces d, ∀ b η : ℝ, 0 < b → P.fitted M b → 0 < η →
    Nonempty (M.ProfileFamily P b η)

def PlanarBounds (M : Model d) : Prop :=
  ∀ {P : Faces d} {b η : ℝ}, 0 < b → 0 < η → ∀ U : M.ProfileFamily P b η,
    (∃ H > 0, U.Band H) ∧ ∃ C > 0, U.SlabBound C

def SkinBound (P : Faces d) : Prop :=
  ∀ H > 0, ∃ C > 0, ∃ L > 0, ∀ R ≥ L, ∀ r ∈ Icc R (2*R), Skin P H C R r

theorem trial_densities (hM : M.Conditions) (ab : Profiles M)
    (planes : M.PlaneApprox) (clip : M.Trimmed) (bounds : M.PlanarBounds)
    (overlap : ∀ P : Faces d, Overlap P) (skin : ∀ P : Faces d, SkinBound P) :
    M.TrialDensities := by
  intro ε he
  have hk : 0 < M.κ := by
    have hd : 0 < d := by have := M.gas.dim; omega
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (volume_pos (tension_bounds ab)) _)
  obtain ⟨P,b,hb,fit,price⟩ := planes (ε/2) (half_pos he)
  have hd : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by have := M.gas.dim; omega)
  let η := ε*M.κ/(8*d)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨U⟩ := clip P b η hb fit hη
  obtain ⟨⟨H,hH,band⟩,C,hC,slabs⟩ := bounds hb hη U
  have hprice : (b+2*η)*d < (1+ε)*M.κ := by
    have eq : η*(8*d) = ε*M.κ := div_mul_cancel₀ _ (by positivity)
    linarith [mul_pos he hk]
  obtain ⟨δ₀, hd₀, R₀, hR₀, trial⟩ :=
    U.trial_at_large_radius hM hb hη hC (mul_pos (by positivity : 0 < 1+ε) hk)
      he band slabs (overlap P) hprice
  obtain ⟨D, hD, L, hL, strip⟩ := skin P H hH
  refine ⟨P,H,hH,U.gap,⟨U.gap_pos,U.gap_small⟩,D,hD,δ₀,hd₀,max R₀ (max L (H+1)),
    hR₀.trans_le (le_max_left _ _), ?_⟩
  intro δ hδ hδ' R hR
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hR
  obtain ⟨hl, hh⟩ := max_le_iff.mp h₂
  obtain ⟨r, hr, hv, hm, he', hin, hout⟩ := trial δ hδ hδ' R h₁
  refine ⟨r, hr, by linarith [hr.1], strip R hl r hr, U.trial δ r, hv, ?_,
    U.trial_gap δ r, hin, hout, hm, he'⟩
  intro k
  refine ⟨P.layerProfile U.g r (fun j => δ*k j), fun x hx => ?_⟩
  rw [ProfileFamily.trial, snap_cell hδ k x hx]

end RoundDrops.Model
