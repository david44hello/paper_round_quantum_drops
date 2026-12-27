-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Radius
public import RoundDrops.Volume

/-!
# Combining the planar estimates at a common scale

Choose the relative width of the averaging interval before the mesh and
the large radius. The same finite list of planes is used for every mesh.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d} {P : Faces d} {b η : ℝ}

def Overlap (P : Faces d) : Prop :=
  ∀ a z ε H : ℝ, 0 < a → a < z → 0 < ε → ∃ L > 0, ∀ R ≥ L,
    (∑ i : P.I, volume.real (P.shell (a*R) (z*R) ∩ P.near i H)) ≤
      (z^d-a^d+ε)*R^d

namespace ProfileFamily

variable (U : M.ProfileFamily P b η)

def Band (H : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ r : ℝ, ∀ x : Pt d,
    (P.gauge x ≤ r-H → U.trial δ r x = M.ρ) ∧
    (r+H < P.gauge x → U.trial δ r x = 0) ∧
    localEnergy M (U.trial δ r) x ≤
      ∑ i : P.I, (P.shell (r-H) (r+H) ∩ P.near i (2*H)).indicator
        (localEnergy M (U.face i δ r)) x

def SlabBound (C : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ i : P.I, ∀ x : Pt d,
    (∫⁻ r : ℝ, localEnergy M (U.face i δ r) x) ≤ ENNReal.ofReal (b+η+C*δ)

theorem trial_at_large_radius (hM : M.Conditions) {H C K ε : ℝ}
    (hb : 0 < b) (hη : 0 < η) (hC : 0 < C) (hK : 0 < K) (he : 0 < ε)
    (bd : U.Band H) (slabs : U.SlabBound C) (overlap : Overlap P)
    (budget : (b+2*η)*d < K) :
    ∃ δ₀ > 0, ∃ R₀ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ R ≥ R₀,
      ∃ r ∈ Icc R (2*R), M.admissible (U.trial δ r) ∧
        |(∫ x, U.trial δ r x) - M.ρ*R^d| ≤ ε*R^d ∧
        M.functional (U.trial δ r) ≤ ENNReal.ofReal (K*R^(d-1)) ∧
        (∀ x ∈ P.body (r-H), U.trial δ r x = M.ρ) ∧
        ∀ x ∉ P.body (r+H), U.trial δ r x = 0 := by
  obtain ⟨t,ht,ht',ha,hz,small⟩ := shell_choice budget (div_pos he hM.positive)
  have ht₀ : 0 < 1-t^2 := by nlinarith only [ht, ht']
  have hlt : 1-t^2 < 1+t+t^2 := by nlinarith only [ht]
  obtain ⟨L, hl, size⟩ := overlap _ _ _ (2*H) ht₀ hlt (sq_pos_of_pos ht)
  refine ⟨min 1 (η/C), lt_min one_pos (div_pos hη hC),
    max L (H/t^2), hl.trans_le (le_max_left _ _), ?_⟩
  intro δ hd hd' R hr
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hd'
  obtain ⟨hr₁,hr₂⟩ := max_le_iff.mp hr
  have hR := hl.trans_le hr₁
  have hlo : (1-t^2)*R ≤ R-H := by
    linarith only [(div_le_iff₀ (sq_pos_of_pos ht)).mp hr₂]
  have hhi : (1+t)*R+H ≤ (1+t+t^2)*R := by linarith only [hlo]
  have hbnd := bd δ hd hd₁
  have hcost (i : P.I) (x : Pt d) :
      (∫⁻ r, localEnergy M (U.face i δ r) x) ≤ ENNReal.ofReal (b+2*η) :=
    (slabs δ hd i x).trans (ENNReal.ofReal_le_ofReal
      (by linarith only [(le_div_iff₀ hC).mp hd₂]))
  obtain ⟨r, hrr, hprice⟩ := U.pick hM hR ht (ht₀.trans hlt) hK
    (show 0 ≤ b+2*η by positivity) hlo hhi (fun r x => (hbnd r x).2.2) hcost (size R hr₁) small
  have hl' : (1-t^2)*R ≤ r-H := hlo.trans (sub_le_sub hrr.1 le_rfl)
  have hh' : r+H ≤ (1+t+t^2)*R := (add_le_add hrr.2 le_rfl).trans hhi
  obtain ⟨valid, mass⟩ := U.mass_close hM hR ht₀ (ht₀.trans hlt) hl' hh' ha.le hz.le
    (fun x => (hbnd r x).1) (fun x => (hbnd r x).2.1)
  exact ⟨r, ⟨hrr.1, hrr.2.trans (mul_le_mul_of_nonneg_right
    (by linarith only [ht']) hR.le)⟩, valid, mass, hprice,
    fun x hx => (hbnd r x).1 hx, fun x hx => (hbnd r x).2.1 (lt_of_not_ge hx)⟩

end ProfileFamily
end RoundDrops.Model
