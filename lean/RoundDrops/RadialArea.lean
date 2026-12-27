-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Wulff

/-!
# The radial surface coefficient

The Euclidean ball of volume one has radius b. Its surface area is
the derivative of the volume of the ball of radius r at r = b.
-/

@[expose] public section
open MeasureTheory Set QuantumVDW
open scoped ENNReal Pointwise
noncomputable section
namespace RoundDrops.Model
variable {d : ℕ} {M : Model d}

def ballVolume (d : ℕ) (r : ℝ) := volume.real {x : Pt d | eucl x < r}

theorem scaled_ball {r : ℝ} (hr : 0 < r) :
    ballVolume d r = r^d * ballVolume d 1 := by
  have eq : {x : Pt d | eucl x < r} = r • {x : Pt d | eucl x < 1} := by
    ext x
    constructor
    · intro hx
      refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' x⟩
      change eucl (r⁻¹ • x) < 1
      rwa [eucl_scale,abs_of_pos (inv_pos.mpr hr),inv_mul_lt_iff₀ hr,mul_one]
    · rintro ⟨y,hy,rfl⟩
      change eucl (r • y) < r
      rw [eucl_scale,abs_of_pos hr]
      exact mul_lt_of_lt_one_right hr hy
  unfold ballVolume Measure.real
  rw [eq,Measure.addHaar_smul_of_nonneg _ hr.le,show Module.finrank ℝ (Pt d) = d by simp [Pt],
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_pos hr d).le]

theorem radial_area (bounds : M.TensionBounds) (hr : M.radial) (e : Pt d) (he : eucl e = 1) :
    ∃ b > 0, ballVolume d b = 1 ∧
      M.κ = (M.tension e).toReal * deriv (ballVolume d) b := by
  have hd : 0 < d := by have := M.gas.dim; omega
  have hv := volume_pos bounds
  obtain ⟨a,ha,c,_,h⟩ := bounds
  have htop := ((h e he).2.trans_lt ENNReal.ofReal_lt_top).ne
  let r := (M.tension e).toReal
  have hp : 0 < r :=
    ENNReal.toReal_pos (((ENNReal.ofReal_pos.mpr ha).trans_le (h e he).1).ne') htop
  have body : M.wulff = {x | eucl x < r} := by
    ext x
    change (∀ f, eucl f = 1 → ENNReal.ofReal (x ⬝ᵥ f) < M.tension f) ↔ eucl x < r
    constructor
    · intro hx
      by_contra! hn
      obtain ⟨f,hf,hxf⟩ := support_direction x (hp.trans_le hn)
      have hh := hx f hf
      rw [hxf,tension_radial hr f e (hf.trans he.symm)] at hh
      exact hn.not_gt ((ENNReal.ofReal_lt_ofReal_iff hp).mp (by
        unfold r
        rwa [ENNReal.ofReal_toReal htop]))
    · intro hx f hf
      rw [tension_radial hr f e (hf.trans he.symm), ← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hp).mpr ((dot_le_length _ _ hf).trans_lt hx)
  let v := ballVolume d 1
  have vol : volume.real M.wulff = r^d * v := by rw [body]; exact scaled_ball hp
  have hv' : 0 < v := pos_of_mul_pos_right (vol ▸ hv) (pow_pos hp d).le
  let b := (v^((d:ℝ)⁻¹))⁻¹
  have hb : 0 < b := by unfold b; positivity
  have unit : b^d * v = 1 := by
    rw [show b = (v^((d:ℝ)⁻¹))⁻¹ from rfl,inv_pow,Real.rpow_inv_natCast_pow hv'.le hd.ne',
      inv_mul_cancel₀ hv'.ne']
  refine ⟨b,hb,(scaled_ball hb).trans unit,?_⟩
  have eq : ballVolume d =ᶠ[nhds b] fun x : ℝ => x^d * v :=
    Filter.Eventually.mono (lt_mem_nhds hb) fun _ hx => scaled_ball hx
  have slope : deriv (ballVolume d) b = d * b^(d-1) * v := by
    rw [eq.deriv_eq]
    exact ((hasDerivAt_pow d b).mul_const v).deriv
  have area : b^(d-1)*v = v^((d:ℝ)⁻¹) := by
    rw [← mul_left_cancel_iff_of_pos hb,← mul_assoc,← pow_succ',Nat.sub_add_cancel hd,unit]
    exact (inv_mul_cancel₀ (Real.rpow_pos_of_pos hv' _).ne').symm
  have root : ((r^d)^((d:ℝ)⁻¹)) = r := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hp.le,mul_inv_cancel₀ (by positivity),Real.rpow_one]
  rw [κ,vol,Real.mul_rpow (pow_pos hp d).le hv'.le,root,slope,mul_assoc (d:ℝ) _ v,area]
  change (d:ℝ)*(r*v^((d:ℝ)⁻¹)) = r*(d*v^((d:ℝ)⁻¹))
  ring

end RoundDrops.Model
