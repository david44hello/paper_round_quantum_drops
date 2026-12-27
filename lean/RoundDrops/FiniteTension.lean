-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.NormalProfile

/-!
# Finiteness of the tension and application of the profile theorems
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW RoundDrops.Published
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

def abrupt (M : Model d) (s : ℝ) := if s ≤ 0 then M.ρ else 0

theorem abrupt_profile (hM : M.Conditions) : M.profile M.abrupt := by
  refine ⟨Measurable.ite measurableSet_Iic measurable_const measurable_const,?_,?_,?_⟩
  · intro s
    unfold abrupt
    split <;> simp [hM.positive.le]
  · exact tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun s hs =>
      (ite_eq_left hs).symm)
  · exact tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun s hs =>
      (ite_eq_right hs.not_ge).symm)

theorem abrupt_pair (hM : M.Conditions) {e : Pt d} (he : eucl e = 1) (s : ℝ) (z : Pt d) :
    ENNReal.ofReal (M.J z * (M.abrupt s-M.abrupt (s-z ⬝ᵥ e))^2) ≤
      ENNReal.ofReal (M.J z) * (Icc (-(d:ℝ)) d).indicator
        (fun _ => ENNReal.ofReal (M.ρ^2)) s := by
  by_cases hz : M.J z = 0
  · simp [hz]
  have hj := J_nonneg hM z
  rw [ENNReal.ofReal_mul hj]
  apply mul_le_mul_of_nonneg_left _ bot_le
  by_cases hs : s ∈ Icc (-(d:ℝ)) d
  · rw [indicator_of_mem hs]
    unfold abrupt
    split_ifs <;> simp
  rw [indicator_of_notMem hs]
  have hb := (Packing.eucl_le z).trans
    (mul_le_of_le_one_right (by positivity) (kernel_size hz))
  have h₁ := (dot_le_length z e he).trans hb
  have h₂ := dot_le_length (-z) e he
  rw [neg_dotProduct,eucl_neg] at h₂
  have hzero : M.abrupt s = M.abrupt (s-z ⬝ᵥ e) := by
    unfold abrupt
    simp only [mem_Icc, not_and_or, not_le] at hs
    split_ifs <;> first | rfl | rcases hs with h|h <;> linarith
  simp [hzero]

theorem tension_finite (hM : M.Conditions) {e : Pt d} (he : eucl e = 1) :
    M.tension e < ∞ := by
  unfold tension
  apply lt_of_le_of_lt (iInf_le_of_le M.abrupt (iInf_le _ (abrupt_profile hM)))
  have hz (s) : (M.W (M.abrupt s)).toENNReal = 0 := by
    unfold abrupt
    split
    · simp [hM.well]
    · rw [← price_eq hM (left_mem_Icc.mpr hM.positive.le), price_zero hM]
      simp
  have bound (s) := lintegral_mono (μ := volume) (abrupt_pair hM he s)
  have hs := lintegral_mono (μ := volume) bound
  have eq (c : ℝ≥0∞) : (∫⁻ z, ENNReal.ofReal (M.J z) * c) = ENNReal.ofReal M.α * c := by
    rw [lintegral_mul_const c M.J_meas.ennreal_ofReal, J_mass hM]
  simp_rw [eq] at hs
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator measurableSet_Icc,
    setLIntegral_const, Real.volume_Icc] at hs
  unfold profileEnergy
  simp_rw [hz,lintegral_zero,zero_add]
  exact lt_of_le_of_lt (ENNReal.div_le_div_right hs _) (by finiteness)

theorem normalized_profiles (hM : M.Conditions) (cited : ProfileTheorems d) : Profiles M := by
  obtain ⟨opt,hpos,hc⟩ := cited M.interfaceData (regular_interface hM)
  have ht : M.interfaceData.σ = M.tension := funext (tension_change hM)
  rw [ht] at hpos opt
  have eq : M.interfaceData.extension = homogeneous M := by
    ext x
    simp only [Interface.extension,homogeneous,ht]
  rw [eq] at hc
  refine ⟨?_,hpos,hc⟩
  intro e he
  obtain ⟨u,hu,hm,hσ⟩ := opt e he
  have hg := decode_profile hM hu
  have h := profile_change hM e hg
  rw [show M.encode ∘ M.decode ∘ u = u from funext fun s => encode_decode hM _,hσ] at h
  refine ⟨_,hg,?_,h.symm,h.symm.trans_lt (tension_finite hM he)⟩
  intro a b hab
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hm hab) 1) (half_pos hM.positive).le

end RoundDrops.Model
