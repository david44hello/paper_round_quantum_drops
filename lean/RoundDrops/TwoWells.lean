-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions
public import RoundDrops.Pieces
public import RoundDrops.Jump
public import RoundDrops.Reference

/-!
# Verification of the two-well assumptions

Choose the sign of the new variable so that an antitone density
becomes a nondecreasing transition. At either end the extension
of the local potential agrees with the corresponding zero well.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

def encode (M : Model d) (x : ℝ) := 1 - 2*x/M.ρ
def decode (M : Model d) (u : ℝ) := M.ρ/2*(1-u)
def clamped (u : ℝ) := max (-1) (min u 1)

def interfaceData (M : Model d) : Interface d where
  J := fun x => M.ρ^2/4 * M.J x
  W := fun u => M.price (M.decode (clamped u)) + (max (|u|-1) 0)^2

theorem encode_mem (hM : M.Conditions) {x : ℝ} (hx : x ∈ Icc 0 M.ρ) :
    M.encode x ∈ Icc (-1) 1 := by
  have hp := hM.positive
  unfold encode
  constructor
  · have h : 2*x/M.ρ ≤ 2 := (div_le_iff₀ hp).mpr (by linarith [hx.2])
    linarith
  · linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hx.1) hp.le]

theorem decode_mem (hM : M.Conditions) {u : ℝ} (hu : u ∈ Icc (-1) 1) :
    M.decode u ∈ Icc 0 M.ρ := by
  have hp := hM.positive
  unfold decode
  constructor <;> nlinarith [hu.1,hu.2]

theorem decode_encode (hM : M.Conditions) (x : ℝ) : M.decode (M.encode x) = x := by
  have h := hM.positive
  unfold encode decode
  field_simp
  ring

theorem encode_decode (hM : M.Conditions) (x : ℝ) : M.encode (M.decode x) = x := by
  have h := hM.positive
  unfold encode decode
  field_simp
  ring

theorem clamped_mem (u : ℝ) : clamped u ∈ Icc (-1) 1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

theorem W_inside {u : ℝ} (hu : u ∈ Icc (-1) 1) :
    M.interfaceData.W u = M.price (M.decode u) := by
  have h : clamped u = u := by rw [clamped,min_eq_left hu.2,max_eq_right hu.1]
  simp [interfaceData,h,max_eq_right (sub_nonpos.mpr (abs_le.mpr hu))]

theorem W_encoded (hM : M.Conditions) {x : ℝ} (hx : x ∈ Icc 0 M.ρ) :
    ENNReal.ofReal (M.interfaceData.W (M.encode x)) = (M.W x).toENNReal := by
  rw [W_inside (encode_mem hM hx), decode_encode hM, ← price_eq hM hx,
    EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]

theorem interior_positive (hM : M.Conditions) {x : ℝ} (hx : x ∈ Ioo 0 M.ρ) :
    0 < M.price x := by
  obtain ⟨c,hc,h⟩ := hM.lower
  have h₁ := h x ⟨hx.1.le,hx.2.le.trans hM.packed⟩
  rw [← price_eq hM ⟨hx.1.le,hx.2.le⟩, EReal.coe_le_coe_iff] at h₁
  exact (mul_pos hc (pow_pos (lt_min hx.1 (abs_pos.mpr (sub_ne_zero.mpr hx.2.ne))) 2)).trans_le h₁

theorem potential_wells (hM : M.Conditions) (u : ℝ) :
    M.interfaceData.W u = 0 ↔ u = -1 ∨ u = 1 := by
  constructor
  · intro h
    by_contra hh
    push Not at hh
    have h₀ := price_nonneg hM (decode_mem hM (clamped_mem u))
    have hi : |u| ≤ 1 := by
      by_contra! h'
      have hx : 0 < max (|u|-1) 0 := lt_max_of_lt_left (by linarith)
      change M.price (M.decode (clamped u)) + (max (|u|-1) 0)^2 = 0 at h
      linarith [pow_pos hx 2]
    obtain ⟨hl,hr⟩ := abs_le.mp hi
    have hl' := lt_of_le_of_ne hl (Ne.symm hh.1)
    have hr' := lt_of_le_of_ne hr hh.2
    have hρ := hM.positive
    have hx : M.decode u ∈ Ioo 0 M.ρ := by
      unfold decode
      constructor <;> nlinarith
    rw [W_inside (abs_le.mp hi)] at h
    exact (interior_positive hM hx).ne' h
  · rintro (rfl|rfl)
    · rw [W_inside (left_mem_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1)),
        show M.decode (-1) = M.ρ by unfold decode; ring, price_dense hM]
    · rw [W_inside (right_mem_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1)),
        show M.decode 1 = 0 by simp [decode],price_zero hM]

theorem kernel_size {x : Pt d} (hx : M.J x ≠ 0) : ‖x‖ ≤ 1 := by
  have h : x ∈ univ.pi (fun _ : Fin d => Icc (-1:ℝ) 1) := by
    by_contra h
    exact hx (by simp [J, M.gas.long.support x h])
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (h j (mem_univ _))

theorem regular_interface (hM : M.Conditions) : M.interfaceData.Regular := by
  have hρ := hM.positive
  have hα := hM.strength
  have hi : Integrable M.gas.J := by
    by_contra hn
    exact one_ne_zero (M.gas.unit_mass.symm.trans (integral_undef hn))
  have hJ : Integrable M.interfaceData.J := (hi.const_mul M.α).const_mul (M.ρ^2/4)
  have hn (x) : 0 ≤ M.interfaceData.J x :=
    mul_nonneg (by positivity) (J_nonneg hM x)
  have h₀ (u) := price_nonneg hM (decode_mem hM (clamped_mem u))
  refine ⟨M.gas.dim,hn,?_,measurable_const.mul M.J_meas,hJ,?_,?_,?_,?_,potential_wells hM,?_⟩
  · intro x
    simp [interfaceData,J,M.gas.long.even]
  · simp only [interfaceData,J,integral_const_mul,M.gas.unit_mass]
    positivity
  · have hm : Measurable M.interfaceData.J := measurable_const.mul M.J_meas
    apply (hJ.mul_const (d:ℝ)).mono' (hm.mul continuous_eucl.measurable).aestronglyMeasurable
    filter_upwards with x
    rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (hn x) (eucl_nonneg x))]
    by_cases hx : M.J x = 0
    · simp [interfaceData,hx]
    apply mul_le_mul_of_nonneg_left _ (hn x)
    exact (Packing.eucl_le x).trans (mul_le_of_le_one_right (by positivity) (kernel_size hx))
  · have hd : Continuous (fun u => M.decode (clamped u)) := by unfold decode clamped; fun_prop
    exact ((price_continuous hM).comp_continuous hd
      (fun u => decode_mem hM (clamped_mem u))).add (by fun_prop)
  · exact fun u => add_nonneg (h₀ u) (sq_nonneg _)
  · intro u hu
    change |u| ≤ M.price (M.decode (clamped u)) + (max (|u|-1) 0)^2
    rw [max_eq_left (by linarith : 0 ≤ |u|-1)]
    nlinarith [h₀ u]

end RoundDrops.Model
