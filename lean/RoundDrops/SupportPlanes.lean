-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Faces

/-!
# Finite supporting planes from compactness of an outer shell
-/

@[expose] public section
open MeasureTheory Filter Topology Set QuantumVDW RoundDrops.Published
open scoped ENNReal Pointwise
noncomputable section
namespace RoundDrops
variable {d : ℕ} {M : Model d}

private theorem normalized_normals_injective {k : ℕ} {e : Fin (k + 1) → Pt d}
    (hunit : ∀ i, eucl (e i) = 1) (hinj : Function.Injective e)
    {h : Fin (k + 1) → ℝ} (hpos : ∀ i, 0 < h i) :
    Function.Injective (fun i => (h i)⁻¹ • e i) := by
  intro i j hij
  dsimp only at hij
  have heq : (h i)⁻¹ = (h j)⁻¹ := by
    have h1 := congrArg eucl hij
    simpa only [Model.eucl_scale, hunit, mul_one,
      abs_of_pos (inv_pos.mpr (hpos _))] using h1
  have hij' : (h j)⁻¹ • e i = (h j)⁻¹ • e j := heq ▸ hij
  have heij : e i = e j := by
    simpa only [smul_inv_smul₀ (hpos j).ne'] using congrArg (h j • ·) hij'
  exact hinj heij

private theorem wulff_norm_lt_of_upper {B : ℝ} (hB : 0 < B)
    (hupper : ∀ e : Pt d, eucl e = 1 → M.tension e ≤ ENNReal.ofReal B) :
    ∀ x ∈ M.wulff, ‖x‖ < B := by
  intro x hx
  apply (norm_le_eucl x).trans_lt
  by_contra! hle
  obtain ⟨e, he, eq⟩ := Model.support_direction x (hB.trans_le hle)
  have h' := (hx e he).trans_le (hupper e he)
  rw [eq, ENNReal.ofReal_lt_ofReal_iff hB] at h'
  exact h'.not_ge hle

private theorem exists_violating_normal (ab : Profiles M) {η : ℝ} (he : 0 < η)
    {x : Pt d} (hx : x ∉ (1 + η) • M.wulff) :
    ∃ u : {e : Pt d // eucl e = 1}, (M.tension u.1).toReal < x ⬝ᵥ u.1 := by
  obtain ⟨a, ha, _, _, hbounds⟩ := Model.tension_bounds ab
  have hs : 0 < 1 + η := by linarith
  by_contra! hle
  apply hx
  refine mem_smul_set.mpr ⟨(1 + η)⁻¹ • x, (Model.wulff_iff ab _).mpr fun e heu => ?_,
    smul_inv_smul₀ hs.ne' x⟩
  have htop : M.tension e ≠ ∞ := ((hbounds e heu).2.trans_lt ENNReal.ofReal_lt_top).ne
  have hpos : 0 < (M.tension e).toReal :=
    ENNReal.toReal_pos (((ENNReal.ofReal_pos.mpr ha).trans_le (hbounds e heu).1).ne') htop
  have hxe : x ⬝ᵥ e ≤ (M.tension e).toReal := hle ⟨e, heu⟩
  rw [Model.homogeneous_unit heu, smul_dotProduct, smul_eq_mul, inv_mul_lt_iff₀ hs]
  linarith [mul_pos he hpos]

private theorem finite_support_cover (ab : Profiles M) {η : ℝ} (he : 0 < η) :
    ∃ (k : ℕ) (e : Fin (k + 1) → Pt d) (R : ℝ),
      (∀ i, eucl (e i) = 1) ∧
      Function.Injective e ∧
      0 < R ∧
      (∀ x : Pt d, (∀ i, x ⬝ᵥ e i ≤ (M.tension (e i)).toReal) → ‖x‖ < R) ∧
      {x : Pt d | ∀ i, x ⬝ᵥ e i ≤ (M.tension (e i)).toReal} ⊆ (1 + η) • M.wulff := by
  obtain ⟨a, ha, B, hB, hbounds⟩ := Model.tension_bounds ab
  have hs : 0 < 1 + η := by linarith
  let R : ℝ := (1 + η) * B
  have hR : 0 < R := mul_pos hs hB
  have hw_norm : ∀ z ∈ (1 + η) • M.wulff, ‖z‖ < R := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_smul_set.mp hz
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_lt_mul_of_pos_left
      (wulff_norm_lt_of_upper hB (fun e heu => (hbounds e heu).2) x hx) hs
  let S := {e : Pt d // eucl e = 1}
  let K : Set (Pt d) := Metric.closedBall (0 : Pt d) R \ ((1 + η) • M.wulff)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : Pt d) R).diff ((Model.wulff_open ab).smul₀ hs.ne')
  let U : S → Set (Pt d) := fun u => {x : Pt d | (M.tension u.1).toReal < x ⬝ᵥ u.1}
  have hU_open : ∀ u : S, IsOpen (U u) := fun u =>
    isOpen_lt continuous_const (continuous_id.dotProduct continuous_const)
  have hK_cover : K ⊆ ⋃ u : S, U u := by
    intro x hx
    rw [mem_iUnion]
    exact exists_violating_normal ab he hx.2
  obtain ⟨t, ht⟩ := hK_compact.elim_finite_subcover U hU_open hK_cover
  have ht_ne : t.Nonempty := by
    let i₀ : Fin d := ⟨0, by have := M.gas.dim; omega⟩
    let x₀ : Pt d := fun _ => R
    have hx₀_norm : ‖x₀‖ = R := le_antisymm
      ((pi_norm_le_iff_of_nonneg hR.le).mpr fun _ => by simp [x₀, abs_of_pos hR])
      (calc R = ‖x₀ i₀‖ := (Real.norm_of_nonneg hR.le).symm
        _ ≤ ‖x₀‖ := norm_le_pi_norm x₀ i₀)
    have hx₀_K : x₀ ∈ K := by
      refine ⟨?_, fun h => (hw_norm x₀ h).ne hx₀_norm⟩
      rw [Metric.mem_closedBall, dist_zero_right, hx₀_norm]
    have hx₀_U := ht hx₀_K
    simp only [mem_iUnion, exists_prop] at hx₀_U
    obtain ⟨u₀, hu₀, _⟩ := hx₀_U
    exact ⟨u₀, hu₀⟩
  have hcard_pos : 0 < t.card := ht_ne.card_pos
  let k : ℕ := t.card - 1
  have hk : t.card = k + 1 := by omega
  let φ : Fin (k + 1) ≃ {u : S // u ∈ t} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hk)).symm
  let e : Fin (k + 1) → Pt d := fun i => (φ i).1.1
  have hunit : ∀ i, eucl (e i) = 1 := fun i => (φ i).1.2
  have hinj : Function.Injective e := fun i j hij =>
    φ.injective (Subtype.ext (Subtype.ext hij))
  have hτ_pos : ∀ i, 0 < (M.tension (e i)).toReal := by
    intro i
    have htop : M.tension (e i) ≠ ∞ :=
      ((hbounds (e i) (hunit i)).2.trans_lt ENNReal.ofReal_lt_top).ne
    exact ENNReal.toReal_pos
      (((ENNReal.ofReal_pos.mpr ha).trans_le (hbounds (e i) (hunit i)).1).ne') htop
  have hK_fin : ∀ x ∈ K, ∃ i : Fin (k + 1), (M.tension (e i)).toReal < x ⬝ᵥ e i := by
    intro x hx
    have hxU := ht hx
    simp only [mem_iUnion, exists_prop] at hxU
    obtain ⟨u, hu, hux⟩ := hxU
    refine ⟨φ.symm ⟨u, hu⟩, ?_⟩
    have heq : e (φ.symm ⟨u, hu⟩) = u.1 := by simp [e]
    rw [heq]
    exact hux
  have hQ_norm : ∀ x : Pt d, (∀ i, x ⬝ᵥ e i ≤ (M.tension (e i)).toReal) → ‖x‖ < R := by
    intro x hx
    by_contra! hRx
    have hx_pos : 0 < ‖x‖ := hR.trans_le hRx
    let c : ℝ := R / ‖x‖
    have hc_pos : 0 < c := div_pos hR hx_pos
    have hc_le : c ≤ 1 := (div_le_one hx_pos).mpr hRx
    let y : Pt d := c • x
    have hy_norm : ‖y‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le, div_mul_cancel₀ _ hx_pos.ne']
    have hy_K : y ∈ K := by
      refine ⟨?_, fun hy_w => (hw_norm y hy_w).ne hy_norm⟩
      rw [Metric.mem_closedBall, dist_zero_right, hy_norm]
    obtain ⟨i, hi⟩ := hK_fin y hy_K
    have hy_le : y ⬝ᵥ e i ≤ (M.tension (e i)).toReal := by
      rw [smul_dotProduct, smul_eq_mul]
      calc c * (x ⬝ᵥ e i) ≤ c * (M.tension (e i)).toReal :=
            mul_le_mul_of_nonneg_left (hx i) hc_pos.le
        _ ≤ 1 * (M.tension (e i)).toReal :=
            mul_le_mul_of_nonneg_right hc_le (hτ_pos i).le
        _ = (M.tension (e i)).toReal := one_mul _
    exact hi.not_ge hy_le
  have hQ_sub : {x : Pt d | ∀ i, x ⬝ᵥ e i ≤ (M.tension (e i)).toReal} ⊆ (1 + η) • M.wulff := by
    intro x hx
    by_contra hx_not
    have hx_K : x ∈ K := by
      refine ⟨?_, hx_not⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hQ_norm x hx).le
    obtain ⟨i, hi⟩ := hK_fin x hx_K
    exact hi.not_ge (hx i)
  exact ⟨k, e, R, hunit, hinj, hR, hQ_norm, hQ_sub⟩

theorem support_planes (hM : M.Conditions) (ab : Profiles M)
    {η : ℝ} (he : 0 < η) :
    ∃ (P : Faces d) (b : ℝ), 0 < b ∧ P.fitted M b ∧
      (d:ℝ)*b ≤ (1+η)*M.κ := by
  let _ := hM
  have hd_pos : 0 < d := by have := M.gas.dim; omega
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hs_pos : 0 < 1 + η := by linarith
  obtain ⟨a, ha, _, _, hbounds⟩ := Model.tension_bounds ab
  obtain ⟨k, e, R, hunit, hinj, hR_pos, hQ_norm, hQ_sub⟩ := finite_support_cover ab he
  let τ : Fin (k + 1) → ℝ := fun i => (M.tension (e i)).toReal
  have htop : ∀ i, M.tension (e i) ≠ ∞ := fun i =>
    ((hbounds (e i) (hunit i)).2.trans_lt ENNReal.ofReal_lt_top).ne
  have hτ_pos : ∀ i, 0 < τ i := fun i =>
    ENNReal.toReal_pos
      (((ENNReal.ofReal_pos.mpr ha).trans_le (hbounds (e i) (hunit i)).1).ne') (htop i)
  let Q : Set (Pt d) := {x : Pt d | ∀ i, x ⬝ᵥ e i ≤ τ i}
  have hW_sub_Q : M.wulff ⊆ Q := by
    intro x hx i
    have hlt := (Model.wulff_iff ab x).mp hx (e i) (hunit i)
    rw [Model.homogeneous_unit (hunit i)] at hlt
    exact hlt.le
  have hvol_W : 0 < volume.real M.wulff := Model.volume_pos (Model.tension_bounds ab)
  have hvol_W_pos : 0 < volume M.wulff := (ENNReal.toReal_pos_iff.mp hvol_W).1
  have hvol_W_ne_top : volume M.wulff ≠ ∞ := (ENNReal.toReal_pos_iff.mp hvol_W).2.ne
  have hvol_dil : volume ((1 + η) • M.wulff) = ENNReal.ofReal ((1 + η) ^ d) * volume M.wulff := by
    rw [Measure.addHaar_smul, show Module.finrank ℝ (Pt d) = d by simp [Pt],
      abs_of_pos (pow_pos hs_pos d)]
  have hQ_le_dil : volume Q ≤ ENNReal.ofReal ((1 + η) ^ d) * volume M.wulff :=
    (measure_mono hQ_sub).trans_eq hvol_dil
  have hdil_ne_top : ENNReal.ofReal ((1 + η) ^ d) * volume M.wulff ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_W_ne_top
  have hQ_ne_top : volume Q ≠ ∞ := ne_top_of_le_ne_top hdil_ne_top hQ_le_dil
  have hQ_pos : 0 < volume Q := hvol_W_pos.trans_le (measure_mono hW_sub_Q)
  let V_Q : ℝ := (volume Q).toReal
  have hVQ_pos : 0 < V_Q := ENNReal.toReal_pos hQ_pos.ne' hQ_ne_top
  have hVQ_le : V_Q ≤ (1 + η) ^ d * volume.real M.wulff := by
    have h1 := ENNReal.toReal_mono hdil_ne_top hQ_le_dil
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hs_pos.le d)] at h1
  let b : ℝ := V_Q ^ ((d : ℝ)⁻¹)
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hVQ_pos _
  have hb_pow : b ^ d = V_Q := Real.rpow_inv_natCast_pow hVQ_pos.le hd_ne
  let h : Fin (k + 1) → ℝ := fun i => b⁻¹ * τ i
  have hh_pos : ∀ i, 0 < h i := fun i => mul_pos (inv_pos.mpr hb_pos) (hτ_pos i)
  have hset : {x : Pt d | ∀ i, x ⬝ᵥ e i ≤ h i} = b⁻¹ • Q := by
    ext x
    rw [mem_smul_set]
    constructor
    · intro hx
      refine ⟨b • x, fun i => ?_, inv_smul_smul₀ hb_pos.ne' x⟩
      rw [smul_dotProduct, smul_eq_mul]
      calc b * (x ⬝ᵥ e i) ≤ b * h i := mul_le_mul_of_nonneg_left (hx i) hb_pos.le
        _ = τ i := mul_inv_cancel_left₀ hb_pos.ne' (τ i)
    · rintro ⟨y, hy, rfl⟩ i
      rw [smul_dotProduct, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hy i) (inv_pos.mpr hb_pos).le
  let P : Faces d := {
    k := k
    e := e
    unit := hunit
    h := h
    pos := hh_pos
    different := normalized_normals_injective hunit hinj hh_pos
    bounded := by
      refine ⟨b⁻¹ * R, mul_pos (inv_pos.mpr hb_pos) hR_pos, fun x hx => ?_⟩
      have hx' : x ∈ b⁻¹ • Q := hset ▸ hx
      obtain ⟨y, hy, rfl⟩ := mem_smul_set.mp hx'
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hb_pos).le]
      exact mul_le_mul_of_nonneg_left (hQ_norm y hy).le (inv_pos.mpr hb_pos).le
    normalized := by
      rw [hset, Measure.addHaar_smul, show Module.finrank ℝ (Pt d) = d by simp [Pt],
        abs_of_pos (pow_pos (inv_pos.mpr hb_pos) d),
        ← ENNReal.ofReal_toReal hQ_ne_top,
        ← ENNReal.ofReal_mul (pow_nonneg (inv_pos.mpr hb_pos).le d),
        inv_pow, hb_pow, inv_mul_cancel₀ hVQ_pos.ne', ENNReal.ofReal_one]
  }
  refine ⟨P, b, hb_pos, ?_, ?_⟩
  · intro i
    change M.tension (e i) = ENNReal.ofReal (b * (b⁻¹ * τ i))
    rw [mul_inv_cancel_left₀ hb_pos.ne', ENNReal.ofReal_toReal (htop i)]
  · have hb_le : b ≤ (1 + η) * volume.real M.wulff ^ ((d : ℝ)⁻¹) := by
      calc b = V_Q ^ ((d : ℝ)⁻¹) := rfl
        _ ≤ ((1 + η) ^ d * volume.real M.wulff) ^ ((d : ℝ)⁻¹) :=
          Real.rpow_le_rpow hVQ_pos.le hVQ_le (by positivity)
        _ = ((1 + η) ^ d) ^ ((d : ℝ)⁻¹) * volume.real M.wulff ^ ((d : ℝ)⁻¹) :=
          Real.mul_rpow (pow_nonneg hs_pos.le d) hvol_W.le
        _ = (1 + η) * volume.real M.wulff ^ ((d : ℝ)⁻¹) := by
          rw [← Real.rpow_natCast (1 + η) d, ← Real.rpow_mul hs_pos.le,
            mul_inv_cancel₀ hd_real_pos.ne', Real.rpow_one]
    calc (d : ℝ) * b ≤ (d : ℝ) * ((1 + η) * volume.real M.wulff ^ ((d : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left hb_le hd_real_pos.le
      _ = (1 + η) * ((d : ℝ) * volume.real M.wulff ^ ((d : ℝ)⁻¹)) := by ring
      _ = (1 + η) * M.κ := rfl

end RoundDrops
