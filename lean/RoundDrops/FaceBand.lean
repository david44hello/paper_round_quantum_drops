-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Layer

/-!
# Localizing the active faces in a polytope
-/

@[expose] public section
open MeasureTheory Filter Topology Set QuantumVDW RoundDrops.Published
open scoped ENNReal Pointwise
noncomputable section
namespace RoundDrops
variable {d : ℕ} {M : Model d}

private theorem W_rho_toENNReal (hM : M.Conditions) : (M.W M.ρ).toENNReal = 0 := by
  rw [hM.well, EReal.toENNReal_zero]

private theorem W_zero_toENNReal (hM : M.Conditions) : (M.W 0).toENNReal = 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 M.ρ := ⟨le_rfl, hM.positive.le⟩
  rw [← Model.price_eq hM h0, Model.price_zero hM, EReal.coe_zero, EReal.toENNReal_zero]

private theorem norm_le_one_of_J_ne_zero {z : Pt d} (hz : M.J z ≠ 0) : ‖z‖ ≤ 1 := by
  have hJz : M.gas.J z ≠ 0 := by
    intro h0
    apply hz
    simp [Model.J, h0]
  have hmem : z ∈ Set.univ.pi (fun _ : Fin d => Icc (-1 : ℝ) 1) := by
    by_contra hnot
    exact hJz (M.gas.long.support z hnot)
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have hj : z j ∈ Icc (-1 : ℝ) 1 := Set.mem_univ_pi.mp hmem j
  rw [Real.norm_eq_abs, abs_le]
  exact hj

private theorem snap_sub_dist_le_two {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (x : Pt d) {z : Pt d} (hz : ‖z‖ ≤ 1) :
    ‖snap δ (x - z) - x‖ ≤ 2 := by
  have h1 : snap δ (x - z) - x = (snap δ (x - z) - (x - z)) - z := by abel
  have h2 : ‖snap δ (x - z) - (x - z)‖ ≤ δ := snap_close hδ0 (x - z)
  calc ‖snap δ (x - z) - x‖
      = ‖(snap δ (x - z) - (x - z)) - z‖ := by rw [h1]
    _ ≤ ‖snap δ (x - z) - (x - z)‖ + ‖z‖ := norm_sub_le _ _
    _ ≤ 2 := by linarith

private theorem localEnergy_eq_zero_of_const (v : Pt d → ℝ) {x : Pt d} {c : ℝ}
    (hW : (M.W c).toENNReal = 0) (hx : v x = c)
    (hxz : ∀ z : Pt d, ‖z‖ ≤ 1 → v (x - z) = c) :
    localEnergy M v x = 0 := by
  have hint : ∀ z : Pt d, ENNReal.ofReal (M.J z * (v x - v (x - z)) ^ 2) = 0 := by
    intro z
    by_cases hJ : M.J z = 0
    · simp [hJ]
    · have hz : ‖z‖ ≤ 1 := norm_le_one_of_J_ne_zero hJ
      rw [hx, hxz z hz]
      simp
  unfold localEnergy
  simp only [hint]
  rw [lintegral_zero, hx, hW, ENNReal.zero_div, add_zero]

private theorem plane_eq_level_sub_mul (P : Faces d) (i : P.I) (r : ℝ) (y : Pt d) :
    P.plane i r y = (P.level i y - r) * P.h i := by
  have hne : P.h i ≠ 0 := ne_of_gt (P.pos i)
  unfold Faces.plane Faces.level
  rw [sub_mul, div_mul_cancel₀ _ hne]

private theorem g_plane_eq_rho {P : Faces d} {b η : ℝ} (U : M.ProfileFamily P b η)
    {C H : ℝ} (hC_pos : 0 < C)
    (hC : ∀ i : P.I, ∀ x y : Pt d, |P.level i x - P.level i y| ≤ C * ‖x - y‖)
    (hH : ∀ i : P.I, U.width ≤ (H - 2 * C) * P.h i)
    {i : P.I} {r : ℝ} {x y : Pt d}
    (hl : P.level i x ≤ r - H) (hy : ‖y - x‖ ≤ 2) :
    U.g i (P.plane i r y) = M.ρ := by
  apply U.left i
  have hdiff : P.level i y - P.level i x ≤ 2 * C := by
    have h1 : P.level i y - P.level i x ≤ |P.level i y - P.level i x| := le_abs_self _
    have h2 : |P.level i y - P.level i x| ≤ C * ‖y - x‖ := hC i y x
    have h3 : C * ‖y - x‖ ≤ C * 2 := mul_le_mul_of_nonneg_left hy hC_pos.le
    linarith
  have hlev : H - 2 * C ≤ r - P.level i y := by linarith
  have hmul : (H - 2 * C) * P.h i ≤ (r - P.level i y) * P.h i :=
    mul_le_mul_of_nonneg_right hlev (P.pos i).le
  have hplane : P.plane i r y = (P.level i y - r) * P.h i :=
    plane_eq_level_sub_mul P i r y
  have hneg : (r - P.level i y) * P.h i = -P.plane i r y := by
    rw [hplane]
    ring
  have hw : U.width ≤ -P.plane i r y := by
    calc U.width
        ≤ (H - 2 * C) * P.h i := hH i
      _ ≤ (r - P.level i y) * P.h i := hmul
      _ = -P.plane i r y := hneg
  linarith

private theorem g_plane_eq_zero {P : Faces d} {b η : ℝ} (U : M.ProfileFamily P b η)
    {C H : ℝ} (hC_pos : 0 < C)
    (hC : ∀ i : P.I, ∀ x y : Pt d, |P.level i x - P.level i y| ≤ C * ‖x - y‖)
    (hH : ∀ i : P.I, U.width ≤ (H - 2 * C) * P.h i)
    {i : P.I} {r : ℝ} {x y : Pt d}
    (hl : r + H ≤ P.level i x) (hy : ‖y - x‖ ≤ 2) :
    U.g i (P.plane i r y) = 0 := by
  apply U.right i
  have hdiff : P.level i x - P.level i y ≤ 2 * C := by
    have h1 : P.level i x - P.level i y ≤ |P.level i y - P.level i x| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    have h2 : |P.level i y - P.level i x| ≤ C * ‖y - x‖ := hC i y x
    have h3 : C * ‖y - x‖ ≤ C * 2 := mul_le_mul_of_nonneg_left hy hC_pos.le
    linarith
  have hlev : H - 2 * C ≤ P.level i y - r := by linarith
  have hmul : (H - 2 * C) * P.h i ≤ (P.level i y - r) * P.h i :=
    mul_le_mul_of_nonneg_right hlev (P.pos i).le
  have hplane : P.plane i r y = (P.level i y - r) * P.h i :=
    plane_eq_level_sub_mul P i r y
  calc U.width
      ≤ (H - 2 * C) * P.h i := hH i
    _ ≤ (P.level i y - r) * P.h i := hmul
    _ = P.plane i r y := hplane.symm

private theorem trial_sub_eq_rho {P : Faces d} {b η : ℝ} (U : M.ProfileFamily P b η)
    {C H : ℝ} (hC_pos : 0 < C)
    (hC : ∀ i : P.I, ∀ x y : Pt d, |P.level i x - P.level i y| ≤ C * ‖x - y‖)
    (hH : ∀ i : P.I, U.width ≤ (H - 2 * C) * P.h i)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {r : ℝ} {x z : Pt d} (hx : P.gauge x ≤ r - H) (hz : ‖z‖ ≤ 1) :
    U.trial δ r (x - z) = M.ρ := by
  rcases U.minimizes δ r (x - z) with ⟨i, hi⟩
  rw [hi]
  unfold Model.ProfileFamily.face
  have hl : P.level i x ≤ r - H := (P.level_le i x).trans hx
  have hy : ‖snap δ (x - z) - x‖ ≤ 2 := snap_sub_dist_le_two hδ0 hδ1 x hz
  exact g_plane_eq_rho U hC_pos hC hH hl hy

private theorem trial_sub_eq_zero {P : Faces d} {b η : ℝ} (U : M.ProfileFamily P b η)
    {C H : ℝ} (hC_pos : 0 < C)
    (hC : ∀ i : P.I, ∀ x y : Pt d, |P.level i x - P.level i y| ≤ C * ‖x - y‖)
    (hH : ∀ i : P.I, U.width ≤ (H - 2 * C) * P.h i)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {r : ℝ} {x z : Pt d} (hx : r + H ≤ P.gauge x) (hz : ‖z‖ ≤ 1) :
    U.trial δ r (x - z) = 0 := by
  rcases P.maximizing x with ⟨i, hi⟩
  have hl : r + H ≤ P.level i x := by linarith
  have hy : ‖snap δ (x - z) - x‖ ≤ 2 := snap_sub_dist_le_two hδ0 hδ1 x hz
  have hface : U.face i δ r (x - z) = 0 := by
    unfold Model.ProfileFamily.face
    exact g_plane_eq_zero U hC_pos hC hH hl hy
  have hle : U.trial δ r (x - z) ≤ U.face i δ r (x - z) := U.trial_le i δ r (x - z)
  have hge : 0 ≤ U.trial δ r (x - z) := (U.trial_values δ r (x - z)).1
  linarith

private theorem min_sq_sub_le_sum_of_le {ι : Type*} [Fintype ι] {p q : ι → ℝ} {a b : ℝ}
    (hab : a ≤ b) (ha_min : ∃ i : ι, a = p i) (hb_le : ∀ i : ι, b ≤ q i) :
    (a - b) ^ 2 ≤ ∑ i : ι, (p i - q i) ^ 2 := by
  rcases ha_min with ⟨i₀, rfl⟩
  have hu : 0 ≤ b - p i₀ := sub_nonneg.mpr hab
  have huv : b - p i₀ ≤ q i₀ - p i₀ := sub_le_sub_right (hb_le i₀) (p i₀)
  have hsq : (p i₀ - b) ^ 2 ≤ (p i₀ - q i₀) ^ 2 := by
    have hmul : (b - p i₀) * (b - p i₀) ≤ (q i₀ - p i₀) * (q i₀ - p i₀) :=
      mul_le_mul huv huv hu (hu.trans huv)
    have h1 : (p i₀ - b) ^ 2 = (b - p i₀) * (b - p i₀) := by ring
    have h2 : (p i₀ - q i₀) ^ 2 = (q i₀ - p i₀) * (q i₀ - p i₀) := by ring
    linarith
  exact hsq.trans (Finset.single_le_sum (fun i _ => sq_nonneg (p i - q i)) (Finset.mem_univ i₀))

private theorem min_sq_sub_le_sum {ι : Type*} [Fintype ι] {p q : ι → ℝ} {a b : ℝ}
    (ha_min : ∃ i : ι, a = p i) (ha_le : ∀ i : ι, a ≤ p i)
    (hb_min : ∃ i : ι, b = q i) (hb_le : ∀ i : ι, b ≤ q i) :
    (a - b) ^ 2 ≤ ∑ i : ι, (p i - q i) ^ 2 := by
  rcases le_total a b with hab | hba
  · exact min_sq_sub_le_sum_of_le hab ha_min hb_le
  · calc (a - b) ^ 2
        = (b - a) ^ 2 := by ring
      _ ≤ ∑ i : ι, (q i - p i) ^ 2 := min_sq_sub_le_sum_of_le hba hb_min ha_le
      _ = ∑ i : ι, (p i - q i) ^ 2 := Finset.sum_congr rfl (fun i _ => by ring)

private theorem measurable_face_integrand {P : Faces d} {b η : ℝ}
    (U : M.ProfileFamily P b η) (i : P.I) (δ r : ℝ) (x : Pt d) :
    Measurable (fun z : Pt d =>
      ENNReal.ofReal (M.J z * (U.face i δ r x - U.face i δ r (x - z)) ^ 2)) := by
  have hface : Measurable (U.face i δ r) := (U.face_measurable i δ).of_uncurry_left
  have hsub : Measurable (fun z : Pt d => x - z) := measurable_const.sub measurable_id
  have hcomp : Measurable (fun z : Pt d => U.face i δ r (x - z)) := hface.comp hsub
  have hdiff : Measurable (fun z : Pt d => U.face i δ r x - U.face i δ r (x - z)) :=
    measurable_const.sub hcomp
  have hprod : Measurable (fun z : Pt d => M.J z * (U.face i δ r x - U.face i δ r (x - z)) ^ 2) :=
    M.J_meas.mul (hdiff.pow_const 2)
  exact hprod.ennreal_ofReal

private theorem localEnergy_trial_le_sum (hM : M.Conditions) {P : Faces d} {b η : ℝ}
    (U : M.ProfileFamily P b η) (δ r : ℝ) (x : Pt d) :
    localEnergy M (U.trial δ r) x ≤ ∑ i : P.I, localEnergy M (U.face i δ r) x := by
  have hW : (M.W (U.trial δ r x)).toENNReal ≤
      ∑ i : P.I, (M.W (U.face i δ r x)).toENNReal := by
    rcases U.minimizes δ r x with ⟨i₀, hi₀⟩
    rw [hi₀]
    exact Finset.single_le_sum (f := fun i => (M.W (U.face i δ r x)).toENNReal)
      (fun _ _ => bot_le) (Finset.mem_univ i₀)
  have hint_pt : ∀ z : Pt d,
      ENNReal.ofReal (M.J z * (U.trial δ r x - U.trial δ r (x - z)) ^ 2) ≤
        ∑ i : P.I, ENNReal.ofReal (M.J z * (U.face i δ r x - U.face i δ r (x - z)) ^ 2) := by
    intro z
    have hsq : (U.trial δ r x - U.trial δ r (x - z)) ^ 2 ≤
        ∑ i : P.I, (U.face i δ r x - U.face i δ r (x - z)) ^ 2 :=
      min_sq_sub_le_sum (U.minimizes δ r x) (fun i => U.trial_le i δ r x)
        (U.minimizes δ r (x - z)) (fun i => U.trial_le i δ r (x - z))
    have hJ : 0 ≤ M.J z := Model.J_nonneg hM z
    have hmul : M.J z * (U.trial δ r x - U.trial δ r (x - z)) ^ 2 ≤
        ∑ i : P.I, M.J z * (U.face i δ r x - U.face i δ r (x - z)) ^ 2 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsq hJ
    calc ENNReal.ofReal (M.J z * (U.trial δ r x - U.trial δ r (x - z)) ^ 2)
        ≤ ENNReal.ofReal (∑ i : P.I, M.J z * (U.face i δ r x - U.face i δ r (x - z)) ^ 2) :=
          ENNReal.ofReal_le_ofReal hmul
      _ = ∑ i : P.I, ENNReal.ofReal (M.J z * (U.face i δ r x - U.face i δ r (x - z)) ^ 2) :=
          ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hJ (sq_nonneg _))
  have hint : (∫⁻ z, ENNReal.ofReal (M.J z * (U.trial δ r x - U.trial δ r (x - z)) ^ 2)) / 4 ≤
      ∑ i : P.I, (∫⁻ z, ENNReal.ofReal (M.J z * (U.face i δ r x - U.face i δ r (x - z)) ^ 2)) / 4 := by
    have h1 : (∫⁻ z, ENNReal.ofReal (M.J z * (U.trial δ r x - U.trial δ r (x - z)) ^ 2)) ≤
        ∑ i : P.I, ∫⁻ z, ENNReal.ofReal (M.J z * (U.face i δ r x - U.face i δ r (x - z)) ^ 2) := by
      calc (∫⁻ z, ENNReal.ofReal (M.J z * (U.trial δ r x - U.trial δ r (x - z)) ^ 2))
          ≤ ∫⁻ z, ∑ i : P.I, ENNReal.ofReal (M.J z * (U.face i δ r x - U.face i δ r (x - z)) ^ 2) :=
            lintegral_mono hint_pt
        _ = ∑ i : P.I, ∫⁻ z, ENNReal.ofReal (M.J z * (U.face i δ r x - U.face i δ r (x - z)) ^ 2) :=
            lintegral_finsetSum Finset.univ (fun i _ => measurable_face_integrand U i δ r x)
    rw [← ENNReal.sum_div]
    exact ENNReal.div_le_div_right h1 4
  unfold localEnergy
  rw [Finset.sum_add_distrib]
  exact add_le_add hW hint

theorem active_faces (hM : M.Conditions) {P : Faces d} {b η : ℝ}
    (U : M.ProfileFamily P b η) :
    ∃ H > 0, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ r : ℝ, ∀ x : Pt d,
      (P.gauge x ≤ r-H → U.trial δ r x = M.ρ) ∧
      (r+H < P.gauge x → U.trial δ r x = 0) ∧
      localEnergy M (U.trial δ r) x ≤
        ∑ i : P.I, (P.shell (r-H) (r+H) ∩ P.near i (2*H)).indicator
          (localEnergy M (U.face i δ r)) x := by
  rcases P.gauge_bound with ⟨C, hC_pos, hC⟩
  let hmin : ℝ := Finset.univ.inf' Finset.univ_nonempty P.h
  have hhmin_pos : 0 < hmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun i _ => P.pos i)
  have hhmin_le : ∀ i : P.I, hmin ≤ P.h i :=
    fun i => Finset.inf'_le P.h (Finset.mem_univ i)
  let H : ℝ := C * 3 + U.width / hmin + 1
  have hH_pos : 0 < H := by
    have hw_div_pos : 0 < U.width / hmin := div_pos U.large hhmin_pos
    dsimp only [H]
    linarith
  have hH : ∀ i : P.I, U.width ≤ (H - 2 * C) * P.h i := by
    intro i
    have hw_div_nonneg : 0 ≤ U.width / hmin := div_nonneg U.large.le hhmin_pos.le
    have h1 : U.width = (U.width / hmin) * hmin :=
      (div_mul_cancel₀ U.width (ne_of_gt hhmin_pos)).symm
    have h2 : (U.width / hmin) * hmin ≤ (U.width / hmin) * P.h i :=
      mul_le_mul_of_nonneg_left (hhmin_le i) hw_div_nonneg
    have h3 : U.width / hmin ≤ H - 2 * C := by
      dsimp only [H]
      linarith
    have h4 : (U.width / hmin) * P.h i ≤ (H - 2 * C) * P.h i :=
      mul_le_mul_of_nonneg_right h3 (P.pos i).le
    linarith
  refine ⟨H, hH_pos, fun δ hδ0 hδ1 r x => ?_⟩
  have hzero_norm : ‖(0 : Pt d)‖ ≤ 1 := by
    rw [norm_zero]
    exact zero_le_one
  have hcl1 : P.gauge x ≤ r - H → U.trial δ r x = M.ρ := by
    intro hx
    have h := trial_sub_eq_rho U hC_pos hC hH hδ0 hδ1 hx hzero_norm
    rwa [sub_zero] at h
  have hcl2 : r + H < P.gauge x → U.trial δ r x = 0 := by
    intro hx
    have h := trial_sub_eq_zero U hC_pos hC hH hδ0 hδ1 hx.le hzero_norm
    rwa [sub_zero] at h
  refine ⟨hcl1, hcl2, ?_⟩
  by_cases hlo : P.gauge x ≤ r - H
  · have hzero : localEnergy M (U.trial δ r) x = 0 :=
      localEnergy_eq_zero_of_const (U.trial δ r) (W_rho_toENNReal hM) (hcl1 hlo)
        (fun z hz => trial_sub_eq_rho U hC_pos hC hH hδ0 hδ1 hlo hz)
    rw [hzero]
    exact bot_le
  · by_cases hhi : r + H < P.gauge x
    · have hzero : localEnergy M (U.trial δ r) x = 0 :=
        localEnergy_eq_zero_of_const (U.trial δ r) (W_zero_toENNReal hM) (hcl2 hhi)
          (fun z hz => trial_sub_eq_zero U hC_pos hC hH hδ0 hδ1 hhi.le hz)
      rw [hzero]
      exact bot_le
    · have hg_hi : P.gauge x ≤ r + H := not_lt.mp hhi
      have hshell : x ∈ P.shell (r - H) (r + H) := ⟨hg_hi, hlo⟩
      have hface_ind : ∀ i : P.I,
          localEnergy M (U.face i δ r) x =
            (P.shell (r - H) (r + H) ∩ P.near i (2 * H)).indicator
              (localEnergy M (U.face i δ r)) x := by
        intro i
        by_cases hnear : x ∈ P.near i (2 * H)
        · have hmem : x ∈ P.shell (r - H) (r + H) ∩ P.near i (2 * H) := ⟨hshell, hnear⟩
          exact (Set.indicator_of_mem hmem (localEnergy M (U.face i δ r))).symm
        · have hnot : x ∉ P.shell (r - H) (r + H) ∩ P.near i (2 * H) := fun h => hnear h.2
          rw [Set.indicator_of_notMem hnot (localEnergy M (U.face i δ r))]
          have hnot_le : ¬(P.gauge x - 2 * H ≤ P.level i x) := hnear
          have hlt : P.level i x < P.gauge x - 2 * H := not_le.mp hnot_le
          have hl : P.level i x ≤ r - H := by linarith
          have hfx : U.face i δ r x = M.ρ := by
            have hy : ‖snap δ (x - 0) - x‖ ≤ 2 :=
              snap_sub_dist_le_two hδ0 hδ1 x hzero_norm
            rw [sub_zero] at hy
            unfold Model.ProfileFamily.face
            exact g_plane_eq_rho U hC_pos hC hH hl hy
          have hfxz : ∀ z : Pt d, ‖z‖ ≤ 1 → U.face i δ r (x - z) = M.ρ := by
            intro z hz
            have hy : ‖snap δ (x - z) - x‖ ≤ 2 :=
              snap_sub_dist_le_two hδ0 hδ1 x hz
            unfold Model.ProfileFamily.face
            exact g_plane_eq_rho U hC_pos hC hH hl hy
          exact localEnergy_eq_zero_of_const (U.face i δ r) (W_rho_toENNReal hM) hfx hfxz
      calc localEnergy M (U.trial δ r) x
          ≤ ∑ i : P.I, localEnergy M (U.face i δ r) x :=
            localEnergy_trial_le_sum hM U δ r x
        _ = ∑ i : P.I, (P.shell (r - H) (r + H) ∩ P.near i (2 * H)).indicator
              (localEnergy M (U.face i δ r)) x :=
            Finset.sum_congr rfl (fun i _ => hface_ind i)

end RoundDrops
