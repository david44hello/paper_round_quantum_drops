-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Faces
public import RoundDrops.Jump

/-!
# Truncation of monotone profiles and a uniform density gap
-/

@[expose] public section
open MeasureTheory Filter Topology Set QuantumVDW RoundDrops.Published
open scoped ENNReal Pointwise
noncomputable section
namespace RoundDrops
variable {d : ℕ} {M : Model d}

private theorem eucl_neg_eq (x : Pt d) : eucl (-x) = eucl x := by
  simp [eucl]

private theorem abs_dot_le_of_J_ne_zero {x e : Pt d} (he : eucl e = 1) (hx : M.J x ≠ 0) :
    |x ⬝ᵥ e| ≤ d := by
  have hJ : M.gas.J x ≠ 0 := fun h => hx (by simp [Model.J, h])
  have hmem : x ∈ Set.univ.pi (fun _ : Fin d => Icc (-1 : ℝ) 1) := by
    by_contra hnot
    exact hJ (M.gas.long.support x hnot)
  have hnorm : ‖x‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    rw [Real.norm_eq_abs, abs_le]
    exact hmem i (mem_univ i)
  have heucl : eucl x ≤ d := by
    calc eucl x ≤ (d : ℝ) * ‖x‖ := Packing.eucl_le x
      _ ≤ (d : ℝ) * 1 := mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg d)
      _ = d := mul_one _
  have h1 : x ⬝ᵥ e ≤ eucl x := Model.dot_le_length x e he
  have h2 : -(x ⬝ᵥ e) ≤ eucl x := by
    have := Model.dot_le_length (-x) e he
    rwa [neg_dotProduct, eucl_neg_eq] at this
  exact (abs_le.mpr ⟨by linarith, h1⟩).trans heucl

private theorem W_toENNReal_eq (hM : M.Conditions) {t : ℝ} (ht : t ∈ Icc 0 M.ρ) :
    (M.W t).toENNReal = ENNReal.ofReal (M.price t) := by
  rw [← M.price_eq hM ht, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]

private theorem W_zero_toENNReal (hM : M.Conditions) : (M.W 0).toENNReal = 0 := by
  rw [W_toENNReal_eq hM ⟨le_rfl, hM.positive.le⟩, M.price_zero hM, ENNReal.ofReal_zero]

private theorem W_dense_toENNReal (hM : M.Conditions) : (M.W M.ρ).toENNReal = 0 := by
  rw [W_toENNReal_eq hM ⟨hM.positive.le, le_rfl⟩, M.price_dense hM, ENNReal.ofReal_zero]

private theorem lintegral_ofReal_indicator_Icc {a b c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ s, ENNReal.ofReal ((Icc a b).indicator (fun _ => c) s)) =
      ENNReal.ofReal (c * (b - a)) := by
  have heq : (fun s => ENNReal.ofReal ((Icc a b).indicator (fun _ => c) s)) =
      (Icc a b).indicator (fun _ => ENNReal.ofReal c) := by
    ext s
    by_cases hs : s ∈ Icc a b <;> simp [hs]
  rw [heq, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
    ← ENNReal.ofReal_mul hc]

private theorem interaction_add_bound (hM : M.Conditions) {e : Pt d} (he : eucl e = 1)
    {g f E : ℝ → ℝ} (hE_meas : Measurable E) (hE_nn : ∀ s, 0 ≤ E s)
    (hpoint : ∀ s t : ℝ, |s - t| ≤ d → (f s - f t) ^ 2 ≤ (g s - g t) ^ 2 + E s) :
    (∫⁻ s, ∫⁻ x, ENNReal.ofReal (M.J x * (f s - f (s - x ⬝ᵥ e)) ^ 2)) / 4 ≤
      (∫⁻ s, ∫⁻ x, ENNReal.ofReal (M.J x * (g s - g (s - x ⬝ᵥ e)) ^ 2)) / 4 +
        (ENNReal.ofReal M.α * ∫⁻ s, ENNReal.ofReal (E s)) / 4 := by
  have hinner (s : ℝ) :
      (∫⁻ x, ENNReal.ofReal (M.J x * (f s - f (s - x ⬝ᵥ e)) ^ 2)) ≤
        ENNReal.ofReal M.α * ENNReal.ofReal (E s) +
          ∫⁻ x, ENNReal.ofReal (M.J x * (g s - g (s - x ⬝ᵥ e)) ^ 2) := by
    have hle : ∀ x : Pt d,
        ENNReal.ofReal (M.J x * (f s - f (s - x ⬝ᵥ e)) ^ 2) ≤
          ENNReal.ofReal (E s) * ENNReal.ofReal (M.J x) +
            ENNReal.ofReal (M.J x * (g s - g (s - x ⬝ᵥ e)) ^ 2) := by
      intro x
      by_cases hJx : M.J x = 0
      · simp [hJx]
      · have hdot : |s - (s - x ⬝ᵥ e)| ≤ d := by
          simpa only [sub_sub_cancel] using abs_dot_le_of_J_ne_zero he hJx
        have hJnn := M.J_nonneg hM x
        have h1 : M.J x * (f s - f (s - x ⬝ᵥ e)) ^ 2 ≤
            E s * M.J x + M.J x * (g s - g (s - x ⬝ᵥ e)) ^ 2 := by
          nlinarith [hpoint s (s - x ⬝ᵥ e) hdot]
        refine (ENNReal.ofReal_le_ofReal h1).trans (ENNReal.ofReal_add_le.trans ?_)
        rw [ENNReal.ofReal_mul (hE_nn s)]
    refine (lintegral_mono hle).trans ?_
    rw [lintegral_add_left (M.J_meas.ennreal_ofReal.const_mul _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, M.J_mass hM,
      mul_comm (ENNReal.ofReal (E s))]
  have houter :
      (∫⁻ s, ∫⁻ x, ENNReal.ofReal (M.J x * (f s - f (s - x ⬝ᵥ e)) ^ 2)) ≤
        (∫⁻ s, ∫⁻ x, ENNReal.ofReal (M.J x * (g s - g (s - x ⬝ᵥ e)) ^ 2)) +
          ENNReal.ofReal M.α * ∫⁻ s, ENNReal.ofReal (E s) := by
    refine (lintegral_mono hinner).trans ?_
    rw [lintegral_add_left (hE_meas.ennreal_ofReal.const_mul _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, add_comm]
  rw [← ENNReal.add_div]
  gcongr

private def cutProfile (ρ : ℝ) (g : ℝ → ℝ) (m s : ℝ) : ℝ :=
  if s ≤ -m then ρ else if m ≤ s then 0 else g s

private theorem cutProfile_left {ρ : ℝ} {g : ℝ → ℝ} {m s : ℝ} (hs : s ≤ -m) :
    cutProfile ρ g m s = ρ := by
  simp [cutProfile, hs]

private theorem cutProfile_right {ρ : ℝ} {g : ℝ → ℝ} {m s : ℝ} (hm : 0 < m) (hs : m ≤ s) :
    cutProfile ρ g m s = 0 := by
  have h : ¬ (s ≤ -m) := by linarith
  simp [cutProfile, h, hs]

private theorem cutProfile_mid {ρ : ℝ} {g : ℝ → ℝ} {m s : ℝ} (hs1 : -m < s) (hs2 : s < m) :
    cutProfile ρ g m s = g s := by
  have h1 : ¬ (s ≤ -m) := by linarith
  have h2 : ¬ (m ≤ s) := by linarith
  simp [cutProfile, h1, h2]

private theorem cutProfile_mem (hM : M.Conditions) {g : ℝ → ℝ} (hg : M.profile g)
    (m s : ℝ) : cutProfile M.ρ g m s ∈ Icc 0 M.ρ := by
  unfold cutProfile
  split_ifs
  · exact ⟨hM.positive.le, le_rfl⟩
  · exact ⟨le_rfl, hM.positive.le⟩
  · exact hg.2.1 s

private theorem cutProfile_antitone (hM : M.Conditions) {g : ℝ → ℝ} (hg : M.profile g)
    (hanti : Antitone g) {m : ℝ} (hm : 0 < m) : Antitone (cutProfile M.ρ g m) := by
  intro s t hst
  by_cases hs : s ≤ -m
  · rw [cutProfile_left hs]
    exact (cutProfile_mem hM hg m t).2
  · by_cases ht : m ≤ t
    · rw [cutProfile_right hm ht]
      exact (cutProfile_mem hM hg m s).1
    · have hs' : -m < s := not_le.mp hs
      have ht' : t < m := not_le.mp ht
      rw [cutProfile_mid hs' (hst.trans_lt ht'), cutProfile_mid (hs'.trans_le hst) ht']
      exact hanti hst

private theorem cutProfile_profile (hM : M.Conditions) {g : ℝ → ℝ} (hg : M.profile g)
    {m : ℝ} (hm : 0 < m) : M.profile (cutProfile M.ρ g m) := by
  refine ⟨?_, cutProfile_mem hM hg m, ?_, ?_⟩
  · exact Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Ici measurable_const hg.1)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (-m)] with s hs
    exact (cutProfile_left hs).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with s hs
    exact (cutProfile_right hm hs).symm

private theorem cutProfile_potential_le (hM : M.Conditions) (g : ℝ → ℝ) (m : ℝ) :
    (∫⁻ s, (M.W (cutProfile M.ρ g m s)).toENNReal) ≤ ∫⁻ s, (M.W (g s)).toENNReal := by
  apply lintegral_mono
  intro s
  dsimp only [cutProfile]
  split_ifs
  · simp [W_dense_toENNReal hM]
  · simp [W_zero_toENNReal hM]
  · exact le_rfl

private theorem cutProfile_sq_bound {g : ℝ → ℝ} (hg : M.profile g)
    (hanti : Antitone g) {m : ℝ} (hm : 2 * (d : ℝ) + 1 ≤ m) :
    ∀ s t : ℝ, |s - t| ≤ d →
      (cutProfile M.ρ g m s - cutProfile M.ρ g m t) ^ 2 ≤
        (g s - g t) ^ 2 +
          ((Icc (-m - d) (-m + d)).indicator (fun _ => (M.ρ - g (-m + d)) ^ 2) s +
            (Icc (m - d) (m + d)).indicator (fun _ => (g (m - d)) ^ 2) s) := by
  intro s t hst
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hm0 : 0 < m := by linarith
  obtain ⟨hst1, hst2⟩ := abs_le.mp hst
  set L := (M.ρ - g (-m + d)) ^ 2
  set R := (g (m - d)) ^ 2
  set EL := (Icc (-m - d) (-m + d)).indicator (fun _ => L) s
  set ER := (Icc (m - d) (m + d)).indicator (fun _ => R) s
  have hEL : 0 ≤ EL := indicator_nonneg (fun _ _ => sq_nonneg _) s
  have hER : 0 ≤ ER := indicator_nonneg (fun _ _ => sq_nonneg _) s
  rcases le_or_gt s (-m) with hs1 | hs1
  · rw [cutProfile_left hs1]
    rcases le_or_gt t (-m) with ht1 | ht1
    · rw [cutProfile_left ht1]
      nlinarith [sq_nonneg (g s - g t)]
    · have ht2 : t < m := by linarith
      rw [cutProfile_mid ht1 ht2]
      have hsL : s ∈ Icc (-m - d) (-m + d) := ⟨by linarith, by linarith⟩
      have hEL_eq : EL = L := indicator_of_mem hsL _
      have hgt1 : g (-m + d) ≤ g t := hanti (by linarith)
      have hgt2 : g t ≤ M.ρ := (hg.2.1 t).2
      nlinarith [sq_nonneg (g s - g t)]
  · rcases le_or_gt m s with hs2 | hs2
    · rw [cutProfile_right hm0 hs2]
      rcases le_or_gt m t with ht2 | ht2
      · rw [cutProfile_right hm0 ht2]
        nlinarith [sq_nonneg (g s - g t)]
      · have ht1 : -m < t := by linarith
        rw [cutProfile_mid ht1 ht2]
        have hsR : s ∈ Icc (m - d) (m + d) := ⟨by linarith, by linarith⟩
        have hER_eq : ER = R := indicator_of_mem hsR _
        have hgt1 : 0 ≤ g t := (hg.2.1 t).1
        have hgt2 : g t ≤ g (m - d) := hanti (by linarith)
        nlinarith [sq_nonneg (g s - g t)]
    · rw [cutProfile_mid hs1 hs2]
      rcases le_or_gt t (-m) with ht1 | ht1
      · rw [cutProfile_left ht1]
        have hsL : s ∈ Icc (-m - d) (-m + d) := ⟨by linarith, by linarith⟩
        have hEL_eq : EL = L := indicator_of_mem hsL _
        have hgs1 : g (-m + d) ≤ g s := hanti (by linarith)
        have hgs2 : g s ≤ M.ρ := (hg.2.1 s).2
        nlinarith [sq_nonneg (g s - g t)]
      · rcases le_or_gt m t with ht2 | ht2
        · rw [cutProfile_right hm0 ht2]
          have hsR : s ∈ Icc (m - d) (m + d) := ⟨by linarith, by linarith⟩
          have hER_eq : ER = R := indicator_of_mem hsR _
          have hgs1 : 0 ≤ g s := (hg.2.1 s).1
          have hgs2 : g s ≤ g (m - d) := hanti (by linarith)
          nlinarith [sq_nonneg (g s - g t)]
        · rw [cutProfile_mid ht1 ht2]
          linarith

private theorem cutProfile_energy (hM : M.Conditions) {e : Pt d} (he : eucl e = 1)
    {g : ℝ → ℝ} (hg : M.profile g) (hanti : Antitone g) {m : ℝ} (hm : 2 * (d : ℝ) + 1 ≤ m) :
    M.profileEnergy e (cutProfile M.ρ g m) ≤
      M.profileEnergy e g +
        ENNReal.ofReal (M.α * (d : ℝ) / 2 * ((M.ρ - g (-m + d)) ^ 2 + (g (m - d)) ^ 2)) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set L := (M.ρ - g (-m + d)) ^ 2
  set R := (g (m - d)) ^ 2
  let E : ℝ → ℝ := fun s =>
    (Icc (-m - d) (-m + d)).indicator (fun _ => L) s +
      (Icc (m - d) (m + d)).indicator (fun _ => R) s
  have hE_meas : Measurable E :=
    (measurable_const.indicator measurableSet_Icc).add
      (measurable_const.indicator measurableSet_Icc)
  have hE_nn (s : ℝ) : 0 ≤ E s :=
    add_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _) s)
      (indicator_nonneg (fun _ _ => sq_nonneg _) s)
  have hint := interaction_add_bound hM he hE_meas hE_nn (cutProfile_sq_bound hg hanti hm)
  have hE_int : (∫⁻ s, ENNReal.ofReal (E s)) ≤ ENNReal.ofReal (2 * (d : ℝ) * (L + R)) := by
    refine (lintegral_mono fun s => ENNReal.ofReal_add_le).trans ?_
    rw [lintegral_add_left
      ((measurable_const.indicator measurableSet_Icc).ennreal_ofReal),
      lintegral_ofReal_indicator_Icc (sq_nonneg _),
      lintegral_ofReal_indicator_Icc (sq_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (by linarith))
        (mul_nonneg (sq_nonneg _) (by linarith))]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have herr : (ENNReal.ofReal M.α * ∫⁻ s, ENNReal.ofReal (E s)) / 4 ≤
      ENNReal.ofReal (M.α * (d : ℝ) / 2 * (L + R)) := by
    refine (ENNReal.div_le_div_right (mul_le_mul_of_nonneg_left hE_int (by positivity)) 4).trans ?_
    have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    rw [← ENNReal.ofReal_mul hM.strength.le, h4, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  unfold Model.profileEnergy
  calc (∫⁻ s, (M.W (cutProfile M.ρ g m s)).toENNReal) +
        (∫⁻ s, ∫⁻ x, ENNReal.ofReal
          (M.J x * (cutProfile M.ρ g m s - cutProfile M.ρ g m (s - x ⬝ᵥ e)) ^ 2)) / 4
      ≤ (∫⁻ s, (M.W (g s)).toENNReal) +
          ((∫⁻ s, ∫⁻ x, ENNReal.ofReal (M.J x * (g s - g (s - x ⬝ᵥ e)) ^ 2)) / 4 +
            ENNReal.ofReal (M.α * (d : ℝ) / 2 * (L + R))) :=
        add_le_add (cutProfile_potential_le hM g m) (hint.trans (add_le_add le_rfl herr))
    _ = _ := by rw [add_assoc]

private def gapProfile (ρ : ℝ) (g : ℝ → ℝ) (m δ s : ℝ) : ℝ :=
  if s ≤ -m then ρ else min (g s) (ρ - δ)

private theorem gapProfile_left {ρ : ℝ} {g : ℝ → ℝ} {m δ s : ℝ} (hs : s ≤ -m) :
    gapProfile ρ g m δ s = ρ := by
  simp [gapProfile, hs]

private theorem gapProfile_gt {ρ : ℝ} {g : ℝ → ℝ} {m δ s : ℝ} (hs : -m < s) :
    gapProfile ρ g m δ s = min (g s) (ρ - δ) := by
  have h : ¬ (s ≤ -m) := by linarith
  simp [gapProfile, h]

private theorem gapProfile_right {ρ : ℝ} {g : ℝ → ℝ} {m δ : ℝ} (hm : 0 < m)
    (hright : ∀ t, m ≤ t → g t = 0) (hδρ : δ < ρ) {s : ℝ} (hs : m ≤ s) :
    gapProfile ρ g m δ s = 0 := by
  rw [gapProfile_gt (by linarith), hright s hs, min_eq_left (by linarith)]

private theorem gapProfile_jump {ρ : ℝ} {g : ℝ → ℝ} {m δ s : ℝ} (hs : -m < s) :
    gapProfile ρ g m δ s ≤ ρ - δ := by
  rw [gapProfile_gt hs]
  exact min_le_right _ _

private theorem gapProfile_mem (hM : M.Conditions) {g : ℝ → ℝ} (hg : M.profile g)
    (m : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδρ : δ < M.ρ) (s : ℝ) :
    gapProfile M.ρ g m δ s ∈ Icc 0 M.ρ := by
  unfold gapProfile
  split_ifs
  · exact ⟨hM.positive.le, le_rfl⟩
  · exact ⟨le_min (hg.2.1 s).1 (by linarith), (min_le_right _ _).trans (by linarith)⟩

private theorem gapProfile_antitone (hM : M.Conditions) {g : ℝ → ℝ} (hg : M.profile g)
    (hanti : Antitone g) (m : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδρ : δ < M.ρ) :
    Antitone (gapProfile M.ρ g m δ) := by
  intro s t hst
  rcases le_or_gt s (-m) with hs | hs
  · rw [gapProfile_left hs]
    exact (gapProfile_mem hM hg m hδ0 hδρ t).2
  · rw [gapProfile_gt hs, gapProfile_gt (hs.trans_le hst)]
    exact min_le_min_right _ (hanti hst)

private theorem gapProfile_profile (hM : M.Conditions) {g : ℝ → ℝ} (hg : M.profile g)
    {m : ℝ} (hm : 0 < m) (hright : ∀ t, m ≤ t → g t = 0)
    {δ : ℝ} (hδ0 : 0 < δ) (hδρ : δ < M.ρ) :
    M.profile (gapProfile M.ρ g m δ) := by
  refine ⟨?_, gapProfile_mem hM hg m hδ0 hδρ, ?_, ?_⟩
  · exact Measurable.ite measurableSet_Iic measurable_const (hg.1.min measurable_const)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (-m)] with s hs
    exact (gapProfile_left hs).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with s hs
    exact (gapProfile_right hm hright hδρ hs).symm

private theorem gapProfile_potential_le (hM : M.Conditions) {g : ℝ → ℝ}
    {m : ℝ} (hm : 0 < m) (hleft : ∀ t, t ≤ -m → g t = M.ρ) (hright : ∀ t, m ≤ t → g t = 0)
    {δ : ℝ} (hδ0 : 0 < δ) (hδρ : δ < M.ρ) :
    (∫⁻ s, (M.W (gapProfile M.ρ g m δ s)).toENNReal) ≤
      (∫⁻ s, (M.W (g s)).toENNReal) + ENNReal.ofReal (2 * m * M.price (M.ρ - δ)) := by
  have hmemδ : M.ρ - δ ∈ Icc 0 M.ρ := ⟨by linarith, by linarith⟩
  have hpoint (s : ℝ) :
      (M.W (gapProfile M.ρ g m δ s)).toENNReal ≤
        (Icc (-m) m).indicator (fun _ => ENNReal.ofReal (M.price (M.ρ - δ))) s +
          (M.W (g s)).toENNReal := by
    by_cases heq : gapProfile M.ρ g m δ s = g s
    · rw [heq]; exact le_add_self
    · have hs1 : -m < s := by
        by_contra h
        have h' := not_lt.mp h
        exact heq ((gapProfile_left h').trans (hleft s h').symm)
      have hs2 : s < m := by
        by_contra h
        have h' := not_lt.mp h
        exact heq ((gapProfile_right hm hright hδρ h').trans (hright s h').symm)
      have hval : gapProfile M.ρ g m δ s = M.ρ - δ := by
        rw [gapProfile_gt hs1] at heq ⊢
        rcases le_total (g s) (M.ρ - δ) with hle | hle
        · exact absurd (min_eq_left hle) heq
        · exact min_eq_right hle
      have hmemS : s ∈ Icc (-m) m := ⟨hs1.le, hs2.le⟩
      rw [hval, W_toENNReal_eq hM hmemδ, indicator_of_mem hmemS _]
      exact le_self_add
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Icc),
    lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
    ← ENNReal.ofReal_mul (M.price_nonneg hM hmemδ), add_comm]
  exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith))

private theorem sq_min_sub_min_le (a b c : ℝ) : (min a c - min b c) ^ 2 ≤ (a - b) ^ 2 := by
  rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb <;>
    simp only [min_eq_left, min_eq_right, ha, hb] <;> nlinarith [sq_nonneg (a - b)]

private theorem gapProfile_sq_bound {g : ℝ → ℝ} {m δ : ℝ}
    (hleft : ∀ t, t ≤ -m → g t = M.ρ) :
    ∀ s t : ℝ, |s - t| ≤ d →
      (gapProfile M.ρ g m δ s - gapProfile M.ρ g m δ t) ^ 2 ≤
        (g s - g t) ^ 2 + (Icc (-m - d) (-m + d)).indicator (fun _ => δ ^ 2) s := by
  intro s t hst
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨hst1, hst2⟩ := abs_le.mp hst
  set E := (Icc (-m - d) (-m + d)).indicator (fun _ => δ ^ 2) s
  have hE : 0 ≤ E := indicator_nonneg (fun _ _ => sq_nonneg _) s
  rcases le_or_gt s (-m) with hs | hs <;> rcases le_or_gt t (-m) with ht | ht
  · rw [gapProfile_left hs, gapProfile_left ht]
    nlinarith [sq_nonneg (g s - g t)]
  · rw [gapProfile_left hs, gapProfile_gt ht]
    have hsI : s ∈ Icc (-m - d) (-m + d) := ⟨by linarith, by linarith⟩
    have hE_eq : E = δ ^ 2 := indicator_of_mem hsI _
    rcases le_total (g t) (M.ρ - δ) with hgt | hgt
    · rw [min_eq_left hgt, hleft s hs]
      linarith [sq_nonneg δ]
    · rw [min_eq_right hgt]
      nlinarith [sq_nonneg (g s - g t)]
  · rw [gapProfile_gt hs, gapProfile_left ht]
    have hsI : s ∈ Icc (-m - d) (-m + d) := ⟨by linarith, by linarith⟩
    have hE_eq : E = δ ^ 2 := indicator_of_mem hsI _
    rcases le_total (g s) (M.ρ - δ) with hgs | hgs
    · rw [min_eq_left hgs, hleft t ht]
      linarith [sq_nonneg δ]
    · rw [min_eq_right hgs]
      nlinarith [sq_nonneg (g s - g t)]
  · rw [gapProfile_gt hs, gapProfile_gt ht]
    linarith [sq_min_sub_min_le (g s) (g t) (M.ρ - δ)]

private theorem gapProfile_energy (hM : M.Conditions) {e : Pt d} (he : eucl e = 1)
    {g : ℝ → ℝ} {m : ℝ} (hm : 0 < m) (hleft : ∀ t, t ≤ -m → g t = M.ρ)
    (hright : ∀ t, m ≤ t → g t = 0) {δ : ℝ} (hδ0 : 0 < δ) (hδρ : δ < M.ρ) :
    M.profileEnergy e (gapProfile M.ρ g m δ) ≤
      M.profileEnergy e g +
        ENNReal.ofReal (2 * m * M.price (M.ρ - δ) + M.α * (d : ℝ) / 2 * δ ^ 2) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  let E : ℝ → ℝ := (Icc (-m - d) (-m + d)).indicator (fun _ => δ ^ 2)
  have hE_meas : Measurable E := measurable_const.indicator measurableSet_Icc
  have hE_nn (s : ℝ) : 0 ≤ E s := indicator_nonneg (fun _ _ => sq_nonneg _) s
  have hint := interaction_add_bound hM he hE_meas hE_nn (gapProfile_sq_bound hleft)
  have herr : (ENNReal.ofReal M.α * ∫⁻ s, ENNReal.ofReal (E s)) / 4 ≤
      ENNReal.ofReal (M.α * (d : ℝ) / 2 * δ ^ 2) := by
    rw [lintegral_ofReal_indicator_Icc (sq_nonneg δ)]
    have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    rw [← ENNReal.ofReal_mul hM.strength.le, h4, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hmemδ : M.ρ - δ ∈ Icc 0 M.ρ := ⟨by linarith, by linarith⟩
  unfold Model.profileEnergy
  calc (∫⁻ s, (M.W (gapProfile M.ρ g m δ s)).toENNReal) +
        (∫⁻ s, ∫⁻ x, ENNReal.ofReal
          (M.J x * (gapProfile M.ρ g m δ s - gapProfile M.ρ g m δ (s - x ⬝ᵥ e)) ^ 2)) / 4
      ≤ ((∫⁻ s, (M.W (g s)).toENNReal) + ENNReal.ofReal (2 * m * M.price (M.ρ - δ))) +
          ((∫⁻ s, ∫⁻ x, ENNReal.ofReal (M.J x * (g s - g (s - x ⬝ᵥ e)) ^ 2)) / 4 +
            ENNReal.ofReal (M.α * (d : ℝ) / 2 * δ ^ 2)) :=
        add_le_add (gapProfile_potential_le hM hm hleft hright hδ0 hδρ)
          (hint.trans (add_le_add le_rfl herr))
    _ = ((∫⁻ s, (M.W (g s)).toENNReal) +
          (∫⁻ s, ∫⁻ x, ENNReal.ofReal (M.J x * (g s - g (s - x ⬝ᵥ e)) ^ 2)) / 4) +
          (ENNReal.ofReal (2 * m * M.price (M.ρ - δ)) +
            ENNReal.ofReal (M.α * (d : ℝ) / 2 * δ ^ 2)) := by ac_rfl
    _ = _ := by
        rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (M.price_nonneg hM hmemδ))
          (by have := hM.strength; positivity)]

theorem trimmed_profiles (hM : M.Conditions) (ab : Profiles M)
    (P : Faces d) {b η : ℝ} (hb : 0 < b) (hf : P.fitted M b) (he : 0 < η) :
    Nonempty (M.ProfileFamily P b η) := by
  have hopt : ∀ i : P.I, ∃ g : ℝ → ℝ, M.profile g ∧ Antitone g ∧
      M.profileEnergy (P.e i) g = M.tension (P.e i) := by
    intro i
    obtain ⟨g, hg, hanti, heq, _⟩ := ab.optimum (P.e i) (P.unit i)
    exact ⟨g, hg, hanti, heq⟩
  choose g₀ hg₀ hanti₀ henergy₀ using hopt
  let hmin : ℝ := Finset.univ.inf' Finset.univ_nonempty P.h
  have hhmin_pos : 0 < hmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => P.pos i
  have hhmin_le (i : P.I) : hmin ≤ P.h i := Finset.inf'_le P.h (Finset.mem_univ i)
  let ε : ℝ := η * hmin
  have hε : 0 < ε := mul_pos he hhmin_pos
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  let mSeq : ℕ → ℝ := fun n => (n : ℝ) + 2 * (d : ℝ) + 1
  have hm_ev : ∀ᶠ n : ℕ in atTop, ∀ i : P.I,
      M.α * (d : ℝ) / 2 * ((M.ρ - g₀ i (-mSeq n + d)) ^ 2 + (g₀ i (mSeq n - d)) ^ 2) <
        ε / 2 := by
    rw [eventually_all]
    intro i
    have ht_right : Tendsto (fun n : ℕ => mSeq n - (d : ℝ)) atTop atTop := by
      have : (fun n : ℕ => mSeq n - (d : ℝ)) = fun n : ℕ => (n : ℝ) + ((d : ℝ) + 1) := by
        ext n; dsimp [mSeq]; ring
      rw [this]
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have ht_left : Tendsto (fun n : ℕ => -mSeq n + (d : ℝ)) atTop atBot := by
      have : (fun n : ℕ => -mSeq n + (d : ℝ)) = fun n : ℕ => -((n : ℝ) + ((d : ℝ) + 1)) := by
        ext n; dsimp [mSeq]; ring
      rw [this]
      exact tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim1 : Tendsto (fun n : ℕ => (M.ρ - g₀ i (-mSeq n + d)) ^ 2) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := M.ρ)).sub ((hg₀ i).2.2.1.comp ht_left)).pow 2)
    have hlim2 : Tendsto (fun n : ℕ => (g₀ i (mSeq n - d)) ^ 2) atTop (𝓝 0) := by
      simpa using (((hg₀ i).2.2.2.comp ht_right).pow 2)
    have hlim : Tendsto (fun n : ℕ =>
        M.α * (d : ℝ) / 2 * ((M.ρ - g₀ i (-mSeq n + d)) ^ 2 + (g₀ i (mSeq n - d)) ^ 2))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := M.α * (d : ℝ) / 2)).mul (hlim1.add hlim2)
    exact hlim.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨n₀, hn₀⟩ := hm_ev.exists
  let m : ℝ := mSeq n₀
  have hm_ge : 2 * (d : ℝ) + 1 ≤ m := by
    dsimp [m, mSeq]
    linarith [Nat.cast_nonneg (α := ℝ) n₀]
  have hm_pos : 0 < m := by linarith
  let g₁ : P.I → ℝ → ℝ := fun i => cutProfile M.ρ (g₀ i) m
  let δSeq : ℕ → ℝ := fun n => M.ρ / ((n : ℝ) + 2)
  have hδ0 (n : ℕ) : 0 < δSeq n := div_pos hM.positive (by positivity)
  have hδρ (n : ℕ) : δSeq n < M.ρ := by
    dsimp [δSeq]
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [hM.positive]
  have hδ_tendsto : Tendsto δSeq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsub_tendsto : Tendsto (fun n : ℕ => M.ρ - δSeq n) atTop (𝓝[Icc 0 M.ρ] M.ρ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (tendsto_const_nhds (x := M.ρ)).sub hδ_tendsto
    · exact .of_forall fun n => ⟨by linarith [hδρ n], by linarith [hδ0 n]⟩
  have hprice_lim : Tendsto (fun n : ℕ => M.price (M.ρ - δSeq n)) atTop (𝓝 0) := by
    have hc : Tendsto M.price (𝓝[Icc 0 M.ρ] M.ρ) (𝓝 (M.price M.ρ)) :=
      (M.price_continuous hM).continuousWithinAt (right_mem_Icc.mpr hM.positive.le)
    rw [M.price_dense hM] at hc
    exact hc.comp hsub_tendsto
  have hδ_ev : ∀ᶠ n : ℕ in atTop,
      2 * m * M.price (M.ρ - δSeq n) + M.α * (d : ℝ) / 2 * (δSeq n) ^ 2 < ε / 2 := by
    have hlim : Tendsto (fun n : ℕ =>
        2 * m * M.price (M.ρ - δSeq n) + M.α * (d : ℝ) / 2 * (δSeq n) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 2 * m * M.price (M.ρ - δSeq n)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 2 * m)).mul hprice_lim
      have h2 : Tendsto (fun n : ℕ => M.α * (d : ℝ) / 2 * (δSeq n) ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := M.α * (d : ℝ) / 2)).mul (hδ_tendsto.pow 2)
      simpa using h1.add h2
    exact hlim.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨k₀, hk₀⟩ := hδ_ev.exists
  let δ : ℝ := δSeq k₀
  let g₂ : P.I → ℝ → ℝ := fun i => gapProfile M.ρ (g₁ i) m δ
  refine ⟨{
    g := g₂
    width := m
    large := hm_pos
    gap := δ
    gap_pos := hδ0 k₀
    gap_small := hδρ k₀
    values := fun i => gapProfile_profile hM (cutProfile_profile hM (hg₀ i) hm_pos) hm_pos
      (fun _ ht => cutProfile_right hm_pos ht) (hδ0 k₀) (hδρ k₀)
    monotone := fun i => gapProfile_antitone hM (cutProfile_profile hM (hg₀ i) hm_pos)
      (cutProfile_antitone hM (hg₀ i) (hanti₀ i) hm_pos) m (hδ0 k₀) (hδρ k₀)
    left := fun i s hs => gapProfile_left hs
    right := fun i s hs => gapProfile_right hm_pos (fun _ ht => cutProfile_right hm_pos ht)
      (hδρ k₀) hs
    jump := fun i s hs => gapProfile_jump hs
    energy := fun i => ?_
  }⟩
  have he1 : M.profileEnergy (P.e i) (g₁ i) ≤
      M.tension (P.e i) + ENNReal.ofReal (ε / 2) := by
    rw [← henergy₀ i]
    exact (cutProfile_energy hM (P.unit i) (hg₀ i) (hanti₀ i) hm_ge).trans
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (hn₀ i).le))
  have he2 : M.profileEnergy (P.e i) (g₂ i) ≤
      M.profileEnergy (P.e i) (g₁ i) + ENNReal.ofReal (ε / 2) :=
    (gapProfile_energy hM (P.unit i) hm_pos (fun _ ht => cutProfile_left ht)
      (fun _ ht => cutProfile_right hm_pos ht) (hδ0 k₀) (hδρ k₀)).trans
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hk₀.le))
  calc M.profileEnergy (P.e i) (g₂ i)
      ≤ M.profileEnergy (P.e i) (g₁ i) + ENNReal.ofReal (ε / 2) := he2
    _ ≤ (M.tension (P.e i) + ENNReal.ofReal (ε / 2)) + ENNReal.ofReal (ε / 2) :=
        add_le_add he1 le_rfl
    _ = ENNReal.ofReal (b * P.h i) + (ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2)) := by
        rw [hf i, add_assoc]
    _ = ENNReal.ofReal (b * P.h i + ε) := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves,
          ← ENNReal.ofReal_add (mul_pos hb (P.pos i)).le hε.le]
    _ ≤ ENNReal.ofReal ((b + η) * P.h i) :=
        ENNReal.ofReal_le_ofReal (by nlinarith [hhmin_le i])

end RoundDrops
