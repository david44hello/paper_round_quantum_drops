-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Layer

/-!
# Volumes of the shell and the inner strip of a polytope
-/

@[expose] public section
open MeasureTheory Filter Topology Set QuantumVDW RoundDrops.Published
open scoped ENNReal Pointwise
noncomputable section
namespace RoundDrops
variable {d : ℕ} {M : Model d}

private theorem pow_sub_pow_le_succ {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ m : ℕ, b ^ (m + 1) - a ^ (m + 1) ≤ ((m + 1 : ℕ) : ℝ) * (b - a) * b ^ m
  | 0 => by
    change b ^ 1 - a ^ 1 ≤ ((1 : ℕ) : ℝ) * (b - a) * b ^ 0
    rw [pow_one, pow_one, pow_zero, Nat.cast_one]
    linarith
  | m + 1 => by
    have hb : 0 ≤ b := ha.trans hab
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have ih := pow_sub_pow_le_succ ha hab m
    have h1 : b * (b ^ (m + 1) - a ^ (m + 1)) ≤ b * (((m + 1 : ℕ) : ℝ) * (b - a) * b ^ m) :=
      mul_le_mul_of_nonneg_left ih hb
    have h2 : (b - a) * a ^ (m + 1) ≤ (b - a) * b ^ (m + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab (m + 1)) hba
    have hid : b ^ (m + 1 + 1) - a ^ (m + 1 + 1) =
        b * (b ^ (m + 1) - a ^ (m + 1)) + (b - a) * a ^ (m + 1) := by
      rw [pow_succ b (m + 1), pow_succ a (m + 1)]
      ring
    have hrhs : b * (((m + 1 : ℕ) : ℝ) * (b - a) * b ^ m) + (b - a) * b ^ (m + 1) =
        ((m + 1 + 1 : ℕ) : ℝ) * (b - a) * b ^ (m + 1) := by
      rw [pow_succ b m]
      push_cast
      ring
    rw [hid, ← hrhs]
    exact add_le_add h1 h2

private theorem pow_sub_pow_le (hd : 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b ^ d - a ^ d ≤ (d : ℝ) * (b - a) * b ^ (d - 1) := by
  have hd_eq : d - 1 + 1 = d := by omega
  have h := pow_sub_pow_le_succ ha hab (d - 1)
  rwa [hd_eq] at h

private theorem body_mono (P : Faces d) {a b : ℝ} (hab : a ≤ b) :
    P.body a ⊆ P.body b := by
  intro x hx
  change P.gauge x ≤ a at hx
  change P.gauge x ≤ b
  exact le_trans hx hab

private theorem shell_volume_le (hd : 1 ≤ d) (P : Faces d) {b s : ℝ}
    (hb : 0 < b) (hs : 0 ≤ s) :
    volume (P.shell (b - s) b) ≤ ENNReal.ofReal ((d : ℝ) * s * b ^ (d - 1)) := by
  by_cases hbs : 0 < b - s
  · have hsub : P.body (b - s) ⊆ P.body b := body_mono P (by linarith)
    have hmeas : NullMeasurableSet (P.body (b - s)) volume :=
      (P.closed_body (b - s)).measurableSet.nullMeasurableSet
    have hvol_in : volume (P.body (b - s)) = ENNReal.ofReal ((b - s) ^ d) :=
      P.body_volume hbs
    have hvol_out : volume (P.body b) = ENNReal.ofReal (b ^ d) :=
      P.body_volume hb
    have hfin : volume (P.body (b - s)) ≠ ∞ := by
      rw [hvol_in]
      exact ENNReal.ofReal_ne_top
    have hshell : volume (P.shell (b - s) b) = ENNReal.ofReal (b ^ d - (b - s) ^ d) := by
      change volume (P.body b \ P.body (b - s)) = _
      rw [measure_sdiff hsub hmeas hfin, hvol_out, hvol_in,
        ← ENNReal.ofReal_sub (b ^ d) (pow_nonneg (le_of_lt hbs) d)]
    rw [hshell]
    apply ENNReal.ofReal_le_ofReal
    have hpow := pow_sub_pow_le hd (le_of_lt hbs) (by linarith : b - s ≤ b)
    have hdiff : b - (b - s) = s := by ring
    rwa [hdiff] at hpow
  · have hbs' : b ≤ s := by linarith
    have hsub : P.shell (b - s) b ⊆ P.body b := fun _ hx => hx.1
    calc volume (P.shell (b - s) b)
      _ ≤ volume (P.body b) := measure_mono hsub
      _ = ENNReal.ofReal (b ^ d) := P.body_volume hb
      _ ≤ ENNReal.ofReal ((d : ℝ) * s * b ^ (d - 1)) := by
        apply ENNReal.ofReal_le_ofReal
        have hd_eq : d - 1 + 1 = d := by omega
        have hbd : b ^ (d - 1 + 1) = b * b ^ (d - 1) := by
          rw [pow_succ]
          ring
        rw [hd_eq] at hbd
        have hbpow : 0 ≤ b ^ (d - 1) := pow_nonneg (le_of_lt hb) (d - 1)
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        calc b ^ d
          _ = b * b ^ (d - 1) := hbd
          _ ≤ s * b ^ (d - 1) := mul_le_mul_of_nonneg_right hbs' hbpow
          _ = 1 * (s * b ^ (d - 1)) := (one_mul _).symm
          _ ≤ (d : ℝ) * (s * b ^ (d - 1)) :=
            mul_le_mul_of_nonneg_right hd1 (mul_nonneg hs hbpow)
          _ = (d : ℝ) * s * b ^ (d - 1) := (mul_assoc _ _ _).symm

private theorem gauge_lipschitz (P : Faces d) :
    ∃ C₀ > 0, ∀ x y : Pt d, P.gauge y - P.gauge x ≤ C₀ * dist x y := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := P.gauge_bound
  refine ⟨C₀, hC₀_pos, fun x y => ?_⟩
  obtain ⟨i, hi⟩ := P.maximizing y
  have hle : P.level i x ≤ P.gauge x := P.level_le i x
  have habs : P.level i y - P.level i x ≤ |P.level i y - P.level i x| := le_abs_self _
  have hlip : |P.level i y - P.level i x| ≤ C₀ * ‖y - x‖ := hC₀ i y x
  rw [dist_comm x y, dist_eq_norm y x]
  linarith

private theorem compl_body_nonempty (hd : 1 ≤ d) (P : Faces d) {u : ℝ} (hu : 0 < u) :
    ((P.body u)ᶜ).Nonempty := by
  obtain ⟨C, _, hC⟩ := P.bounded_scale
  let y : Pt d := fun _ => C * u + 1
  refine ⟨y, ?_⟩
  intro hy
  have hnorm_le : ‖y‖ ≤ C * u := hC u hu y hy
  let j₀ : Fin d := ⟨0, by omega⟩
  have hj₀ : C * u + 1 ≤ ‖y j₀‖ := by
    change C * u + 1 ≤ ‖C * u + 1‖
    rw [Real.norm_eq_abs]
    exact le_abs_self _
  have hle_norm : ‖y j₀‖ ≤ ‖y‖ := norm_le_pi_norm y j₀
  linarith

private theorem infDist_subset_shell (hd : 1 ≤ d) (P : Faces d) {C₀ : ℝ} (hC₀_pos : 0 < C₀)
    (hlip : ∀ x y : Pt d, P.gauge y - P.gauge x ≤ C₀ * dist x y)
    {b w t : ℝ} (hb : 0 < b) (hwt : w < t) :
    {x ∈ P.body b | Metric.infDist x (P.body b)ᶜ ≤ w} ⊆ P.shell (b - C₀ * t) b := by
  intro x hx
  rcases hx with ⟨hx_body, hx_dist⟩
  refine ⟨hx_body, ?_⟩
  intro hxin
  have hne : ((P.body b)ᶜ).Nonempty := compl_body_nonempty hd P hb
  have hlt : Metric.infDist x (P.body b)ᶜ < t := lt_of_le_of_lt hx_dist hwt
  obtain ⟨y, hy, hdist⟩ := (Metric.infDist_lt_iff hne).mp hlt
  have hy_not : ¬ P.gauge y ≤ b := hy
  have hy_gt : b < P.gauge y := not_le.mp hy_not
  have hx_le : P.gauge x ≤ b - C₀ * t := hxin
  have hgauge_diff : P.gauge y - P.gauge x ≤ C₀ * dist x y := hlip x y
  have hmul : C₀ * dist x y < C₀ * t := mul_lt_mul_of_pos_left hdist hC₀_pos
  linarith

private theorem ennreal_le_of_forall_gt {A : ℝ≥0∞} {K w : ℝ} (hK : 0 < K) (hw : 0 ≤ w)
    (h : ∀ t : ℝ, w < t → A ≤ ENNReal.ofReal (K * t)) :
    A ≤ ENNReal.ofReal (K * w) := by
  have hA_top : A ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h (w + 1) (by linarith))
  rw [ENNReal.le_ofReal_iff_toReal_le hA_top (mul_nonneg (le_of_lt hK) hw)]
  by_contra hnot
  have hlt : K * w < A.toReal := not_le.mp hnot
  let δ : ℝ := (A.toReal - K * w) / 2
  have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) (by norm_num)
  let t : ℝ := w + δ / K
  have hwt : w < t := lt_add_of_pos_right w (div_pos hδ hK)
  have ht_nonneg : 0 ≤ K * t := mul_nonneg (le_of_lt hK) (le_trans hw (le_of_lt hwt))
  have hle : A.toReal ≤ K * t := ENNReal.toReal_le_of_le_ofReal ht_nonneg (h t hwt)
  have hKt : K * t = K * w + δ := by
    dsimp [t]
    rw [mul_add, mul_div_cancel₀ δ (ne_of_gt hK)]
  have hδ2 : 2 * δ = A.toReal - K * w := by dsimp [δ]; ring
  linarith

theorem polytope_skin (hd : 2 ≤ d) (P : Faces d) {H : ℝ} (hH : 0 < H) :
    ∃ C > 0, ∃ L > 0, ∀ R ≥ L, ∀ r ∈ Icc R (2*R),
      volume (P.shell (r-H) (r+H)) ≤ ENNReal.ofReal (C*R^(d-1)) ∧
      ∀ w : ℝ, 0 ≤ w →
      volume {x ∈ P.body (r-H) | Metric.infDist x (P.body (r-H))ᶜ ≤ w} ≤
        ENNReal.ofReal (C*w*R^(d-1)) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨C₀, hC₀_pos, hlip⟩ := gauge_lipschitz P
  let C₁ : ℝ := (d : ℝ) * (2 * H) * 3 ^ (d - 1)
  let C₂ : ℝ := (d : ℝ) * C₀ * 2 ^ (d - 1)
  let C : ℝ := max C₁ C₂
  let L : ℝ := 2 * H
  have hC₁_pos : 0 < C₁ :=
    mul_pos (mul_pos hd_pos (by linarith)) (pow_pos (by norm_num) (d - 1))
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left C₁ C₂)
  have hL_pos : 0 < L := by dsimp [L]; linarith
  refine ⟨C, hC_pos, L, hL_pos, ?_⟩
  intro R hR r hr
  rcases Set.mem_Icc.mp hr with ⟨hr_lo, hr_hi⟩
  have hR_pos : 0 < R := lt_of_lt_of_le hL_pos hR
  have hLR : 2 * H ≤ R := hR
  have hrH_pos : 0 < r - H := by linarith
  have hr_add_pos : 0 < r + H := by linarith
  have hr_sub_le : r - H ≤ 2 * R := by linarith
  have hr_add_le : r + H ≤ 3 * R := by linarith
  have hRpow_pos : 0 < R ^ (d - 1) := pow_pos hR_pos (d - 1)
  have hRpow_nn : 0 ≤ R ^ (d - 1) := le_of_lt hRpow_pos
  constructor
  · have h_eq : r - H = (r + H) - 2 * H := by ring
    calc volume (P.shell (r - H) (r + H))
      _ = volume (P.shell ((r + H) - 2 * H) (r + H)) := by rw [h_eq]
      _ ≤ ENNReal.ofReal ((d : ℝ) * (2 * H) * (r + H) ^ (d - 1)) :=
        shell_volume_le hd1 P hr_add_pos (by linarith : 0 ≤ 2 * H)
      _ ≤ ENNReal.ofReal (C * R ^ (d - 1)) := by
        apply ENNReal.ofReal_le_ofReal
        have hpow : (r + H) ^ (d - 1) ≤ 3 ^ (d - 1) * R ^ (d - 1) := by
          rw [← mul_pow (3 : ℝ) R (d - 1)]
          exact pow_le_pow_left₀ (le_of_lt hr_add_pos) hr_add_le (d - 1)
        have hcoef_nn : 0 ≤ (d : ℝ) * (2 * H) := mul_nonneg (le_of_lt hd_pos) (by linarith)
        calc (d : ℝ) * (2 * H) * (r + H) ^ (d - 1)
          _ ≤ (d : ℝ) * (2 * H) * (3 ^ (d - 1) * R ^ (d - 1)) :=
            mul_le_mul_of_nonneg_left hpow hcoef_nn
          _ = C₁ * R ^ (d - 1) := by dsimp [C₁]; ring
          _ ≤ C * R ^ (d - 1) := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hRpow_nn
  · intro w hw
    let K : ℝ := C * R ^ (d - 1)
    have hK_pos : 0 < K := mul_pos hC_pos hRpow_pos
    have hKw : C * w * R ^ (d - 1) = K * w := by dsimp [K]; ring
    rw [hKw]
    refine ennreal_le_of_forall_gt hK_pos hw (fun t hwt => ?_)
    have ht_pos : 0 < t := lt_of_le_of_lt hw hwt
    have hC₀t_nn : 0 ≤ C₀ * t := mul_nonneg (le_of_lt hC₀_pos) (le_of_lt ht_pos)
    have hsub := infDist_subset_shell hd1 P hC₀_pos hlip hrH_pos hwt
    calc volume {x ∈ P.body (r - H) | Metric.infDist x (P.body (r - H))ᶜ ≤ w}
      _ ≤ volume (P.shell ((r - H) - C₀ * t) (r - H)) := measure_mono hsub
      _ ≤ ENNReal.ofReal ((d : ℝ) * (C₀ * t) * (r - H) ^ (d - 1)) :=
        shell_volume_le hd1 P hrH_pos hC₀t_nn
      _ ≤ ENNReal.ofReal (K * t) := by
        apply ENNReal.ofReal_le_ofReal
        have hpow : (r - H) ^ (d - 1) ≤ 2 ^ (d - 1) * R ^ (d - 1) := by
          rw [← mul_pow (2 : ℝ) R (d - 1)]
          exact pow_le_pow_left₀ (le_of_lt hrH_pos) hr_sub_le (d - 1)
        have hcoef_nn : 0 ≤ (d : ℝ) * (C₀ * t) := mul_nonneg (le_of_lt hd_pos) hC₀t_nn
        calc (d : ℝ) * (C₀ * t) * (r - H) ^ (d - 1)
          _ ≤ (d : ℝ) * (C₀ * t) * (2 ^ (d - 1) * R ^ (d - 1)) :=
            mul_le_mul_of_nonneg_left hpow hcoef_nn
          _ = C₂ * R ^ (d - 1) * t := by dsimp [C₂]; ring
          _ ≤ C * R ^ (d - 1) * t :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hRpow_nn) (le_of_lt ht_pos)
          _ = K * t := rfl

end RoundDrops
