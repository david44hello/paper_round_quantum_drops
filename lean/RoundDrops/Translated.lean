-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.BoxReduction
public import RoundDrops.WallAccount
public import RoundDrops.BoxLimits

/-!
# Lower comparison from the translated experiment

Choose the accuracy of one sparse sector after the wall price is
fixed. The collar correction is made small by reducing the inverse
range. Only the final box size depends on the given bounded state.
-/

@[expose] public section
open MeasureTheory Set QuantumVDW Filter Topology RoundDrops.Published RoundDrops.Cut
noncomputable section
namespace RoundDrops.Model

variable {d n : ℕ} {M : Model d} {ψ : Sector M.gas n} {R γ δ : ℝ}
variable {hp : M.gas.normalized {x | ∀ j, |x j| < R} ψ}
variable {N c a c₀ k p e C η m b ε E S t L z r : ℝ}

/-- Average the pointwise charge on the low blocks and use packing on
the high ones. The count identity here comes from the particles in the
very same translated experiment. -/
theorem preactivation_mass (T : Reading hp γ δ) (hM : M.Conditions)
    (hR : 0 < R) (hg : 0 < γ) (hw : T.wide) {D U : ℝ}
    (hc : 0 ≤ c) (hD : 0 < D) (hr : 1/2 ≤ M.collar γ δ)
    (pay : Initial T c D U E) :
    γ^d*n/δ^d ≤ (4*(closePacking d+D))*(U+E) := by
  let V := γ^d*n/δ^d
  let J (i : Fin T.m) := ∑ j, payment T.K M.ρ c (T.X i).n j
  have hd := T.hd
  have hcp := hM.positive.trans_le hM.packed
  have pos (i j) : 0 ≤ payment T.K M.ρ c (T.X i).n j := by
    exact add_nonneg (mul_nonneg hc (le_min (T.nn hg i j) (sq_nonneg _)))
      (Finset.sum_nonneg fun k _ => div_nonneg (mul_nonneg (T.pos j k) (sq_nonneg _)) (by norm_num))
  have how (i) (hi : 0 < T.weights i) :
      V/2 ≤ closePacking d*(T.Z i).card + D*J i := by
    have mass := T.collared_mass (b := 1/2) hg (by linarith) i
    have lhs : V/2 ≤ ∑ j, (T.X i).n j := by
      unfold V
      rw [div_right_comm,div_le_iff₀ (pow_pos hd d),mul_comm (∑ j, _)]
      change (1-1/2)*(γ^d*n) ≤ δ^d * _ at mass
      linarith
    have card : closePacking d*(T.Z i).card =
        ∑ j, if j ∈ T.Z i then closePacking d else 0 := by simp [mul_comm]
    unfold J
    rw [card,Finset.mul_sum,← Finset.sum_add_distrib]
    refine lhs.trans (Finset.sum_le_sum ?_)
    intro j _
    by_cases hj : j ∈ T.Z i
    · rw [ite_eq_left hj]
      exact (pay.packed i hi j).trans (le_add_of_nonneg_right (mul_nonneg hD.le (pos i j)))
    · rw [ite_eq_right hj,zero_add]
      exact pay.outside i hi j hj
  have trace : ∑ i, T.weights i = 1 := (T.record hM hR hg hw).trace
  have hu : 0 ≤ U := by
    rw [← pay.high]
    unfold Reading.highCount mean Reading.weights
    exact Finset.sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg (Nat.cast_nonneg _)
  have hj : 0 ≤ mean T.weights J :=
    Finset.sum_nonneg fun i _ => mul_nonneg measureReal_nonneg (Finset.sum_nonneg fun j _ => pos i j)
  have hm : V/2 ≤ closePacking d*U + D*mean T.weights J := by
    rw [← pay.high,Reading.highCount,mean,mean,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    conv_lhs => rw [← one_mul (V/2),← trace,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rcases (show 0 ≤ T.weights i from measureReal_nonneg).eq_or_lt with h|h
    · simp [← h]
    · rw [mul_left_comm (closePacking d),mul_left_comm D,← mul_add]
      exact mul_le_mul_of_nonneg_left (how i h) h.le
  have rel : mean T.weights J / 2 - U/2 ≤ E := pay.relative
  change V ≤ _
  linarith [mul_le_mul_of_nonneg_left (show U ≤ 2*(U+E) by linarith) hcp.le,
    mul_le_mul_of_nonneg_left (show mean T.weights J ≤ 2*(U+E) by linarith) hD.le]

/-- The small variance of the high blocks forces their mean number to be
bounded by a multiple of the uncollared mass, independently of the torus. -/
theorem Reading.high_mass (T : Reading hp γ δ) (hM : M.Conditions)
    (hR : 0 < R) (hg : 0 < γ) (hw : T.wide) {U q : ℝ}
    (stats : DenseMoments T U q) (hq : q ≤ M.ρ^2/2) (hu : 0 ≤ U) :
    U ≤ 4/M.ρ * (γ^d*n/δ^d) := by
  let V := γ^d*n/δ^d
  have hρ := hM.positive
  have one (i) : M.ρ^2 * (T.Z i).card ≤
      2*M.ρ*V + ∑ j, layer (T.Z i) M.ρ (T.X i).n j := by
    have hv : (∑ j, T.raw i j) = V := by
      rw [show V = γ^d*n/δ^d from rfl,eq_div_iff (pow_pos T.hd d).ne', mul_comm]
      exact T.raw_mass i
    have card : M.ρ^2 * (T.Z i).card =
        ∑ j, if j ∈ T.Z i then M.ρ^2 else 0 := by simp [mul_comm]
    rw [card,← hv, Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j ∈ T.Z i
    · rw [ite_eq_left hj,layer,ite_eq_left hj]
      nlinarith [sq_nonneg ((T.X i).n j),mul_le_mul_of_nonneg_left (T.below hg i j) hρ.le]
    · simp only [ite_eq_right hj,layer,add_zero]
      exact mul_nonneg (by positivity) (T.raw_nn hg _ _)
  have trace : ∑ i, T.weights i = 1 := (T.record hM hR hg hw).trace
  have cmp := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (one i) (show 0 ≤ T.weights i from measureReal_nonneg)
  simp only [mul_left_comm (T.weights _) (M.ρ^2),mul_add,Finset.sum_add_distrib,
    ← Finset.sum_mul,trace,one_mul,← Finset.mul_sum] at cmp
  change M.ρ^2*T.highCount ≤ 2*M.ρ*V + T.highVariance at cmp
  rw [stats.high] at cmp
  rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
  apply le_of_mul_le_mul_left _ hρ
  unfold V at cmp
  linarith [stats.momentZ,mul_le_mul_of_nonneg_right hq hu]

theorem Reading.relax_moments {T : Reading hp γ δ} {U q t : ℝ}
    (h : DenseMoments T U q) (hu : 0 ≤ U) (hq : q ≤ t) :
    DenseMoments T U t :=
  ⟨h.high,h.dense,h.thin.trans (mul_le_mul_of_nonneg_right hq hu),
    h.momentZ.trans (mul_le_mul_of_nonneg_right hq hu),
    h.momentA.trans (mul_le_mul_of_nonneg_right hq T.denseCount_nn)⟩

theorem assemble_boxes (hM : M.Conditions) (hR : 0 < R) (hg : 0 < γ)
    (hd : 0 < δ) (hz : 1-z ≤ M.collar γ δ)
    (hc : 0 ≤ c) (hr : 0 ≤ r) (he : 0 ≤ e) (hC : 0 ≤ C)
    (scale : δ^d*E = S) (small : C*(1/2+ε/4)*η + (r+e+m) + b ≤ ε/4*c₀)
    {U pL tail : ℕ → ℝ} (hu : ∀ i, 0 ≤ U i)
    (mass : ∀ i, U i ≤ L*(γ^d*n/δ^d))
    (pressure : Tendsto pL atTop (𝓝 0)) (loss : Tendsto tail atTop (𝓝 0))
    (T : ℕ → Reading hp γ δ)
    (hw : ∀ i, (T i).wide)
    (data : ∀ i, MeasuredBlocks (T i) N c a k p e)
    (stats : ∀ i, DenseMoments (T i) (U i) (t^2))
    (walls : ∀ i, WallBounds (T i) ε c c₀ C η m b (U i) E (pL i) (tail i))
    (est : ∀ i j, 0 < (T i).weights j → ((T i).X j).Estimates M (T i).K ε c N p r e) :
    ∃ X : M.Boxes ψ γ δ ε S, ∀ᶠ i in atTop, (X.A i).Density z t L := by
  let A := fun i => Reading.account hM hR hg (hw i) (walls i) (data i).symmetry
    hc hr he hC (hu i) scale small (est i)
  have den (i) : (A i).Density z t L := by
    refine Reading.record_density hM hR hg (hw i) (A i) hz ?_ (stats i)
    change δ^d * U i ≤ L * (γ^d*n)
    rw [mul_comm, ← le_div_iff₀ (pow_pos hd d), mul_div_assoc]
    exact mass i
  have hpL : Tendsto (fun i => δ^d * ((T i).denseCount*pL i)) atTop (𝓝 0) := by
    have bound (i) := (stats i).dense.trans (mul_le_mul_of_nonneg_left (mass i) (by norm_num))
    simpa using (bounded_times_null (fun i => (T i).denseCount_nn) bound pressure).const_mul (δ^d)
  have htail : Tendsto (fun i => δ^d * (C*(1/2+ε/4)*tail i*U i)) atTop (𝓝 0) := by
    have h := (bounded_times_null hu mass loss).const_mul (δ^d * (C*(1/2+ε/4)))
    rw [mul_zero] at h
    apply h.congr'
    exact Eventually.of_forall fun i => by ring
  exact ⟨⟨fun i => (T i).grid hM hR hg (hw i), fun i => (T i).record hM hR hg (hw i),
    A, hpL, htail⟩, Eventually.of_forall den⟩

/-- The lower comparison construction from the cited inputs.
All powers used in the small-excess gate are uniform in the particle
number and in the support radius of the normalized wave function. -/
theorem boxes_from_partition (hM : M.Conditions) (dilute : Dilute M)
    (partition : TranslatedPartition M) : M.BoxConstruction := by
  classical
  intro ε hε hε'
  obtain ⟨N,cut⟩ := choose_cutoff hM dilute hε
  obtain ⟨c,hc,a,ha,c₀,hc₀,params⟩ :=
    partition ε hε hε' N cut.pos cut.density cut.strength
  let r := min (ε/8*a) (ε*c₀/20)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  obtain ⟨k,hk,localEst⟩ := Blocks.measured_estimates hM cut hε (by linarith) hr
  have hρ := hM.positive
  have hcp := hρ.trans_le hM.packed
  refine ⟨4/M.ρ,by positivity,?_⟩
  intro t ht _ z hz δ₀ hd₀
  obtain ⟨δ,hd,hδ,C,hC,η,hη,hη',s,hs,hs',D,hD,g,hg,run⟩ :=
    params (min (t^2) (M.ρ^2/2)) (lt_min (by positivity) (by positivity)) k hk r hr δ₀ hd₀
  obtain ⟨g',hg',collarLimit⟩ := small_collar M (lt_min hz (by norm_num : (0:ℝ) < 1/2)) hd
  refine ⟨δ, hd, hδ, min g g', lt_min hg hg', s/(2*(4*(closePacking d+D))), by positivity, ?_⟩
  intro γ hγ hγ' n hn R hR ψ hp hE
  obtain ⟨hμ,p,hp',e,he,m,hm,b,hb,experiment⟩ := run γ hγ (le_min_iff.mp hγ').1
  have hcollar := collarLimit γ hγ (le_min_iff.mp hγ').2
  have hsmall := Reading.charge_small hε' hC hη.le hη' he.2 hm hb
    (by linarith [show r ≤ ε*c₀/20 from min_le_right _ _] : 20*r ≤ ε*c₀)
  let S := γ^d * (M.gas.energy (M.gas.potential M.α γ) ψ - M.bulk γ * n)
  let E := S/δ^d
  let V := γ^d*n/δ^d
  have hV : 0 < V := by have : 0 < n := hn; unfold V; positivity
  have hscale : δ^d*E = S := mul_div_cancel₀ _ (pow_pos hd d).ne'
  obtain ⟨Y⟩ := experiment n hn R hR ψ hp
  obtain ⟨j, large⟩ := box_offset γ R hd
  let ix := fun i : ℕ => i+j
  choose T tw initial after using fun i => Y.observe (ix i)
  have wide (i) : (T i).wide := large i _ (tw i)
  have ready (i : ℕ) : 0 < Y.U (ix i) ∧ E ≤ s*Y.U (ix i) :=
    mass_gate hV (by positivity) hs hs'
      (preactivation_mass (T i) hM hR hγ (wide i) hc.1 hD
        (by linarith [min_le_right z (1/2:ℝ)]) (initial i))
      (scaled_excess hγ hd hE)
  have cases (i) := after i (ready i).1 (ready i).2
  have data (i) := (cases i).1
  have stats (i) := (cases i).2.1
  have walls (i) := (cases i).2.2
  refine assemble_boxes hM hR hγ hd (by linarith [min_le_left z (1/2:ℝ)]) hc.1 hr.le he.1 hC hscale hsmall
    (fun i => (ready i).1.le) (fun i => (T i).high_mass hM hR hγ (wide i) (stats i)
      (min_le_right _ _) (ready i).1.le) (null_shifted Y.pressure j)
    (null_shifted Y.falseTail j) T wide data (fun i => Reading.relax_moments (stats i) (ready i).1.le (min_le_left _ _))
    (fun i => Classical.choice (walls i)) ?_
  intro i l hl
  exact localEst hc.1 hc.2 hμ hp' (min_le_left _ _) ((T i).nn hγ l)
    ((data i).pairs l hl) ((data i).geometry l hl) ((data i).sectors l hl)

end RoundDrops.Model
