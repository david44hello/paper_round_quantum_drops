-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Cluster

/-!
# Constructing a negative well with quadratic separation

Minimize a density quotient after subtracting a linear and a quadratic
term. The tangent line to the quadratic at its minimizer supplies the
strength. The remainder supplies the required separation.
-/

@[expose] public section

open QuantumVDW MeasureTheory Set
noncomputable section
namespace RoundDrops

theorem negative_tangent {f : ℝ → EReal} {R : ℝ} (h : Admissible f R)
    (hn : ∀ t, 0 ≤ f t) :
    ∃ A > 0, ∃ b < 0, ∃ y ∈ Ioc 0 R,
      f y = ((y*(b+A*y+y^2) : ℝ) : EReal) ∧
      ∀ x ∈ Icc 0 R, ((x*(b+A*x+x^2) : ℝ) : EReal) ≤ f x := by
  let q := R/4
  let x₀ := 2*q
  have hq : 0 < q := div_pos h.pos (by norm_num)
  have hx : 0 < x₀ := by unfold x₀; positivity
  have hx' : x₀ < R := by dsimp [x₀,q]; linarith [h.pos]
  let g := fun x => (f x).toReal
  have hg (x) : 0 ≤ g x := EReal.toReal_nonneg (hn _)
  let A := (g x₀ / x₀ + 2)/q
  have ha : 0 < A := div_pos (by have := hg x₀; positivity) hq
  let L := -A*R-R^2
  let H := -A*q-q^2-1
  let β (x : ℝ) := g x / x - A*x - x^2
  have hβ (x) (hxx : x ∈ Icc q R) : L ≤ β x := by
    have hxp := hq.trans_le hxx.1
    unfold L β
    nlinarith [div_nonneg (hg x) hxp.le, hxx.2]
  have hβ' (x : ℝ) (hxx : 0 < x) : x*(β x+A*x+x^2) = g x := by
    unfold β
    ring_nf
    field_simp
  have hu : β x₀ ≤ H := by
    have hh : A*q = g x₀ / x₀ + 2 := div_mul_cancel₀ _ hq.ne'
    have ht : A*x₀ = 2*(g x₀/x₀+2) := by rw [← hh]; unfold x₀; ring
    unfold β H
    rw [ht]
    nlinarith [show x₀ = 2*q by rfl, sq_nonneg q]
  let S : Set (ℝ × ℝ) := (Icc q R ×ˢ Icc L H) ∩
    {p | f p.1 ≤ ((p.1*(p.2+A*p.1+p.1^2) : ℝ) : EReal)}
  have hs : IsCompact S := by
    have hh : Continuous (fun p : ℝ × ℝ =>
        (p.1, ((p.1*(p.2+A*p.1+p.1^2) : ℝ) : EReal))) :=
      continuous_fst.prodMk (continuous_coe_real_ereal.comp (by fun_prop))
    exact (isCompact_Icc.prod isCompact_Icc).inter_right (h.lsc.isClosed_epigraph.preimage hh)
  have member (x) (hxx : x ∈ Icc q R) (hfin : f x ≠ ⊤) (hub : β x ≤ H) :
      (x, β x) ∈ S := by
    refine ⟨⟨hxx, hβ x hxx, hub⟩, ?_⟩
    change f x ≤ ((x*(β x+A*x+x^2) : ℝ) : EReal)
    rw [hβ' x (hq.trans_le hxx.1), show g x = (f x).toReal from rfl, EReal.coe_toReal hfin (h.ne_bot _)]
  have hxq : q ≤ x₀ := by unfold x₀; linarith
  obtain ⟨⟨y,b⟩, hy, hmin⟩ := hs.exists_isMinOn
    ⟨_, member _ ⟨hxq,hx'.le⟩ (h.finite _ hx.le hx').ne hu⟩ continuous_snd.continuousOn
  have hyq : y ∈ Icc q R := hy.1.1
  have hy0 := hq.trans_le hyq.1
  have hbh : b ≤ H := hy.1.2.2
  have hb : b < 0 := by unfold H at hbh; nlinarith [mul_pos ha hq, sq_nonneg q]
  have lower (x) (hxR : x ∈ Icc 0 R) :
      ((x*(b+A*x+x^2) : ℝ) : EReal) ≤ f x := by
    rcases le_total x q with hus | hsu
    · have h₁ : b + A*x + x^2 ≤ 0 := by
        unfold H at hbh
        nlinarith [hxR.1]
      exact le_trans (show ((x*(b+A*x+x^2) : ℝ) : EReal) ≤ 0 from
        by exact_mod_cast (mul_nonpos_of_nonneg_of_nonpos hxR.1 h₁)) (hn x)
    by_cases hf : f x = ⊤
    · rw [hf]; exact le_top
    have hbβ : b ≤ β x := by
      rcases le_total (β x) H with hle | hge
      · exact hmin (member x ⟨hsu,hxR.2⟩ hf hle)
      exact hbh.trans hge
    rw [← EReal.coe_toReal hf (h.ne_bot x), EReal.coe_le_coe_iff]
    change x * _ ≤ g x
    rw [← hβ' x (hq.trans_le hsu)]
    exact mul_le_mul_of_nonneg_left (by linarith) hxR.1
  exact ⟨A, ha, b, hb, y, ⟨hy0,hyq.2⟩, le_antisymm hy.2 (lower y ⟨hy0.le,hyq.2⟩), lower⟩

theorem cubic_separation {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    y/2 * min x |x-y| ^ 2 ≤ x*(x-y)^2 := by
  rcases le_total x (y/2) with h | h
  · have h1 : x ≤ |x-y| := by linarith [neg_le_abs (x-y)]
    rw [min_eq_left h1]
    have h2 : y/2 ≤ |x-y| := by linarith [neg_le_abs (x-y)]
    calc
      _ = x * (x * (y/2)) := by ring
      _ ≤ x * (|x-y| * |x-y|) := mul_le_mul_of_nonneg_left
          (mul_le_mul h1 h2 (by positivity) (abs_nonneg _)) hx
      _ = _ := by rw [← sq, sq_abs]
  · have h1 : min x |x-y| ^ 2 ≤ (x-y)^2 := by
      rw [sq_le_sq, abs_of_nonneg (le_min hx (abs_nonneg _))]
      exact min_le_right _ _
    exact mul_le_mul h h1 (sq_nonneg _) hx

end RoundDrops
