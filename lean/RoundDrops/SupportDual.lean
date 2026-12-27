-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.RegistryDefinitions
public import RoundDrops.Pieces

/-!
# Support function of the open Wulff body

Extend a linear form on a line using the sublinear homogeneous
tension. Contracting its representing point toward zero gives
points of the strict Wulff body.
-/

@[expose] public section
open MeasureTheory Filter Set Topology QuantumVDW RoundDrops.Published
open scoped ENNReal Pointwise
noncomputable section
namespace RoundDrops.Model
variable {d : ℕ} {M : Model d}

theorem homogeneous_scaling (c : ℝ) (hc : 0 < c) (x : Pt d) :
    homogeneous M (c • x) = c * homogeneous M x := by
  unfold homogeneous
  rw [eucl_scale,abs_of_pos hc,smul_smul,mul_inv_rev, mul_assoc (eucl x)⁻¹,
    inv_mul_cancel₀ hc.ne',mul_one,mul_assoc]

theorem homogeneous_subadditive (ab : Profiles M) (x y : Pt d) :
    homogeneous M (x+y) ≤ homogeneous M x + homogeneous M y := by
  have h := ab.convex.2 (mem_univ x) (mem_univ y)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [← smul_add, homogeneous_scaling _ (by norm_num), smul_eq_mul, smul_eq_mul] at h
  linarith

theorem supporting_map (ab : Profiles M) {e : Pt d} (he : eucl e = 1) :
    ∃ g : Pt d →ₗ[ℝ] ℝ, g e = homogeneous M e ∧ ∀ x, g x ≤ homogeneous M x := by
  let f : Pt d →ₗ[ℝ] ℝ := {
    toFun := fun x => (x ⬝ᵥ e) * homogeneous M e
    map_add' := fun x y => by rw [add_dotProduct,add_mul]
    map_smul' := fun a x => by simp [smul_dotProduct,mul_assoc] }
  have hee : e ⬝ᵥ e = 1 := by
    have h := Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (e i)))
    rw [show Real.sqrt (∑ i, (e i)^2) = 1 from he,one_pow] at h
    simpa only [dotProduct, sq] using h.symm
  have hdom (x : (f.toPMap (Submodule.span ℝ {e})).domain) :
      f x ≤ homogeneous M x := by
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
      (show (x : Pt d) ∈ Submodule.span ℝ {e} from x.property)
    rw [← ha,map_smul,smul_eq_mul]
    have hf : f e = homogeneous M e := by simp [f,hee]
    rw [hf]
    rcases lt_or_ge 0 a with h|h
    · exact (homogeneous_scaling a h e).ge
    · have hn (y : Pt d) : 0 ≤ homogeneous M y :=
        mul_nonneg (eucl_nonneg y) ENNReal.toReal_nonneg
      exact (mul_nonpos_of_nonpos_of_nonneg h (hn _)).trans (hn _)
  obtain ⟨g,hg,hle⟩ := exists_extension_of_le_sublinear
    (f.toPMap (Submodule.span ℝ {e})) (homogeneous M) homogeneous_scaling
    (homogeneous_subadditive ab) hdom
  have he' : e ∈ Submodule.span ℝ ({e} : Set (Pt d)) := Submodule.subset_span (mem_singleton e)
  have h : g e = f e := hg ⟨e,he'⟩
  exact ⟨g,h.trans (by simp [f,hee]),hle⟩

theorem dot_representation (g : Pt d →ₗ[ℝ] ℝ) :
    ∃ y : Pt d, ∀ x, y ⬝ᵥ x = g x := by
  refine ⟨fun j => g (Pi.single j 1),fun x => ?_⟩
  have h : (∑ i, x i • (Pi.single i (1:ℝ) : Pt d)) = x := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have he := congrArg g h
  rw [map_sum] at he
  simp only [map_smul,smul_eq_mul] at he
  rw [dotProduct_comm]
  exact he

theorem wulff_origin (ab : Profiles M) : (0 : Pt d) ∈ M.wulff := by
  obtain ⟨a,ha,h⟩ := ab.positive
  intro e he
  simpa using (ENNReal.ofReal_pos.mpr ha).trans_le (h e he)

theorem wulff_convex (ab : Profiles M) : Convex ℝ M.wulff := by
  intro x hx y hy a b ha hb he
  apply (wulff_iff ab _).mpr
  intro e h
  have hx' := (wulff_iff ab x).mp hx e h
  have hy' := (wulff_iff ab y).mp hy e h
  rw [add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
  calc
    _ ≤ a * max (x ⬝ᵥ e) (y ⬝ᵥ e) + b * max (x ⬝ᵥ e) (y ⬝ᵥ e) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    _ < _ := by rw [← add_mul, he, one_mul]; exact max_lt hx' hy'

theorem wulff_bounded (ab : Profiles M) : Bornology.IsBounded M.wulff := by
  obtain ⟨_,_,b,hb,h⟩ := tension_bounds ab
  refine (Metric.isBounded_ball (x := (0:Pt d)) (r := b)).subset ?_
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  apply (norm_le_eucl x).trans_lt
  by_contra! hle
  obtain ⟨e,he,eq⟩ := support_direction x (hb.trans_le hle)
  have h' := (hx e he).trans_le (h e he).2
  rw [eq,ENNReal.ofReal_lt_ofReal_iff hb] at h'
  exact h'.not_ge hle

theorem support_wulff (ab : Profiles M) : supports M.wulff M.tension := by
  intro e he
  rw [← homogeneous_unit he]
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact ((wulff_iff ab x).mp hx e he).le
  intro b hb
  obtain ⟨g,hg,hle⟩ := supporting_map ab he
  obtain ⟨y,hy⟩ := dot_representation g
  have hlim : Tendsto (fun t : ℝ => t*homogeneous M e) (𝓝[<] 1) (𝓝 (homogeneous M e)) := by
    have h : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa using h.mul_const (homogeneous M e)
  apply le_of_tendsto hlim
  have h₁ : ∀ᶠ t in 𝓝[<] (1:ℝ), t < 1 := self_mem_nhdsWithin
  filter_upwards [h₁,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with t ht ht'
  have hm : t • y ∈ M.wulff := by
    refine (wulff_iff ab _).mpr fun x hx => ?_
    have hx' := (wulff_iff ab _).mp (wulff_origin ab) x hx
    rw [zero_dotProduct] at hx'
    rw [smul_dotProduct,smul_eq_mul,hy]
    exact (mul_le_mul_of_nonneg_left (hle x) (le_of_lt ht')).trans_lt
      (mul_lt_of_lt_one_left hx' ht)
  exact hb ⟨t • y,hm,by simp only [smul_dotProduct,smul_eq_mul,hy,hg]⟩

end RoundDrops.Model
