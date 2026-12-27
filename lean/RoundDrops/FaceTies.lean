-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Faces

/-!
# Volume occupied by competing support planes
-/

@[expose] public section
open MeasureTheory Filter Topology Set QuantumVDW RoundDrops.Published
open scoped ENNReal Pointwise
noncomputable section
namespace RoundDrops
variable {d : ℕ} {M : Model d}

private theorem mem_body_gauge (P : Faces d) (r : ℝ) (x : Pt d) :
    x ∈ P.body r ↔ P.gauge x ≤ r := by
  rw [Faces.body, mem_ofPred]

private theorem mem_near_iff (P : Faces d) (i : P.I) (δ : ℝ) (x : Pt d) :
    x ∈ P.near i δ ↔ P.gauge x - δ ≤ P.level i x := by
  rw [Faces.near, mem_ofPred]

private theorem isClosed_near (P : Faces d) (i : P.I) (δ : ℝ) :
    IsClosed (P.near i δ) := by
  rw [Faces.near]
  exact isClosed_le (P.continuous_gauge.sub continuous_const) (P.continuous_level i)

private theorem measurableSet_shell (P : Faces d) (a b : ℝ) :
    MeasurableSet (P.shell a b) := by
  rw [Faces.shell]
  exact (P.closed_body b).measurableSet.diff (P.closed_body a).measurableSet

private theorem body_mono (P : Faces d) {a b : ℝ} (hab : a ≤ b) :
    P.body a ⊆ P.body b := by
  intro x hx
  rw [mem_body_gauge] at hx ⊢
  exact le_trans hx hab

private theorem body_volume_ne_top (P : Faces d) {r : ℝ} (hr : 0 < r) :
    volume (P.body r) ≠ ∞ := by
  rw [P.body_volume hr]
  exact ENNReal.ofReal_ne_top

private theorem shell_volume_ne_top (P : Faces d) {a b : ℝ} (hb : 0 < b) :
    volume (P.shell a b) ≠ ∞ := by
  rw [Faces.shell]
  exact measure_ne_top_of_subset sdiff_subset (body_volume_ne_top P hb)

private theorem body_volume_real (P : Faces d) {r : ℝ} (hr : 0 < r) :
    volume.real (P.body r) = r ^ d := by
  rw [measureReal_def, P.body_volume hr, ENNReal.toReal_ofReal (pow_nonneg hr.le d)]

private theorem shell_volume_real (P : Faces d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    volume.real (P.shell a b) = b ^ d - a ^ d := by
  have hb : 0 < b := ha.trans hab
  rw [Faces.shell,
    measureReal_sdiff (body_mono P hab.le) (P.closed_body a).measurableSet (body_volume_ne_top P hb),
    body_volume_real P hb, body_volume_real P ha]

private def dotLinear (w : Pt d) : Pt d →ₗ[ℝ] ℝ where
  toFun x := x ⬝ᵥ w
  map_add' x y := add_dotProduct x y w
  map_smul' c x := by rw [smul_dotProduct, RingHom.id_apply]

private theorem dotLinear_apply (w x : Pt d) : dotLinear w x = x ⬝ᵥ w := rfl

private theorem hyperplane_null {w : Pt d} (hw : w ≠ 0) :
    volume {x : Pt d | x ⬝ᵥ w = 0} = 0 := by
  have hker : LinearMap.ker (dotLinear w) ≠ ⊤ := by
    rw [ne_eq, LinearMap.ker_eq_top]
    intro h0
    apply hw
    ext a
    have ha : dotLinear w (Pi.single a 1) = 0 := by
      rw [h0, LinearMap.zero_apply]
    rw [dotLinear_apply, single_one_dotProduct] at ha
    rw [Pi.zero_apply]
    exact ha
  have hset : {x : Pt d | x ⬝ᵥ w = 0} = (LinearMap.ker (dotLinear w) : Set (Pt d)) := by
    ext x
    rw [mem_ofPred, SetLike.mem_coe, LinearMap.mem_ker, dotLinear_apply]
  rw [hset]
  exact Measure.addHaar_submodule volume (LinearMap.ker (dotLinear w)) hker

private theorem level_eq_dotProduct (P : Faces d) (i : P.I) (x : Pt d) :
    P.level i x = x ⬝ᵥ ((P.h i)⁻¹ • P.e i) := by
  rw [Faces.level, dotProduct_smul, smul_eq_mul, div_eq_inv_mul]

private theorem aedisjoint_near_zero (P : Faces d) {i j : P.I} (hij : i ≠ j) :
    AEDisjoint (volume : Measure (Pt d)) (P.near i 0) (P.near j 0) := by
  let w : Pt d := (P.h i)⁻¹ • P.e i - (P.h j)⁻¹ • P.e j
  have hw : w ≠ 0 := by
    intro h0
    exact hij (P.different (sub_eq_zero.mp h0))
  rw [AEDisjoint]
  refine measure_mono_null ?_ (hyperplane_null hw)
  intro x hx
  have hi0 : P.gauge x - 0 ≤ P.level i x := (mem_near_iff P i 0 x).mp hx.1
  have hj0 : P.gauge x - 0 ≤ P.level j x := (mem_near_iff P j 0 x).mp hx.2
  have hi : P.level i x = P.gauge x := le_antisymm (P.level_le i x) (by linarith)
  have hj : P.level j x = P.gauge x := le_antisymm (P.level_le j x) (by linarith)
  rw [mem_ofPred]
  change x ⬝ᵥ ((P.h i)⁻¹ • P.e i - (P.h j)⁻¹ • P.e j) = 0
  rw [dotProduct_sub, ← level_eq_dotProduct P i x, ← level_eq_dotProduct P j x, hi, hj, sub_self]

private theorem sum_near_zero_le (P : Faces d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∑ i : P.I, volume.real (P.shell a b ∩ P.near i 0)) ≤ b ^ d - a ^ d := by
  have hb : 0 < b := ha.trans hab
  have hshell_fin : volume (P.shell a b) ≠ ∞ := shell_volume_ne_top P hb
  let f : P.I → Set (Pt d) := fun i => P.shell a b ∩ P.near i 0
  have hpart_fin : ∀ i ∈ (Finset.univ : Finset P.I), volume (f i) ≠ ∞ :=
    fun _ _ => measure_ne_top_of_subset inter_subset_left hshell_fin
  have hmeas : ∀ i ∈ (Finset.univ : Finset P.I), NullMeasurableSet (f i) volume :=
    fun i _ =>
      ((measurableSet_shell P a b).inter (isClosed_near P i 0).measurableSet).nullMeasurableSet
  have hdisj : Set.Pairwise (↑(Finset.univ : Finset P.I))
      (Function.onFun (AEDisjoint volume) f) :=
    fun _ _ _ _ hij => (aedisjoint_near_zero P hij).mono inter_subset_right inter_subset_right
  calc
    (∑ i : P.I, volume.real (f i))
      = volume.real (⋃ i ∈ (Finset.univ : Finset P.I), f i) :=
        (measureReal_biUnion_finset₀ (s := Finset.univ) (f := f) hdisj hmeas hpart_fin).symm
    _ ≤ volume.real (P.shell a b) :=
        measureReal_mono (iUnion₂_subset fun _ _ => inter_subset_left) hshell_fin
    _ = b ^ d - a ^ d := shell_volume_real P ha hab

private def stepTol (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem stepTol_pos (n : ℕ) : 0 < stepTol n := by
  rw [stepTol]
  exact inv_pos.mpr n.cast_add_one_pos

private theorem stepTol_anti : Antitone stepTol := by
  intro m n hmn
  rw [stepTol, stepTol]
  have hle : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  exact inv_anti₀ m.cast_add_one_pos (by linarith)

private theorem near_mono (P : Faces d) (i : P.I) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    P.near i δ₁ ⊆ P.near i δ₂ := by
  intro x hx
  rw [mem_near_iff] at hx ⊢
  linarith

private theorem iInter_shell_near (P : Faces d) (a b : ℝ) (i : P.I) :
    (⋂ n : ℕ, (P.shell a b ∩ P.near i (stepTol n))) = P.shell a b ∩ P.near i 0 := by
  ext x
  rw [mem_iInter]
  constructor
  · intro h
    refine ⟨(h 0).1, ?_⟩
    rw [mem_near_iff]
    by_contra hlt
    rw [not_le] at hlt
    have hpos : 0 < P.gauge x - P.level i x := by linarith
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    rw [one_div] at hn
    have hnear : P.gauge x - stepTol n ≤ P.level i x :=
      (mem_near_iff P i (stepTol n) x).mp (h n).2
    rw [stepTol] at hnear
    linarith
  · rintro ⟨hxs, hx0⟩ n
    exact ⟨hxs, near_mono P i (stepTol_pos n).le hx0⟩

private theorem tendsto_near_volume_real (P : Faces d) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (i : P.I) :
    Tendsto (fun n : ℕ => volume.real (P.shell a b ∩ P.near i (stepTol n))) atTop
      (𝓝 (volume.real (P.shell a b ∩ P.near i 0))) := by
  have hb : 0 < b := ha.trans hab
  have hshell_fin : volume (P.shell a b) ≠ ∞ := shell_volume_ne_top P hb
  let s : ℕ → Set (Pt d) := fun n => P.shell a b ∩ P.near i (stepTol n)
  have hs_meas : ∀ n : ℕ, NullMeasurableSet (s n) volume :=
    fun n => ((measurableSet_shell P a b).inter
      (isClosed_near P i (stepTol n)).measurableSet).nullMeasurableSet
  have hs_anti : Antitone s := by
    intro m n hmn x hx
    exact ⟨hx.1, near_mono P i (stepTol_anti hmn) hx.2⟩
  have hs_fin : ∃ n : ℕ, volume (s n) ≠ ∞ :=
    ⟨0, measure_ne_top_of_subset inter_subset_left hshell_fin⟩
  have htend : Tendsto (volume ∘ s) atTop (𝓝 (volume (P.shell a b ∩ P.near i 0))) := by
    rw [← iInter_shell_near P a b i]
    exact tendsto_measure_iInter_atTop hs_meas hs_anti hs_fin
  have h0_fin : volume (P.shell a b ∩ P.near i 0) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_left hshell_fin
  simp_rw [measureReal_def]
  exact (ENNReal.tendsto_toReal h0_fin).comp htend

theorem near_face_measure (P : Faces d) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {ε : ℝ} (he : 0 < ε) :
    ∃ τ > 0, (∑ i : P.I, volume.real (P.shell a b ∩ P.near i τ)) ≤ b^d - a^d + ε := by
  have htsum : Tendsto (fun n : ℕ => ∑ i : P.I, volume.real (P.shell a b ∩ P.near i (stepTol n)))
      atTop (𝓝 (∑ i : P.I, volume.real (P.shell a b ∩ P.near i 0))) :=
    tendsto_finsetSum Finset.univ fun i _ => tendsto_near_volume_real P ha hab i
  have hle : (∑ i : P.I, volume.real (P.shell a b ∩ P.near i 0)) ≤ b ^ d - a ^ d :=
    sum_near_zero_le P ha hab
  have hlt : (∑ i : P.I, volume.real (P.shell a b ∩ P.near i 0)) < b ^ d - a ^ d + ε := by
    linarith
  have hev : ∀ᶠ n : ℕ in atTop,
      (∑ i : P.I, volume.real (P.shell a b ∩ P.near i (stepTol n))) < b ^ d - a ^ d + ε :=
    (tendsto_order.mp htsum).2 (b ^ d - a ^ d + ε) hlt
  obtain ⟨n, hn⟩ := hev.exists
  exact ⟨stepTol n, stepTol_pos n, hn.le⟩

end RoundDrops
