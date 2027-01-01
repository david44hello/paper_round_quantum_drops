-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.OnePiece

/-!
# One piece controls the whole density

Select by charge per fraction. The omitted mass costs exactly its L¹ norm,
since the pieces are pointwise dominated by the translated density.
-/

@[expose] public section
open MeasureTheory Set Filter Topology QuantumVDW RoundDrops.Published
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d}

theorem recover (hM : M.Conditions) (ab : Profiles M)
    {u w : Pt d → ℝ} (hu : M.admissible u) (hm : (∫ x, u x) = M.ρ)
    (hw : M.admissible w) (b : Pt d) (sub : ∀ x, w x ≤ u (x+b))
    {τ : ℝ} (ht : 0 < τ) (hl : 1-τ < M.fraction w)
    (hc : M.close w M.ρ (3*τ)) : M.close u M.ρ (4*τ) := by
  obtain ⟨z, hz⟩ := hc
  have hρ := hM.positive
  have hi : Integrable (fun x => u (x+b) - w x) :=
    (hu.2.2.comp_add_right b).sub hw.2.2
  have hdiff : discrepancy (fun x => u (x+b)) w ≤ ENNReal.ofReal (τ*M.ρ) := by
    unfold discrepancy
    rw [← ofReal_integral_eq_lintegral_ofReal hi.abs (.of_forall fun _ => abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simp only [abs_of_nonneg (sub_nonneg.mpr (sub _))]
    rw [integral_sub (hu.2.2.comp_add_right b) hw.2.2, integral_add_right_eq_self, hm]
    linarith [(lt_div_iff₀ hρ).mp hl]
  refine ⟨z+b, ?_⟩
  have heq : M.error u M.ρ (z+b) = M.error (fun x => u (x+b)) M.ρ z := by
    unfold error
    rw [← lintegral_add_right_eq_self (fun x =>
      ENNReal.ofReal |u x - (M.drop M.ρ (z+b)).indicator (fun _ => M.ρ) x|) b]
    apply lintegral_congr
    intro x
    have hmem : x+b ∈ M.drop M.ρ (z+b) ↔ x ∈ M.drop M.ρ z := by
      rw [drop_preimage, drop_preimage, mem_preimage, mem_preimage,
        show -(z+b)+(x+b) = -z+x by abel]
    by_cases hx : x ∈ M.drop M.ρ z
    · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx]
    · rw [indicator_of_notMem (mt hmem.mp hx), indicator_of_notMem hx]
  rw [heq]
  refine (error_triangle hM ab hρ _ w hw.1 z).trans ((add_le_add hdiff hz).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem normalized_density (hM : M.Conditions) (ab : Profiles M)
    {P : Set (Pt d) → ℝ≥0∞} (compact : M.PieceLimit P) (fmp : M.WulffEstimate P)
    (small : M.SmallPieces) (partition : M.PartitionEstimate) : M.Normalized := by
  intro η hη hη'
  have hk := kappa_pos ab
  let τ := η/4
  have ht : 0 < τ := by unfold τ; positivity
  obtain ⟨δ, hd, uniform⟩ := cheap_good hM ab compact fmp small ht (by unfold τ; linarith)
  obtain ⟨C, hc, cut⟩ := partition
  let ε := min τ (δ/4)
  have he : 0 < ε := lt_min ht (by positivity)
  have het : ε ≤ τ := min_le_left _ _
  have hed : ε ≤ δ/4 := min_le_right _ _
  let R := max 1 (C/(ε*M.κ))
  have hr : 1 ≤ R := le_max_left _ _
  have hrp := one_pos.trans_le hr
  have hcut : C/R ≤ ε*M.κ := by
    have H : C/(ε*M.κ) ≤ R := le_max_right _ _
    exact (div_le_iff₀ hrp).mpr (((div_le_iff₀ (mul_pos he hk)).mp H).trans_eq (mul_comm _ _))
  obtain ⟨L, hL, localize⟩ := uniform R hr
  refine ⟨ε, he, max 1 L, one_pos.trans_le (le_max_left _ _), ?_⟩
  intro s hs u hu hm
  have heq : 4*τ = η := by dsimp [τ]; ring
  by_cases low : M.rescaledEnergy s u ≤ ENNReal.ofReal ((1+ε)*M.κ)
  · obtain ⟨w, hw, box, sub, mass, cost⟩ :=
      cut R hr s (max_le_iff.mp hs).1 u hu hm
    have hsum : (∑' i, M.rescaledEnergy s (w i)) < ENNReal.ofReal ((1+δ)*M.κ) := by
      refine lt_of_le_of_lt (cost.trans (add_le_add low (ENNReal.ofReal_le_ofReal hcut))) ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_lt_ofReal_iff
        (by positivity)]
      nlinarith
    have hnn (i) := fraction_nonneg hM (hw i)
    obtain ⟨i, hi, hcost⟩ := select_piece hnn mass hsum
    have hupper : M.fraction (w i) ≤ 1 :=
      (mass.summable.le_tsum i (fun j _ => hnn j)).trans_eq mass.tsum_eq
    obtain ⟨hmass, h₁, h₂⟩ := localize _ (max_le_iff.mp hs).2 (w i)
      ⟨(max_le_iff.mp hs).1, hw i, box i, hi, hupper, hcost.le⟩
    obtain ⟨b, hb⟩ := sub i
    constructor
    · have hl := (h₁.trans (le_tsum (fun j => M.rescaledEnergy s (w j)) i)).trans cost
      by_contra! h
      have h' := hl.trans ((add_le_add h.le (ENNReal.ofReal_le_ofReal hcut)))
      rw [← ENNReal.ofReal_add (mul_nonneg (by linarith) hk.le) (by positivity),
        ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg (sub_nonneg.mpr hη'.le) hk.le)
          (mul_nonneg he.le hk.le))] at h'
      nlinarith
    · intro _
      rw [← heq]
      exact recover hM ab hu hm (hw i) b hb ht hmass h₂
  · refine ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hk.le)).trans
      (le_of_not_ge low), fun h => (low h).elim⟩

end RoundDrops.Model
