-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.SplitEnergy
public import RoundDrops.RegistryDefinitions
public import RoundDrops.Support.QuantumVDW.Relative
public import RoundDrops.Support.QuantumVDW.SphereCover

/-!
# Common split gap and localization error
There are only finitely many divisions for each fixed number of particles.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Channels
open Sphere Truncate

variable {d N m : ℕ} {g : Gas d} {v : Pt d → ℝ} {R : ℝ}

def label (A : Finset (Fin N)) (i : Fin N) : Bool := decide (i ∈ A)

lemma label_perm (A : Finset (Fin N)) (π : Equiv.Perm (Fin N)) (h : label A ∘ π = label A) :
    A.map π.toEmbedding = A := by
  ext i
  have he := congrFun h (π.symm i)
  simpa [label,Finset.mem_map_equiv,iff_comm] using he

lemma split_value (A : Finset (Fin N)) :
    Slice.sumBottom g v (label A) = g.bottom v A.card + g.bottom v (N-A.card) := by
  have ht : Slice.fiber (label A) true = A := by ext; simp [Slice.fiber,label]
  have hf : Slice.fiber (label A) false = Aᶜ := by ext; simp [Slice.fiber,label]
  unfold Slice.sumBottom
  simp [ht,hf, Finset.card_compl]

theorem gap (hs : StrictSplit (g.bottom v) N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : {A // A ∈ divisions N},
      g.bottom v N + 2 * δ ≤ Slice.sumBottom g v (label A.val) := by
  have hall : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ A : {A // A ∈ divisions N},
      g.bottom v N + 2 * δ ≤ Slice.sumBottom g v (label A.val) := by
    rw [eventually_all]
    intro A
    obtain ⟨ha,hb⟩ := mem_divisions.mp A.property
    have hl : A.val.card < N := by
      simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hb)
    have he := hs _ (Finset.card_pos.mpr ha) hl
    have hpos := half_pos (sub_pos.mpr he)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hpos)] with δ hδ
    rw [split_value]
    change δ < _ at hδ
    linarith
  have hpos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  exact (hpos.and hall).exists

theorem cost_bound {Z : Type*} [Fintype Z] {w : Z → Position d N → ℝ}
    {C D : ℝ} (hD : 0 ≤ D) (hw : ∀ z, Multiplier (w z) C D) (ψ : Wave d N m) :
    Localization.cost w ψ ≤ N * (d : ℝ) * (Fintype.card Z * D ^ 2) * ψ.mass := by
  have h1 (i : Fin N) (a : Fin d) (x : Position d N) :
      (∑ z, fderiv ℝ (w z) x (dir i a) ^ 2) ≤ Fintype.card Z * D ^ 2 := by
    calc _ ≤ ∑ _z : Z, D ^ 2 := by
            refine Finset.sum_le_sum fun z _ => ?_
            have h := ((hw z).partial_le (dir i a) x).trans
              (mul_le_of_le_one_right hD (norm_dir_le i a))
            simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = _ := by simp
  unfold Localization.cost
  calc _ ≤ ∑ σ, ∑ _i : Fin N, ∑ _a : Fin d,
          ∫ x, (Fintype.card Z * D ^ 2) * ‖ψ.val σ x‖ ^ 2 := by
            refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun i _ =>
              Finset.sum_le_sum fun a _ => integral_mono (Localization.integrable_cost hw ψ σ _)
                ((Packing.integrable_norm_sq ψ σ).const_mul _) fun x => ?_
            exact mul_le_mul_of_nonneg_right (h1 i a x) (sq_nonneg _)
    _ = _ := by
      simp only [integral_const_mul, Finset.sum_const, Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,← Finset.mul_sum, Wave.mass]
      ring

end QuantumVDW.Channels
