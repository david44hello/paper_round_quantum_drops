-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Inputs.Fock

/-!
# From one binary tensor to the law of the whole layer

Keep the joint distribution of block counts throughout the induction.
At this stage there is no estimate on the chemical energy, and the
attractions inside the old region must remain unchanged.
-/

@[expose] public section
open MeasureTheory Set QuantumVDW Finset
noncomputable section
namespace RoundDrops.BathGrid.Bath

variable {d : ℕ} {M : Model d} {γ δ μ p t B : ℝ} {G : BathGrid M δ}
variable {W : G.Bath γ μ p t} {A D S : Finset G.B} {F : Ensemble W → Prop}

namespace Cleared
variable (Y : W.Cleared A D B)

def record (S : Finset G.B) (n : G.B → ℕ) (ω : Y.Ω) (i : G.B) : ℕ :=
  if i ∈ S then n i else if i ∈ A then Y.N i ω else 0

theorem record_total (hd : Disjoint A S) (n : G.B → ℕ) (ω : Y.Ω) :
    (∑ i, Y.record S n ω i) = Y.number S n ω := by
  have h (i) : Y.record S n ω i =
      (if i ∈ A then Y.N i ω else 0) + (if i ∈ S then n i else 0) := by
    by_cases hi : i ∈ S
    · have ha : i ∉ A := fun ha => Finset.disjoint_left.mp hd ha hi
      simp [record,hi,ha]
    · simp [record,hi]
  simp_rw [h]
  simp [number,sum_add_distrib]

theorem record_density (hd : Disjoint A S) (n : G.B → ℕ) (hn : ∀ i ∉ S, n i = 0)
    (ω : Y.Ω) (i : G.B) :
    Y.record S n ω i = if i ∈ A then Y.N i ω else n i := by
  by_cases hi : i ∈ S
  · have ha : i ∉ A := fun ha => Finset.disjoint_left.mp hd ha hi
    simp [record,hi,ha]
  · simp [record,hi,hn i hi]

theorem assemble {X : Ensemble W} (join : Ensemble.Binary F) (hX : F X)
    (hs : X.sites = A) (hr : X.region = G.clearedRegion γ A)
    (hl : X.law = Y.P.map (fun ω i => if i ∈ A then Y.N i ω else 0))
    (hd : Disjoint A S) (hc : ∀ i ∈ S, G.chart.inner i)
    (n : G.B → ℕ) (V : G.B → Set (Pt d)) (sep : G.isolatedRegions γ A S V)
    (e : G.B → ℝ) (waves : ∀ i ∈ S, ∃ ψ : Sector M.gas (n i),
      M.gas.normalized (V i) ψ ∧ M.gas.energy M.gas.φ ψ = e i)
    (T : Finset G.B) (ht : T ⊆ S) :
    ∃ Z, F Z ∧ Z.sites = A ∪ T ∧
      (∀ x ∈ Z.region, x ∈ G.clearedRegion γ A ∨ ∃ i ∈ T, x ∈ V i) ∧
      Z.law = Y.P.map (Y.record T n) ∧
      Z.free = X.free + ∑ i ∈ T, e i / (δ/γ)^d ∧
      ∀ j ∈ A, ∀ k ∈ A, Z.J j k = X.J j k := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨X,hX,by simpa using hs,fun _ hx => Or.inl (hr ▸ hx),?_,by simp,by simp⟩
    exact hl
  | insert i T hi ih =>
    have hiS := ht (mem_insert_self i T)
    have hiA : i ∉ A := fun h => Finset.disjoint_left.mp hd h hiS
    have ht' : T ⊆ S := fun _ h => ht (mem_insert_of_mem h)
    obtain ⟨Z,hZ,Hs,Hr,Hl,He,HJ⟩ := ih ht'
    have apart : ∀ x ∈ Z.region, ∀ y ∈ V i, 1 ≤ eucl (x-y) ∧ M.gas.φ (x-y) = 0 := by
      intro x hx y hy
      rcases Hr x hx with hx|⟨j,hj,hx⟩
      · exact sep.2.2 i hiS x hx y hy
      · exact sep.2.1 j (ht' hj) i hiS (fun eq => hi (eq ▸ hj)) x hx y hy
    obtain ⟨ψ,hψ,ep⟩ := waves i hiS
    obtain ⟨U,hu,h₁,h₂,h₃,h₄,h₅⟩ := join Z hZ i (by simp [Hs,hiA,hi]) (hc i hiS)
      (V i) (sep.1 i hiS) apart (n i) ψ hψ
    refine ⟨U,hu,by rw [h₁,Hs,Finset.union_insert],?_,?_,?_,?_⟩
    · intro x hx
      rw [h₂] at hx
      rcases hx with hx|hx
      · rcases Hr x hx with hx|⟨j,hj,hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨j,mem_insert_of_mem hj,hx⟩
      · exact Or.inr ⟨i,mem_insert_self _ _,hx⟩
    · rw [h₃,Hl,Measure.map_map (measurable_of_countable _) (measurable_of_finite _)]
      congr 1
      funext ω j
      by_cases hj : j = i
      · subst j
        simp [record]
      · simp [record,hj]
    · rw [h₄,ep,He,sum_insert hi]
      ring
    · intro j hj k hk
      exact (h₅ j (fun eq => hiA (eq ▸ hj)) k (fun eq => hiA (eq ▸ hk))).trans (HJ j hj k hk)

theorem split_attraction {X Z : Ensemble W} (hs : X.sites = A)
    (hj : ∀ j ∈ A, ∀ k ∈ A, Z.J j k = X.J j k) :
    (∑ i, ∑ j, Z.J i j/2) =
      (∑ i, ∑ j, X.J i j/2) + within A Z.J + between A Z.J := by
  let cross (i j : G.B) := if i ∉ A ∧ j ∈ A then Z.J i j else 0
  have sum (i j) : Z.J i j/2 = X.J i j/2 +
      (if i ∉ A ∧ j ∉ A then Z.J i j/2 else 0) + cross i j/2 + cross j i/2 := by
    by_cases hi : i ∈ A
    · by_cases hk : j ∈ A
      · simp [hi,hk,cross,hj i hi j hk]
      · have hx := X.vacant j (hs.symm ▸ hk) i
        simp [hi,hk,cross,X.symm i j,hx,Z.symm i j]
    · have hx := X.vacant i (hs.symm ▸ hi) j
      by_cases hk : j ∈ A <;> simp [hi,hk,hx,cross]
  have ident : (∑ i, ∑ j, cross j i / 2) = ∑ i, ∑ j, cross i j/2 := sum_comm
  have same : (∑ i, ∑ j, cross i j/2) = between A Z.J / 2 := by
    simp only [between,cross,Finset.sum_div]
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [sum i j]
  simp only [sum_add_distrib,ident,same,within]
  ring

theorem tensor {X : Ensemble W} (join : Ensemble.Binary F) (hX : F X)
    (hs : X.sites = A) (hr : X.region = G.clearedRegion γ A)
    (hl : X.law = Y.P.map (fun ω i => if i ∈ A then Y.N i ω else 0))
    (hb : (∫ k, X.state.value k ∂X.state.P) / (δ/γ)^d = Y.bare)
    (hd : Disjoint A S) (hc : ∀ i ∈ S, G.chart.inner i)
    (n : G.B → ℕ) (hn : ∀ i ∉ S, n i = 0)
    (V : G.B → Set (Pt d)) (sep : G.isolatedRegions γ A S V)
    (e : G.B → ℝ) (waves : ∀ i ∈ S, ∃ ψ : Sector M.gas (n i),
      M.gas.normalized (V i) ψ ∧ M.gas.energy M.gas.φ ψ = e i) :
    Nonempty (Tensor S n e Y) := by
  obtain ⟨Z,_,hz,_,law,free,old⟩ :=
    Y.assemble join hX hs hr hl hd hc n V sep e waves S (Finset.Subset.refl _)
  have est (i j) := Z.pair i j
  simp_rw [law, integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable, Y.record_density hd n hn] at est
  refine ⟨⟨Z.state,?_,Z.J,?_,W.β,?_,W.nonneg,W.small,?_,?_⟩⟩
  · rw [← Z.count,law,Measure.map_map (measurable_of_countable _) (measurable_of_finite _)]
    congr 1
    funext ω
    exact (Y.record_total hd n ω).symm
  · unfold Ensemble.free at free
    rw [hb,split_attraction hs old] at free
    linarith
  · intro i hi hi'
    exact Z.vacant i (by simp [hz,hi,hi'])
  · intro i hi j hj
    simpa only [ite_eq_right hi,ite_eq_right hj,integral_const,probReal_univ,one_smul,mul_assoc]
      using est i j
  · intro i hi j hj
    simpa only [ite_eq_right hi,ite_eq_left hj,integral_const_mul,mean,mul_assoc] using est i j

end Cleared
end RoundDrops.BathGrid.Bath
