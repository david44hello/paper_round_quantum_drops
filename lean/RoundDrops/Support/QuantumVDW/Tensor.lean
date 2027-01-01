-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.SquareWell
public import RoundDrops.Support.QuantumVDW.Tensor.Product

/-!
# Waves in two separated regions: the energies add up

`exists_product`: normalized waves in `A` and `B`, at a distance of at least the range of the
force, have a normalized symmetrized product in `A ∪ B`, and its energy is the sum.
-/

@[expose] public section

open _root_.MeasureTheory Set Function Filter
open scoped ContDiff Topology ENNReal

noncomputable section

namespace QuantumVDW.Tensor

variable {d n m : ℕ} {g : Gas d} {A B : Set (Pt d)} {ψ : Sector g n} {χ : Sector g m}
  {v : Pt d → ℝ} {R : ℝ}

theorem disjoint_closure (hR : 1 ≤ R) (hAB : ∀ x ∈ A, ∀ y ∈ B, R ≤ eucl (x - y)) :
    Disjoint (closure A) (closure B) := by
  have hcl : IsClosed {p : Pt d × Pt d | R ≤ eucl (p.1 - p.2)} :=
    isClosed_le continuous_const (continuous_eucl.comp (continuous_fst.sub continuous_snd))
  have hsub : closure A ×ˢ closure B ⊆ {p : Pt d × Pt d | R ≤ eucl (p.1 - p.2)} := by
    rw [← closure_prod_eq]
    exact hcl.closure_subset_iff.2 fun p hp => hAB p.1 hp.1 p.2 hp.2
  refine Set.disjoint_left.2 fun x hx hy => ?_
  have h : R ≤ eucl (x - x) := hsub (Set.mk_mem_prod hx hy)
  have h0 : eucl (x - x) = 0 := by simp [eucl]
  linarith

theorem sum_spins (f : Fin (g.spin ^ n) → ℝ) (h : Fin (g.spin ^ m) → ℝ) :
    ∑ τ : Spins g.spin (n + m), f (spinIndex g n (τ ∘ Fin.castAdd m)) *
      h (spinIndex g m (τ ∘ Fin.natAdd n)) = (∑ k, f k) * ∑ k, h k := by
  let e : Spins g.spin (n + m) ≃ Spins g.spin n × Spins g.spin m := (Fin.appendEquiv n m).symm
  calc _ = ∑ τ, (fun q : Spins g.spin n × Spins g.spin m =>
            f (spinIndex g n q.1) * h (spinIndex g m q.2)) (e τ) := rfl
    _ = ∑ q : Spins g.spin n × Spins g.spin m, f (spinIndex g n q.1) * h (spinIndex g m q.2) :=
        Equiv.sum_comp e (fun q : Spins g.spin n × Spins g.spin m =>
          f (spinIndex g n q.1) * h (spinIndex g m q.2))
    _ = _ := by
        rw [Fintype.sum_prod_type, ← Equiv.sum_comp (spinIndex g n) f,
          ← Equiv.sum_comp (spinIndex g m) h, Finset.sum_mul_sum]

theorem sum_spins_add (T : Spins g.spin (n + m) → ℝ) (f f' : Fin (g.spin ^ n) → ℝ)
    (h h' : Fin (g.spin ^ m) → ℝ)
    (hT : ∀ τ, T τ = f (spinIndex g n (τ ∘ Fin.castAdd m)) * h (spinIndex g m (τ ∘ Fin.natAdd n)) +
      f' (spinIndex g n (τ ∘ Fin.castAdd m)) * h' (spinIndex g m (τ ∘ Fin.natAdd n))) :
    ∑ τ, T τ = (∑ k, f k) * (∑ k, h k) + (∑ k, f' k) * ∑ k, h' k := by
  rw [Finset.sum_congr rfl fun τ _ => hT τ, Finset.sum_add_distrib, sum_spins, sum_spins]

/-! ### The product before symmetrization -/

theorem mass_prodVal (ψ : Sector g n) (χ : Sector g m) :
    ∑ τ, ∫ x, ‖prodVal g ψ χ τ x‖ ^ 2 = ψ.mass * χ.mass := by
  simp only [prodVal, norm_mul, mul_pow]
  rw [Wave.mass, Wave.mass, ← sum_spins]
  exact Finset.sum_congr rfl fun τ _ => integral_split (fun x => ‖ψ.val _ x‖ ^ 2)
    (fun x => ‖χ.val _ x‖ ^ 2)

theorem kinetic_prodGrad (ψ : Sector g n) (χ : Sector g m) :
    ∑ τ, ∑ i, ∑ a, ∫ x, ‖prodGrad g ψ χ τ i a x‖ ^ 2 =
      ψ.kinetic * χ.mass + ψ.mass * χ.kinetic := by
  have h1 : ∀ τ, ∑ i, ∑ a, ∫ x, ‖prodGrad g ψ χ τ i a x‖ ^ 2 =
      (fun k => ∑ i, ∑ a, ∫ x, ‖ψ.grad k i a x‖ ^ 2) (spinIndex g n (τ ∘ Fin.castAdd m)) *
        (fun k => ∫ x, ‖χ.val k x‖ ^ 2) (spinIndex g m (τ ∘ Fin.natAdd n)) +
      (fun k => ∫ x, ‖ψ.val k x‖ ^ 2) (spinIndex g n (τ ∘ Fin.castAdd m)) *
        (fun k => ∑ i, ∑ a, ∫ x, ‖χ.grad k i a x‖ ^ 2) (spinIndex g m (τ ∘ Fin.natAdd n)) := by
    intro τ
    rw [Fin.sum_univ_add]
    simp only [prodGrad, Fin.addCases_left, Fin.addCases_right, norm_mul, mul_pow,
      Finset.sum_mul, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
        integral_split (fun x => ‖ψ.grad _ i a x‖ ^ 2) (fun x => ‖χ.val _ x‖ ^ 2)
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
        integral_split (fun x => ‖ψ.val _ x‖ ^ 2) (fun x => ‖χ.grad _ i a x‖ ^ 2)
  exact sum_spins_add _ (fun k => ∑ i, ∑ a, ∫ x, ‖ψ.grad k i a x‖ ^ 2)
    (fun k => ∫ x, ‖ψ.val k x‖ ^ 2) (fun k => ∫ x, ‖χ.val k x‖ ^ 2)
    (fun k => ∑ i, ∑ a, ∫ x, ‖χ.grad k i a x‖ ^ 2) h1

theorem integrable_sq {N : ℕ} {f : Position d N → ℂ} (hf : MemLp f 2 volume) :
    Integrable fun x => ‖f x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

theorem pair_ae (hrange : ∀ x, R ≤ eucl x → v x = 0)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, R ≤ eucl (x - y))
    (hψ : g.normalized A ψ) (hχ : g.normalized B χ) (τ : Spins g.spin (n + m)) :
    ∀ᵐ x : Position d (n + m), interaction v x * ‖prodVal g ψ χ τ x‖ ^ 2 =
      (interaction v (x ∘ Fin.castAdd m) *
          ‖ψ.val (spinIndex g n (τ ∘ Fin.castAdd m)) (x ∘ Fin.castAdd m)‖ ^ 2) *
        ‖χ.val (spinIndex g m (τ ∘ Fin.natAdd n)) (x ∘ Fin.natAdd n)‖ ^ 2 +
      ‖ψ.val (spinIndex g n (τ ∘ Fin.castAdd m)) (x ∘ Fin.castAdd m)‖ ^ 2 *
        (interaction v (x ∘ Fin.natAdd n) *
          ‖χ.val (spinIndex g m (τ ∘ Fin.natAdd n)) (x ∘ Fin.natAdd n)‖ ^ 2) := by
  filter_upwards [prodVal_supp hψ hχ τ] with x hx
  by_cases h0 : prodVal g ψ χ τ x = 0
  · have h1 := h0
    rw [prodVal, mul_eq_zero] at h1
    rcases h1 with h1 | h1 <;> simp [h0, h1]
  · obtain ⟨h1, h2⟩ := hx h0
    rw [interaction_split x fun i j => hrange _ (hAB _ (h1.2 i) _ (h2.2 j)), prodVal, norm_mul,
      mul_pow]
    ring

theorem integrable_pair (hrange : ∀ x, R ≤ eucl x → v x = 0)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, R ≤ eucl (x - y))
    (hψ : g.normalized A ψ) (hχ : g.normalized B χ)
    (iψ : ∀ σ, Integrable fun x => interaction v x * ‖ψ.val σ x‖ ^ 2)
    (iχ : ∀ σ, Integrable fun x => interaction v x * ‖χ.val σ x‖ ^ 2)
    (τ : Spins g.spin (n + m)) :
    Integrable fun x : Position d (n + m) => interaction v x * ‖prodVal g ψ χ τ x‖ ^ 2 :=
  ((integrable_split (iψ _) (integrable_sq (χ.square _))).add
    (integrable_split (integrable_sq (ψ.square _)) (iχ _))).congr
      ((pair_ae hrange hAB hψ hχ τ).mono fun _ h => h.symm)

theorem pair_prodVal (hrange : ∀ x, R ≤ eucl x → v x = 0)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, R ≤ eucl (x - y))
    (hψ : g.normalized A ψ) (hχ : g.normalized B χ)
    (iψ : ∀ σ, Integrable fun x => interaction v x * ‖ψ.val σ x‖ ^ 2)
    (iχ : ∀ σ, Integrable fun x => interaction v x * ‖χ.val σ x‖ ^ 2) :
    ∑ τ, ∫ x, interaction v x * ‖prodVal g ψ χ τ x‖ ^ 2 =
      ψ.pair v * χ.mass + ψ.mass * χ.pair v := by
  have h1 : ∀ τ, ∫ x, interaction v x * ‖prodVal g ψ χ τ x‖ ^ 2 =
      (fun k => ∫ x, interaction v x * ‖ψ.val k x‖ ^ 2) (spinIndex g n (τ ∘ Fin.castAdd m)) *
        (fun k => ∫ x, ‖χ.val k x‖ ^ 2) (spinIndex g m (τ ∘ Fin.natAdd n)) +
      (fun k => ∫ x, ‖ψ.val k x‖ ^ 2) (spinIndex g n (τ ∘ Fin.castAdd m)) *
        (fun k => ∫ x, interaction v x * ‖χ.val k x‖ ^ 2) (spinIndex g m (τ ∘ Fin.natAdd n)) := by
    intro τ
    rw [integral_congr_ae (pair_ae hrange hAB hψ hχ τ), integral_add]
    · congr 1
      · exact integral_split (fun x => interaction v x * ‖ψ.val _ x‖ ^ 2) (fun x => ‖χ.val _ x‖ ^ 2)
      · exact integral_split (fun x => ‖ψ.val _ x‖ ^ 2) (fun x => interaction v x * ‖χ.val _ x‖ ^ 2)
    · exact integrable_split (iψ _) (integrable_sq (χ.square _))
    · exact integrable_split (integrable_sq (ψ.square _)) (iχ _)
  exact sum_spins_add _ (fun k => ∫ x, interaction v x * ‖ψ.val k x‖ ^ 2)
    (fun k => ∫ x, ‖ψ.val k x‖ ^ 2) (fun k => ∫ x, ‖χ.val k x‖ ^ 2)
    (fun k => ∫ x, interaction v x * ‖χ.val k x‖ ^ 2) h1

/-! ### After symmetrization -/

/-- For each symmetric weight, symmetrization changes nothing in the integral of the density. -/
theorem weighted_product (hdis : Disjoint (closure A) (closure B))
    (hψ : g.normalized A ψ) (hχ : g.normalized B χ) (W : Position d (n + m) → ℝ)
    (hW : ∀ (p : Equiv.Perm (Fin (n + m))) x, W (x ∘ p) = W x)
    (hint : ∀ τ, Integrable fun x => W x * ‖prodVal g ψ χ τ x‖ ^ 2) :
    ∑ k, ∫ x, W x * ‖(product g ψ χ).val k x‖ ^ 2 =
      ∑ τ, ∫ x, W x * ‖prodVal g ψ χ τ x‖ ^ 2 := by
  have h1 := sum_integral_symm g.statistics (J := Unit) (fun _ => 1) W hW
    (fun τ _ => prodVal g ψ χ τ) (Nat.card (block n m) : ℝ)
    (ae_core g.statistics hdis (fun _ => 1) (fun _ _ _ => rfl) (fun τ _ => prodVal g ψ χ τ)
      (fun k hk τ _ => prodVal_sym hψ hχ hk τ)
      (fun τ _ => (prodVal_supp hψ hχ τ).mono fun y hy hne =>
        ⟨fun i => subset_closure ((hy hne).1.2 i), fun i => subset_closure ((hy hne).2.2 i)⟩))
    (fun τ _ => hint τ)
  simp only [Finset.univ_unique, Finset.sum_singleton] at h1
  rw [← Equiv.sum_comp (spinIndex g (n + m))]
  have h2 : ∀ (τ : Spins g.spin (n + m)) (x : Position d (n + m)),
      W x * ‖(product g ψ χ).val (spinIndex g (n + m) τ) x‖ ^ 2 =
        scale n m ^ 2 * (W x * ‖∑ p : Equiv.Perm (Fin (n + m)),
          g.statistics.character p * prodVal g ψ χ (τ ∘ p) (x ∘ p)‖ ^ 2) := by
    intro τ x
    rw [product_val]
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    ring
  simp only [h2, integral_const_mul, ← Finset.mul_sum]
  rw [h1, ← mul_assoc, scale_sq, one_mul]

theorem kinetic_product (hdis : Disjoint (closure A) (closure B))
    (hψ : g.normalized A ψ) (hχ : g.normalized B χ) :
    (product g ψ χ).kinetic = ψ.kinetic * χ.mass + ψ.mass * χ.kinetic := by
  have h1 : ∀ a : Fin d, _ := fun a =>
    sum_integral_symm g.statistics (J := Fin (n + m)) (fun p => p⁻¹) (fun _ => 1) (fun _ _ => rfl)
      (fun τ i => prodGrad g ψ χ τ i a) (Nat.card (block n m) : ℝ)
      (ae_core g.statistics hdis (fun p => p⁻¹) (fun p k j => by simp)
        (fun τ i => prodGrad g ψ χ τ i a)
        (fun k hk τ i => prodGrad_sym hψ hχ hk τ i a)
        (fun τ i => prodGrad_supp hψ hχ τ i a))
      (fun τ i => by simpa using integrable_sq (memLp_prodGrad g ψ χ τ i a))
  have h2 : ∀ (τ : Spins g.spin (n + m)) (i : Fin (n + m)) (a : Fin d) (x : Position d (n + m)),
      ‖(product g ψ χ).grad (spinIndex g (n + m) τ) i a x‖ ^ 2 =
        scale n m ^ 2 * (1 * ‖∑ p : Equiv.Perm (Fin (n + m)),
          g.statistics.character p * prodGrad g ψ χ (τ ∘ p) (p⁻¹ i) a (x ∘ p)‖ ^ 2) := by
    intro τ i a x
    rw [product_grad]
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    ring
  have h3 : ∀ f : Spins g.spin (n + m) → Fin (n + m) → Fin d → ℝ,
      ∑ τ, ∑ i, ∑ a, f τ i a = ∑ a, ∑ τ, ∑ i, f τ i a := by
    intro f
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin d)))]
    rw [Finset.sum_comm]
  rw [← kinetic_prodGrad, Wave.kinetic, ← Equiv.sum_comp (spinIndex g (n + m)), h3, h3]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [h2, integral_const_mul, ← Finset.mul_sum]
  have h4 := h1 a
  simp only [integral_const_mul, ← Finset.mul_sum] at h4
  rw [h4, one_mul, ← mul_assoc, scale_sq, one_mul]

theorem mass_product (hdis : Disjoint (closure A) (closure B))
    (hψ : g.normalized A ψ) (hχ : g.normalized B χ) :
    (product g ψ χ).mass = ψ.mass * χ.mass := by
  have h := weighted_product hdis hψ hχ (fun _ => 1) (fun _ _ => rfl)
    (fun τ => by simpa using integrable_sq (memLp_prodVal g ψ χ τ))
  simp only [one_mul] at h
  rw [Wave.mass, h, mass_prodVal]

theorem pair_product (hR : 1 ≤ R) (heven : ∀ x, v (-x) = v x)
    (hrange : ∀ x, R ≤ eucl x → v x = 0)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, R ≤ eucl (x - y))
    (hψ : g.normalized A ψ) (hχ : g.normalized B χ)
    (iψ : ∀ σ, Integrable fun x => interaction v x * ‖ψ.val σ x‖ ^ 2)
    (iχ : ∀ σ, Integrable fun x => interaction v x * ‖χ.val σ x‖ ^ 2) :
    (product g ψ χ).pair v = ψ.pair v * χ.mass + ψ.mass * χ.pair v := by
  rw [Wave.pair, weighted_product (disjoint_closure hR hAB) hψ hχ (interaction v)
    (interaction_perm heven) (integrable_pair hrange hAB hψ hχ iψ iχ),
    pair_prodVal hrange hAB hψ hχ iψ iχ]

theorem separated_join {x : Position d (n + m)} (hR : 1 ≤ R)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, R ≤ eucl (x - y))
    (h : (separated (x ∘ Fin.castAdd m) ∧ ∀ i, x (Fin.castAdd m i) ∈ A) ∧
      (separated (x ∘ Fin.natAdd n) ∧ ∀ i, x (Fin.natAdd n i) ∈ B)) :
    separated x ∧ ∀ i, x i ∈ A ∪ B := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  constructor
  · intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j => exact h1 i j fun h => hij (by rw [h])
      | right j => exact hR.trans (hAB _ (h2 i) _ (h4 j))
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [eucl_sub_comm]
        exact hR.trans (hAB _ (h2 j) _ (h4 i))
      | right j => exact h3 i j fun h => hij (by rw [h])
  · intro i
    induction i using Fin.addCases with
    | left i => exact Or.inl (h2 i)
    | right i => exact Or.inr (h4 i)

theorem separated_perm {N : ℕ} {D : Set (Pt d)} {x : Position d N} (p : Equiv.Perm (Fin N))
    (h : separated (x ∘ p) ∧ ∀ i, (x ∘ p) i ∈ D) : separated x ∧ ∀ i, x i ∈ D := by
  constructor
  · intro i j hij
    simpa using h.1 (p⁻¹ i) (p⁻¹ j) fun he => hij (p⁻¹.injective he)
  · intro i
    simpa using h.2 (p⁻¹ i)

/-- The symmetrized product is a normalized wave of `n + m` particles in the union. -/
theorem normalized_product (hR : 1 ≤ R) (hAB : ∀ x ∈ A, ∀ y ∈ B, R ≤ eucl (x - y))
    (hψ : g.normalized A ψ) (hχ : g.normalized B χ) :
    g.normalized (A ∪ B) (product g ψ χ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mass_product (disjoint_closure hR hAB) hψ hχ, hψ.1, hχ.1, one_mul]
  · intro σ
    have h1 : ∀ᵐ x : Position d (n + m), ∀ p : Equiv.Perm (Fin (n + m)), _ :=
      ae_all_iff.2 fun p => ae_perm p (prodVal_supp hψ hχ ((spinIndex g (n + m)).symm σ ∘ p))
    filter_upwards [h1] with x hx hne
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hne)
    exact separated_perm p (separated_join hR hAB (hx p (right_ne_zero_of_mul hp)))
  · intro q σ
    refine .of_forall fun x => ?_
    rw [product_val, product_val, mul_left_comm]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft q) (fun p : Equiv.Perm (Fin (n + m)) =>
      g.statistics.character p * prodVal g ψ χ (σ ∘ p) (x ∘ p)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Equiv.coe_mulLeft, character_mul, Equiv.Perm.coe_mul, ← Function.comp_assoc]
    linear_combination (-(g.statistics.character p) * prodVal g ψ χ ((σ ∘ q) ∘ p) ((x ∘ q) ∘ p)) *
      character_mul_self g.statistics q

/-- Main statement, with the least assumption on the size of the force: the pair energy of the two
waves is integrable. (Without it the integral in `Wave.pair` is zero by convention.) The regions
need not be open or measurable, and nothing is assumed about the gradients. -/
theorem exists_product_of_integrable (hR : 1 ≤ R) (heven : ∀ x, v (-x) = v x)
    (hrange : ∀ x, R ≤ eucl x → v x = 0)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, R ≤ eucl (x - y))
    (hψ : g.normalized A ψ) (hχ : g.normalized B χ)
    (iψ : ∀ σ, Integrable fun x => interaction v x * ‖ψ.val σ x‖ ^ 2)
    (iχ : ∀ σ, Integrable fun x => interaction v x * ‖χ.val σ x‖ ^ 2) :
    ∃ ζ : Sector g (n + m), g.normalized (A ∪ B) ζ ∧
      g.energy v ζ = g.energy v ψ + g.energy v χ := by
  refine ⟨product g ψ χ, normalized_product hR hAB hψ hχ, ?_⟩
  rw [Gas.energy, Gas.energy, Gas.energy, kinetic_product (disjoint_closure hR hAB) hψ hχ,
    pair_product hR heven hrange hAB hψ hχ iψ iχ, hψ.1, hχ.1]
  ring

/-! ### Forces that are bounded outside of the hard core -/

theorem measurable_interaction {N : ℕ} (hv : Measurable v) :
    Measurable (interaction v : Position d N → ℝ) := by
  unfold interaction
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  split_ifs
  · exact hv.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
  · exact measurable_const

theorem abs_interaction_le {N : ℕ} {C : ℝ} (hC : ∀ x, 1 ≤ eucl x → |v x| ≤ C) (hC0 : 0 ≤ C)
    {x : Position d N} (hx : separated x) : |interaction v x| ≤ N * (N * C) := by
  unfold interaction
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (N * C) fun i _ => ?_).trans (by simp)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ C fun j _ => ?_).trans (by simp)
  split_ifs with h
  · exact hC _ (hx i j h.ne)
  · simpa using hC0

theorem integrable_of_bounded {D : Set (Pt d)} (hv : Measurable v)
    (hb : ∃ C, ∀ x, 1 ≤ eucl x → |v x| ≤ C) (hψ : g.normalized D ψ) (σ : Fin (g.spin ^ n)) :
    Integrable fun x => interaction v x * ‖ψ.val σ x‖ ^ 2 := by
  obtain ⟨C, hC⟩ := hb
  have hC' : ∀ x, 1 ≤ eucl x → |v x| ≤ max C 0 := fun x hx => (hC x hx).trans (le_max_left _ _)
  refine ((integrable_sq (ψ.square σ)).const_mul (n * (n * max C 0))).mono'
    ((measurable_interaction hv).aestronglyMeasurable.mul
      (integrable_sq (ψ.square σ)).aestronglyMeasurable) ?_
  filter_upwards [hψ.2.1 σ] with x hx
  by_cases h0 : ψ.val σ x = 0
  · simp [h0]
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖ψ.val σ x‖)]
    exact mul_le_mul_of_nonneg_right (abs_interaction_le hC' (le_max_right _ _) (hx h0).1)
      (sq_nonneg _)

/-- **Disjoint product.** Normalized waves in two regions at a distance of at least the range `R`
of the force have a normalized product in the union, and the energies add up. The assumption on
the force is the one of the short force in `Gas`. -/
theorem exists_product (hv : IsShortForce v R)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, R ≤ eucl (x - y))
    (hψ : g.normalized A ψ) (hχ : g.normalized B χ) :
    ∃ ζ : Sector g (n + m), g.normalized (A ∪ B) ζ ∧
      g.energy v ζ = g.energy v ψ + g.energy v χ :=
  exists_product_of_integrable hv.one_le hv.even hv.range hAB hψ hχ
    (integrable_of_bounded hv.measurable hv.bounded hψ)
    (integrable_of_bounded hv.measurable hv.bounded hχ)

end QuantumVDW.Tensor
