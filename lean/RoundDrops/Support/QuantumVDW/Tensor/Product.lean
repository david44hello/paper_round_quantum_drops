-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.Tensor.Weak
public import RoundDrops.Support.QuantumVDW.Tensor.Sym

/-!
# The symmetrized product of two waves in separated regions
-/

@[expose] public section

open _root_.MeasureTheory Set Function Filter
open scoped ContDiff Topology ENNReal

noncomputable section

namespace QuantumVDW.Tensor

variable {d n m : ℕ} (g : Gas d)

/-- The product of two waves, before symmetrization. -/
def prodVal (ψ : Sector g n) (χ : Sector g m) (τ : Spins g.spin (n + m))
    (x : Position d (n + m)) : ℂ :=
  ψ.val (spinIndex g n (τ ∘ Fin.castAdd m)) (x ∘ Fin.castAdd m) *
    χ.val (spinIndex g m (τ ∘ Fin.natAdd n)) (x ∘ Fin.natAdd n)

/-- The gradient of the product. -/
def prodGrad (ψ : Sector g n) (χ : Sector g m) (τ : Spins g.spin (n + m)) (i : Fin (n + m))
    (a : Fin d) (x : Position d (n + m)) : ℂ :=
  Fin.addCases (motive := fun _ => ℂ)
    (fun i => ψ.grad (spinIndex g n (τ ∘ Fin.castAdd m)) i a (x ∘ Fin.castAdd m) *
      χ.val (spinIndex g m (τ ∘ Fin.natAdd n)) (x ∘ Fin.natAdd n))
    (fun j => ψ.val (spinIndex g n (τ ∘ Fin.castAdd m)) (x ∘ Fin.castAdd m) *
      χ.grad (spinIndex g m (τ ∘ Fin.natAdd n)) j a (x ∘ Fin.natAdd n)) i

theorem prodGrad_left (ψ : Sector g n) (χ : Sector g m) (τ : Spins g.spin (n + m)) (i : Fin n)
    (a : Fin d) : prodGrad g ψ χ τ (Fin.castAdd m i) a = fun x =>
      ψ.grad (spinIndex g n (τ ∘ Fin.castAdd m)) i a (x ∘ Fin.castAdd m) *
        χ.val (spinIndex g m (τ ∘ Fin.natAdd n)) (x ∘ Fin.natAdd n) := by
  funext x
  simp only [prodGrad, Fin.addCases_left]

theorem prodGrad_right (ψ : Sector g n) (χ : Sector g m) (τ : Spins g.spin (n + m)) (i : Fin m)
    (a : Fin d) : prodGrad g ψ χ τ (Fin.natAdd n i) a = fun x =>
      ψ.val (spinIndex g n (τ ∘ Fin.castAdd m)) (x ∘ Fin.castAdd m) *
        χ.grad (spinIndex g m (τ ∘ Fin.natAdd n)) i a (x ∘ Fin.natAdd n) := by
  funext x
  simp only [prodGrad, Fin.addCases_right]

theorem memLp_split {f : Position d n → ℂ} {h : Position d m → ℂ} (hf : MemLp f 2 volume)
    (hh : MemLp h 2 volume) :
    MemLp (fun x : Position d (n + m) => f (x ∘ Fin.castAdd m) * h (x ∘ Fin.natAdd n)) 2 volume :=
  (memLp_tensor hf hh).comp_measurePreserving measurePreserving_splitE

theorem memLp_prodVal (ψ : Sector g n) (χ : Sector g m) (τ : Spins g.spin (n + m)) :
    MemLp (prodVal g ψ χ τ) 2 volume :=
  memLp_split (ψ.square _) (χ.square _)

theorem memLp_prodGrad (ψ : Sector g n) (χ : Sector g m) (τ : Spins g.spin (n + m))
    (i : Fin (n + m)) (a : Fin d) : MemLp (prodGrad g ψ χ τ i a) 2 volume := by
  induction i using Fin.addCases with
  | left i =>
    rw [prodGrad_left]
    exact memLp_split (ψ.gradSquare _ i a) (χ.square _)
  | right i =>
    rw [prodGrad_right]
    exact memLp_split (ψ.square _) (χ.gradSquare _ i a)

theorem locInt {N : ℕ} {f : Position d N → ℂ} (hf : MemLp f 2 volume) : LocallyIntegrable f :=
  hf.locallyIntegrable (by norm_num)

theorem weak_prod (ψ : Sector g n) (χ : Sector g m) (τ : Spins g.spin (n + m))
    (i : Fin (n + m)) (a : Fin d) :
    IsWeak (prodVal g ψ χ τ) (prodGrad g ψ χ τ i a) (Pi.single i (Pi.single a 1)) := by
  induction i using Fin.addCases with
  | left i =>
    have h := IsWeak.tensor_left (g := χ.val (spinIndex g m (τ ∘ Fin.natAdd n)))
      (ψ.weak (spinIndex g n (τ ∘ Fin.castAdd m)) i a) (ψ.square _) (ψ.gradSquare _ i a) (χ.square _)
    rw [← splitE_single_left] at h
    have h' := h.comp_equiv (splitE d n m) measurePreserving_splitE
    rw [prodGrad_left]
    exact h'
  | right i =>
    have h := IsWeak.tensor_right (f := ψ.val (spinIndex g n (τ ∘ Fin.castAdd m)))
      (χ.weak (spinIndex g m (τ ∘ Fin.natAdd n)) i a) (ψ.square _) (χ.square _) (χ.gradSquare _ i a)
    rw [← splitE_single_right] at h
    have h' := h.comp_equiv (splitE d n m) measurePreserving_splitE
    rw [prodGrad_right]
    exact h'

/-! ### The symmetrized wave -/

/-- The factor that restores the norm. -/
def scale (n m : ℕ) : ℝ := (Real.sqrt ((Nat.card (block n m) : ℝ) * ((n + m).factorial : ℝ)))⁻¹

theorem scale_sq (n m : ℕ) :
    scale n m ^ 2 * ((Nat.card (block n m) : ℝ) * ((n + m).factorial : ℝ)) = 1 := by
  have h1 : (0 : ℝ) < Nat.card (block n m) := by exact_mod_cast Nat.card_pos
  have h2 : (0 : ℝ) < ((n + m).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h3 := mul_pos h1 h2
  rw [scale, inv_pow, Real.sq_sqrt h3.le]
  exact inv_mul_cancel₀ h3.ne'

/-- One term of the symmetrized sum. -/
def term (ψ : Sector g n) (χ : Sector g m) (τ : Spins g.spin (n + m))
    (p : Equiv.Perm (Fin (n + m))) (x : Position d (n + m)) : ℂ :=
  g.statistics.character p * prodVal g ψ χ (τ ∘ p) (x ∘ p)

/-- One term of the gradient of the symmetrized sum. -/
def termGrad (ψ : Sector g n) (χ : Sector g m) (τ : Spins g.spin (n + m)) (i : Fin (n + m))
    (a : Fin d) (p : Equiv.Perm (Fin (n + m))) (x : Position d (n + m)) : ℂ :=
  g.statistics.character p * prodGrad g ψ χ (τ ∘ p) (p⁻¹ i) a (x ∘ p)

theorem memLp_term (ψ : Sector g n) (χ : Sector g m) (τ : Spins g.spin (n + m))
    (p : Equiv.Perm (Fin (n + m))) : MemLp (term g ψ χ τ p) 2 volume :=
  ((memLp_prodVal g ψ χ (τ ∘ p)).comp_measurePreserving (measurePreserving_permE p)).const_mul _

theorem memLp_termGrad (ψ : Sector g n) (χ : Sector g m) (τ : Spins g.spin (n + m))
    (i : Fin (n + m)) (a : Fin d) (p : Equiv.Perm (Fin (n + m))) :
    MemLp (termGrad g ψ χ τ i a p) 2 volume :=
  ((memLp_prodGrad g ψ χ (τ ∘ p) (p⁻¹ i) a).comp_measurePreserving
    (measurePreserving_permE p)).const_mul _

theorem weak_term (ψ : Sector g n) (χ : Sector g m) (τ : Spins g.spin (n + m))
    (i : Fin (n + m)) (a : Fin d) (p : Equiv.Perm (Fin (n + m))) :
    IsWeak (term g ψ χ τ p) (termGrad g ψ χ τ i a p) (Pi.single i (Pi.single a 1)) := by
  have h := weak_prod g ψ χ (τ ∘ p) (p⁻¹ i) a
  rw [← permE_single] at h
  exact (h.comp_equiv (permE p) (measurePreserving_permE p)).const_mul (g.statistics.character p)

theorem weak_symm (ψ : Sector g n) (χ : Sector g m) (τ : Spins g.spin (n + m))
    (i : Fin (n + m)) (a : Fin d) :
    IsWeak (fun x => (scale n m : ℂ) * ∑ p : Equiv.Perm (Fin (n + m)), term g ψ χ τ p x)
      (fun x => (scale n m : ℂ) * ∑ p : Equiv.Perm (Fin (n + m)), termGrad g ψ χ τ i a p x)
      (Pi.single i (Pi.single a 1)) :=
  (IsWeak.sum Finset.univ (fun p _ => weak_term g ψ χ τ i a p)
    (fun p _ => locInt (memLp_term g ψ χ τ p))
    (fun p _ => locInt (memLp_termGrad g ψ χ τ i a p))).const_mul _

/-- The normalized sum over all orders of the particles. -/
def product (ψ : Sector g n) (χ : Sector g m) : Sector g (n + m) where
  val k x := (scale n m : ℂ) * ∑ p : Equiv.Perm (Fin (n + m)),
    term g ψ χ ((spinIndex g (n + m)).symm k) p x
  grad k i a x := (scale n m : ℂ) * ∑ p : Equiv.Perm (Fin (n + m)),
    termGrad g ψ χ ((spinIndex g (n + m)).symm k) i a p x
  square _k := (memLp_finsetSum _ fun p _ => memLp_term g ψ χ _ p).const_mul _
  gradSquare _k i a := (memLp_finsetSum _ fun p _ => memLp_termGrad g ψ χ _ i a p).const_mul _
  weak _k i a := weak_symm g ψ χ _ i a

theorem product_val (ψ : Sector g n) (χ : Sector g m) (τ : Spins g.spin (n + m))
    (x : Position d (n + m)) : (product g ψ χ).val (spinIndex g (n + m) τ) x =
      (scale n m : ℂ) * ∑ p : Equiv.Perm (Fin (n + m)),
        g.statistics.character p * prodVal g ψ χ (τ ∘ p) (x ∘ p) := by
  simp only [product, Equiv.symm_apply_apply, term]

theorem product_grad (ψ : Sector g n) (χ : Sector g m) (τ : Spins g.spin (n + m))
    (i : Fin (n + m)) (a : Fin d) (x : Position d (n + m)) :
    (product g ψ χ).grad (spinIndex g (n + m) τ) i a x =
      (scale n m : ℂ) * ∑ p : Equiv.Perm (Fin (n + m)),
        g.statistics.character p * prodGrad g ψ χ (τ ∘ p) (p⁻¹ i) a (x ∘ p) := by
  simp only [product, Equiv.symm_apply_apply, termGrad]

/-! ### Exchange inside of the two groups, and supports -/

variable {g} {A B : Set (Pt d)} {ψ : Sector g n} {χ : Sector g m}

theorem prodVal_sym (hψ : g.normalized A ψ) (hχ : g.normalized B χ)
    {k : Equiv.Perm (Fin (n + m))} (hk : k ∈ block n m) (τ : Spins g.spin (n + m)) :
    ∀ᵐ y : Position d (n + m),
      prodVal g ψ χ (τ ∘ k) (y ∘ k) = g.statistics.character k * prodVal g ψ χ τ y := by
  obtain ⟨a, b, ha, hb, hs⟩ := block_split hk
  filter_upwards [ae_left (m := m) (hψ.2.2 a (τ ∘ Fin.castAdd m)),
    ae_right (n := n) (hχ.2.2 b (τ ∘ Fin.natAdd n))] with y h1 h2
  have e1 : (τ ∘ k) ∘ Fin.castAdd m = (τ ∘ Fin.castAdd m) ∘ a := by ext i; simp [ha]
  have e2 : (τ ∘ k) ∘ Fin.natAdd n = (τ ∘ Fin.natAdd n) ∘ b := by ext i; simp [hb]
  have e3 : (y ∘ k) ∘ Fin.castAdd m = (y ∘ Fin.castAdd m) ∘ a := by ext i; simp [ha]
  have e4 : (y ∘ k) ∘ Fin.natAdd n = (y ∘ Fin.natAdd n) ∘ b := by ext i; simp [hb]
  rw [prodVal, prodVal, e1, e2, e3, e4, h1, h2, character_block g.statistics hs]
  ring

theorem prodVal_supp (hψ : g.normalized A ψ) (hχ : g.normalized B χ) (τ : Spins g.spin (n + m)) :
    ∀ᵐ y : Position d (n + m), prodVal g ψ χ τ y ≠ 0 →
      (separated (y ∘ Fin.castAdd m) ∧ ∀ i, y (Fin.castAdd m i) ∈ A) ∧
      (separated (y ∘ Fin.natAdd n) ∧ ∀ i, y (Fin.natAdd n i) ∈ B) := by
  filter_upwards [ae_left (m := m) (hψ.2.1 (spinIndex g n (τ ∘ Fin.castAdd m))),
    ae_right (n := n) (hχ.2.1 (spinIndex g m (τ ∘ Fin.natAdd n)))] with y h1 h2 h
  exact ⟨h1 (left_ne_zero_of_mul h), h2 (right_ne_zero_of_mul h)⟩

theorem prodGrad_sym (hψ : g.normalized A ψ) (hχ : g.normalized B χ)
    {k : Equiv.Perm (Fin (n + m))} (hk : k ∈ block n m) (τ : Spins g.spin (n + m))
    (i : Fin (n + m)) (a : Fin d) :
    ∀ᵐ y : Position d (n + m), prodGrad g ψ χ (τ ∘ k) (k⁻¹ i) a (y ∘ k) =
      g.statistics.character k * prodGrad g ψ χ τ i a y := by
  have h1 := weak_prod g ψ χ (τ ∘ k) (k⁻¹ i) a
  rw [← permE_single] at h1
  have h2 := (h1.comp_equiv (permE k) (measurePreserving_permE k)).congr
    (prodVal_sym hψ hχ hk τ) (ae_eq_refl _)
  have h3 := (weak_prod g ψ χ τ i a).const_mul (g.statistics.character k)
  exact h2.unique h3
    (locInt ((memLp_prodGrad g ψ χ (τ ∘ k) (k⁻¹ i) a).comp_measurePreserving
      (measurePreserving_permE k)))
    (locInt ((memLp_prodGrad g ψ χ τ i a).const_mul _))

/-- The gradient vanishes outside of the closures. This follows from the support of the waves. -/
theorem prodGrad_supp (hψ : g.normalized A ψ) (hχ : g.normalized B χ) (τ : Spins g.spin (n + m))
    (i : Fin (n + m)) (a : Fin d) :
    ∀ᵐ y : Position d (n + m), prodGrad g ψ χ τ i a y ≠ 0 →
      (∀ i, y (Fin.castAdd m i) ∈ closure A) ∧ ∀ i, y (Fin.natAdd n i) ∈ closure B := by
  let C : Set (Position d (n + m)) :=
    {y | (∀ i, y (Fin.castAdd m i) ∈ closure A) ∧ ∀ i, y (Fin.natAdd n i) ∈ closure B}
  have hC : IsClosed C := by
    refine IsClosed.and ?_ ?_
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_closure.preimage (continuous_apply _)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_closure.preimage (continuous_apply _)
  have h0 : ∀ᵐ y : Position d (n + m), y ∈ Cᶜ → prodVal g ψ χ τ y = 0 := by
    filter_upwards [prodVal_supp hψ hχ τ] with y hy hyC
    by_contra hne
    obtain ⟨h1, h2⟩ := hy hne
    exact hyC ⟨fun i => subset_closure (h1.2 i), fun i => subset_closure (h2.2 i)⟩
  filter_upwards [(weak_prod g ψ χ τ i a).zero_on (locInt (memLp_prodGrad g ψ χ τ i a))
    hC.isOpen_compl h0] with y hy hne
  by_contra hyC
  exact hne (hy hyC)

end QuantumVDW.Tensor
