-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Support.QuantumVDW.PackingCount

/-!
# Stability of bounded pair potentials with finite range

A pair potential that is bounded outside of the hard core and has finite range gives every separated configuration of `n`
points an energy between `-C n` and `C n`. The same follows for the wave functions of the gas.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace QuantumVDW.Packing

variable {d n m : ℕ}

/-- Bounded by `B` outside of the hard core, and zero from the Euclidean length `R` on. -/
structure FiniteRange (v : Pt d → ℝ) (B R : ℝ) : Prop where
  bounded : ∀ x, 1 ≤ eucl x → |v x| ≤ B
  range : ∀ x, R ≤ eucl x → v x = 0

/-- The energy per particle is at most this number. -/
noncomputable def siteBound (d : ℕ) (B R : ℝ) : ℝ := cellCount d (2 * max R 0) * max B 0

lemma siteBound_nonneg (d : ℕ) (B R : ℝ) : 0 ≤ siteBound d B R :=
  mul_nonneg (cellCount_nonneg (by positivity)) (le_max_right _ _)

/-- The interaction of one particle with all others. -/
lemma site_sum_le {v : Pt d → ℝ} {B R : ℝ} (hv : FiniteRange v B R) {x : Position d n} (hx : separated x) (i : Fin n) :
    ∑ j : Fin n, |if i < j then v (x i - x j) else 0| ≤ siteBound d B R := by
  classical
  let t : Finset (Fin n) := Finset.univ.filter fun j => eucl (x i - x j) < R
  have h1 : ∀ j, |if i < j then v (x i - x j) else 0| ≤ if j ∈ t then max B 0 else 0 := by
    intro j
    by_cases hij : i < j
    · by_cases hj : eucl (x i - x j) < R
      · have : j ∈ t := by simp [t, hj]
        simp only [hij, this, ite_true]
        exact (hv.bounded _ (hx i j hij.ne)).trans (le_max_left _ _)
      · have : j ∉ t := by simp [t, hj]
        simp only [hij, this, ite_true, ite_false]
        rw [hv.range _ (not_lt.1 hj), abs_zero]
    · simp only [hij, ite_false, abs_zero]
      split_ifs
      · exact le_max_right _ _
      · exact le_rfl
  have h2 : (t.card : ℝ) ≤ cellCount d (2 * max R 0) := by
    refine card_le_cellCount hx t (fun k => x i k - max R 0) (by positivity) fun j hj k => ?_
    have h3 : eucl (x i - x j) < R := by simpa [t] using hj
    have h4 := (abs_le_eucl (x i - x j) k).trans (h3.le.trans (le_max_left R 0))
    rw [Pi.sub_apply, abs_le] at h4
    constructor <;> linarith [h4.1, h4.2]
  calc ∑ j : Fin n, |if i < j then v (x i - x j) else 0| ≤ ∑ j : Fin n, if j ∈ t then max B 0 else 0 :=
        Finset.sum_le_sum fun j _ => h1 j
    _ = t.card * max B 0 := by rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ siteBound d B R := mul_le_mul_of_nonneg_right h2 (le_max_right _ _)

/-- The interaction energy of a separated configuration is at most a constant times the particle number. -/
theorem abs_interaction_le {v : Pt d → ℝ} {B R : ℝ} (hv : FiniteRange v B R) {x : Position d n} (hx : separated x) :
    |interaction v x| ≤ siteBound d B R * n := by
  calc |interaction v x| ≤ ∑ i : Fin n, ∑ j : Fin n, |if i < j then v (x i - x j) else 0| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin n, siteBound d B R := Finset.sum_le_sum fun i _ => site_sum_le hv hx i
    _ = siteBound d B R * n := by simp [mul_comm]

/-! ## Wave functions -/

lemma integrable_norm_sq (ψ : Wave d n m) (σ : Fin m) : Integrable fun x => ‖ψ.val σ x‖ ^ 2 := by
  simpa using (ψ.square σ).norm.integrable_sq

/-- A bound of the interaction on the separated configurations gives the same bound of the pair energy. -/
lemma abs_pair_le_of_interaction {v : Pt d → ℝ} {C : ℝ} (hv : ∀ x : Position d n, separated x → |interaction v x| ≤ C)
    (ψ : Wave d n m) (hψ : ∀ σ, ∀ᵐ x ∂volume, ψ.val σ x ≠ 0 → separated x) : |ψ.pair v| ≤ C * ψ.mass := by
  rw [Wave.pair, Wave.mass, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_norm_sq ψ σ).const_mul _) ?_
  filter_upwards [hψ σ] with x hx
  by_cases h0 : ψ.val σ x = 0
  · simp [h0]
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ ‖ψ.val σ x‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right (hv x (hx h0)) (by positivity)

/-- The pair energy of a wave function that vanishes outside of the separated configurations. -/
lemma abs_pair_le_mass {v : Pt d → ℝ} {B R : ℝ} (hv : FiniteRange v B R) (ψ : Wave d n m)
    (hψ : ∀ σ, ∀ᵐ x ∂volume, ψ.val σ x ≠ 0 → separated x) : |ψ.pair v| ≤ siteBound d B R * n * ψ.mass :=
  abs_pair_le_of_interaction (fun _ hx => abs_interaction_le hv hx) ψ hψ

lemma kinetic_nonneg (ψ : Wave d n m) : 0 ≤ ψ.kinetic :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => by positivity

variable {g : Gas d} {D : Set (Pt d)} {v : Pt d → ℝ} {B R : ℝ}

theorem abs_pair_le (hv : FiniteRange v B R) {ψ : Sector g n} (hψ : g.normalized D ψ) :
    |ψ.pair v| ≤ siteBound d B R * n := by
  have := abs_pair_le_mass hv ψ fun σ => by
    filter_upwards [hψ.2.1 σ] with x hx h0 using (hx h0).1
  rwa [hψ.1, mul_one] at this

/-- Stability: the energy of a normalized wave function is at least `-C n`. -/
theorem energy_ge (hv : FiniteRange v B R) {ψ : Sector g n} (hψ : g.normalized D ψ) :
    -(siteBound d B R) * n ≤ g.energy v ψ := by
  have h1 := (abs_le.1 (abs_pair_le hv hψ)).1
  have h2 := mul_nonneg g.kinetic_pos.le (kinetic_nonneg ψ)
  rw [Gas.energy]; linarith

lemma energies_bddBelow (hv : FiniteRange v B R) (g : Gas d) (n : ℕ) :
    BddBelow {e | ∃ ψ : Sector g n, g.normalized univ ψ ∧ e = g.energy v ψ} :=
  ⟨-(siteBound d B R) * n, by rintro _ ⟨ψ, hψ, rfl⟩; exact energy_ge hv hψ⟩

/-- The ground state energy is at least `-C n`. -/
theorem bottom_ge (hv : FiniteRange v B R) (g : Gas d) (n : ℕ) : -(siteBound d B R) * n ≤ g.bottom v n := by
  rw [Gas.bottom]
  rcases Set.eq_empty_or_nonempty {e | ∃ ψ : Sector g n, g.normalized univ ψ ∧ e = g.energy v ψ} with h | h
  · rw [h, Real.sInf_empty]
    have := mul_nonneg (siteBound_nonneg d B R) (Nat.cast_nonneg (α := ℝ) n)
    linarith
  · refine le_csInf h ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    exact energy_ge hv hψ

/-- A normalized wave function in the open cube has at most `packingCount d L` particles. -/
theorem particles_le_packingCount {L : ℝ} {ψ : Sector g n} (hψ : g.normalized (cube d L) ψ) : n ≤ packingCount d L := by
  by_contra hn
  have h0 : ∀ σ, ∀ᵐ x ∂volume, ψ.val σ x = 0 := fun σ => by
    filter_upwards [hψ.2.1 σ] with x hx
    by_contra h
    exact hn (le_packingCount (hx h).1 (hx h).2)
  have h1 : ψ.mass = 0 := by
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [integral_eq_zero_of_ae]
    filter_upwards [h0 σ] with x hx
    simp [hx]
  rw [hψ.1] at h1
  exact one_ne_zero h1

/-! ## The potentials of the gas -/

/-- The potential with the scaled long force has finite range for every `γ > 0`. The constants depend on `γ`. -/
theorem finiteRange_potential (g : Gas d) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ B R, FiniteRange (g.potential α γ) B R := by
  obtain ⟨B, hB⟩ := g.short.bounded
  obtain ⟨A, hA⟩ := g.long.bounded
  refine ⟨B + |α * γ ^ d| * A, max g.r (d / γ + 1), fun x hx => ?_, fun x hx => ?_⟩
  · rw [Gas.potential]
    refine (abs_sub _ _).trans (add_le_add (hB x hx) ?_)
    rw [abs_mul, abs_of_nonneg (g.long.nonneg _)]
    exact mul_le_mul_of_nonneg_left (hA _) (abs_nonneg _)
  · have h1 := g.short.range x ((le_max_left _ _).trans hx)
    have h2 : g.J (γ • x) = 0 := by
      refine g.long.support _ fun hmem => ?_
      have h3 : ‖x‖ ≤ 1 / γ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
        have hk := hmem k (mem_univ k)
        simp only [Pi.smul_apply, smul_eq_mul, mem_Icc] at hk
        rw [Real.norm_eq_abs, le_div_iff₀ hγ, mul_comm, ← abs_of_pos hγ, ← abs_mul]
        exact abs_le.2 hk
      have h4 : eucl x ≤ d / γ := by
        refine (eucl_le x).trans ?_
        rw [div_eq_mul_one_div]
        gcongr
      have h5 := (le_max_right g.r (d / γ + 1)).trans hx
      linarith
    rw [Gas.potential, h1, h2, mul_zero, sub_zero]

end QuantumVDW.Packing
