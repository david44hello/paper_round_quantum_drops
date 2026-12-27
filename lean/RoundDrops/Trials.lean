-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Cluster

/-!
# Recovering every particle number from mean trial bounds

We evaluate a single nonnegative combination of the surface excess and
the deviation in the number. This gives both required bounds for one
outcome of the same trial. The remainder is then paid at the coarse rate.
-/

@[expose] public section

open MeasureTheory Filter Topology QuantumVDW
noncomputable section
namespace RoundDrops

variable {d : ℕ}

theorem scale_identity (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    γ^d * scale (exponent d) γ n = (γ^d * n) ^ exponent d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hm : (d:ℝ) * exponent d = (d:ℝ) - 1 := by
    exact mul_div_cancel₀ _ hd'.ne'
  have hg : (γ^d) ^ exponent d = γ^d / γ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hγ.le, hm, Real.rpow_sub_one hγ.ne']
  rw [Real.mul_rpow (pow_pos hγ d).le (Nat.cast_nonneg n), hg]
  unfold scale
  ring

/-- Joint selection from a mean energy bound and a mean absolute error.
The result works with a countable law as well as a finite one. -/
theorem select_trial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {cost err : Ω → ℝ} {t C V : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1/2) (hc : 0 < C) (hv : 0 < V)
    (hn : ∀ x, 0 ≤ cost x) (he : ∀ x, 0 ≤ err x)
    (ic : Integrable cost P) (ie : Integrable err P)
    (mean : ∫ x, cost x ∂P ≤ (1 + t^2) * C)
    (dev : ∫ x, err x ∂P ≤ t^2 * V) :
    ∃ x, cost x ≤ (1 + 2*t) * C ∧ err x ≤ 2*t*V := by
  have htv := mul_pos ht hv
  have i₁ := ic.div_const C
  have i₂ := ie.div_const (t*V)
  obtain ⟨x, hx⟩ := exists_le_integral (i₁.add i₂)
  simp only [Pi.add_apply] at hx
  rw [integral_add i₁ i₂, integral_div, integral_div] at hx
  have a : (∫ x, cost x ∂P) / C ≤ 1+t^2 := (div_le_iff₀ hc).mpr mean
  have b : (∫ x, err x ∂P) / (t*V) ≤ t :=
    (div_le_iff₀ htv).mpr (by linarith)
  have h : cost x / C + err x / (t*V) ≤ 1+2*t := hx.trans (by nlinarith)
  refine ⟨x, (div_le_iff₀ hc).mp ?_, ?_⟩
  · linarith [div_nonneg (he x) htv.le]
  · have h' : err x / (t*V) ≤ 2 := by linarith [div_nonneg (hn x) hc.le]
    linarith [(div_le_iff₀ htv).mp h']

theorem small_parameter {A C p ε : ℝ} (ha : 0 < A) (hp : 0 < p) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1/2 ∧
      (1+2*t)*A + C*(4*t)^p ≤ (1+ε)*A := by
  let f := fun t : ℝ => (1+2*t)*A + C*(4*t)^p
  have hc : Continuous f := by
    have hpow : Continuous fun t : ℝ => (4*t)^p :=
      (Real.continuous_rpow_const hp.le).comp (continuous_const.mul continuous_id)
    exact ((continuous_const.add (continuous_const.mul continuous_id)).mul
      continuous_const).add (continuous_const.mul hpow)
  have h0 : f 0 < (1+ε)*A := by
    simp only [f, mul_zero, Real.zero_rpow hp.ne', add_zero, one_mul]
    nlinarith
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hc.continuousWithinAt
  have hr : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hl : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1/2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
  obtain ⟨t, ht, ht', h⟩ := (hr.and (hl.and (hlim.eventually (gt_mem_nhds h0)))).exists
  exact ⟨t, ht, ht'.le, h.le⟩

namespace Model

variable (M : Model d)

def excess (γ : ℝ) (n : ℕ) := M.E γ n - M.bulk γ * n
def scaledCost (γ : ℝ) (n : ℕ) := γ^d * M.excess γ n

/-- The outstanding trial construction in Section 4, with target mass
V = ρ λ^d in interaction units. Its two estimates must use the same law. -/
def TrialEstimates : Prop :=
  ∀ a : ℝ, 0 < a → ∃ g > 0, ∃ V₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ g →
    ∀ V : ℝ, V₀ ≤ V → ∃ P : Measure ℕ, IsProbabilityMeasure P ∧
      Integrable (M.scaledCost γ) P ∧ Integrable (fun n : ℕ => |γ^d * n - V|) P ∧
      (∫ n, M.scaledCost γ n ∂P) ≤ (1+a) * (M.coefficient * V ^ exponent d) ∧
      (∫ n : ℕ, |γ^d * n - V| ∂P) ≤ a*V

def Upper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g > 0, ∃ V > 0, ∀ γ : ℝ, 0 < γ → γ ≤ g →
    ∀ n : ℕ, Large d V γ n →
      M.excess γ n ≤ (1+ε)*M.coefficient * scale (exponent d) γ n

variable {M}

theorem excess_subadditive {γ : ℝ} (hγ : 0 < γ) :
    Subadditive (M.scaledCost γ) := by
  intro m n
  have hs : M.E γ (m+n) ≤ M.E γ m + M.E γ n :=
    subadditive_energy M.gas M.α hγ m n
  unfold scaledCost excess
  rw [← mul_add, Nat.cast_add]
  exact mul_le_mul_of_nonneg_left (by linarith) (pow_pos hγ d).le

theorem zero_energy {γ : ℝ} (hγ : 0 < γ) : M.E γ 0 = 0 := by
  obtain ⟨_, _, h⟩ := Packing.finiteRange_potential M.gas M.α hγ
  exact bottom_zero h M.gas

theorem coarse_scaled (rough : RoundDrops.Published.Coarse M) :
    ∃ C > 0, ∃ g > 0, ∀ γ : ℝ, 0 < γ → γ ≤ g →
      ∀ n : ℕ, M.scaledCost γ n ≤ C * (γ^d * n) ^ exponent d := by
  obtain ⟨_, _, C, hc, g, hg, est⟩ := rough
  refine ⟨C, hc, g, hg, fun γ hγ h n => ?_⟩
  by_cases hn : n = 0
  · simp [hn, scaledCost, excess, zero_energy hγ,
      Real.zero_rpow (exponent_bounds M.gas.dim).1.ne']
  have he := (est γ hγ h n (Nat.one_le_iff_ne_zero.mpr hn)).2
  rw [← scale_identity M.gas.dim hγ, mul_left_comm C]
  apply mul_le_mul_of_nonneg_left _ (pow_pos hγ d).le
  exact he.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le)

/-- The selected particle count undershoots by at most a fraction 4t.
Subadditivity and the uniform coarse rate pay for exactly the missing count. -/
theorem fill_remainder {s : ℕ → ℝ} (hs : Subadditive s)
    {t A C p q V : ℝ} (ht : 0 < t) (ha : 0 < A) (hc : 0 < C)
    (hp : 0 < p) (hq : 0 < q) (hv : 0 < V)
    (coarse : ∀ n : ℕ, s n ≤ C * (q*n)^p)
    {k N : ℕ} (target : (1+2*t)*V = q*N)
    (dev : |q*k - V| ≤ 2*t*V) (cost : s k ≤ (1+2*t)*(A*V^p)) :
    s N ≤ ((1+2*t)*A + C*(4*t)^p)*(q*N)^p := by
  obtain ⟨hl, hu⟩ := abs_le.mp dev
  have hk : k ≤ N := by
    have h : q*k ≤ q*N := by linarith
    exact_mod_cast (le_of_mul_le_mul_left h hq)
  have hvn : V ≤ q * N := by nlinarith
  have hr : q * (↑(N-k) : ℝ) ≤ 4*t * (q*N) := by
    rw [Nat.cast_sub hk]
    nlinarith [mul_le_mul_of_nonneg_left hvn ht.le]
  calc
    s N = s (k + (N-k)) := by rw [Nat.add_sub_of_le hk]
    _ ≤ _ := hs k (N-k)
    _ ≤ (1+2*t)*(A*V^p) + C * (q * ↑(N-k))^p := add_le_add cost (coarse _)
    _ ≤ (1+2*t)*(A*(q*N)^p) + C * (4*t * (q*N))^p := by gcongr
    _ = _ := by rw [Real.mul_rpow (by positivity : 0 ≤ 4*t) (by positivity)]; ring

theorem upper_of_trials (hM : M.Conditions) (rough : RoundDrops.Published.Coarse M)
    (ha : 0 < M.coefficient) (trial : M.TrialEstimates) : M.Upper := by
  intro ε hε
  have hp := (exponent_bounds M.gas.dim).1
  obtain ⟨C, hc, g, hg, coarse⟩ := coarse_scaled rough
  obtain ⟨t, ht, ht', hprice⟩ := small_parameter (C := C) ha hp hε
  obtain ⟨r, hr, v, hv, trials⟩ := trial (t^2) (sq_pos_of_pos ht)
  have hf : 0 < 1+2*t := by positivity
  refine ⟨min g r, lt_min hg hr, v*(1+2*t), mul_pos hv hf, ?_⟩
  intro γ hγ hg' N hN
  have hq := pow_pos hγ d
  let V := γ^d * N / (1+2*t)
  have hv' : v ≤ V := (le_div_iff₀ hf).mpr
    (((div_le_iff₀ hq).mp hN).trans_eq (mul_comm _ _))
  have hv0 := hv.trans_le hv'
  obtain ⟨P, hP, ic, ie, mean, dev⟩ := trials γ hγ (le_min_iff.mp hg').2 V hv'
  have hn (k : ℕ) : 0 ≤ M.scaledCost γ k :=
    mul_nonneg hq.le (sub_nonneg.mpr ((bulk_limit hM hγ).2 k))
  obtain ⟨k, hcost, herr⟩ := select_trial ht ht' (mul_pos ha (Real.rpow_pos_of_pos hv0 _))
    hv0 hn (fun _ => abs_nonneg _) ic ie mean dev
  have target : (1+2*t)*V = γ^d * N := mul_div_cancel₀ _ hf.ne'
  have near := fill_remainder (excess_subadditive hγ) ht ha hc hp hq hv0
    (coarse γ hγ (le_min_iff.mp hg').1) target herr hcost
  apply le_of_mul_le_mul_left _ hq
  rw [mul_left_comm (γ^d), scale_identity M.gas.dim hγ]
  exact near.trans (mul_le_mul_of_nonneg_right hprice (by positivity))

end Model
end RoundDrops
