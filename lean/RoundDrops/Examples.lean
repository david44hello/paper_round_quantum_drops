-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Tangent
public import RoundDrops.SquareGas
public import RoundDrops.States

/-!
# A nonzero example for each particle statistics

The hard core has diameter one. The attractive kernel is constant on
the Euclidean unit ball. A variational choice of the strength produces
an isolated positive-density well as required in the main results.
-/

@[expose] public section
open MeasureTheory QuantumVDW Set
noncomputable section
namespace RoundDrops

variable {d : ℕ}

theorem example_model (g : Gas d) (h0 : g.T = 0) (hφ : g.φ = 0) :
    ∃ M : Model d, M.gas = g ∧ M.Conditions := by
  have hp : g.p 0 1 0 = 0 := by
    apply (vacuum_edge (strict_trials g) h0 0 one_pos 0).mpr
    intro n
    obtain ⟨ψ, hψ⟩ := line_trial (strict_trials g) n
    have hz : g.potential 0 1 = 0 := by ext; simp [Gas.potential, hφ]
    rw [Gas.E, hz, zero_mul]
    refine le_csInf ⟨_, ψ, hψ, rfl⟩ ?_
    rintro _ ⟨χ, _, rfl⟩
    have hpair : χ.pair 0 = 0 := by simp [Wave.pair, interaction]
    rw [Gas.energy, hpair, add_zero]
    exact mul_nonneg g.kinetic_pos.le (Packing.kinetic_nonneg _)
  have hnn (t : ℝ) : 0 ≤ g.reference t := by
    have he : g.potential 0 1 = g.φ := by ext; simp [Gas.potential]
    rw [Gas.p, he] at hp
    unfold Gas.reference dual
    simpa [hp] using le_iSup (fun μ : ℝ => ((μ*t-g.pressure g.φ μ : ℝ) : EReal)) 0
  obtain ⟨A, hA, b, hb, y, hy, hval, hlo⟩ := negative_tangent (ground_reference g h0) hnn
  let α := 2*(A+2*y)
  let μ := b-y^2
  have cost (x : ℝ) :
      x*(b+A*x+x^2) - (α/2*x^2 + μ*x) = x*(x-y)^2 := by unfold α μ; ring
  have hy0 := hy.1
  refine ⟨⟨g,α,μ,y⟩, rfl, h0, ?_, by change 0 < α; unfold α; positivity,
    by change μ < 0; unfold μ; nlinarith [sq_nonneg y], hy0, hy.2, ?_, y/2, half_pos hy0, ?_⟩
  · intro x _
    change 0 ≤ g.φ x
    rw [hφ]; exact le_rfl
  · change g.reference y - ((α/2*y^2+μ*y : ℝ) : EReal) = 0
    rw [hval, ← EReal.coe_sub, cost]
    simp
  · intro x hx
    change ((y/2 * min x |x-y| ^ 2 : ℝ) : EReal) ≤
      g.reference x - ((α/2*x^2 + μ*x : ℝ) : EReal)
    refine le_trans ?_ (EReal.sub_le_sub (hlo x hx) (le_refl _))
    rw [← EReal.coe_sub, cost, EReal.coe_le_coe_iff]
    exact cubic_separation hx.1 hy0

theorem radial_example (s : Statistics) :
    ∃ M : Model 3, M.Conditions ∧ M.radial ∧ M.gas.statistics = s ∧ M.gas.spin = 2 ∧
      ∀ n : ℕ, ∀ γ δ : ℝ, 0 < γ → 0 < δ → ∃ S : M.State n,
        IsProbabilityMeasure S.law ∧ ∃ t : ℝ, S.hasEnergy γ t ∧
          M.E γ n ≤ t ∧ t < M.E γ n + δ := by
  obtain ⟨M, hg, hM⟩ := example_model (hardSpheres s 0 le_rfl) rfl rfl
  refine ⟨M, hM, ?_, by rw [hg]; rfl, by rw [hg]; rfl, fun n γ δ => Model.near_ground_exists M n⟩
  intro x y hxy
  rw [hg]
  change squareWell 3 x = squareWell 3 y
  by_cases hy : eucl y ≤ 1 <;> simp [squareWell, euclBall, hxy, hy]

end RoundDrops
