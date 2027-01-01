-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.Transport

/-!
# Shape from the density comparison

The tolerances are uniform in both the volume and the inverse range.
Selection of a center occurs inside the event for the observed positions.
-/

@[expose] public section
open MeasureTheory Set QuantumVDW RoundDrops.Published
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d n : ℕ} {M : Model d}

private theorem tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {V a q : ℝ}
    (hv : 0 < V) (ha : 0 < a) (hq : q ≤ a^2)
    (i : Integrable f P) (nn : ∀ x, 0 ≤ f x) (mean : (∫ x, f x ∂P) ≤ q * V) :
    P.real {x | a*V < f x} ≤ a := by
  have m := mul_meas_ge_le_integral_of_nonneg (ae_of_all P nn) i (a*V)
  have sub : {x | a*V < f x} ⊆ {x | a*V ≤ f x} := fun x h => (show a*V < f x from h).le
  refine le_of_mul_le_mul_left ?_ (mul_pos ha hv)
  exact (mul_le_mul_of_nonneg_left (measureReal_mono sub) (mul_pos ha hv).le).trans
    (m.trans (mean.trans ((mul_le_mul_of_nonneg_right hq hv.le).trans_eq (by ring))))

private theorem transport_event (hM : M.Conditions) (ab : Profiles M)
    {γ h q u : ℝ} (D : M.Ensemble) {ψ : Sector M.gas n} (tr : D.transports ψ γ h q)
    (hu : 0 < u) (hv : 0 < γ^d * n) (hq : q ≤ u^2)
    (good : D.P.real {ω | ¬M.close (D.v ω) (γ^d*n) u} ≤ u)
    (avg : ∀ v : Pt d → ℝ, M.admissible v → ∀ z : Pt d,
      M.error (averaged h v) (γ^d*n) z ≤ M.error v (γ^d*n) z + ENNReal.ofReal (u*(γ^d*n))) :
    (waveLaw ψ).real {x | ¬M.close (observed γ h x) (γ^d*n) (4*u)} ≤ 2*u := by
  obtain ⟨X, U, R, law, nn, iR, hR, mean⟩ := tr
  let V := γ^d * n
  let F := {x : Position d n | ¬M.close (observed γ h x) V (4*u)}
  let B := {ω | ¬M.close (D.v ω) V u}
  let T := {ω | u*V < R ω}
  have ht : D.P.real T ≤ u := tail hv hu hq iR nn mean
  have hsub : X ⁻¹' F ⊆ B ∪ T := by
    intro ω hbad
    by_contra hn
    obtain ⟨hb, ht'⟩ := not_or.mp hn
    have hclose : M.close (D.v ω) V u := by_contra fun hn => hb hn
    obtain ⟨z, hz⟩ := hclose
    have hr : R ω ≤ u*V := le_of_not_gt ht'
    apply hbad
    refine ⟨z - γ • U ω, ?_⟩
    rw [← error_shift]
    have htri := error_triangle hM ab hv (observed γ h (shifted (X ω) (U ω)))
      (averaged h (D.v ω)) (measurable_average (D.valid ω).1) z
    have h₁ := (hR ω).trans (ENNReal.ofReal_le_ofReal hr)
    have h₂ := (avg _ (D.valid ω) z).trans (add_le_add_left hz _)
    refine htri.trans ((add_le_add h₁ h₂).trans ?_)
    have hpos : 0 ≤ u*V := (mul_pos hu hv).le
    rw [← ENNReal.ofReal_add hpos hpos, ← ENNReal.ofReal_add hpos (add_nonneg hpos hpos)]
    exact ENNReal.ofReal_le_ofReal (by change u*V+(u*V+u*V) ≤ 4*u*V; nlinarith)
  change (waveLaw ψ).real F ≤ 2*u
  rw [measureReal_def, law F]
  exact (measureReal_mono hsub).trans ((measureReal_union_le B T).trans
    ((add_le_add good ht).trans_eq (by ring)))

private theorem adjust_energy {γ q b ε t : ℝ}
    (hγ : 0 < γ) (hq : 0 < q) (hq' : q < 1) (hqε : 5*q ≤ ε)
    (hb : b ≤ q * M.coefficient) (hc : 0 < M.coefficient)
    (hi : M.excess γ n ≤ (1+q)*M.coefficient * scale (exponent d) γ n)
    (he : t ≤ M.E γ n + b * scale (exponent d) γ n) :
    (1+q) * (γ^d * (t - M.bulk γ * n)) ≤
      (1+ε) * M.coefficient * (γ^d * n) ^ exponent d := by
  have hs : 0 ≤ scale (exponent d) γ n := by unfold scale; positivity
  have h₁ : t - M.bulk γ * n ≤ (1+2*q)*M.coefficient * scale (exponent d) γ n := by
    unfold excess at hi
    linarith [mul_le_mul_of_nonneg_right hb hs]
  have h₂ : (1+q)*(1+2*q) ≤ 1+ε := by nlinarith
  rw [← scale_identity M.gas.dim hγ]
  calc
    _ ≤ (1+q) * (γ^d * ((1+2*q)*M.coefficient * scale (exponent d) γ n)) := by gcongr
    _ = (1+q)*(1+2*q) * (M.coefficient * (γ^d * scale (exponent d) γ n)) := by ring
    _ ≤ _ := by rw [mul_assoc (1+ε)]; gcongr

theorem shape_of_comparison (hM : M.Conditions) (ab : Profiles M)
    (comp : M.ClusterComparison) (stable : M.AverageStability)
    (random : M.RandomShape) (upper : M.Upper) : M.Shape := by
  refine ⟨?_, round_drop hM (tension_bounds ab)⟩
  intro h hh η hη
  let u := η/4
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨ε, he, U, hu₀, rand⟩ := random u hu
  obtain ⟨W, hw, avg⟩ := stable h hh u hu
  let q := min (min (1/2) (ε/5)) (min (u^2) (ε^2))
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q < 1 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  have hqε : 5*q ≤ ε := by
    linarith [show q ≤ ε/5 from (min_le_left _ _).trans (min_le_right _ _)]
  have hqu : q ≤ u^2 := (min_le_right _ _).trans (min_le_left _ _)
  have hq2 : q ≤ ε^2 := (min_le_right _ _).trans (min_le_right _ _)
  have ha := coefficient_of_bounds hM (tension_bounds ab)
  let b := min q (q*M.coefficient)
  have hb : 0 < b := lt_min hq (mul_pos hq ha)
  have hb1 : b ≤ 1 := (min_le_left _ _).trans hq1.le
  have hbq : b ≤ q*M.coefficient := min_le_right _ _
  obtain ⟨g, hg, V, hv, compare⟩ := comp q hq hq1 h hh
  obtain ⟨r, hr, L, hl, bound⟩ := upper q hq
  let V₀ := max (max U W) (max V L)
  have hv₀ : 0 < V₀ := hu₀.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨η/2 * b, by positivity, min g r, lt_min hg hr, V₀, hv₀, ?_⟩
  intro γ hγ hs N hn S t energy near
  have hd := pow_pos hγ d
  have hvol : V₀ ≤ γ^d * N := ((div_le_iff₀ hd).mp hn).trans_eq (mul_comm _ _)
  have hpos := hv₀.trans_le hvol
  obtain ⟨hUW, hVL⟩ := max_le_iff.mp hvol
  obtain ⟨hU, hW⟩ := max_le_iff.mp hUW
  obtain ⟨hV, hL⟩ := max_le_iff.mp hVL
  have hnV : Large d V γ N := (div_le_iff₀ hd).mpr (hV.trans_eq (mul_comm _ _))
  have hnL : Large d L γ N := (div_le_iff₀ hd).mpr (hL.trans_eq (mul_comm _ _))
  have hi := bound γ hγ (le_min_iff.mp hs).2 N hnL
  have hn0 := (div_pos hv hd).trans_le hnV
  have hscale : 0 < scale (exponent d) γ N := by unfold scale; positivity
  apply le_trans (mixture_bound hγ (half_pos hη).le (mul_pos hb hscale) _ _ S energy)
  · apply ENNReal.ofReal_le_ofReal
    have hdiv : (t-M.E γ N)/(b*scale (exponent d) γ N) ≤ η/2 :=
      (div_le_iff₀ (mul_pos hb hscale)).mpr (by linarith)
    linarith
  intro l hl' ψ hp hψ
  have hcoarse := hψ.trans (add_le_add_right (mul_le_of_le_one_left hscale.le hb1) _)
  obtain ⟨D, ⟨hmean, im, hmass⟩, tr⟩ :=
    compare γ hγ (le_min_iff.mp hs).1 N hnV l hl' ψ hp hcoarse
  have hm := tail hpos he hq2 im (fun _ => abs_nonneg _) hmass
  have hy := hmean.trans (adjust_energy hγ hq hq1 hqε hbq ha hi hψ)
  have good := rand _ hU D hy hm
  have result := transport_event hM ab D tr hu hpos hqu good (avg _ hW)
  rwa [show 4*u = η by dsimp [u]; ring, show 2*u = η/2 by dsimp [u]; ring] at result

end RoundDrops.Model
