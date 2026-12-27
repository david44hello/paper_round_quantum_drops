-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import RoundDrops.TwoWells

/-!
# The profile problem in normal coordinates

Integrating against the projected measure and integrating against the
original kernel give the same energy. The affine change interchanges
the two endpoints and preserves the interaction exactly.
-/

@[expose] public section
open MeasureTheory Filter Set Topology QuantumVDW
open scoped ENNReal
noncomputable section
namespace RoundDrops.Model

variable {d : ℕ} {M : Model d} {g u : ℝ → ℝ}

theorem encode_interaction (hM : M.Conditions) (z : Pt d) (x y : ℝ) :
    M.interfaceData.J z * (M.encode x - M.encode y)^2 = M.J z * (x-y)^2 := by
  have h := hM.positive
  simp only [interfaceData, encode]
  field_simp
  ring

theorem encode_profile (hM : M.Conditions) (hg : M.profile g) :
    Interface.transition (M.encode ∘ g) := by
  have hp := hM.positive
  have hc : Continuous M.encode := by unfold encode; fun_prop
  refine ⟨hc.measurable.comp hg.1,fun s => encode_mem hM (hg.2.1 _),?_,?_⟩
  · have h := (hc.tendsto _).comp hg.2.2.1
    rwa [show M.encode M.ρ = -1 by unfold encode; field_simp; ring] at h
  · have h := (hc.tendsto _).comp hg.2.2.2
    rwa [show M.encode 0 = 1 by simp [encode]] at h

theorem decode_profile (hM : M.Conditions) (hu : Interface.transition u) :
    M.profile (M.decode ∘ u) := by
  have hc : Continuous M.decode := by unfold decode; fun_prop
  refine ⟨hc.measurable.comp hu.1,fun s => decode_mem hM (hu.2.1 _),?_,?_⟩
  · have h := (hc.tendsto _).comp hu.2.2.1
    rwa [show M.decode (-1) = M.ρ by unfold decode; ring] at h
  · have h := (hc.tendsto _).comp hu.2.2.2
    rwa [show M.decode 1 = 0 by simp [decode]] at h

theorem projection (hM : M.Conditions) (e : Pt d) (hg : M.profile g) (s : ℝ) :
    (∫⁻ r, ENNReal.ofReal ((M.encode (g s)-M.encode (g (s-r)))^2) ∂M.interfaceData.projected e)
      = ∫⁻ z, ENNReal.ofReal (M.J z * (g s - g (s-z ⬝ᵥ e))^2) := by
  have hd : Measurable (fun x : Pt d => x ⬝ᵥ e) :=
    (continuous_id.dotProduct continuous_const).measurable
  have h := (encode_profile hM hg).1
  have hm : Measurable (fun r : ℝ =>
      ENNReal.ofReal ((M.encode (g s)-M.encode (g (s-r)))^2)) :=
    ((measurable_const.sub (h.comp (measurable_const.sub measurable_id))).pow_const 2).ennreal_ofReal
  rw [Interface.projected, lintegral_map hm hd]
  refine (lintegral_withDensity_eq_lintegral_mul volume
    (regular_interface hM).measurable.ennreal_ofReal (hm.comp hd)).trans ?_
  apply lintegral_congr
  intro z
  simp only [Pi.mul_apply, Function.comp_apply,
    ← ENNReal.ofReal_mul ((regular_interface hM).positive z), encode_interaction hM]

theorem profile_change (hM : M.Conditions) (e : Pt d) (hg : M.profile g) :
    M.interfaceData.action e (M.encode ∘ g) = M.profileEnergy e g := by
  have h (s) := W_encoded hM (hg.2.1 s)
  simp only [Interface.action,profileEnergy,Function.comp_apply,h,projection hM e hg]

theorem tension_change (hM : M.Conditions) (e : Pt d) : M.interfaceData.σ e = M.tension e := by
  unfold Interface.σ tension
  apply le_antisymm
  · refine le_iInf fun f => le_iInf fun hf => ?_
    exact iInf_le_of_le (M.encode ∘ f) (iInf_le_of_le (encode_profile hM hf)
      (profile_change hM e hf).le)
  · refine le_iInf fun f => le_iInf fun hf => ?_
    have h := profile_change hM e (decode_profile hM hf)
    rw [show M.encode ∘ M.decode ∘ f = f from funext fun s => encode_decode hM _] at h
    exact iInf_le_of_le (M.decode ∘ f) (iInf_le_of_le (decode_profile hM hf) h.ge)

end RoundDrops.Model
