/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris Roos
-/
module

public import ParabolicCarleson.Defs
public import ParabolicCarleson.Auto.Sec9SummationPrincipalValue

@[expose] public section

open ParabolicCarleson
open Filter MeasureTheory Topology
open scoped ENNReal SchwartzMap

namespace Auto

/-- The parabolic Carleson operator is bounded on `L^p` for all `1 < p < ∞`.

*Implementation notes:*
We prefer to formulate this as an a priori estimate on Schwartz functions.
This is equivalent to saying that the operator extends to a bounded operator `L^p → L^p`.
-/
theorem parabolic_carleson {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : 𝓢(ℝ × ℝ, ℂ),
      eLpNorm (parabolicCarleson f) p volume ≤
        ENNReal.ofReal C * eLpNorm f p volume := by
  have hreal : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp'.ne hp
  have hp_eq := ENNReal.ofReal_toReal hp'.ne
  obtain ⟨C, hC, hbound⟩ := Auto.fullStrongLp p.toReal hreal
  refine ⟨C, hC, fun f ↦ ?_⟩
  obtain ⟨P, hP, hmeas, hnorm⟩ := hbound f (f.memLp (ENNReal.ofReal p.toReal) volume)
  have hEq : parabolicHT f =ᵐ[volume] P := hP.mono fun z hz ↦
    funext fun c ↦ (show Tendsto _ ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 (P z c)) from hz.2 c).limUnder_eq
  have hOp : parabolicCarleson f =ᵐ[volume] Auto.fullMax P := hEq.mono fun z hz ↦ by
    simp only [parabolicCarleson, Auto.fullMax, hz, ofReal_norm]
  rw [eLpNorm_congr_ae hOp, eLpNorm_eq_lintegral_rpow_enorm_toReal
    (zero_lt_one.trans hp).ne' hp'.ne hmeas.aestronglyMeasurable]
  simpa only [enorm_eq_self, hp_eq] using hnorm

end Auto
