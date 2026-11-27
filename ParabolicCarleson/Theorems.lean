/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris Roos
-/
module

public import ParabolicCarleson.Defs
public import ParabolicCarleson.Auto.ParabolicCarleson

/-!
# Main theorem

The parabolic Carleson operator is bounded on Lp.
-/

@[expose] public section

open ParabolicCarleson
open Filter MeasureTheory Topology
open scoped ENNReal SchwartzMap

/-- The parabolic Carleson operator is bounded on `L^p` for all `1 < p < ∞`.

*Implementation notes:*
We prefer to formulate this as an a priori estimate on Schwartz functions.
This is equivalent to saying that the operator extends to a bounded operator `L^p → L^p`.
-/
theorem parabolic_carleson {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : 𝓢(ℝ × ℝ, ℂ),
      eLpNorm (parabolicCarleson f) p volume ≤
        ENNReal.ofReal C * eLpNorm f p volume := Auto.parabolic_carleson hp hp'
