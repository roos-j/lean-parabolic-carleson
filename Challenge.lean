/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
This file was assembled by Codex from the human-written files `ParabolicCarleson/Defs.lean`, `ParabolicCarleson/Theorems.lean`.
No comments were added by Codex.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Challenge file for Comparator
-/

@[expose] public noncomputable section

namespace ParabolicCarleson

open Filter MeasureTheory Topology
open scoped ENNReal

/-- The modulated Hilbert transform along the parabola. -/
def parabolicHTTrunc (f : (ℝ × ℝ) → ℂ) (z c : ℝ × ℝ) (ε R : ℝ) : ℂ :=
  ∫ t in {t : ℝ | ε < |t| ∧ |t| ≤ R},
    f (z - (t, t ^ 2)) *
      Complex.exp (Complex.I * (2 * Real.pi * (c.1 * t + c.2 * t ^ 2) : ℝ)) / (t : ℂ)

/-- The modulated principal value for the pair of coefficients `c = (a, b)`. -/
def parabolicHT (f : (ℝ × ℝ) → ℂ) (z c : ℝ × ℝ) : ℂ :=
  limUnder ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (fun r ↦ parabolicHTTrunc f z c r.1 r.2)

/-- The parabolic Carleson operator. -/
def parabolicCarleson (f : (ℝ × ℝ) → ℂ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ⨆ c : ℝ × ℝ, ‖parabolicHT f z c‖ₑ

end ParabolicCarleson

@[expose] public section

open ParabolicCarleson
open Filter MeasureTheory Topology
open scoped ENNReal SchwartzMap

/-- The parabolic Carleson operator is bounded on `L^p` for all `1 < p < ∞`.
-/
theorem parabolic_carleson {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : 𝓢(ℝ × ℝ, ℂ),
      eLpNorm (parabolicCarleson f) p volume ≤
        ENNReal.ofReal C * eLpNorm f p volume := by sorry
