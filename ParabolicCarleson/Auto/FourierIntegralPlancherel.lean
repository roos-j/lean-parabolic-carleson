/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module
public import Mathlib.Analysis.Fourier.LpSpace

/-!
# Plancherel for pointwise Fourier integrals

The pointwise inverse transform of data in both L¹ and L² agrees almost
everywhere with its L² realization. This applies in any finite-dimensional
real inner product space.
-/

open MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap TemperedDistribution RealInnerProductSpace
@[expose] public section
namespace Auto
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integral_fourierInv_mul_swap {f g : E → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    (∫ z, g z * 𝓕⁻ f z) = ∫ z, 𝓕⁻ g z * f z := by
  let L : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := -innerₗ E
  have hL : Continuous (fun p : E × E => L p.1 p.2) :=
    (-(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)).continuous₂
  have hsym : L.flip = L := by
    ext x y
    change -(inner ℝ y x) = -(inner ℝ x y)
    rw [real_inner_comm]
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (L := L) (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar hL hf hg
  rw [hsym] at h
  have hdef (q : E → ℂ) :
      VectorFourier.fourierIntegral Real.fourierChar volume L q = 𝓕⁻ q := rfl
  rw [hdef, hdef] at h
  simpa only [ContinuousLinearMap.mul_apply', mul_comm] using h

/-- The inverse Fourier transform of integrable square-integrable data
agrees almost everywhere with its (L^2) realization (bp:ann:six). -/
theorem ae_fourierInv_eq_Lp {f : E → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    𝓕⁻ f =ᵐ[volume] (𝓕⁻ (hf₂.toLp f) : Lp ℂ 2 (volume : Measure E)) := by
  let F : Lp ℂ 2 (volume : Measure E) := hf₂.toLp f
  let G : Lp ℂ 2 (volume : Measure E) := 𝓕⁻ F
  have hcont : Continuous (𝓕⁻ f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (-(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)).continuous₂ hf
  have hG : LocallyIntegrable (G : E → ℂ) volume :=
    (Lp.memLp G).locallyIntegrable (by norm_num)
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable hG
  intro ψ hψ hψc
  have hs : Function.support (fun x => (ψ x : ℂ)) = Function.support ψ := by
    ext x
    simp [Function.mem_support]
  have hψc' : HasCompactSupport (fun x => (ψ x : ℂ)) := by
    simpa only [HasCompactSupport, tsupport, hs] using hψc
  have hψ' : ContDiff ℝ (⊤ : ℕ∞) (fun x => (ψ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ
  let φ := hψc'.toSchwartzMap hψ'
  have hφ (x : E) : φ x = (ψ x : ℂ) := rfl
  have hdist := congrArg (fun T : 𝓢'(E, ℂ) => T φ)
    (Lp.fourierInv_toTemperedDistribution_eq F)
  change (𝓕⁻ (F : 𝓢'(E, ℂ))) φ = Lp.toTemperedDistribution G φ at hdist
  rw [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at hdist
  calc
    _ = ∫ x, φ x * 𝓕⁻ f x := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hφ, Complex.real_smul]
    _ = ∫ x, 𝓕⁻ (φ : E → ℂ) x * f x := integral_fourierInv_mul_swap hf φ.integrable
    _ = ∫ x, (𝓕⁻ φ) x • F x := by
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp] with x hx
      rw [smul_eq_mul, hx, SchwartzMap.fourierInv_coe]
    _ = ∫ x, φ x • G x := hdist
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hφ, Complex.real_smul, smul_eq_mul]

theorem integral_fourier_mul_swap {f g : E → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    (∫ z, g z * 𝓕 f z) = ∫ z, 𝓕 g z * f z := by
  let L : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := innerₗ E
  have hL : Continuous (fun p : E × E => L p.1 p.2) :=
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous₂
  have hsym : L.flip = L := by
    ext x y
    change inner ℝ y x = inner ℝ x y
    rw [real_inner_comm]
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (L := L) (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar hL hf hg
  rw [hsym] at h
  have hdef (q : E → ℂ) :
      VectorFourier.fourierIntegral Real.fourierChar volume L q = 𝓕 q := rfl
  rw [hdef, hdef] at h
  simpa only [ContinuousLinearMap.mul_apply', mul_comm] using h

/-- The Fourier transform of integrable square-integrable data
agrees almost everywhere with its (L^2) realization. -/
theorem ae_fourier_eq_Lp {f : E → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    𝓕 f =ᵐ[volume] (𝓕 (hf₂.toLp f) : Lp ℂ 2 (volume : Measure E)) := by
  let F : Lp ℂ 2 (volume : Measure E) := hf₂.toLp f
  let G : Lp ℂ 2 (volume : Measure E) := 𝓕 F
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous₂ hf
  have hG : LocallyIntegrable (G : E → ℂ) volume :=
    (Lp.memLp G).locallyIntegrable (by norm_num)
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable hG
  intro ψ hψ hψc
  have hs : Function.support (fun x => (ψ x : ℂ)) = Function.support ψ := by
    ext x
    simp [Function.mem_support]
  have hψc' : HasCompactSupport (fun x => (ψ x : ℂ)) := by
    simpa only [HasCompactSupport, tsupport, hs] using hψc
  have hψ' : ContDiff ℝ (⊤ : ℕ∞) (fun x => (ψ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ
  let φ := hψc'.toSchwartzMap hψ'
  have hφ (x : E) : φ x = (ψ x : ℂ) := rfl
  have hdist := congrArg (fun T : 𝓢'(E, ℂ) => T φ)
    (Lp.fourier_toTemperedDistribution_eq F)
  change (𝓕 (F : 𝓢'(E, ℂ))) φ = Lp.toTemperedDistribution G φ at hdist
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at hdist
  calc
    _ = ∫ x, φ x * 𝓕 f x := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hφ, Complex.real_smul]
    _ = ∫ x, 𝓕 (φ : E → ℂ) x * f x := integral_fourier_mul_swap hf φ.integrable
    _ = ∫ x, (𝓕 φ) x • F x := by
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp] with x hx
      rw [smul_eq_mul, hx, SchwartzMap.fourier_coe]
    _ = ∫ x, φ x • G x := hdist
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hφ, Complex.real_smul, smul_eq_mul]

private theorem integral_sq_norm_eq_eLpNorm_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = (eLpNorm f 2 μ).toReal ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (fun z => sq_nonneg ‖f z‖)) (hf.norm.pow 2),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf]
  have heq (z : X) : ENNReal.ofReal (‖f z‖ ^ 2) = ‖f z‖ₑ ^ (2 : ℝ) := by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.rpow_natCast, Nat.cast_ofNat]
  simp_rw [heq]
  norm_num only [ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num

/-- Plancherel for the inverse Fourier integral on the Euclidean frequency
space, applied to integrable square-integrable data. -/
theorem integral_sq_norm_fourierInv {f : E → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    (∫ z : E, ‖𝓕⁻ f z‖ ^ 2) = ∫ z : E, ‖f z‖ ^ 2 := by
  let F : Lp ℂ 2 (volume : Measure E) := hf₂.toLp f
  let G : Lp ℂ 2 (volume : Measure E) := 𝓕⁻ F
  have hnorm : ‖G‖ = ‖F‖ := (Lp.fourierTransformₗᵢ E ℂ).symm.norm_map F
  have h₁ : (∫ z : E, ‖𝓕⁻ f z‖ ^ 2) = ∫ z : E, ‖G z‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_fourierInv_eq_Lp hf hf₂] with z hz
    rw [hz]
  rw [h₁, integral_sq_norm_eq_eLpNorm_sq (Lp.aestronglyMeasurable G),
    integral_sq_norm_eq_eLpNorm_sq hf.aestronglyMeasurable]
  have heq := eLpNorm_congr_ae (p := 2) hf₂.coeFn_toLp
  rw [← heq, ← Lp.norm_def G, ← Lp.norm_def F, hnorm]

end Auto
