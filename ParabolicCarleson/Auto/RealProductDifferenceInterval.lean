/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import ParabolicCarleson.Auto.FourierIntegralPlancherel

/-!
# A quantitative interval in a product difference set

The Fourier transform of the product of two restricted Lebesgue measures
has square decay by Plancherel. Four independent products on each side of
the difference give an integrable transform with a finite first moment.
See bp:ann:wordinterval in the local blueprint.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal FourierTransform RealInnerProductSpace MeasureTheory SchwartzMap

namespace Auto

private noncomputable def wordChar (x : ℝ) : ℂ :=
  Complex.exp (((-2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

private theorem wordChar_norm (x : ℝ) : ‖wordChar x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem continuous_wordChar : Continuous wordChar := by unfold wordChar; fun_prop

private theorem wordChar_add (x y : ℝ) : wordChar (x + y) = wordChar x * wordChar y := by
  unfold wordChar
  rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem wordChar_neg (x : ℝ) : wordChar (-x) = star (wordChar x) := by
  unfold wordChar
  change _ = (starRingEnd ℂ) _
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.ofReal_neg]
  ring

private noncomputable def measureWordFourier (μ : Measure ℝ) (ξ : ℝ) : ℂ :=
  ∫ x, wordChar (x * ξ) ∂μ

private theorem integrable_wordChar (μ : Measure ℝ) [IsFiniteMeasure μ] (ξ : ℝ) :
    Integrable (fun x => wordChar (x * ξ)) μ := by
  apply Integrable.of_bound (C := 1) (continuous_wordChar.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun _ => (wordChar_norm _).le

private theorem norm_measureWordFourier_le (μ : Measure ℝ) [IsFiniteMeasure μ] (ξ : ℝ) :
    ‖measureWordFourier μ ξ‖ ≤ μ.real univ := by
  unfold measureWordFourier
  exact (norm_integral_le_integral_norm _).trans_eq (by simp [wordChar_norm, measureReal_def])

private noncomputable def productWordMeasure (E : Set ℝ) : Measure ℝ :=
  Measure.map (fun q : ℝ × ℝ => q.1 * q.2) ((volume.restrict E).prod (volume.restrict E))

private theorem productWordMeasure_fourier_decay {E : Set ℝ} (hE : IsCompact E)
    (hEp : 0 < volume.real E) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖measureWordFourier (productWordMeasure E) ξ‖ ^ 2 ≤ (volume.real E) ^ 2 * |ξ|⁻¹ := by
  let μ := (volume : Measure ℝ).restrict E
  have : IsFiniteMeasure μ := ⟨by simpa [μ, Measure.restrict_apply_univ] using hE.measure_lt_top (μ := volume)⟩
  let e := E.indicator (fun _ : ℝ => (1 : ℂ))
  have he : MemLp e 2 volume := memLp_indicator_const 2 hE.measurableSet 1 (Or.inr hE.measure_lt_top.ne)
  have he₁ : Integrable e := integrable_indicator_iff hE.measurableSet |>.mpr
    (integrableOn_const hE.measure_lt_top.ne)
  let F := 𝓕 e
  have hF (t : ℝ) : F t = ∫ x, wordChar (x * t) ∂μ := by
    rw [show F t = 𝓕 e t from rfl, Real.fourier_real_eq_integral_exp_smul]
    rw [← integral_indicator hE.measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ E
    · simp only [e, indicator_of_mem hx, smul_eq_mul, mul_one, wordChar]
      congr 3; ring
    · simp [e, indicator_of_notMem hx]
  have hψ : measureWordFourier (productWordMeasure E) ξ = ∫ u, F (u * ξ) ∂μ := by
    unfold measureWordFourier productWordMeasure
    have hm : Measurable (fun q : ℝ × ℝ => q.1 * q.2) := by fun_prop
    have hf : Continuous (fun x : ℝ => wordChar (x * ξ)) :=
      continuous_wordChar.comp (continuous_id.mul continuous_const)
    rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
    have hi : Integrable (fun q : ℝ × ℝ => wordChar (q.1 * q.2 * ξ)) (μ.prod μ) :=
      Integrable.of_bound (C := 1) (continuous_wordChar.comp (by fun_prop)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ => (wordChar_norm _).le)
    rw [integral_prod _ hi]
    apply integral_congr_ae
    filter_upwards with u
    rw [hF]
    apply integral_congr_ae
    filter_upwards with v
    congr 1
    ring
  have hF₂ : MemLp F 2 volume := by
    have h := ae_fourierInv_eq_Lp he₁ he
    have hm := (Lp.memLp (𝓕⁻ (he.toLp e) : Lp ℂ 2 (volume : Measure ℝ))).ae_eq h.symm
    have hpres : MeasurePreserving (fun x : ℝ => -x) volume volume := by
      exact (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).measurePreserving
    have hm' := hm.comp_measurePreserving hpres
    simpa only [Function.comp_def, Real.fourierInv_eq_fourier_neg, neg_neg] using hm'
  have hFvol : (∫ t : ℝ, ‖F t‖ ^ 2) = volume.real E := by
    have hs := integral_sq_norm_fourierInv he₁ he
    have hpres : MeasurePreserving (fun x : ℝ => -x) volume volume :=
      (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).measurePreserving
    have hf : (∫ t : ℝ, ‖F t‖ ^ 2) = ∫ t : ℝ, ‖𝓕⁻ e t‖ ^ 2 := by
      rw [← hpres.integral_comp (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).toHomeomorph.measurableEmbedding]
      simp [F, Real.fourierInv_eq_fourier_neg]
    rw [hf, hs]
    have heq : (fun t => ‖e t‖ ^ 2) = E.indicator (fun _ => (1 : ℝ)) := by
      funext t
      by_cases ht : t ∈ E <;> simp [e, ht]
    rw [heq, integral_indicator hE.measurableSet, integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one]
  let f (u : ℝ) := ‖F (u * ξ)‖
  have hfc : Continuous f := by
    have hF' : Continuous F := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ he₁
    exact (hF'.comp (continuous_id.mul continuous_const)).norm
  have hS : Integrable (fun u => f u ^ 2) volume := by
    have hh : Integrable (fun x => ‖F x‖ ^ (2 : ℕ)) volume := hF₂.integrable_norm_pow (by norm_num)
    exact (integrable_comp_mul_right_iff _ hξ).2 hh
  have hi : Integrable f μ := by
    refine Integrable.of_bound hfc.aestronglyMeasurable (volume.real E) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    change ‖F (x * ξ)‖ ≤ volume.real E
    rw [hF]
    exact (norm_integral_le_integral_norm _).trans_eq (by simp [wordChar_norm, μ, measureReal_def])
  let A : ℝ := volume.real E
  let m := ∫ x, f x ∂μ
  let c := m / A
  have hcs : m ^ 2 ≤ A * ∫ x, f x ^ 2 ∂μ := by
    have hs := integral_nonneg (μ := μ) (f := fun x => (f x - c) ^ 2) (fun _ => sq_nonneg _)
    simp_rw [sub_sq] at hs
    have hlinear : Integrable (fun x => 2 * f x * c) μ := (hi.const_mul 2).mul_const c
    rw [integral_add (f := fun x : ℝ => f x ^ 2 - 2 * f x * c) (g := fun _ => c ^ 2)
      (hS.restrict.sub hlinear) (integrable_const _),
      integral_sub (f := fun x : ℝ => f x ^ 2) (g := fun x => 2 * f x * c) hS.restrict hlinear,
      integral_mul_const, integral_const_mul, integral_const, smul_eq_mul] at hs
    rw [show μ.real univ = A from measureReal_restrict_apply_univ E] at hs
    change 0 ≤ ((∫ x, f x ^ 2 ∂μ) - 2 * m * c + A * c ^ 2) at hs
    have hA : 0 < A := hEp
    have hm : A * c = m := by unfold c; field_simp
    have hmul := mul_nonneg hA.le hs
    nlinarith [congrArg (· * m) hm, congrArg (· * (A * c)) hm]
  have hψm : ‖measureWordFourier (productWordMeasure E) ξ‖ ≤ m := by
    rw [hψ]
    exact norm_integral_le_integral_norm _
  refine (pow_le_pow_left₀ (norm_nonneg _) hψm 2).trans (hcs.trans ?_)
  have h01 : (∫ x, f x ^ 2 ∂μ) ≤ ∫ x, f x ^ 2 :=
    setIntegral_le_integral hS (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left h01 hEp.le).trans_eq ?_
  change A * (∫ x, ‖F (x * ξ)‖ ^ 2) = _
  rw [Measure.integral_comp_mul_right (fun x => ‖F x‖ ^ 2) ξ, smul_eq_mul, abs_inv, hFvol]
  change A * (|ξ|⁻¹ * A) = A ^ 2 * |ξ|⁻¹
  ring

private theorem norm_wordChar_sub_le (x y : ℝ) :
    ‖wordChar x - wordChar y‖ ≤ (2 * Real.pi) * |x - y| := by
  let c : ℂ := (-2 * Real.pi : ℝ) * Complex.I
  have hc (t : ℝ) : HasDerivAt wordChar (wordChar t * c) t := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c).cexp
    have he : wordChar = fun z : ℝ => Complex.exp (c * (z : ℂ)) := by
      funext z
      unfold wordChar c
      push_cast
      congr 1
      ring
    rw [he]
    simpa [c] using h
  have hnorm (t : ℝ) : ‖deriv wordChar t‖ = 2 * Real.pi := by
    rw [(hc t).deriv, norm_mul, wordChar_norm, one_mul]
    unfold c
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [show -2 * Real.pi = -(2 * Real.pi) by ring, abs_neg, abs_of_pos (by positivity)]
  simpa only [Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_deriv_le
      (s := (univ : Set ℝ)) (fun t _ => (hc t).differentiableAt)
      (fun t _ => (hnorm t).le) convex_univ (mem_univ y) (mem_univ x))

open scoped Pointwise in
private theorem ae_mem_conv_add {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {A B : Set ℝ} (hA : IsCompact A) (hB : IsCompact B)
    (ha : ∀ᵐ x ∂μ, x ∈ A) (hb : ∀ᵐ y ∂ν, y ∈ B) :
    ∀ᵐ z ∂(μ ∗ ν), z ∈ A + B := by
  rw [Measure.conv]
  apply (ae_map_iff measurable_add.aemeasurable (hA.add hB).measurableSet).mpr
  apply (Measure.ae_prod_iff_ae_ae (measurable_add (hA.add hB).measurableSet)).2
  filter_upwards [ha] with x hx
  filter_upwards [hb] with y hy
  exact Set.add_mem_add hx hy

private theorem measureWordFourier_conv {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ξ : ℝ) :
    measureWordFourier (μ ∗ ν) ξ = measureWordFourier μ ξ * measureWordFourier ν ξ := by
  unfold measureWordFourier
  have hf : Integrable (fun t => wordChar (t * ξ)) (μ ∗ ν) := by
    apply Integrable.of_bound (C := 1)
      (continuous_wordChar.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun _ => (wordChar_norm _).le
  rw [integral_conv hf]
  simp_rw [add_mul, wordChar_add, integral_const_mul, integral_mul_const]

private theorem measureWordFourier_map_neg {μ : Measure ℝ} [IsFiniteMeasure μ] (ξ : ℝ) :
    measureWordFourier (μ.map fun x => -x) ξ = star (measureWordFourier μ ξ) := by
  unfold measureWordFourier
  have hf : Continuous (fun x => wordChar (x * ξ)) := continuous_wordChar.comp (continuous_id.mul continuous_const)
  rw [integral_map measurable_neg.aemeasurable hf.aestronglyMeasurable]
  change _ = (starRingEnd ℂ) (∫ x, wordChar (x * ξ) ∂μ)
  rw [← integral_conj]
  simp only [neg_mul, wordChar_neg]
  rfl

private theorem productWordMeasure_absolutelyContinuous {E : Set ℝ} :
    productWordMeasure E ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun S hS hS₀ => ?_
  unfold productWordMeasure
  rw [Measure.map_apply measurable_mul hS, Measure.prod_apply (measurable_mul hS)]
  have hn : ∀ᵐ x ∂((volume : Measure ℝ).restrict E), x ≠ 0 :=
    ae_restrict_of_ae (by
      change volume {x : ℝ | ¬ x ≠ 0} = 0
      simp)
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hn] with x hx
  have h : volume ((x * ·) ⁻¹' S) = 0 := by rw [Real.volume_preimage_mul_left hx, hS₀, mul_zero]
  exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self (s := E) (μ := volume) _).trans_eq h)

private theorem ae_mem_productWordMeasure {E : Set ℝ} (hE : IsCompact E) :
    ∀ᵐ x ∂productWordMeasure E, x ∈ (fun q : ℝ × ℝ => q.1 * q.2) '' (E ×ˢ E) := by
  have hμ : IsFiniteMeasure ((volume : Measure ℝ).restrict E) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hE.measure_lt_top⟩
  have hP := (hE.prod hE).image (continuous_fst.mul continuous_snd)
  unfold productWordMeasure
  apply (ae_map_iff measurable_mul.aemeasurable hP.measurableSet).mpr
  apply (Measure.ae_prod_iff_ae_ae (measurable_mul hP.measurableSet)).2
  filter_upwards [ae_restrict_mem hE.measurableSet] with u hu
  filter_upwards [ae_restrict_mem hE.measurableSet] with v hv
  exact mem_image_of_mem _ (show (u,v) ∈ E ×ˢ E from ⟨hu,hv⟩)

private theorem continuous_measureWordFourier {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Continuous (measureWordFourier μ) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := innerSL ℝ
  have h := VectorFourier.fourierIntegral_continuous (μ := μ) (L := L.toLinearMap₁₂)
    Real.continuous_fourierChar L.continuous₂ (f := fun _ => (1 : ℂ)) (integrable_const _)
  convert h using 1
  funext x
  unfold measureWordFourier VectorFourier.fourierIntegral
  congr 1
  funext y
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_one]
  rw [wordChar]
  congr 2
  apply Complex.ofReal_injective.eq_iff.mpr
  change -2 * Real.pi * (y * x) = 2 * Real.pi * (-(inner ℝ y x))
  rw [RCLike.inner_apply]
  simp
  ring

private theorem measureWordFourier_eq_fourier_rnDeriv {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hac : μ ≪ volume) :
    measureWordFourier μ = 𝓕 (fun x => ((μ.rnDeriv volume x).toReal : ℂ)) := by
  funext ξ
  rw [Real.fourier_real_eq_integral_exp_smul, measureWordFourier,
    ← integral_rnDeriv_smul (f := fun x => wordChar (x * ξ)) hac]
  congr 1
  funext x
  rw [wordChar, Complex.real_smul, smul_eq_mul, mul_comm]
  congr 3
  ring

private theorem fourierInv_eq_zero_off_concentration {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hac : μ ≪ volume) {S : Set ℝ} (hS : IsClosed S) (hm : ∀ᵐ x ∂μ, x ∈ S)
    (hF : Integrable (measureWordFourier μ)) :
    EqOn (𝓕⁻ (measureWordFourier μ)) 0 Sᶜ := by
  let f (x : ℝ) : ℂ := (μ.rnDeriv volume x).toReal
  have hf : Integrable f := (Complex.ofRealCLM.integrable_comp Measure.integrable_toReal_rnDeriv)
  have he := measureWordFourier_eq_fourier_rnDeriv hac
  have hae : 𝓕⁻ (measureWordFourier μ) =ᵐ[volume] f := by
    rw [he]
    have hFf : Integrable (𝓕 f) := he ▸ hF
    have hc : Continuous (𝓕⁻ (𝓕 f)) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (-(innerSL ℝ)).continuous₂ hFf
    apply ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable hf.locallyIntegrable
    intro ψ hψ hψc
    have hs : Function.support (fun x => (ψ x : ℂ)) = Function.support ψ := by
      ext x
      simp [Function.mem_support]
    have hψsup : HasCompactSupport (fun x => (ψ x : ℂ)) := by
      simpa only [HasCompactSupport, tsupport, hs] using hψc
    let φ := hψsup.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hψ)
    have hfourier (g₁ g₂ : ℝ → ℂ) (h₁ : Integrable g₁) (h₂ : Integrable g₂) :
        (∫ z, g₂ z * 𝓕 g₁ z) = ∫ z, 𝓕 g₂ z * g₁ z := by
      let L : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := innerₗ ℝ
      have hL : Continuous (fun p : ℝ × ℝ => L p.1 p.2) := (innerSL ℝ).continuous₂
      have hsym : L.flip = L := by
        apply LinearMap.ext
        intro x
        apply LinearMap.ext
        intro y
        exact real_inner_comm x y
      have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
        (L := L) (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar hL h₁ h₂
      rw [hsym] at h
      have hdef (q : ℝ → ℂ) : VectorFourier.fourierIntegral Real.fourierChar volume L q = 𝓕 q := rfl
      rw [hdef, hdef] at h
      simpa only [ContinuousLinearMap.mul_apply', mul_comm] using h
    calc
      _ = ∫ x, φ x * 𝓕⁻ (𝓕 f) x := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => Complex.real_smul
      _ = ∫ x, 𝓕⁻ (φ : ℝ → ℂ) x * 𝓕 f x :=
        integral_fourierInv_mul_swap hFf φ.integrable
      _ = ∫ x, 𝓕 (𝓕⁻ (φ : ℝ → ℂ)) x * f x := hfourier _ _ hf (by rw [← SchwartzMap.fourierInv_coe]; exact (𝓕⁻ φ).integrable)
      _ = ∫ x, φ x * f x := by
        rw [← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
      _ = _ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => (Complex.real_smul).symm
  have hzero : f =ᵐ[(volume : Measure ℝ).restrict Sᶜ] 0 := by
    filter_upwards [ae_restrict_of_ae (Measure.ae_rnDeriv_ne_zero_imp_of_ae volume hm),
      ae_restrict_mem hS.isOpen_compl.measurableSet] with x hx hxs
    have hz : μ.rnDeriv volume x = 0 := by by_contra! h; exact hxs (hx h)
    simp [f, hz]
  have hc : Continuous (𝓕⁻ (measureWordFourier μ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (-(innerSL ℝ)).continuous₂ hF
  have hh : 𝓕⁻ (measureWordFourier μ) =ᵐ[(volume : Measure ℝ).restrict Sᶜ] f := ae_restrict_of_ae hae
  exact Measure.eqOn_open_of_ae_eq (hh.trans hzero) hS.isOpen_compl
    hc.continuousOn continuous_const.continuousOn

private theorem productWordMeasure_real_univ {E : Set ℝ} :
    (productWordMeasure E).real univ = volume.real E ^ 2 := by
  unfold productWordMeasure
  rw [measureReal_def, Measure.map_apply measurable_mul MeasurableSet.univ, preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
  simp [measureReal_def, ENNReal.toReal_mul, pow_two]

private theorem measureWordFourier_near_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    {B : ℝ} (hBound : ∀ᵐ x ∂μ, |x| ≤ B) (ξ : ℝ) :
    ‖measureWordFourier μ ξ - (μ.real univ : ℂ)‖ ≤
      2 * Real.pi * B * |ξ| * μ.real univ := by
  have h0 : wordChar 0 = 1 := by simp [wordChar]
  have hf := integrable_wordChar μ ξ
  have he : (μ.real univ : ℂ) = ∫ _ : ℝ, (1 : ℂ) ∂μ := by
    rw [integral_const, Complex.real_smul, mul_one]
  rw [measureWordFourier, he, ← integral_sub hf (integrable_const _)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hm : ∫ x, ‖wordChar (x * ξ) - 1‖ ∂μ ≤ ∫ _ : ℝ, (2 * Real.pi * B * |ξ|) ∂μ := by
    apply integral_mono_ae (hf.sub (integrable_const _)).norm (integrable_const _)
    filter_upwards [hBound] with x hx
    rw [← h0]
    refine (norm_wordChar_sub_le _ _).trans ?_
    rw [sub_zero, abs_mul]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hx (abs_nonneg ξ)) (by positivity : 0 ≤ 2 * Real.pi)
  simpa only [integral_const, smul_eq_mul, mul_comm (μ.real univ)] using hm

private theorem productWord_fourier_moment {E : Set ℝ} (hE : IsCompact E) (hEp : 0 < volume.real E)
    (ξ : ℝ) :
    (1 + |ξ|) * ‖measureWordFourier (productWordMeasure E) ξ‖ ^ 8 ≤
      4 * ((volume.real E) ^ 16 + (volume.real E) ^ 8) * (1 + ξ ^ 2)⁻¹ := by
  let a := volume.real E
  let μ := productWordMeasure E
  have hμ : IsFiniteMeasure μ := by
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict E) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hE.measure_lt_top⟩
    unfold μ productWordMeasure
    infer_instance
  let f := ‖measureWordFourier μ ξ‖
  have hf : f ≤ a ^ 2 := (norm_measureWordFourier_le μ ξ).trans_eq productWordMeasure_real_univ
  have hden : 0 < 1 + ξ ^ 2 := by positivity
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ hden).2
  by_cases hx : |ξ| ≤ 1
  · have hf' : f ^ 8 ≤ a ^ 16 := by
      calc
        _ ≤ (a ^ 2) ^ 8 := pow_le_pow_left₀ (norm_nonneg _) hf _
        _ = _ := by ring
    have hx2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hx2
    calc
      _ ≤ (2 : ℝ) * a ^ 16 * 2 := by gcongr <;> linarith
      _ ≤ _ := by nlinarith [pow_nonneg (le_of_lt hEp) 8]
  · have hx' : 1 < |ξ| := lt_of_not_ge hx
    have hξ : ξ ≠ 0 := abs_pos.mp (zero_lt_one.trans hx')
    have hd := productWordMeasure_fourier_decay hE hEp hξ
    have hd' : f ^ 2 * |ξ| ≤ a ^ 2 := (le_mul_inv_iff₀ (abs_pos.mpr hξ)).mp hd
    have hf' : f ^ 8 * |ξ| ^ 4 ≤ a ^ 8 := by
      calc
        _ = (f ^ 2 * |ξ|) ^ 4 := by ring
        _ ≤ (a ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) hd' 4
        _ = _ := by ring
    have h₁ : 1 + |ξ| ≤ 2 * |ξ| := by linarith
    have h₂ : 1 + ξ ^ 2 ≤ 2 * |ξ| ^ 2 := by
      rw [sq_abs]
      nlinarith only [pow_le_pow_left₀ zero_le_one hx'.le 2, sq_abs ξ]
    have h₃ : |ξ| ^ 3 ≤ |ξ| ^ 4 :=
      pow_le_pow_right₀ hx'.le (by decide)
    calc
      _ ≤ (2 * |ξ|) * f ^ 8 * (2 * |ξ| ^ 2) := by gcongr
      _ = 4 * (f ^ 8 * |ξ| ^ 3) := by ring
      _ ≤ 4 * (f ^ 8 * |ξ| ^ 4) := by gcongr
      _ ≤ _ := by nlinarith [pow_nonneg (le_of_lt hEp) 16]

private theorem fourierInv_wordChar (F : ℝ → ℂ) (t : ℝ) :
    𝓕⁻ F t = ∫ ξ, wordChar (-(ξ * t)) * F ξ := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext ξ
  rw [smul_eq_mul, wordChar]
  congr 3
  ring

private theorem inverseFourier_norm_sub_le {F : ℝ → ℂ} (hF : Integrable F)
    (hM : Integrable (fun x => |x| * ‖F x‖)) (t s : ℝ) :
    ‖𝓕⁻ F t - 𝓕⁻ F s‖ ≤ (2 * Real.pi * ∫ x, |x| * ‖F x‖) * |t - s| := by
  have hi (v : ℝ) : Integrable (fun ξ => wordChar (-(ξ * v)) * F ξ) := by
    refine hF.norm.mono' (by
      have hc : Continuous (fun ξ : ℝ => wordChar (-(ξ * v))) := continuous_wordChar.comp (by fun_prop)
      exact hc.aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
    filter_upwards with x
    simp [wordChar_norm]
  rw [fourierInv_wordChar, fourierInv_wordChar, ← integral_sub (hi t) (hi s)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := integral_mono_ae ((hi t).sub (hi s)).norm
    ((hM.const_mul (2 * Real.pi)).mul_const |t - s|)
    (Filter.Eventually.of_forall fun x => by
      simp only [Pi.sub_apply]
      rw [← sub_mul, norm_mul]
      refine (mul_le_mul_of_nonneg_right (norm_wordChar_sub_le _ _) (norm_nonneg _)).trans_eq ?_
      rw [show -(x * t) - -(x * s) = -(x * (t - s)) by ring, abs_neg, abs_mul]
      ring)
  simpa only [Pi.sub_apply, integral_mul_const, integral_const_mul] using h

private theorem productWord_invFourier_at_zero_lower {E : Set ℝ} (hE : IsCompact E) {B : ℝ}
    (hB : 1 ≤ B) (hbox : E ⊆ Icc (-B) B) (hEp : 0 < volume.real E)
    (hFI : Integrable (fun ξ => ‖measureWordFourier (productWordMeasure E) ξ‖ ^ 8)) :
    let A := volume.real E
    let F (ξ : ℝ) : ℂ := (‖measureWordFourier (productWordMeasure E) ξ‖ ^ 8 : ℝ)
    (A ^ 2 / 2) ^ 8 * (2 / (4 * Real.pi * B ^ 2)) ≤ (𝓕⁻ F 0).re := by
  let A := volume.real E
  let μ := productWordMeasure E
  have hμ : IsFiniteMeasure μ := by
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict E) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hE.measure_lt_top⟩
    unfold μ productWordMeasure
    infer_instance
  let q := (4 * Real.pi * B ^ 2)⁻¹
  have hqp : 0 < q := by unfold q; positivity
  have hb : ∀ᵐ x ∂μ, |x| ≤ B ^ 2 := by
    filter_upwards [ae_mem_productWordMeasure hE] with x hx
    rcases hx with ⟨⟨y,z⟩, hyz, rfl⟩
    change |y * z| ≤ B ^ 2
    rw [abs_mul, sq]
    exact mul_le_mul (abs_le.mpr (hbox hyz.1)) (abs_le.mpr (hbox hyz.2)) (abs_nonneg _) (by positivity)
  have hlo (x : ℝ) (hx : x ∈ Icc (-q) q) : A ^ 2 / 2 ≤ ‖measureWordFourier μ x‖ := by
    have h := measureWordFourier_near_zero hb x
    rw [show μ.real univ = A ^ 2 from productWordMeasure_real_univ] at h
    have hq : (2 * Real.pi * B ^ 2) * q = 1 / 2 := by
      unfold q
      have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hB₀ : B ≠ 0 := by positivity
      field_simp
      ring
    have h' := h.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_le.mpr hx) (by positivity : 0 ≤ 2 * Real.pi * B ^ 2))
      (sq_nonneg A)).trans_eq (by rw [hq]))
    have ht := norm_sub_norm_le (↑(A ^ 2) : ℂ) (measureWordFourier μ x)
    rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg A)] at ht
    linarith
  have hRI : (A ^ 2 / 2) ^ 8 * (2 * q) ≤ ∫ x, ‖measureWordFourier μ x‖ ^ 8 := by
    calc
      _ = ∫ _ in Icc (-q) q, (A ^ 2 / 2) ^ 8 := by
        rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith : 0 ≤ q - -q), smul_eq_mul]
        ring
      _ ≤ ∫ x in Icc (-q) q, ‖measureWordFourier μ x‖ ^ 8 := by
        apply setIntegral_mono_on (integrableOn_const (isCompact_Icc.measure_lt_top.ne)) hFI.integrableOn measurableSet_Icc
        exact fun x hx => pow_le_pow_left₀ (by positivity) (hlo x hx) _
      _ ≤ _ := setIntegral_le_integral hFI (Filter.Eventually.of_forall (fun _ => by positivity))
  change (A ^ 2 / 2) ^ 8 * (2 / (4 * Real.pi * B ^ 2)) ≤
    (𝓕⁻ (fun ξ => ((‖measureWordFourier μ ξ‖ ^ 8 : ℝ) : ℂ)) 0).re
  rw [fourierInv_wordChar]
  simp only [mul_zero, neg_zero, show wordChar 0 = 1 from by simp [wordChar], one_mul]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  convert hRI using 1
  unfold q
  ring

open scoped Pointwise in
/-- The values of the sum of four products of pairs of elements of a set. -/
noncomputable def fourProductSum (E : Set ℝ) : Set ℝ :=
  ((E * E) + (E * E)) + ((E * E) + (E * E))

open scoped Pointwise in
/-- The difference of two sums of four products contains a quantitative
interval about zero (bp:ann:wordinterval). -/
theorem intervalInProductDifferenceWord {E : Set ℝ} (hE : IsCompact E) {B : ℝ}
    (hB : 1 ≤ B) (hbox : E ⊆ Icc (-B) B) (hEp : 0 < volume.real E) :
    let A := volume.real E
    let r := (A ^ 2 / 2) ^ 8 * (2 / (4 * Real.pi * B ^ 2)) /
      (16 * Real.pi ^ 2 * (A ^ 16 + A ^ 8))
    0 < r ∧ Icc (-r) r ⊆ fourProductSum E - fourProductSum E := by
  let A := volume.real E
  let σ := productWordMeasure E
  let τ := (σ ∗ σ) ∗ (σ ∗ σ)
  let ν := τ ∗ (τ.map fun x => -x)
  let F := measureWordFourier ν
  let H := 4 * (A ^ 16 + A ^ 8)
  let K := 2 * Real.pi * (H * Real.pi)
  let L := (A ^ 2 / 2) ^ 8 * (2 / (4 * Real.pi * B ^ 2))
  have hσ : IsFiniteMeasure σ := by
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict E) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hE.measure_lt_top⟩
    unfold σ productWordMeasure
    infer_instance
  have hτ : IsFiniteMeasure τ := by unfold τ; infer_instance
  have hν : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hF (ξ : ℝ) : F ξ = (‖measureWordFourier σ ξ‖ ^ 8 : ℝ) := by
    unfold F ν
    rw [measureWordFourier_conv, measureWordFourier_map_neg]
    have hτ' : measureWordFourier τ ξ = measureWordFourier σ ξ ^ 4 := by
      unfold τ
      simp_rw [measureWordFourier_conv]
      ring
    rw [hτ']
    change _ * (starRingEnd ℂ) _ = _
    rw [Complex.mul_conj, ← Complex.sq_norm, norm_pow, ← pow_mul]
  have hFc : Continuous F := continuous_measureWordFourier
  have hFbound (ξ : ℝ) : (1 + |ξ|) * ‖F ξ‖ ≤ H * (1 + ξ ^ 2)⁻¹ := by
    rw [hF, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact productWord_fourier_moment hE hEp ξ
  have hEnv : Integrable (fun x : ℝ => H * (1 + x ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul H
  have hFI : Integrable F := hEnv.mono' hFc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
    refine le_trans ?_ (hFbound x)
    exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (abs_nonneg x)))
  have hM : Integrable (fun x => |x| * ‖F x‖) :=
    hEnv.mono' (continuous_abs.mul hFc.norm).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
      exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans (hFbound x))
  have hLip (t : ℝ) : ‖𝓕⁻ F t - 𝓕⁻ F 0‖ ≤ K * |t| := by
    have hi : ∫ x, |x| * ‖F x‖ ≤ H * Real.pi := by
      rw [← integral_univ_inv_one_add_sq, ← integral_const_mul]
      exact integral_mono hM hEnv (fun x =>
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans (hFbound x))
    have h := inverseFourier_norm_sub_le hFI hM t 0
    simp only [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity)) (abs_nonneg _))
  have hFreal : Integrable (fun ξ => ‖measureWordFourier σ ξ‖ ^ 8) := by
    have he : (fun ξ => ‖measureWordFourier σ ξ‖ ^ 8) = fun ξ => (F ξ).re := by
      funext x
      rw [hF, Complex.ofReal_re]
    rw [he]
    exact Complex.reCLM.integrable_comp hFI
  have hL : L ≤ (𝓕⁻ F 0).re := by
    rw [funext hF]
    exact productWord_invFourier_at_zero_lower hE hB hbox hEp hFreal
  have hLp : 0 < L := by unfold L A; positivity
  have hKp : 0 < K := by unfold K H A; positivity
  let r := L / (2 * K)
  have hr : 0 < r := div_pos hLp (by positivity)
  have hPa : IsCompact (E * E) := hE.mul hE
  have hτc : IsCompact (fourProductSum E) := (hPa.add hPa).add (hPa.add hPa)
  have hS : IsCompact (fourProductSum E - fourProductSum E) := by
    rw [sub_eq_add_neg]
    exact hτc.add hτc.neg
  have hσa : ∀ᵐ x ∂σ, x ∈ E * E := by
    filter_upwards [ae_mem_productWordMeasure hE] with x hx
    obtain ⟨⟨u,v⟩, huv, rfl⟩ := hx
    exact Set.mul_mem_mul huv.1 huv.2
  have hτa : ∀ᵐ x ∂τ, x ∈ fourProductSum E := by
    have h := ae_mem_conv_add hPa hPa hσa hσa
    exact ae_mem_conv_add (hPa.add hPa) (hPa.add hPa) h h
  have hνa : ∀ᵐ x ∂ν, x ∈ fourProductSum E - fourProductSum E := by
    have h : ∀ᵐ x ∂(τ.map fun x => -x), x ∈ -(fourProductSum E) := by
      apply (ae_map_iff measurable_neg.aemeasurable hτc.neg.measurableSet).mpr
      filter_upwards [hτa] with x hx
      exact Set.neg_mem_neg.mpr hx
    rw [sub_eq_add_neg]
    exact ae_mem_conv_add hτc hτc.neg hτa h
  have hνac : ν ≪ volume := by
    have hσac : σ ≪ volume := productWordMeasure_absolutelyContinuous
    have hτac : τ ≪ volume := Measure.conv_absolutelyContinuous (Measure.conv_absolutelyContinuous hσac)
    have hNegac : τ.map (fun x => -x) ≪ (volume : Measure ℝ).map (fun x => -x) :=
      hτac.map measurable_neg
    have hNeg : (volume : Measure ℝ).map (fun x => -x) = volume :=
      (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).measurePreserving.map_eq
    rw [hNeg] at hNegac
    exact Measure.conv_absolutelyContinuous hNegac
  have hZero := fourierInv_eq_zero_off_concentration hνac hS.isClosed hνa hFI
  have hsubset : Icc (-r) r ⊆ fourProductSum E - fourProductSum E := by
    intro t ht
    by_contra! htn
    have hzt : 𝓕⁻ F t = 0 := hZero htn
    have h := hLip t
    rw [hzt, zero_sub, norm_neg] at h
    have he : K * r = L / 2 := by
      unfold r
      field_simp
    have hu := (Complex.re_le_norm _).trans
      (h.trans ((mul_le_mul_of_nonneg_left (abs_le.mpr ht) hKp.le).trans_eq he))
    linarith
  have he : 2 * K = 16 * Real.pi ^ 2 * (A ^ 16 + A ^ 8) := by unfold K H; ring
  simpa only [r, he, L, A] using And.intro hr hsubset
end Auto
