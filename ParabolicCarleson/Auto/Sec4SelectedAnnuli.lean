/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import ParabolicCarleson.Auto.Sec3UnmodulatedMaximal
public import ParabolicCarleson.Auto.Sec2AnnulusInverse

/-!
# Analytic estimates for selected annuli

This module formalizes the operators and estimates of Section 4 of the blueprint.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators SchwartzMap

@[expose] public section

namespace Auto

/-- The normalized displacement at physical width r. -/
def annulusDisplacement (r t : ℝ) : Plane := parabola (r*t)

theorem continuous_annulusDisplacement (r : ℝ) : Continuous (annulusDisplacement r) := by
  unfold annulusDisplacement parabola
  fun_prop

/-- Output mask and phase factor of one selected annular integral. -/
noncomputable def selectedAnnulusWeight (k : ℝ → ℂ) (r : ℝ)
    (V : Set Plane) (a b : Plane → ℝ) (z : Plane) (t : ℝ) : ℂ :=
  k t * V.indicator (fun _ => (1:ℂ)) z * quadraticCharacter (r*a z*t+r^2*b z*t^2)

theorem measurable_selectedAnnulusWeight {k : ℝ → ℂ} (hk : Measurable k) (r : ℝ)
    {V : Set Plane} (hV : MeasurableSet V) {a b : Plane → ℝ}
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun p : Plane × ℝ => selectedAnnulusWeight k r V a b p.1 p.2) := by
  have hV' : Measurable (V.indicator (fun _ => (1:ℂ))) := measurable_const.indicator hV
  have hχ : Continuous quadraticCharacter := by unfold quadraticCharacter; fun_prop
  unfold selectedAnnulusWeight
  fun_prop

theorem norm_selectedAnnulusWeight_le (k : ℝ → ℂ) (r : ℝ) (V : Set Plane)
    (a b : Plane → ℝ) (z : Plane) (t : ℝ) :
    ‖selectedAnnulusWeight k r V a b z t‖ ≤ ‖k t‖ := by
  by_cases hz : z ∈ V <;> simp [selectedAnnulusWeight,hz,norm_quadraticCharacter]

/-- One modulated curve shell, with a measurable output mask. -/
noncomputable def selectedAnnulus (k : ℝ → ℂ) (r : ℝ) (V : Set Plane)
    (a b : Plane → ℝ) (f : Plane → ℂ) (z : Plane) : ℂ :=
  ∫ t : ℝ, selectedAnnulusWeight k r V a b z t * f (z - annulusDisplacement r t)

/-- The adjoint formula at a source point. -/
noncomputable def selectedAnnulusAdjoint (k : ℝ → ℂ) (r : ℝ) (V : Set Plane)
    (a b : Plane → ℝ) (g : Plane → ℂ) (w : Plane) : ℂ :=
  ∫ t : ℝ, star (selectedAnnulusWeight k r V a b (w + annulusDisplacement r t) t) *
    g (w + annulusDisplacement r t)

private theorem map_annulusShift (v : ℝ → Plane) (hv : Measurable v) :
    MeasurePreserving (fun p : Plane × ℝ => (p.1 + v p.2,p.2))
      ((volume : Measure Plane).prod (volume : Measure ℝ))
      ((volume : Measure Plane).prod (volume : Measure ℝ)) := by
  have h := (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun t z => z + v t) (by unfold Function.uncurry; fun_prop)
    (Filter.Eventually.of_forall fun t =>
      (measurePreserving_add_right (volume : Measure Plane) (v t)).map_eq)
  exact Measure.measurePreserving_swap.comp (h.comp Measure.measurePreserving_swap)

private theorem ae_annulusShift {f g : Plane → ℂ} (hfg : f =ᵐ[volume] g)
    (v : ℝ → Plane) (hv : Measurable v) :
    ∀ᵐ z : Plane ∂volume, ∀ᵐ t : ℝ ∂volume, f (z+v t) = g (z+v t) := by
  let N := toMeasurable (volume : Measure Plane) {z | f z ≠ g z}
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN₀ : volume N = 0 := (measure_toMeasurable _).trans (ae_iff.mp hfg)
  have h : ∀ᵐ z : Plane ∂volume, ∀ᵐ t : ℝ ∂volume, z+v t ∉ N := by
    apply (Measure.ae_ae_comm (μ := (volume : Measure Plane)) (ν := (volume : Measure ℝ))
      (p := fun z t => z+v t ∉ N) (hNm.compl.preimage (measurable_fst.add (hv.comp measurable_snd)))).mpr
    apply Filter.Eventually.of_forall
    intro t
    have haz : ∀ᵐ z : Plane ∂volume, z ∉ N := ae_iff.mpr (by simpa using hN₀)
    exact (measurePreserving_add_right (volume : Measure Plane) (v t)).quasiMeasurePreserving.ae haz
  filter_upwards [h] with z hz
  filter_upwards [hz] with t ht
  by_contra! hn
  exact ht (subset_toMeasurable _ _ hn)

theorem selectedAnnulus_congr_ae {f g : Plane → ℂ} (h : f =ᵐ[volume] g)
    (k : ℝ → ℂ) (r : ℝ) (V : Set Plane) (a b : Plane → ℝ) :
    selectedAnnulus k r V a b f =ᵐ[volume] selectedAnnulus k r V a b g := by
  filter_upwards [ae_annulusShift h (fun t => -annulusDisplacement r t)
    (continuous_annulusDisplacement r).measurable.neg] with z hz
  apply integral_congr_ae
  filter_upwards [hz] with t ht
  simp only [sub_eq_add_neg,ht]

theorem selectedAnnulusAdjoint_congr_ae {f g : Plane → ℂ} (h : f =ᵐ[volume] g)
    (k : ℝ → ℂ) (r : ℝ) (V : Set Plane) (a b : Plane → ℝ) :
    selectedAnnulusAdjoint k r V a b f =ᵐ[volume] selectedAnnulusAdjoint k r V a b g := by
  filter_upwards [ae_annulusShift h _ (continuous_annulusDisplacement r).measurable] with z hz
  apply integral_congr_ae
  filter_upwards [hz] with t ht
  rw [ht]

/-- Conjugating by a sheared quadratic subtracts its two displacement jets. -/
theorem selectedAnnulus_conjugation (k : ℝ → ℂ) (r : ℝ) (V : Set Plane)
    (a b : Plane → ℝ) (u : PhasePolynomial) (f : Plane → ℂ) (z : Plane) :
    selectedAnnulus k r V a b f z =
      quadraticCharacter (u.eval z) *
        selectedAnnulus k r V (fun z => a z - u.linearJet z) (fun z => b z - u.quadraticJet z)
          (fun w => quadraticCharacter (-u.eval w) * f w) z := by
  unfold selectedAnnulus selectedAnnulusWeight
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have hjet := u.eval_sub_parabola z (r*t)
  have he : r*a z*t+r^2*b z*t^2 = u.eval z +
      (r*(a z-u.linearJet z)*t + r^2*(b z-u.quadraticJet z)*t^2) +
      (-u.eval (z-annulusDisplacement r t)) := by
    unfold annulusDisplacement
    nlinarith only [hjet]
  rw [he,quadraticCharacter_add,quadraticCharacter_add]
  ring

private theorem ae_integrable_annulus_of_dominated {k : ℝ → ℂ} (hk : Measurable k)
    (hki : Integrable k) {v : ℝ → Plane} (hv : Measurable v)
    {W : Plane × ℝ → ℂ} (hW : Measurable W) (hWk : ∀ z t, ‖W (z,t)‖ ≤ ‖k t‖)
    {f : Plane → ℂ} (hf : Measurable f) {p : ℝ} (hp : 1 < p)
    (hfp : MemLp f (ENNReal.ofReal p) volume) :
    (∀ᵐ z : Plane ∂volume, Integrable (fun t : ℝ => W (z,t) * f (z+v t))) ∧
    eLpNorm (fun z => ∫ t : ℝ, W (z,t) * f (z+v t)) (ENNReal.ofReal p) volume ≤
      (∫⁻ t : ℝ, ‖k t‖ₑ) * eLpNorm f (ENNReal.ofReal p) volume := by
  let K (t : ℝ) := Complex.ofReal ‖k t‖
  let F (z : Plane) := Complex.ofReal ‖f z‖
  let p₀ := ENNReal.ofReal p
  have hKm : Measurable K := Complex.continuous_ofReal.measurable.comp hk.norm
  have hK : Integrable K := hki.norm.ofReal
  have hFm : Measurable F := Complex.continuous_ofReal.measurable.comp hf.norm
  have hKe (t : ℝ) : ‖K t‖ₑ = ‖k t‖ₑ := by simp [K, ← ofReal_norm]
  have hFe (z : Plane) : ‖F z‖ₑ = ‖f z‖ₑ := by simp [F, ← ofReal_norm]
  have hFn : eLpNorm F p₀ volume = eLpNorm f p₀ volume :=
    eLpNorm_congr_enorm_ae hFm.aestronglyMeasurable hf.aestronglyMeasurable (Filter.Eventually.of_forall hFe)
  have hFp : MemLp F p₀ volume := by
    change eLpNorm F p₀ volume < ⊤
    rwa [hFn]
  obtain ⟨hI,hL⟩ := weightedTranslate_Lp (m := volume) hKm hK hv.neg hFm hp hFp
  have hI' : ∀ᵐ z : Plane ∂volume, Integrable (fun t : ℝ => K t * F (z+v t)) := by simpa only [Pi.neg_apply,sub_neg_eq_add] using hI
  have hL' : eLpNorm (fun z => ∫ t : ℝ, K t * F (z+v t)) p₀ volume ≤
      (∫⁻ t : ℝ, ‖K t‖ₑ)*eLpNorm F p₀ volume := by simpa only [Pi.neg_apply,sub_neg_eq_add] using hL

  let A (z : Plane) (t : ℝ) := W (z,t)*f (z+v t)
  let B (z : Plane) (t : ℝ) := ‖k t‖*‖f (z+v t)‖
  have hAm : Measurable (Function.uncurry A) :=
    hW.mul (hf.comp (measurable_fst.add (hv.comp measurable_snd)))
  have hdom (z : Plane) (t : ℝ) : ‖A z t‖ ≤ B z t := by
    unfold A B
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hWk z t) (norm_nonneg _)
  have hB₀ (z : Plane) (t : ℝ) : 0 ≤ B z t := by dsimp [B]; positivity
  have hBc (z : Plane) (t : ℝ) : Complex.ofReal (B z t) = K t * F (z+v t) :=
    Complex.ofReal_mul _ _
  have hBi : ∀ᵐ z : Plane ∂volume, Integrable (B z) := by
    filter_upwards [hI'] with z hz
    have he : Integrable (fun t => Complex.ofReal (B z t)) := by simp_rw [hBc]; exact hz
    exact he.re
  refine ⟨?_,?_⟩
  · filter_upwards [hBi] with z hz
    exact hz.mono' (hAm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall (hdom z))
  · simp_rw [hKe,hFn] at hL'
    refine (eLpNorm_mono_enorm_ae (g := fun z => ∫ t : ℝ, K t * F (z+v t))
      (hAm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_).trans hL'
    filter_upwards [hBi] with z hz
    have he : (∫ t : ℝ, K t * F (z+v t)) = Complex.ofReal (∫ t : ℝ, B z t) := by
      simp_rw [← hBc]
      exact integral_complex_ofReal
    rw [he,← ofReal_norm,← ofReal_norm,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg (hB₀ z))]
    exact ENNReal.ofReal_le_ofReal (norm_integral_le_of_norm_le hz (Filter.Eventually.of_forall (hdom z)))

theorem selectedAnnulus_eLpNorm_le {k : ℝ → ℂ} (hk : Measurable k) (hki : Integrable k) (r : ℝ)
    {V : Set Plane} (hV : MeasurableSet V) {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b)
    {f : Plane → ℂ} (hf : Measurable f) {p : ℝ} (hp : 1 < p) (hfp : MemLp f (ENNReal.ofReal p) volume) :
    (∀ᵐ z : Plane ∂volume, Integrable (fun t : ℝ =>
      selectedAnnulusWeight k r V a b z t * f (z-annulusDisplacement r t))) ∧
    eLpNorm (selectedAnnulus k r V a b f) (ENNReal.ofReal p) volume ≤
      (∫⁻ t : ℝ, ‖k t‖ₑ) * eLpNorm f (ENNReal.ofReal p) volume := by
  exact ae_integrable_annulus_of_dominated hk hki (continuous_annulusDisplacement r).measurable.neg
      (measurable_selectedAnnulusWeight hk r hV ha hb) (norm_selectedAnnulusWeight_le k r V a b) hf hp hfp

theorem selectedAnnulusAdjoint_eLpNorm_le {k : ℝ → ℂ} (hk : Measurable k) (hki : Integrable k) (r : ℝ)
    {V : Set Plane} (hV : MeasurableSet V) {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b)
    {g : Plane → ℂ} (hg : Measurable g) {p : ℝ} (hp : 1 < p) (hgp : MemLp g (ENNReal.ofReal p) volume) :
    (∀ᵐ w : Plane ∂volume, Integrable (fun t : ℝ =>
      star (selectedAnnulusWeight k r V a b (w+annulusDisplacement r t) t) * g (w+annulusDisplacement r t))) ∧
    eLpNorm (selectedAnnulusAdjoint k r V a b g) (ENNReal.ofReal p) volume ≤
      (∫⁻ t : ℝ, ‖k t‖ₑ) * eLpNorm g (ENNReal.ofReal p) volume := by
  have hv := (continuous_annulusDisplacement r).measurable
  have hw := (measurable_selectedAnnulusWeight hk r hV ha hb).comp
    ((measurable_fst.add (hv.comp measurable_snd)).prodMk measurable_snd)
  exact ae_integrable_annulus_of_dominated hk hki hv (continuous_star.measurable.comp hw)
    (by intro w t; simp only [Function.comp_apply,norm_star]; exact norm_selectedAnnulusWeight_le k r V a b _ t) hg hp hgp

private theorem integrable_annulusPair {k : ℝ → ℂ} (hki : Integrable k)
    {W : Plane × ℝ → ℂ} (hW : Measurable W) (hWk : ∀ z t, ‖W (z,t)‖ ≤ ‖k t‖)
    {v : ℝ → Plane} (hv : Measurable v) {f g : Plane → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume) :
    Integrable (fun p : Plane × ℝ => W p * f (p.1+v p.2) * star (g p.1))
      ((volume : Measure Plane).prod (volume : Measure ℝ)) := by
  let F (p : Plane × ℝ) := W p * f (p.1+v p.2) * star (g p.1)
  have hF : Measurable F := (hW.mul (hf.comp (measurable_fst.add (hv.comp measurable_snd)))).mul
    (continuous_star.measurable.comp (hg.comp measurable_fst))
  have hp : (2:ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  let C : ℝ := (∫ z : Plane, ‖f z‖^(2:ℝ))^(1/(2:ℝ)) *
    (∫ z : Plane, ‖g z‖^(2:ℝ))^(1/(2:ℝ))
  have hf₂' : MemLp f (ENNReal.ofReal 2) volume := by simpa using hf₂
  have hg₂' : MemLp g (ENNReal.ofReal 2) volume := by simpa using hg₂
  have hfg (t : ℝ) : Integrable (fun z : Plane => ‖f (z+v t)‖ * ‖g z‖) ∧
      (∫ z : Plane, ‖f (z+v t)‖ * ‖g z‖) ≤ C := by
    have hpres := measurePreserving_add_right (volume : Measure Plane) (v t)
    have hf₂t := hf₂.comp_measurePreserving hpres
    have hf₂t' : MemLp (fun z : Plane => f (z+v t)) (ENNReal.ofReal 2) volume := by
      simpa only [ENNReal.ofReal_ofNat,Function.comp_def] using hf₂t
    refine ⟨hf₂t.norm.integrable_mul hg₂.norm, ?_⟩
    have h := integral_mul_norm_le_Lp_mul_Lq hp hf₂t' hg₂'
    have he : (∫ z : Plane, ‖f (z+v t)‖^(2:ℝ)) = ∫ z : Plane, ‖f z‖^(2:ℝ) :=
      hpres.integral_comp (MeasurableEquiv.addRight (v t)).measurableEmbedding (fun z => ‖f z‖^(2:ℝ))
    rw [he] at h
    exact h
  have hdom (z : Plane) (t : ℝ) : ‖F (z,t)‖ ≤ ‖k t‖ * (‖f (z+v t)‖ * ‖g z‖) := by
    simp only [F,norm_mul,norm_star,mul_assoc]
    exact mul_le_mul_of_nonneg_right (hWk z t) (by positivity)
  apply (integrable_prod_iff' hF.aestronglyMeasurable).mpr
  have hSlice (t : ℝ) : Integrable (fun z : Plane => F (z,t)) :=
    ((hfg t).1.const_mul _).mono'
      (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hdom z t)
  refine ⟨Filter.Eventually.of_forall hSlice, ?_⟩
  refine (hki.norm.mul_const C).mono'
    (hF.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  calc
    _ ≤ ∫ z : Plane, ‖k t‖ * (‖f (z+v t)‖ * ‖g z‖) :=
      integral_mono (hSlice t).norm ((hfg t).1.const_mul _) (fun z => hdom z t)
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hfg t).2 (norm_nonneg _)

/-- The selected annular operator and its translated formula satisfy the L² adjoint identity. -/
theorem selectedAnnulus_adjoint_pairing {k : ℝ → ℂ} (hk : Measurable k) (hki : Integrable k)
    (r : ℝ) {V : Set Plane} (hV : MeasurableSet V) {a b : Plane → ℝ}
    (ha : Measurable a) (hb : Measurable b) {f g : Plane → ℂ}
    (hf : Measurable f) (hg : Measurable g) (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume) :
    (∫ z : Plane, selectedAnnulus k r V a b f z * star (g z)) =
      ∫ w : Plane, f w * star (selectedAnnulusAdjoint k r V a b g w) := by
  let W (p : Plane × ℝ) := selectedAnnulusWeight k r V a b p.1 p.2
  let v := annulusDisplacement r
  let S (p : Plane × ℝ) := (p.1 + v p.2, p.2)
  let F (p : Plane × ℝ) := W p * f (p.1-v p.2) * star (g p.1)
  let G (p : Plane × ℝ) := W (S p) * f p.1 * star (g (S p).1)
  have hv := (continuous_annulusDisplacement r).measurable
  have hW : Measurable W := measurable_selectedAnnulusWeight hk r hV ha hb
  have hG : Measurable G :=
    ((hW.comp (map_annulusShift v hv).measurable).mul (hf.comp measurable_fst)).mul
      (continuous_star.measurable.comp (hg.comp ((map_annulusShift v hv).measurable.fst)))
  have hFi : Integrable F ((volume : Measure Plane).prod (volume : Measure ℝ)) :=
    integrable_annulusPair hki hW (norm_selectedAnnulusWeight_le k r V a b) (v := fun t => -v t)
      (by fun_prop) hf hg hf₂ hg₂
  have hEq (p : Plane × ℝ) : F (S p) = G p := by simp [F,G,S]
  have hS : MeasurePreserving S ((volume : Measure Plane).prod (volume : Measure ℝ))
      ((volume : Measure Plane).prod (volume : Measure ℝ)) := map_annulusShift v hv
  have hGi : Integrable G ((volume : Measure Plane).prod (volume : Measure ℝ)) := by
    have h := hS.integrable_comp_of_integrable hFi
    simpa only [Function.comp_def,hEq] using h
  calc
    _ = ∫ p : Plane × ℝ, F p ∂((volume : Measure Plane).prod (volume : Measure ℝ)) := by
      rw [integral_prod F hFi]
      simp_rw [selectedAnnulus, ← integral_mul_const]
      rfl
    _ = ∫ p : Plane × ℝ, G p ∂((volume : Measure Plane).prod (volume : Measure ℝ)) := by
      have hmap : AEStronglyMeasurable F (Measure.map S ((volume : Measure Plane).prod (volume : Measure ℝ))) := by
        rw [hS.map_eq]
        exact hFi.aestronglyMeasurable
      calc
        _ = ∫ p : Plane × ℝ, F p ∂(Measure.map S ((volume : Measure Plane).prod (volume : Measure ℝ))) := by
          rw [hS.map_eq]
        _ = _ := by rw [integral_map hS.measurable.aemeasurable hmap]; simp only [hEq]
    _ = _ := by
      rw [integral_prod G hGi]
      apply integral_congr_ae
      filter_upwards with w
      unfold selectedAnnulusAdjoint
      have hstar : (∫ t : ℝ, star (star (W (S (w,t))) * g (S (w,t)).1)) =
          star (∫ t : ℝ, star (W (S (w,t))) * g (S (w,t)).1) := integral_conj
      change _ = f w * star (∫ t : ℝ, star (W (S (w,t))) * g (S (w,t)).1)
      rw [← hstar,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      change W (S (w,t)) * f w * star (g (S (w,t)).1) =
        f w * star (star (W (S (w,t))) * g (S (w,t)).1)
      rw [star_mul,star_star]
      ring

/-- The adjoint vanishes away from a concentric parabolic enlargement of its output mask. -/
theorem selectedAnnulusAdjoint_eq_zero_of_notMem {k : ℝ → ℂ} {L r : ℝ}
    (hr : 0 < r) (hL : 0 ≤ L) (hk : ∀ t, L < |t| → k t = 0)
    {c : Plane} {V : Set Plane} (hV : V ⊆ parabolicBox c r)
    (a b : Plane → ℝ) (g : Plane → ℂ) {w : Plane} (hw : w ∉ parabolicBox c ((1+L)*r)) :
    selectedAnnulusAdjoint k r V a b g w = 0 := by
  unfold selectedAnnulusAdjoint
  have hz (t : ℝ) (ht : |t| ≤ L) : w + annulusDisplacement r t ∉ V := by
    intro htV
    apply hw
    have hbox := mem_parabolicBox_iff.mp (hV htV)
    have hrt : |r*t| ≤ r*L := by
      rw [abs_mul,abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left ht hr.le
    have hrt₂ : (r*t)^2 ≤ (r*L)^2 := by
      rw [← sq_abs (r*t)]
      exact pow_le_pow_left₀ (abs_nonneg _) hrt _
    apply mem_parabolicBox_iff.mpr
    change |w.1+r*t-c.1| < r ∧ |w.2+(r*t)^2-c.2| < r^2 at hbox
    constructor
    · rw [show w.1-c.1 = (w.1+r*t-c.1) - r*t by ring]
      exact (abs_sub _ _).trans_lt (by nlinarith [hbox.1,hrt])
    · rw [show w.2-c.2 = (w.2+(r*t)^2-c.2) - (r*t)^2 by ring]
      refine (abs_sub _ _).trans_lt ?_
      rw [abs_of_nonneg (sq_nonneg (r*t))]
      nlinarith [hbox.2,hrt₂,mul_nonneg hL (sq_nonneg r)]
  have hf (t : ℝ) : selectedAnnulusWeight k r V a b (w+annulusDisplacement r t) t = 0 := by
    by_cases ht : |t| ≤ L
    · simp [selectedAnnulusWeight,hz t ht]
    · simp [selectedAnnulusWeight,hk t (lt_of_not_ge ht)]
  simp [hf]

/-- The adjoint of an input bounded by an indicator has the corresponding L¹ mass bound. -/
theorem selectedAnnulusAdjoint_lintegral_enorm_le {k : ℝ → ℂ} (hk : Measurable k)
    (r : ℝ) (V : Set Plane) (a b : Plane → ℝ) {g : Plane → ℂ}
    {P : Set Plane} (hP : MeasurableSet P) (hgP : ∀ z, ‖g z‖ₑ ≤ P.indicator (fun _ => (1:ℝ≥0∞)) z) :
    (∫⁻ w : Plane, ‖selectedAnnulusAdjoint k r V a b g w‖ₑ) ≤
      (∫⁻ t : ℝ, ‖k t‖ₑ)*volume P := by
  let v := annulusDisplacement r
  let J (p : Plane × ℝ) := ‖k p.2‖ₑ * P.indicator (fun _ => (1:ℝ≥0∞)) (p.1+v p.2)
  have hv := (continuous_annulusDisplacement r).measurable
  have hJ : Measurable J := (hk.comp measurable_snd).enorm.mul
    ((measurable_const.indicator hP).comp (measurable_fst.add (hv.comp measurable_snd)))
  have hS (t : ℝ) : (∫⁻ w : Plane, J (w,t)) = ‖k t‖ₑ * volume P := by
    change (∫⁻ w : Plane, ‖k t‖ₑ * P.indicator (fun _ => (1:ℝ≥0∞)) (w+v t)) = _
    have hi : Measurable (P.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hP
    have hi' : Measurable (fun w => P.indicator (fun _ => (1:ℝ≥0∞)) (w+v t)) :=
      hi.comp (by fun_prop)
    rw [lintegral_const_mul'' _ hi'.aemeasurable]
    have htr : (∫⁻ w : Plane, P.indicator (fun _ => (1:ℝ≥0∞)) (w+v t)) =
        ∫⁻ w : Plane, P.indicator (fun _ => (1:ℝ≥0∞)) w :=
      (measurePreserving_add_right (volume : Measure Plane) (v t)).lintegral_comp hi
    rw [htr,lintegral_indicator hP,lintegral_const,one_mul,
      Measure.restrict_apply MeasurableSet.univ,univ_inter]
  calc
    _ ≤ ∫⁻ w : Plane, ∫⁻ t : ℝ, J (w,t) := by
      apply lintegral_mono
      intro w
      unfold selectedAnnulusAdjoint
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t => ?_)
      rw [enorm_mul,show ‖star (selectedAnnulusWeight k r V a b (w+v t) t)‖ₑ =
        ‖selectedAnnulusWeight k r V a b (w+v t) t‖ₑ by simp [← ofReal_norm]]
      exact mul_le_mul' (by
        rw [← ofReal_norm,← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (norm_selectedAnnulusWeight_le k r V a b _ _)) (hgP _)
    _ = ∫⁻ t : ℝ, ∫⁻ w : Plane, J (w,t) :=
      lintegral_lintegral_swap (μ := volume) (ν := volume) (f := fun w t => J (w,t)) hJ.aemeasurable
    _ = _ := by simp_rw [hS,lintegral_mul_const'' _ hk.enorm.aemeasurable]

/-- Complex L² of the physical plane. -/
noncomputable abbrev PlaneL2 := Lp ℂ 2 (volume : Measure Plane)

private noncomputable def weightedAnnulusL2 {k : ℝ → ℂ} (hk : Measurable k) (hki : Integrable k)
    {v : ℝ → Plane} (hv : Measurable v) {W : Plane × ℝ → ℂ}
    (hW : Measurable W) (hWk : ∀ z t, ‖W (z,t)‖ ≤ ‖k t‖) : PlaneL2 →L[ℂ] PlaneL2 := by
  let T (f : Plane → ℂ) (z : Plane) := ∫ t : ℝ, W (z,t) * f (z+v t)
  let K := ∫⁻ t : ℝ, ‖k t‖ₑ
  have hI (f : PlaneL2) : ∀ᵐ z : Plane ∂volume, Integrable (fun t : ℝ => W (z,t) * f (z+v t)) :=
    (ae_integrable_annulus_of_dominated hk hki hv hW hWk (Lp.stronglyMeasurable f).measurable
      (by norm_num : (1:ℝ)<2) (by simpa using Lp.memLp f)).1
  have hN (f : PlaneL2) : eLpNorm (T f) 2 volume ≤ K * eLpNorm f 2 volume := by
    simpa only [T, K, ENNReal.ofReal_ofNat] using
      (ae_integrable_annulus_of_dominated hk hki hv hW hWk (Lp.stronglyMeasurable f).measurable
        (by norm_num : (1:ℝ)<2) (by simpa using Lp.memLp f)).2
  have hK : K < ⊤ := hki.hasFiniteIntegral
  have hLp (f : PlaneL2) : MemLp (T f) 2 volume := by
    change eLpNorm (T f) 2 volume < ⊤
    exact (hN f).trans_lt (ENNReal.mul_lt_top hK (Lp.memLp f).eLpNorm_lt_top)
  let L : PlaneL2 →ₗ[ℂ] PlaneL2 :=
    { toFun := fun f => (hLp f).toLp (T f)
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hLp (f+g)),MemLp.coeFn_toLp (hLp f),
          MemLp.coeFn_toLp (hLp g),Lp.coeFn_add ((hLp f).toLp (T f)) ((hLp g).toLp (T g)),
          hI f,hI g,ae_annulusShift (Lp.coeFn_add f g) v hv] with z hfg hf hg hadd hfi hgi hshift
        rw [hfg,hadd,Pi.add_apply,hf,hg]
        unfold T
        have he : (∫ t : ℝ, W (z,t) * (f+g : PlaneL2) (z+v t)) =
            ∫ t : ℝ, (W (z,t) * f (z+v t) + W (z,t) * g (z+v t)) := by
          apply integral_congr_ae
          filter_upwards [hshift] with t ht
          rw [ht,Pi.add_apply,mul_add]
        rw [he,integral_add hfi hgi]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hLp (c • f)),MemLp.coeFn_toLp (hLp f),
          Lp.coeFn_smul c ((hLp f).toLp (T f)),ae_annulusShift (Lp.coeFn_smul c f) v hv]
          with z hcf hf hsmul hshift
        rw [RingHom.id_apply,hcf,hsmul,Pi.smul_apply,hf]
        unfold T
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards [hshift] with t ht
        rw [ht,Pi.smul_apply,mul_smul_comm] }
  exact L.mkContinuous K.toReal (fun f => by
    change ‖(hLp f).toLp (T f)‖ ≤ _
    rw [Lp.norm_toLp,Lp.norm_def,← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hK.ne (Lp.memLp f).eLpNorm_lt_top.ne) (hN f))

private theorem coeFn_weightedAnnulusL2 {k : ℝ → ℂ} (hk : Measurable k) (hki : Integrable k)
    {v : ℝ → Plane} (hv : Measurable v) {W : Plane × ℝ → ℂ}
    (hW : Measurable W) (hWk : ∀ z t, ‖W (z,t)‖ ≤ ‖k t‖) (f : PlaneL2) :
    ⇑(weightedAnnulusL2 hk hki hv hW hWk f) =ᵐ[volume]
      fun z => ∫ t : ℝ, W (z,t) * f (z+v t) := by
  unfold weightedAnnulusL2
  simp only [LinearMap.mkContinuous_apply]
  apply MemLp.coeFn_toLp
  have hb := (ae_integrable_annulus_of_dominated hk hki hv hW hWk (Lp.stronglyMeasurable f).measurable
    (by norm_num : (1:ℝ)<2) (by simpa using Lp.memLp f)).2
  rw [ENNReal.ofReal_ofNat] at hb
  exact hb.trans_lt (ENNReal.mul_lt_top hki.hasFiniteIntegral (Lp.memLp f).eLpNorm_lt_top)

/-- Representatives of the bounded complex L² operator and its adjoint
    satisfy the integral formulas of bp:an:adjoint. -/
theorem annulusAdjoint {k : ℝ → ℂ} (hk : Measurable k) (hki : Integrable k)
    (r : ℝ) {V : Set Plane} (hV : MeasurableSet V) {a b : Plane → ℝ}
    (ha : Measurable a) (hb : Measurable b) :
    ∃ T A : PlaneL2 →L[ℂ] PlaneL2,
      (∀ f : PlaneL2, ⇑(T f) =ᵐ[volume] selectedAnnulus k r V a b f) ∧
      (∀ g : PlaneL2, ⇑(A g) =ᵐ[volume] selectedAnnulusAdjoint k r V a b g) ∧
      ∀ f g : PlaneL2, (∫ z : Plane, T f z * star (g z)) = ∫ w : Plane, f w * star (A g w) := by
  let v := annulusDisplacement r
  let W (p : Plane × ℝ) := selectedAnnulusWeight k r V a b p.1 p.2
  let W' (p : Plane × ℝ) := star (W (p.1+v p.2,p.2))
  have hv : Measurable v := (continuous_annulusDisplacement r).measurable
  have hW : Measurable W := measurable_selectedAnnulusWeight hk r hV ha hb
  have hW' : Measurable W' := continuous_star.measurable.comp
    (hW.comp ((measurable_fst.add (hv.comp measurable_snd)).prodMk measurable_snd))
  have hb₁ := norm_selectedAnnulusWeight_le k r V a b
  have hb₂ (z : Plane) (t : ℝ) : ‖W' (z,t)‖ ≤ ‖k t‖ := by
    change ‖star (W (z+v t,t))‖ ≤ _
    rw [norm_star]
    exact hb₁ _ _
  let T := weightedAnnulusL2 hk hki hv.neg hW hb₁
  let A := weightedAnnulusL2 hk hki hv hW' hb₂
  have hT (f : PlaneL2) : ⇑(T f) =ᵐ[volume] selectedAnnulus k r V a b f := by
    filter_upwards [coeFn_weightedAnnulusL2 hk hki hv.neg hW hb₁ f] with z hz
    rw [show T f z = ∫ t : ℝ, W (z,t) * f (z + (-v) t) from hz]
    unfold selectedAnnulus
    simp only [Pi.neg_apply,sub_eq_add_neg]
    rfl
  have hA (g : PlaneL2) : ⇑(A g) =ᵐ[volume] selectedAnnulusAdjoint k r V a b g :=
    coeFn_weightedAnnulusL2 hk hki hv hW' hb₂ g
  refine ⟨T,A,hT,hA,fun f g => ?_⟩
  calc
    _ = ∫ z : Plane, selectedAnnulus k r V a b f z * star (g z) := by
      apply integral_congr_ae
      filter_upwards [hT f] with z hz
      rw [hz]
    _ = ∫ w : Plane, f w * star (selectedAnnulusAdjoint k r V a b g w) :=
      selectedAnnulus_adjoint_pairing hk hki r hV ha hb (Lp.stronglyMeasurable f).measurable
        (Lp.stronglyMeasurable g).measurable (Lp.memLp f) (Lp.memLp g)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hA g] with w hw
      rw [hw]

private theorem enorm_le_mul_essInf {B : Set Plane} (hB : MeasurableSet B) {F : Plane → ℝ≥0∞}
    {A : ℝ≥0∞} (hA : A ≠ 0) (hA' : A ≠ ⊤) {N : ℝ≥0∞} (h : ∀ z ∈ B, N ≤ A * F z) :
    N ≤ A * essInf F (volume.restrict B) := by
  have hle : N/A ≤ essInf F (volume.restrict B) := by
    refine le_essInf_of_ae_le _ ?_ ⟨⊤,fun _ _ => le_top⟩
    filter_upwards [ae_restrict_mem hB] with z hz
    exact (ENNReal.div_le_iff hA hA').mpr (by simpa [mul_comm] using h z hz)
  exact (ENNReal.div_mul_cancel hA hA').symm.le.trans
    (by simpa only [mul_comm] using mul_le_mul_left hle A)

theorem parabolicKernel_compact (ψ : 𝓢(Plane,ℂ)) (hψ : HasCompactSupport ψ)
    {s : ℝ} (hs : 0 < s) : HasCompactSupport (parabolicScaledKernel ψ s) := by
  have hsub : Function.support (parabolicScaledKernel ψ s) ⊆
      parabolicDilation s '' tsupport ψ := by
    intro z hz
    refine ⟨parabolicDilation s⁻¹ z,subset_tsupport _ ?_,?_⟩
    · apply Function.mem_support.mpr
      intro hz0
      apply Function.mem_support.mp hz
      change s⁻¹^3 • ψ (parabolicDilation s⁻¹ z) = 0
      rw [hz0,smul_zero]
    · rcases z with ⟨x,y⟩
      simp only [parabolicDilation_apply,Prod.mk.injEq]
      constructor <;> field_simp
  exact HasCompactSupport.of_support_subset_isCompact
    (hψ.isCompact.image (parabolicDilation s).continuous) hsub

theorem parabolicKernel_contDiff (ψ : 𝓢(Plane,ℂ)) (s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (parabolicScaledKernel ψ s) := by
  unfold parabolicScaledKernel
  exact ((ψ.smooth _).comp (parabolicDilation s⁻¹).contDiff).const_smul (s⁻¹ ^ 3 : ℝ)

open scoped Convolution in
private theorem parabolicMollifier_fderiv_apply (ψ : 𝓢(Plane,ℂ)) (hψ : HasCompactSupport ψ)
    {s : ℝ} (hs : 0 < s) {f : Plane → ℂ} (hf : LocallyIntegrable f volume) (z d : Plane) :
    fderiv ℝ (planeConvolution (parabolicScaledKernel ψ s) f) z d =
      ∫ y : Plane, f y * fderiv ℝ (parabolicScaledKernel ψ s) (z-y) d := by
  let K := parabolicScaledKernel ψ s
  let L := ContinuousLinearMap.mul ℝ ℂ
  have hK : HasCompactSupport K := parabolicKernel_compact ψ hψ hs
  have hKd : ContDiff ℝ 1 K := (parabolicKernel_contDiff ψ s).of_le (by simp)
  have hder := hK.hasFDerivAt_convolution_right L hf hKd z
  change fderiv ℝ (f ⋆[L, volume] K) z d = _
  rw [hder.fderiv, convolution_precompR_apply L hf (hK.fderiv ℝ)
    (hKd.continuous_fderiv one_ne_zero)]
  rfl

private theorem parabolicMollifier_fderiv_axis (ψ : 𝓢(Plane,ℂ)) (hψ : HasCompactSupport ψ)
    {s : ℝ} (hs : 0 < s) {f : Plane → ℂ} (hf : LocallyIntegrable f volume) (z : Plane) :
    fderiv ℝ (planeConvolution (parabolicScaledKernel ψ s) f) z (1,0) =
      parabolicSchwartzConvolution 1 0 ψ s f z ∧
    fderiv ℝ (planeConvolution (parabolicScaledKernel ψ s) f) z (0,1) =
      parabolicSchwartzConvolution 0 1 ψ s f z := by
  constructor
  all_goals
    rw [parabolicMollifier_fderiv_apply ψ hψ hs hf]
    unfold parabolicSchwartzConvolution parabolicPartial
    norm_num [iteratedFDeriv_one_apply]
    all_goals
      apply integral_congr_ae
      filter_upwards with y
      rw [mul_comm (f y)]
      congr 1
      exact (iteratedFDeriv_one_apply (fun _ => _)).symm

theorem parabolicSchwartzConvolution_essInf_bound (ψ : 𝓢(Plane,ℂ)) (a b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v Λ : ℝ}, 0 < v → 1 ≤ Λ → ∀ {c z : Plane},
      z ∈ physicalRectangle c v → ∀ {f : Plane → ℂ}, Measurable f →
      ‖parabolicSchwartzConvolution a b ψ (v/Λ) f z‖ₑ ≤
        ENNReal.ofReal (C*((v/Λ)^(a+2*b))⁻¹*Λ^3) *
          essInf (parabolicBoxMaximal (fun y => ‖f y‖ₑ)) (volume.restrict (physicalRectangle c v)) := by
  obtain ⟨C,hC,h⟩ := parabolicSchwartzConvolution_le_rect ψ a b
  refine ⟨C,hC,?_⟩
  intro v Λ hv hΛ c z hz f hf
  apply enorm_le_mul_essInf
  · exact measurableSet_Ico.prod measurableSet_Ico
  · exact ENNReal.ofReal_ne_zero_iff.mpr (by have : 0 < Λ := zero_lt_one.trans_le hΛ; positivity)
  · exact ENNReal.ofReal_ne_top
  · exact fun y hy => h hv hΛ hz hy hf

theorem planeConvolution_eq_parabolicSchwartzConvolution_zero (ψ : 𝓢(Plane,ℂ))
    (s : ℝ) (f : Plane → ℂ) (z : Plane) :
    planeConvolution (parabolicScaledKernel ψ s) f z = parabolicSchwartzConvolution 0 0 ψ s f z := by
  unfold planeConvolution parabolicSchwartzConvolution parabolicPartial
  simp [Nat.add_zero,iteratedFDeriv_zero_apply,mul_comm]

/-- Mollification and the two normalized first derivatives are bounded by the
    box maximal function averaged in the essential-infimum sense. -/
theorem parabolicMollifierBounds (ψ : 𝓢(Plane,ℂ)) (hψ : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v Λ : ℝ}, 0 < v → 1 ≤ Λ → ∀ {c z : Plane},
      z ∈ physicalRectangle c v → ∀ {f : Plane → ℂ}, Measurable f → LocallyIntegrable f volume →
      let U := essInf (parabolicBoxMaximal (fun y => ‖f y‖ₑ)) (volume.restrict (physicalRectangle c v))
      let P := planeConvolution (parabolicScaledKernel ψ (v/Λ)) f
      let P₀ := planeConvolution (parabolicScaledKernel parabolicLowPassBump (v/Λ)) f
      ‖P z‖ₑ ≤ ENNReal.ofReal (C*Λ^3)*U ∧
      ‖P₀ z‖ₑ ≤ ENNReal.ofReal (C*Λ^3)*U ∧
      ‖v • fderiv ℝ P z (1,0)‖ₑ ≤ ENNReal.ofReal (C*Λ^5)*U ∧
      ‖v^2 • fderiv ℝ P z (0,1)‖ₑ ≤ ENNReal.ofReal (C*Λ^5)*U := by
  obtain ⟨C,hC,h⟩ := parabolicSchwartzConvolution_essInf_bound ψ 0 0
  obtain ⟨C₀,hC₀,h₀⟩ := parabolicSchwartzConvolution_essInf_bound parabolicLowPassBump 0 0
  obtain ⟨Cx,hCx,hx⟩ := parabolicSchwartzConvolution_essInf_bound ψ 1 0
  obtain ⟨Cy,hCy,hy⟩ := parabolicSchwartzConvolution_essInf_bound ψ 0 1
  let A := C + C₀ + Cx + Cy
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro v Λ hv hΛ c z hz f hf hfi
  have hΛ' := zero_lt_one.trans_le hΛ
  let s := v/Λ
  have hs : 0 < s := div_pos hv hΛ'
  let U := essInf (parabolicBoxMaximal (fun y => ‖f y‖ₑ)) (volume.restrict (physicalRectangle c v))
  have h3 {C' : ℝ} (hC' : C' ≤ A) : ENNReal.ofReal (C'*Λ^3)*U ≤ ENNReal.ofReal (A*Λ^3)*U :=
    mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hC' (pow_nonneg hΛ'.le _))) _
  have hAxis := parabolicMollifier_fderiv_axis ψ hψ hs hfi z
  have h5 {C' : ℝ} (hC' : 0 ≤ C') (hCA : C' ≤ A) {a : ℕ} (ha : a ≤ 2) (G : ℂ)
      (hG : ‖G‖ₑ ≤ ENNReal.ofReal (C'*(s^a)⁻¹*Λ^3)*U) :
      ‖v^a • G‖ₑ ≤ ENNReal.ofReal (A*Λ^5)*U := by
    rw [← ofReal_norm,norm_smul,Real.norm_of_nonneg (pow_nonneg hv.le _),
      ENNReal.ofReal_mul (by positivity),ofReal_norm]
    refine (mul_le_mul_right hG _).trans ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    have he : v^a*(C'*(s^a)⁻¹*Λ^3) = C'*Λ^(a+3) := by
      dsimp [s]
      rw [div_pow,inv_div,pow_add]
      have hne : v^a ≠ 0 := pow_ne_zero _ hv.ne'
      field_simp
    rw [he]
    exact mul_le_mul hCA (pow_le_pow_right₀ hΛ (by omega)) (by positivity) (by dsimp [A]; positivity)
  refine ⟨?_,?_,?_,?_⟩
  · rw [planeConvolution_eq_parabolicSchwartzConvolution_zero]
    exact (by simpa only [Nat.mul_zero,Nat.add_zero,pow_zero,inv_one,mul_one] using h hv hΛ hz hf : _ ≤ ENNReal.ofReal (C*Λ^3)*U).trans (h3 (by dsimp [A]; linarith))
  · rw [planeConvolution_eq_parabolicSchwartzConvolution_zero]
    exact (by simpa only [Nat.mul_zero,Nat.add_zero,pow_zero,inv_one,mul_one] using h₀ hv hΛ hz hf : _ ≤ ENNReal.ofReal (C₀*Λ^3)*U).trans (h3 (by dsimp [A]; linarith))
  · rw [hAxis.1]
    simpa only [pow_one] using h5 hCx.le (by dsimp [A]; linarith) (by decide : (1:ℕ) ≤ 2) _
      (by simpa only [Nat.mul_zero,Nat.add_zero] using hx hv hΛ hz hf)
  · rw [hAxis.2]
    exact h5 hCy.le (by dsimp [A]; linarith) (by decide : (2:ℕ) ≤ 2) _
      (by simpa only [Nat.mul_one,Nat.zero_add] using hy hv hΛ hz hf)

private theorem parabolicDilation_sub (s : ℝ) (z w : Plane) :
    parabolicDilation s (z-w) = parabolicDilation s z-parabolicDilation s w :=
  (parabolicDilation s).map_sub z w

private theorem parabolicDilation_displacement (s r t : ℝ) :
    parabolicDilation s (annulusDisplacement r t) = annulusDisplacement (s*r) t := by
  apply Prod.ext <;> simp [annulusDisplacement,parabola] <;> ring

private theorem norm_annulusDisplacement_le {δ L t : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hL : 0 ≤ L) (ht : |t| ≤ L) :
    ‖annulusDisplacement δ t‖ ≤ δ * (1+L+L^2) := by
  have h₁ : |δ*t| ≤ δ*L := by
    rw [abs_mul,abs_of_nonneg hδ]
    exact mul_le_mul_of_nonneg_left ht hδ
  have h₂ : (δ*t)^2 ≤ δ*L^2 := by
    rw [mul_pow,← sq_abs t]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht 2) (sq_nonneg δ)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hδ (sub_nonneg.mpr hδ')]) (sq_nonneg L))
  change max ‖δ*t‖ ‖(δ*t)^2‖ ≤ _
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (δ*t)),max_le_iff]
  exact ⟨h₁.trans (by nlinarith [mul_nonneg hδ (sq_nonneg L)]),
    h₂.trans (by nlinarith [mul_nonneg hδ hL])⟩

private theorem exists_translatedMollifier_majorant (ψ : 𝓢(Plane,ℂ)) (hψ : HasCompactSupport ψ)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ Φ : Plane → ℝ, HasCompactSupport Φ ∧ ContDiff ℝ (⊤ : ℕ∞) Φ ∧ (∀ u, 0 ≤ Φ u) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 → ∀ {t : ℝ}, |t| ≤ L → ∀ u : Plane,
      ‖ψ (u-annulusDisplacement δ t)-ψ u‖ ≤ C*δ*Φ u := by
  let D : ℝ := 1+L+L^2
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨R,hR⟩ := hψ.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  let S := max 1 R
  have hS : 0 < S := zero_lt_one.trans_le (le_max_left ..)
  let B : ContDiffBump (0 : Plane) := ⟨S+D,S+D+1,by positivity,by linarith⟩
  let A := 1 + SchwartzMap.seminorm ℝ 0 1 ψ
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨B,B.hasCompactSupport,B.contDiff,fun _ => B.nonneg,A*D,mul_pos hA hD,?_⟩
  intro δ hδ hδ' t ht u
  let d := annulusDisplacement δ t
  have hd : ‖d‖ ≤ δ*D := norm_annulusDisplacement_le hδ hδ' hL ht
  by_cases hu : ‖u‖ ≤ S+D
  · have huB : B u = 1 := B.one_of_mem_closedBall (by simpa [B,Metric.mem_closedBall,dist_zero_right] using hu)
    rw [huB,mul_one]
    have hM : ‖ψ (u-d)-ψ u‖ ≤ A*‖(u-d)-u‖ := by
      apply Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ) (𝕜 := ℝ) (C := A)
      · exact fun z _ => (ψ.smooth 1).differentiable one_ne_zero z
      · intro z _
        rw [← norm_iteratedFDeriv_one ψ]
        exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ ψ 1 z).trans (by dsimp [A]; linarith)
      · exact convex_univ
      · trivial
      · trivial
    rw [show (u-d)-u = -d by abel,norm_neg] at hM
    calc
      _ ≤ A*(δ*D) := hM.trans (mul_le_mul_of_nonneg_left hd hA.le)
      _ = _ := by ring
  · have hdz : ‖d‖ ≤ D := hd.trans (by nlinarith)
    have hzero {w : Plane} (hw : S < ‖w‖) : ψ w = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      exact (not_lt_of_ge ((hR w hmem).trans (le_max_right _ _))) hw
    have hU : S < ‖u‖ := by linarith [lt_of_not_ge hu]
    have hUd : S < ‖u-d‖ := by
      have h := norm_add_le (u-d) d
      rw [sub_add_cancel] at h
      linarith [lt_of_not_ge hu]
    rw [hzero hU,hzero hUd,sub_self,norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hA.le hD.le) hδ) B.nonneg

/-- The translated spatial mollifier gains a factor r/s and is dominated
    by a fixed smooth compactly supported positive convolution. -/
theorem parabolicMollifier_translate_le (ψ : 𝓢(Plane,ℂ)) (hψ : HasCompactSupport ψ)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ Φ : Plane → ℝ, HasCompactSupport Φ ∧ ContDiff ℝ (⊤ : ℕ∞) Φ ∧ (∀ u, 0 ≤ Φ u) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ {r s : ℝ}, 0 < r → r ≤ s → ∀ {t : ℝ}, |t| ≤ L →
      ∀ {f : Plane → ℂ}, LocallyIntegrable f volume → ∀ z : Plane,
        ‖planeConvolution (parabolicScaledKernel ψ s) f (z-annulusDisplacement r t) -
          planeConvolution (parabolicScaledKernel ψ s) f z‖ₑ ≤
          ENNReal.ofReal (C*(r/s)) *
            ∫⁻ y : Plane, ENNReal.ofReal (s⁻¹^3 * Φ (parabolicDilation s⁻¹ (z-y))) * ‖f y‖ₑ := by
  obtain ⟨Φ,hΦ,hΦs,hΦ₀,C,hC,h⟩ := exists_translatedMollifier_majorant ψ hψ hL
  refine ⟨Φ,hΦ,hΦs,hΦ₀,C,hC,?_⟩
  intro r s hr hrs t ht f hf z
  have hs := hr.trans_le hrs
  let K := parabolicScaledKernel ψ s
  let d := annulusDisplacement r t
  let δ := r/s
  have hδ : 0 ≤ δ := (div_pos hr hs).le
  have hδ' : δ ≤ 1 := (div_le_iff₀ hs).mpr (by simpa using hrs)
  have hK := parabolicKernel_compact ψ hψ hs
  have hKi (w : Plane) : Integrable (fun y : Plane => f y * K (w-y)) :=
    hK.convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ) hf
      (parabolicKernel_contDiff ψ s).continuous w
  change ‖(∫ y : Plane, f y*K ((z-d)-y)) - ∫ y : Plane, f y*K (z-y)‖ₑ ≤ _
  rw [← integral_sub (hKi (z-d)) (hKi z)]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hscalar : 0 ≤ C*δ := mul_nonneg hC.le hδ
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  let u := parabolicDilation s⁻¹ (z-y)
  have hdiff : parabolicDilation s⁻¹ ((z-d)-y) = u-annulusDisplacement δ t := by
    rw [show (z-d)-y = (z-y)-d by abel,parabolicDilation_sub]
    unfold d δ u
    rw [parabolicDilation_displacement,inv_mul_eq_div]
  have hker : ‖K ((z-d)-y)-K (z-y)‖ ≤ s⁻¹^3*(C*δ*Φ u) := by
    change ‖s⁻¹^3 • ψ (parabolicDilation s⁻¹ ((z-d)-y)) -
      s⁻¹^3 • ψ (parabolicDilation s⁻¹ (z-y))‖ ≤ _
    rw [hdiff,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (h hδ hδ' ht u) (by positivity)
  rw [← mul_sub,enorm_mul,← ofReal_norm (K _ - K _)]
  change ‖f y‖ₑ * ENNReal.ofReal ‖K ((z-d)-y)-K (z-y)‖ ≤
    ENNReal.ofReal (C*δ) * (ENNReal.ofReal (s⁻¹^3*Φ u) * ‖f y‖ₑ)
  calc
    _ ≤ ‖f y‖ₑ * ENNReal.ofReal (s⁻¹^3*(C*δ*Φ u)) :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal hker) _
    _ = _ := by
      rw [show s⁻¹^3*(C*δ*Φ u) = (C*δ)*(s⁻¹^3*Φ u) by ring,ENNReal.ofReal_mul hscalar]
      ac_rfl

/-- The nth Fourier mode of a compact annular amplitude of period T. -/
noncomputable def annularMode (k : ℝ → ℂ) (T : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  k t * quadraticCharacter ((n:ℝ)*t/T)

/-- The multiplier of convolution by an annular Fourier mode along the parabola. -/
noncomputable def annularModeSymbol (k : ℝ → ℂ) (T r : ℝ) (n : ℤ) (ξ : Plane) : ℂ :=
  ∫ t : ℝ, annularMode k T n t * quadraticCharacter (-planePairing ξ (annulusDisplacement r t))

theorem annularModeSymbol_decay (k : ℝ → ℂ) (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k)
    {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 0 < r → ∀ (n : ℤ) (ξ : Plane),
      ‖annularModeSymbol k T r n ξ‖ ≤
        C*(1+|(n:ℝ)|)^2 / Real.sqrt (1+r*parabolicSize ξ) := by
  obtain ⟨R,hR,hzero⟩ := exists_curve_support_radius hkc
  have hR₁ : 1 ≤ R := by linarith
  have hcompact := isCompact_Icc (a := -R) (b := R)
  obtain ⟨M,hM⟩ := hcompact.exists_bound_of_continuousOn hk.continuous.continuousOn
  obtain ⟨N,hN⟩ := hcompact.exists_bound_of_continuousOn (hk.continuous_deriv (by norm_num)).continuousOn
  let A := 1 + |M|
  let B := 1 + |N|
  let C₀ := 16*(1+R)*(A+2*R*B)
  let D := 2+T⁻¹
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hD : 2 ≤ D := le_add_of_nonneg_right (inv_nonneg.mpr hT.le)
  refine ⟨C₀*D,by positivity,?_⟩
  intro r hr n ξ
  let c := -r^2*ξ.2
  let l := (n:ℝ)/T-r*ξ.1
  let H := max |c| |l|
  let w := r*parabolicSize ξ
  let x := |(n:ℝ)|
  have hH : 0 ≤ H := (abs_nonneg c).trans (le_max_left ..)
  have hw : 0 ≤ w := mul_nonneg hr.le (parabolicSize_nonneg _)
  have hx : 0 ≤ x := abs_nonneg _
  have hphase (t : ℝ) : (n:ℝ)*t/T + (-planePairing ξ (annulusDisplacement r t)) =
      c*t^2+l*t+0 := by
    unfold c l planePairing annulusDisplacement parabola
    ring
  have hOsc : ‖annularModeSymbol k T r n ξ‖ ≤ C₀ / Real.sqrt (1+H) := by
    unfold annularModeSymbol annularMode
    simp_rw [mul_assoc,← quadraticCharacter_add,hphase]
    have ho := quadraticCompactOscillation_line hR₁ c l 0 hk hzero
      (M := A) (N := B) (fun t ht => (hM t ht).trans (by dsimp [A]; linarith [le_abs_self M]))
      (fun t ht => (hN t ht).trans (by dsimp [B]; linarith [le_abs_self N]))
    simpa only [C₀,H,div_mul_eq_mul_div] using ho
  have hW : w ≤ 1+H+x/T := by
    have hwD : w = parabolicSize (parabolicDilation r ξ) := (parabolicSize_dilation hr.le ξ).symm
    rw [hwD,parabolicSize_le_iff (by positivity : 0 ≤ 1+H+x/T)]
    constructor
    · change |r*ξ.1| ≤ _
      rw [show r*ξ.1 = (n:ℝ)/T-l by unfold l; ring]
      have hl := abs_sub ((n:ℝ)/T) l
      rw [abs_div,abs_of_pos hT] at hl
      linarith [hl,le_max_right |c| |l|]
    · change |r^2*ξ.2| ≤ _
      have hc : |r^2*ξ.2| ≤ H := by
        have h := le_max_left |c| |l|
        simpa only [H,c,neg_mul,abs_neg] using h
      have hnon : 0 ≤ x/T := div_nonneg hx hT.le
      nlinarith [sq_nonneg (H+x/T)]
  have hDW : 1+w ≤ D*(1+x)*(1+H) := by
    have hD₀ := (by linarith : 0 ≤ D)
    have hX : 2+H+x/T ≤ (2+T⁻¹)*(1+x)*(1+H) := by
      rw [div_eq_mul_inv]
      nlinarith [mul_nonneg (inv_nonneg.mpr hT.le) hH,
        mul_nonneg hx hH,mul_nonneg (mul_nonneg (inv_nonneg.mpr hT.le) hx) hH,
        inv_nonneg.mpr hT.le]
    have hD' : D = 2+T⁻¹ := rfl
    rw [hD']
    linarith
  have hDsq : D*(1+x) ≤ (D*(1+x)^2)^2 := by
    have hDx : 1 ≤ D*(1+x) := by nlinarith [mul_nonneg (show 0 ≤ D by linarith) hx]
    have hle : D*(1+x) ≤ D*(1+x)^2 := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      nlinarith [sq_nonneg x]
    have hY : 1 ≤ D*(1+x)^2 := hDx.trans hle
    have hY₀ : 0 ≤ D*(1+x)^2 := zero_le_one.trans hY
    exact hle.trans (by nlinarith [mul_nonneg hY₀ (sub_nonneg.mpr hY)])
  have hS : Real.sqrt (1+w) ≤ D*(1+x)^2 * Real.sqrt (1+H) := by
    have hs : 1+w ≤ (D*(1+x)^2)^2*(1+H) :=
      hDW.trans (mul_le_mul_of_nonneg_right hDsq (by positivity))
    have h := Real.sqrt_le_sqrt hs
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)] at h
    exact h
  refine hOsc.trans ?_
  have h₁ : 0 < Real.sqrt (1+H) := Real.sqrt_pos.mpr (by positivity)
  have h₂ : 0 < Real.sqrt (1+w) := Real.sqrt_pos.mpr (by positivity)
  apply (div_le_div_iff₀ h₁ h₂).mpr
  calc
    C₀*Real.sqrt (1+w) ≤ C₀*(D*(1+x)^2 * Real.sqrt (1+H)) :=
      mul_le_mul_of_nonneg_left hS hC₀.le
    _ = _ := by ring

theorem norm_integral_character_sub_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {g : X → ℂ} (hg : Integrable g μ) {q : X → ℝ}
    {D : ℝ} (hq : ∀ x, g x ≠ 0 → |q x| ≤ D) :
    ‖∫ x, g x * (quadraticCharacter (q x) - 1) ∂μ‖ ≤ (2*Real.pi*D) * (∫ x, ‖g x‖ ∂μ) := by
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hg.norm.const_mul _)
  filter_upwards with x
  by_cases hx : g x = 0
  · simp [hx]
  have he := norm_quadraticCharacter_sub_le (q x) 0
  have h0 : quadraticCharacter 0 = 1 := by simp [quadraticCharacter]
  rw [h0,sub_zero] at he
  have hb : ‖quadraticCharacter (q x) - 1‖ ≤ 2*Real.pi*D :=
    he.trans (mul_le_mul_of_nonneg_left (hq x hx) (by positivity [Real.pi_pos]))
  rw [norm_mul,mul_comm (2*Real.pi*D)]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

theorem integral_character_sub {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℂ} (hg : Integrable g μ) {q : X → ℝ} (hq : Measurable q) :
    (∫ x, g x * quadraticCharacter (q x) ∂μ) - (∫ x, g x ∂μ) =
      ∫ x, g x * (quadraticCharacter (q x)-1) ∂μ := by
  have hχ : Continuous quadraticCharacter := by unfold quadraticCharacter; fun_prop
  have hI : Integrable (fun x => g x * quadraticCharacter (q x)) μ := by
    refine hg.norm.mono' (hg.aestronglyMeasurable.mul (hχ.measurable.comp hq).aestronglyMeasurable) ?_
    filter_upwards with x
    simp [norm_quadraticCharacter]
  rw [← integral_sub hI hg]
  apply integral_congr_ae
  filter_upwards with x
  ring

private theorem abs_phase_at_small_frequency {z ξ : Plane} {R : ℝ}
    (hz₁ : |z.1| ≤ R) (hz₂ : |z.2| ≤ R^2)
    (hξ : parabolicSize ξ ≤ 1) :
    |planePairing ξ z| ≤ (R+R^2)*parabolicSize ξ := by
  let w := parabolicSize ξ
  have hw : 0 ≤ w := parabolicSize_nonneg _
  obtain ⟨h₁,h₂⟩ := (parabolicSize_le_iff hw).mp (le_refl w)
  have hw₂ : w^2 ≤ w := by nlinarith [mul_nonneg hw (sub_nonneg.mpr hξ)]
  calc
    _ ≤ |ξ.1*z.1|+|ξ.2*z.2| := abs_add_le _ _
    _ ≤ w*R+w*R^2 := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul h₁ hz₁ (abs_nonneg _) hw)
        (mul_le_mul (h₂.trans hw₂) hz₂ (abs_nonneg _) hw)
    _ = _ := by ring

/-- Cancellation for the unmodulated mean-zero shell at low frequencies. -/
theorem annularModeSymbol_zeroMode_small (k : ℝ → ℂ) (hki : Integrable k)
    (hkc : HasCompactSupport k) (hzero : (∫ t : ℝ, k t) = 0) (T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 0 < r → ∀ ξ : Plane, r*parabolicSize ξ ≤ 1 →
      ‖annularModeSymbol k T r 0 ξ‖ ≤ C*(r*parabolicSize ξ) := by
  obtain ⟨R,hR,hRzero⟩ := exists_curve_support_radius hkc
  let C := 1 + (2*Real.pi*(R+R^2))*(∫ t : ℝ, ‖k t‖)
  have hI : 0 ≤ ∫ t : ℝ, ‖k t‖ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨C,by dsimp [C]; positivity [Real.pi_pos],?_⟩
  intro r hr ξ hξ
  let η := parabolicDilation r ξ
  let w := r*parabolicSize ξ
  have heta : parabolicSize η = w := parabolicSize_dilation hr.le ξ
  have hphase (t : ℝ) : planePairing ξ (annulusDisplacement r t) = planePairing η (parabola t) := by
    unfold η annulusDisplacement parabola planePairing
    simp only [parabolicDilation_apply]
    ring
  have hm : Measurable (fun t : ℝ => -planePairing η (parabola t)) := by unfold planePairing parabola; fun_prop
  have h := integral_character_sub hki hm
  rw [hzero,sub_zero] at h
  unfold annularModeSymbol annularMode
  have h0 : quadraticCharacter 0 = 1 := by simp [quadraticCharacter]
  simp only [Int.cast_zero,zero_mul,zero_div,h0,mul_one]
  change ‖∫ t : ℝ, k t * quadraticCharacter (-planePairing ξ (annulusDisplacement r t))‖ ≤ _
  simp_rw [hphase]
  rw [h]
  have hB : ∀ t : ℝ, k t ≠ 0 → |-planePairing η (parabola t)| ≤ (R+R^2)*w := by
    intro t ht
    have hmem : t ∈ Icc (-R) R := not_not.mp (mt (hRzero t) ht)
    have h₁ := abs_le.mpr hmem
    have h₂ : |(parabola t).2| ≤ R^2 := by
      change |t^2| ≤ _
      rw [abs_of_nonneg (sq_nonneg _),← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg _) h₁ _
    rw [abs_neg,← heta]
    exact abs_phase_at_small_frequency h₁ h₂ (heta.trans_le hξ)
  refine (norm_integral_character_sub_le hki hB).trans ?_
  unfold C
  nlinarith [show 0 ≤ w by unfold w; exact mul_nonneg hr.le (parabolicSize_nonneg _)]

/-- The Fourier symbol of a unit-mass spatial mollifier differs from one
    by at most a constant times the minimum of unit size and frequency size. -/
theorem spatialMollifierSymbol_sub_le (ψ : 𝓢(Plane,ℂ)) (hψ : HasCompactSupport ψ)
    (hψ₁ : (∫ z : Plane, ψ z) = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : Plane, ‖1-planeFourier ψ ξ‖ ≤ C*min 1 (parabolicSize ξ) := by
  obtain ⟨R₀,hR₀⟩ := hψ.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  let R := max 1 R₀
  let M := ∫ z : Plane, ‖ψ z‖
  have hR : 1 ≤ R := le_max_left ..
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  let C := 1 + 2*M + (2*Real.pi*(R+R^2))*M
  refine ⟨C,by dsimp [C]; positivity [Real.pi_pos],?_⟩
  intro ξ
  let w := parabolicSize ξ
  have hw : 0 ≤ w := parabolicSize_nonneg _
  have hm : Measurable (fun z : Plane => -planePairing ξ z) := by unfold planePairing; fun_prop
  rw [norm_sub_rev,← hψ₁,planeFourier,integral_character_sub ψ.integrable hm]
  by_cases hsmall : w ≤ 1
  · rw [min_eq_right hsmall]
    have hB (z : Plane) (hz : ψ z ≠ 0) : |-planePairing ξ z| ≤ (R+R^2)*w := by
      have hmem := subset_tsupport _ (Function.mem_support.mpr hz)
      have hn : ‖z‖ ≤ R := (hR₀ z hmem).trans (le_max_right ..)
      obtain ⟨h₁,h₂⟩ := norm_prod_le_iff.mp hn
      rw [abs_neg]
      exact abs_phase_at_small_frequency (by simpa only [Real.norm_eq_abs] using h₁)
        ((by simpa only [Real.norm_eq_abs] using h₂ : |z.2| ≤ R).trans (by nlinarith)) hsmall
    refine (norm_integral_character_sub_le ψ.integrable hB).trans ?_
    change 2*Real.pi*((R+R^2)*w)*M ≤ C*w
    unfold C
    nlinarith [mul_nonneg hM hw]
  · rw [min_eq_left (le_of_not_ge hsmall),mul_one]
    have he : ‖∫ z : Plane, ψ z * (quadraticCharacter (-planePairing ξ z)-1)‖ ≤ 2*M := by
      rw [← integral_const_mul]
      apply norm_integral_le_of_norm_le (ψ.integrable.norm.const_mul 2)
      filter_upwards with z
      rw [norm_mul,mul_comm (2:ℝ)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (norm_sub_le _ _).trans_eq (by rw [norm_quadraticCharacter,norm_one]; norm_num)
    exact he.trans (by dsimp [C]; nlinarith [show 0 ≤ 2*Real.pi*(R+R^2)*M by positivity [Real.pi_pos]])

private theorem star_quadraticCharacter (x : ℝ) : star (quadraticCharacter x) = quadraticCharacter (-x) := by
  unfold quadraticCharacter
  change starRingEnd ℂ (Complex.exp _) = _
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  congr 2
  push_cast
  ring

theorem annularMode_measurable {k : ℝ → ℂ} (hk : Measurable k) (T : ℝ) (n : ℤ) :
    Measurable (annularMode k T n) := by
  unfold annularMode quadraticCharacter
  fun_prop

theorem integrable_annularMode {k : ℝ → ℂ} (hk : Measurable k) (hki : Integrable k) (T : ℝ) (n : ℤ) :
    Integrable (annularMode k T n) := by
  refine hki.norm.mono' (annularMode_measurable hk T n).aestronglyMeasurable ?_
  filter_upwards with t
  simp [annularMode,norm_quadraticCharacter]

private theorem integrable_star_annularMode {k : ℝ → ℂ} (hk : Measurable k) (hki : Integrable k)
    (T : ℝ) (n : ℤ) : Integrable (fun t => star (annularMode k T n t)) := by
  refine (integrable_annularMode hk hki T n).norm.mono'
    (continuous_star.measurable.comp (annularMode_measurable hk T n)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun _ => norm_star _ |>.le

/-- The constant-coefficient curve adjoint at the nth mode. -/
noncomputable def annularModeAdjoint (k : ℝ → ℂ) (T r : ℝ) (n : ℤ) (f : Plane → ℂ) (z : Plane) : ℂ :=
  ∫ t : ℝ, star (annularMode k T n t) * f (z+annulusDisplacement r t)

theorem measurable_annularModeAdjoint {k : ℝ → ℂ} (hk : Measurable k) (T r : ℝ) (n : ℤ)
    {f : Plane → ℂ} (hf : Measurable f) : Measurable (annularModeAdjoint k T r n f) := by
  have h : Measurable (fun p : Plane × ℝ => star (annularMode k T n p.2) * f (p.1+annulusDisplacement r p.2)) :=
    (continuous_star.measurable.comp ((annularMode_measurable hk T n).comp measurable_snd)).mul
      (hf.comp (measurable_fst.add ((continuous_annulusDisplacement r).measurable.comp measurable_snd)))
  exact h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ)) |>.measurable

theorem integrable_annularModeAdjoint {k : ℝ → ℂ} (hk : Measurable k) (hki : Integrable k)
    (T r : ℝ) (n : ℤ) {f : Plane → ℂ} (hf : Integrable f) :
    Integrable (annularModeAdjoint k T r n f) := by
  have h := integrable_weightedTranslate_joint (m := volume) (integrable_star_annularMode hk hki T n)
    (ϕ := fun t => -annulusDisplacement r t) (continuous_annulusDisplacement r).measurable.neg hf
  change Integrable (fun z : Plane => ∫ t : ℝ, star (annularMode k T n t) * f (z+annulusDisplacement r t))
  simpa only [sub_neg_eq_add] using h.integral_prod_right

theorem planeFourier_annularModeAdjoint {k : ℝ → ℂ} (hk : Measurable k) (hki : Integrable k)
    (T r : ℝ) (n : ℤ) {f : Plane → ℂ} (hf : Integrable f) (ξ : Plane) :
    planeFourier (annularModeAdjoint k T r n f) ξ =
      star (annularModeSymbol k T r n ξ) * planeFourier f ξ := by
  have h := planeFourier_weightedTranslate (m := volume) (integrable_star_annularMode hk hki T n)
    (ϕ := fun t => -annulusDisplacement r t) (continuous_annulusDisplacement r).measurable.neg hf ξ
  simp only [sub_neg_eq_add] at h
  unfold annularModeAdjoint
  rw [h]
  unfold annularModeSymbol
  have hs : (∫ t : ℝ, star (annularMode k T n t * quadraticCharacter (-planePairing ξ (annulusDisplacement r t)))) =
      star (∫ t : ℝ, annularMode k T n t * quadraticCharacter (-planePairing ξ (annulusDisplacement r t))) :=
    integral_conj
  rw [← hs]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [star_mul,star_quadraticCharacter,neg_neg]
  have he : planePairing ξ (-annulusDisplacement r t) = -planePairing ξ (annulusDisplacement r t) := by
    unfold planePairing
    simp
    ring
  rw [he,neg_neg]
  ring

theorem annularModeAdjoint_eLpNorm_le {k : ℝ → ℂ} (hk : Measurable k) (hki : Integrable k)
    (T r : ℝ) (n : ℤ) {f : Plane → ℂ} (hf : Measurable f) (hf₂ : MemLp f 2 volume) :
    (∀ᵐ z : Plane ∂volume, Integrable (fun t : ℝ => star (annularMode k T n t) * f (z+annulusDisplacement r t))) ∧
    eLpNorm (annularModeAdjoint k T r n f) 2 volume ≤
      (∫⁻ t : ℝ, ‖k t‖ₑ)*eLpNorm f 2 volume := by
  have h := weightedTranslate_Lp (m := volume) (g := fun t => star (annularMode k T n t))
    (continuous_star.measurable.comp (annularMode_measurable hk T n)) (integrable_star_annularMode hk hki T n)
    (ϕ := fun t => -annulusDisplacement r t) (continuous_annulusDisplacement r).measurable.neg
    hf (by norm_num : (1:ℝ)<2) (by simpa using hf₂)
  have hn (t : ℝ) : ‖star (annularMode k T n t)‖ₑ = ‖k t‖ₑ := by
    simp [← ofReal_norm,annularMode,norm_quadraticCharacter]
  refine ⟨?_,?_⟩
  · simpa only [sub_neg_eq_add] using h.1
  · change eLpNorm (fun z : Plane => ∫ t : ℝ, star (annularMode k T n t) * f (z+annulusDisplacement r t))
      2 volume ≤ _
    simpa only [sub_neg_eq_add,hn,ENNReal.ofReal_ofNat] using h.2

private theorem min_div_sqrt_le {w A : ℝ} (hw : 0 ≤ w) (hA : 0 < A) :
    min 1 (w/A) / Real.sqrt (1+w) ≤ (Real.sqrt A)⁻¹ := by
  have hA' := Real.sqrt_pos.mpr hA
  have hW := Real.sqrt_pos.mpr (by positivity : 0 < 1+w)
  rw [← one_div]
  apply (div_le_div_iff₀ hW hA').mpr
  rw [one_mul]
  by_cases h : w ≤ A
  · rw [min_eq_right ((div_le_one₀ hA).2 h),div_mul_eq_mul_div]
    apply (div_le_iff₀ hA).mpr
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt hA.le,Real.sq_sqrt (by positivity)]
    have h' : w^2 ≤ A*(1+w) := by nlinarith [mul_nonneg hw (sub_nonneg.mpr h)]
    have ht := mul_le_mul_of_nonneg_right h' hA.le
    nlinarith only [ht]
  · rw [min_eq_left ((le_div_iff₀ hA).2 (by linarith)),one_mul]
    exact Real.sqrt_le_sqrt (by linarith)

theorem annularHighPassSymbol_le (k : ℝ → ℂ) (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k)
    {T : ℝ} (hT : 0 < T) (ψ : 𝓢(Plane,ℂ)) (hψ : HasCompactSupport ψ)
    (hψ₁ : (∫ z : Plane, ψ z) = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r A : ℝ}, 0 < r → 0 < A → ∀ (n : ℤ) (ξ : Plane),
      ‖(1-planeFourier ψ (parabolicDilation (r/A) ξ))*star (annularModeSymbol k T r n ξ)‖ ≤
        C*(1+|(n:ℝ)|)^2*(Real.sqrt A)⁻¹ := by
  obtain ⟨C,hC,h⟩ := annularModeSymbol_decay k hk hkc hT
  obtain ⟨D,hD,h'⟩ := spatialMollifierSymbol_sub_le ψ hψ hψ₁
  refine ⟨C*D,by positivity,?_⟩
  intro r A hr hA n ξ
  let w := r*parabolicSize ξ
  have hw : 0 ≤ w := mul_nonneg hr.le (parabolicSize_nonneg _)
  have he : parabolicSize (parabolicDilation (r/A) ξ) = w/A := by
    rw [parabolicSize_dilation (div_nonneg hr.le hA.le)]
    unfold w
    ring
  rw [norm_mul,norm_star]
  rw [show C*D*(1+|(n:ℝ)|)^2*(Real.sqrt A)⁻¹ =
    (C*D*(1+|(n:ℝ)|)^2)/Real.sqrt A by rw [div_eq_mul_inv]]
  calc
    _ ≤ (D*min 1 (w/A))*(C*(1+|(n:ℝ)|)^2/Real.sqrt (1+w)) :=
      mul_le_mul (he ▸ h' (parabolicDilation (r/A) ξ)) (h hr n ξ) (norm_nonneg _) (by positivity)
    _ = C*D*(1+|(n:ℝ)|)^2*(min 1 (w/A)/Real.sqrt (1+w)) := by ring
    _ ≤ _ := by
      rw [div_eq_mul_inv (C*D*(1+|(n:ℝ)|)^2)]
      exact mul_le_mul_of_nonneg_left (min_div_sqrt_le hw hA) (by positivity)

theorem eLpNorm_two_le_of_integrable_dense {T : (Plane → ℂ) → Plane → ℂ}
    {C B : ℝ≥0∞} (hC : C < ⊤) (hB : B < ⊤)
    (hsub : ∀ {f g : Plane → ℂ}, Measurable f → Measurable g → MemLp f 2 volume → MemLp g 2 volume →
      T (f-g) =ᵐ[volume] T f - T g)
    (hcrude : ∀ {f : Plane → ℂ}, Measurable f → MemLp f 2 volume →
      eLpNorm (T f) 2 volume ≤ B*eLpNorm f 2 volume)
    (hsharp : ∀ {f : Plane → ℂ}, Measurable f → MemLp f 2 volume → Integrable f →
      eLpNorm (T f) 2 volume ≤ C*eLpNorm f 2 volume)
    {f : Plane → ℂ} (hf : Measurable f) (hf₂ : MemLp f 2 volume) :
    eLpNorm (T f) 2 volume ≤ C*eLpNorm f 2 volume := by
  apply ENNReal.le_of_forall_pos_le_add
  intro δ hδ _
  let D := 1+C+B
  have hD : D < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨by simp,hC⟩,hB⟩
  have hD₀ : D ≠ 0 := by unfold D; simp
  have hδ₀ : (δ:ℝ≥0∞) ≠ 0 := by simpa using hδ.ne'
  have hε : (δ:ℝ≥0∞)/D ≠ 0 := (ENNReal.div_pos hδ₀ hD.ne).ne'
  obtain ⟨g,hgc,hfg,hg,hg₂⟩ := hf₂.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε
  have hI := hg.integrable_of_hasCompactSupport hgc (μ := volume)
  have h₂ : (1:ℝ≥0∞) ≤ 2 := by norm_num
  have hgN : eLpNorm g 2 volume ≤ eLpNorm f 2 volume + eLpNorm (f-g) 2 volume := by
    have he : g = f + -(f-g) := by abel
    conv_lhs => rw [he]
    simpa only [eLpNorm_neg] using eLpNorm_add_le (μ := volume) (f := f) (g := -(f-g)) h₂
  have hE : T f =ᵐ[volume] T g + T (f-g) := by
    filter_upwards [hsub hf hg.measurable hf₂ hg₂] with z hz
    change T (f-g) z = T f z-T g z at hz
    change T f z = T g z + T (f-g) z
    rw [hz]
    abel
  rw [eLpNorm_congr_ae hE]
  calc
    _ ≤ eLpNorm (T g) 2 volume + eLpNorm (T (f-g)) 2 volume := eLpNorm_add_le h₂
    _ ≤ C*(eLpNorm f 2 volume + eLpNorm (f-g) 2 volume) + B*eLpNorm (f-g) 2 volume :=
      add_le_add ((hsharp hg.measurable hg₂ hI).trans (mul_le_mul_right hgN _))
        (hcrude (hf.sub hg.measurable) (hf₂.sub hg₂))
    _ = C*eLpNorm f 2 volume+(C+B)*eLpNorm (f-g) 2 volume := by ring
    _ ≤ C*eLpNorm f 2 volume + δ := by
      refine add_le_add (le_refl _) ?_
      have hCD : C+B ≤ D := by unfold D; rw [add_assoc]; exact le_add_self
      refine (mul_le_mul' hCD hfg).trans_eq ?_
      rw [mul_comm,ENNReal.div_mul_cancel hD₀ hD.ne]

theorem planeConvolution_sub_input_l2 {K f g : Plane → ℂ} (hK : Integrable K)
    {B : ℝ} (hB : ∀ z, ‖K z‖ ≤ B) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    planeConvolution K (f-g) = planeConvolution K f - planeConvolution K g := by
  funext z
  have hfi := planeConvolution_slice_integrable_Lp hK hB Real.HolderConjugate.two_two
    (by simpa using hf) z
  have hgi := planeConvolution_slice_integrable_Lp hK hB Real.HolderConjugate.two_two
    (by simpa using hg) z
  simp only [planeConvolution,Pi.sub_apply,sub_mul,integral_sub hfi hgi]

/-- The high-pass part of an annular mode's adjoint after spatial smoothing. -/
noncomputable def annularModeHighPass (ψ : 𝓢(Plane,ℂ)) (k : ℝ → ℂ)
    (T r A : ℝ) (n : ℤ) (f : Plane → ℂ) : Plane → ℂ :=
  let G := annularModeAdjoint k T r n f
  G - planeConvolution (parabolicScaledKernel ψ (r/A)) G

/-- Uniform L² tail estimate for the adjoint of a single annular Fourier mode. -/
theorem annularMultiplierTail (k : ℝ → ℂ) (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k)
    {T : ℝ} (hT : 0 < T) (ψ : 𝓢(Plane,ℂ)) (hψ : HasCompactSupport ψ)
    (hψ₁ : (∫ z : Plane, ψ z) = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r A : ℝ}, 0 < r → 0 < A → ∀ (n : ℤ) {f : Plane → ℂ},
      Measurable f → MemLp f 2 volume →
      eLpNorm (annularModeHighPass ψ k T r A n f) 2 volume ≤
        ENNReal.ofReal (C*(1+|(n:ℝ)|)^2*(Real.sqrt A)⁻¹)*eLpNorm f 2 volume := by
  obtain ⟨C,hC,hSym⟩ := annularHighPassSymbol_le k hk hkc hT ψ hψ hψ₁
  refine ⟨C,hC,?_⟩
  intro r A hr hA n f hf hf₂
  let s := r/A
  let K := parabolicScaledKernel ψ s
  let D (u : Plane → ℂ) := annularModeAdjoint k T r n u
  let Q (u : Plane → ℂ) := D u - planeConvolution K (D u)
  let M : ℝ := ∫ y : Plane, ‖K y‖
  let L := ∫⁻ t : ℝ, ‖k t‖ₑ
  let B₀ := (1+ENNReal.ofReal M)*L
  let C₀ := C*(1+|(n:ℝ)|)^2*(Real.sqrt A)⁻¹
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hki : Integrable k := hk.continuous.integrable_of_hasCompactSupport hkc
  have hL : L < ⊤ := hki.hasFiniteIntegral
  have hB₀ : B₀ < ⊤ := ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨by simp,ENNReal.ofReal_lt_top⟩) hL
  have hs : 0 < s := div_pos hr hA
  have hKi : Integrable K := integrable_parabolicScaledKernel ψ hs
  have hKm : Measurable K := (parabolicKernel_contDiff ψ s).continuous.measurable
  have hKb := norm_parabolicScaledKernel_le ψ hs
  have hKf (ξ : Plane) : ‖planeFourier K ξ‖ ≤ M := by
    unfold planeFourier M
    apply norm_integral_le_of_norm_le hKi.norm
    filter_upwards with y
    simp [norm_quadraticCharacter]
  have hDmeas {u : Plane → ℂ} (hu : Measurable u) : Measurable (D u) :=
    measurable_annularModeAdjoint hk.continuous.measurable T r n hu
  have hDnorm {u : Plane → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 volume) :
      eLpNorm (D u) 2 volume ≤ L*eLpNorm u 2 volume :=
    (annularModeAdjoint_eLpNorm_le hk.continuous.measurable hki T r n hu hu₂).2
  have hDmem {u : Plane → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 volume) : MemLp (D u) 2 volume :=
    (hDnorm hu hu₂).trans_lt (ENNReal.mul_lt_top hL hu₂.eLpNorm_lt_top)
  have hPnorm {u : Plane → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 volume) :
      eLpNorm (planeConvolution K (D u)) 2 volume ≤ ENNReal.ofReal M*eLpNorm (D u) 2 volume :=
    planeConvolution_eLpNorm_two_le hKm hKi hKb hM hKf (hDmeas hu) (hDmem hu hu₂)
  have hcrude {u : Plane → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 volume) :
      eLpNorm (Q u) 2 volume ≤ B₀*eLpNorm u 2 volume := by
    unfold Q B₀
    calc
      _ ≤ eLpNorm (D u) 2 volume + eLpNorm (planeConvolution K (D u)) 2 volume := by
        simpa only [sub_eq_add_neg,eLpNorm_neg] using
          eLpNorm_add_le (μ := volume) (f := D u) (g := -planeConvolution K (D u)) (by norm_num)
      _ ≤ L*eLpNorm u 2 volume + ENNReal.ofReal M*(L*eLpNorm u 2 volume) :=
        add_le_add (hDnorm hu hu₂) ((hPnorm hu hu₂).trans (mul_le_mul_right (hDnorm hu hu₂) _))
      _ = _ := by ring
  have hsub {u v : Plane → ℂ} (hu : Measurable u) (hv : Measurable v)
      (hu₂ : MemLp u 2 volume) (hv₂ : MemLp v 2 volume) :
      Q (u-v) =ᵐ[volume] Q u - Q v := by
    have hDsub : D (u-v) =ᵐ[volume] D u-D v := by
      filter_upwards [(annularModeAdjoint_eLpNorm_le hk.continuous.measurable hki T r n hu hu₂).1,
        (annularModeAdjoint_eLpNorm_le hk.continuous.measurable hki T r n hv hv₂).1] with z hU hV
      simp only [D,annularModeAdjoint,Pi.sub_apply,mul_sub,integral_sub hU hV]
    have heq : planeConvolution K (D (u-v)) = planeConvolution K (D u-D v) := by
      funext z
      apply integral_congr_ae
      filter_upwards [hDsub] with y hy
      rw [hy]
    unfold Q
    rw [heq,planeConvolution_sub_input_l2 hKi hKb (hDmem hu hu₂) (hDmem hv hv₂)]
    filter_upwards [hDsub] with z hz
    simp only [Pi.sub_apply] at hz ⊢
    rw [hz]
    abel
  have hsharp {u : Plane → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 volume) (huI : Integrable u) :
      eLpNorm (Q u) 2 volume ≤ ENNReal.ofReal C₀ * eLpNorm u 2 volume := by
    have hDi : Integrable (D u) :=
      integrable_annularModeAdjoint hk.continuous.measurable hki T r n huI
    have hPi := planeConvolution_integrable hKi hDi
    have hQi : Integrable (Q u) := hDi.sub hPi
    have hQ₂ : MemLp (Q u) 2 volume := (hcrude hu hu₂).trans_lt (ENNReal.mul_lt_top hB₀ hu₂.eLpNorm_lt_top)
    have hFourier (ξ : Plane) : planeFourier (Q u) ξ =
        ((1-planeFourier ψ (parabolicDilation s ξ))*star (annularModeSymbol k T r n ξ)) *
          planeFourier u ξ := by
      unfold Q D
      rw [planeFourier_sub hDi hPi,planeConvolution_fourier hKi hDi,
        show planeFourier K ξ = planeFourier ψ (parabolicDilation s ξ) from planeFourier_scaledKernel ψ hs ξ,
        planeFourier_annularModeAdjoint hk.continuous.measurable hki T r n huI]
      ring
    rw [← planeFourier_eLpNorm_two hQi hQ₂,← planeFourier_eLpNorm_two huI hu₂]
    refine (eLpNorm_mono (g := C₀ • planeFourier u) (planeFourier_continuous hQi).aestronglyMeasurable
      (fun ξ => ?_)).trans_eq ?_
    · rw [hFourier,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hC₀,norm_mul]
      exact mul_le_mul_of_nonneg_right (hSym hr hA n ξ) (norm_nonneg (planeFourier u ξ))
    · rw [eLpNorm_const_smul,← ofReal_norm C₀,Real.norm_of_nonneg hC₀]
  exact eLpNorm_two_le_of_integrable_dense (T := Q) (C := ENNReal.ofReal C₀) ENNReal.ofReal_lt_top hB₀
    (fun hu hv hu₂ hv₂ => hsub hu hv hu₂ hv₂) (fun hu hu₂ => hcrude hu hu₂)
    (fun hu hu₂ hui => hsharp hu hu₂ hui) hf hf₂

private noncomputable def profileTimeDerivative
    (F : ℝ × Plane → ℂ) (m : ℕ) (q : ℝ × Plane) : ℂ :=
  iteratedFDeriv ℝ m F q (fun _ => (1,0))

private theorem profileTimeDerivative_contDiff {F : ℝ × Plane → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (profileTimeDerivative F m) := by
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ × Plane) ℂ →L[ℝ] ℂ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => ℝ × Plane) ℂ (fun _ => (1,0))
  have h := hF.iteratedFDeriv_right (i := m) (m := ((⊤:ℕ∞):WithTop ℕ∞)) (by simp)
  exact L.contDiff.comp h

private theorem iteratedDeriv_profileTimeDerivative {F : ℝ × Plane → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (m : ℕ) (p : Plane) (t : ℝ) :
    iteratedDeriv m (fun t => F (t,p)) t = profileTimeDerivative F m (t,p) := by
  let L : ℝ →L[ℝ] ℝ × Plane := ContinuousLinearMap.inl ℝ ℝ Plane
  let q : ℝ × Plane := (0,p)
  let G (x : ℝ × Plane) := F (x+q)
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := hF.comp (contDiff_id.add contDiff_const)
  have he : (fun t => F (t,p)) = G ∘ L := by
    funext v
    simp [G,L,q]
  rw [he,iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_right hG t (by simp),ContinuousMultilinearMap.compContinuousLinearMap_apply]
  unfold G profileTimeDerivative
  rw [iteratedFDeriv_comp_add_right]
  simp [L,q]

private theorem profileTimeDerivative_uniform {F : ℝ × Plane → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (m : ℕ) {T P : ℝ} (_hT : 0 ≤ T) (hP : 0 ≤ P) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, |t| ≤ T → ∀ {p : Plane}, ‖p‖ ≤ P →
      ‖iteratedDeriv m (fun v => F (v,p)) t‖ ≤ C ∧
      ‖iteratedDeriv m (fun v => F (v,p)) t - iteratedDeriv m (fun v => F (v,0)) t‖ ≤ C*‖p‖ := by
  let G := profileTimeDerivative F m
  let B := Metric.closedBall (0:ℝ × Plane) (max T P)
  have hG := profileTimeDerivative_contDiff hF m
  have hK : IsCompact B := isCompact_closedBall _ _
  obtain ⟨U,hU⟩ := hK.exists_bound_of_continuousOn hG.continuous.continuousOn
  obtain ⟨V,hV⟩ := hK.exists_bound_of_continuousOn
    (hG.continuous_fderiv (by simp)).continuousOn
  let C := 1 + |U| + |V|
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro t ht p hp
  have htp : (t,p) ∈ B := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_prod_le_iff,Real.norm_eq_abs]
    exact ⟨ht.trans (le_max_left ..),hp.trans (le_max_right ..)⟩
  have ht₀ : (t,0) ∈ B := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_prod_le_iff,Real.norm_eq_abs,norm_zero]
    exact ⟨ht.trans (le_max_left ..),hP.trans (le_max_right ..)⟩
  simp only [iteratedDeriv_profileTimeDerivative hF]
  constructor
  · exact (hU (t,p) htp).trans (by dsimp [C]; linarith [le_abs_self U,abs_nonneg V])
  · have h := Convex.norm_image_sub_le_of_norm_fderiv_le (s := B) (f := G) (C := C)
      (fun z _ => hG.differentiable (by simp) z)
      (fun z hz => (hV z hz).trans (by dsimp [C]; linarith [le_abs_self V,abs_nonneg U]))
      (convex_closedBall _ _) ht₀ htp
    have hd : ‖(t,p)-(t,0)‖ = ‖p‖ := by
      simp [Prod.norm_def]
    rwa [hd] at h

private theorem norm_fourierCoeffOn_le {a b M : ℝ} (hab : a < b)
    {f : ℝ → ℂ} (hf : ∀ t ∈ Icc a b, ‖f t‖ ≤ M) (n : ℤ) :
    ‖fourierCoeffOn hab f n‖ ≤ M := by
  have hD : 0 < b-a := sub_pos.mpr hab
  rw [fourierCoeffOn_eq_integral, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hI : ‖∫ t in a..b, fourier (-n) (t : AddCircle (b-a)) • f t‖ ≤ M*|b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have htab : t ∈ Icc a b := by
      rw [uIoc_of_le hab.le] at ht
      exact ⟨ht.1.le,ht.2⟩
    simpa only [norm_smul,fourier_apply,Circle.norm_coe,one_mul] using hf t htab
  rw [abs_of_pos hD] at hI
  calc
    _ ≤ (1/(b-a))*(M*(b-a)) := mul_le_mul_of_nonneg_left hI (by positivity)
    _ = _ := by field_simp

private theorem fourierCoeffOn_iteratedDeriv {a b : ℝ} (hab : a < b)
    {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hz : ∀ j : ℕ, iteratedDeriv j f a = iteratedDeriv j f b) {n : ℤ} (hn : n ≠ 0) (m : ℕ) :
    fourierCoeffOn hab f n =
      (((b-a:ℝ):ℂ)/(2*Real.pi*Complex.I*n))^m * fourierCoeffOn hab (iteratedDeriv m f) n := by
  let C : ℂ := ((b-a:ℝ):ℂ)/(2*Real.pi*Complex.I*n)
  have hs (j : ℕ) : fourierCoeffOn hab (iteratedDeriv j f) n =
      C * fourierCoeffOn hab (iteratedDeriv (j+1) f) n := by
    have hdiff := hf.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j)
    have hder (x : ℝ) : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f x) x := by
      rw [iteratedDeriv_succ]
      exact (hdiff x).hasDerivAt
    have hcont := hf.continuous_iteratedDeriv (m := j+1) (by simp)
    rw [fourierCoeffOn_of_hasDerivAt hab hn (fun x _ => hder x) (hcont.intervalIntegrable _ _),hz j,
      sub_self,mul_zero,zero_sub,one_div]
    unfold C
    push_cast
    ring
  induction m with
  | zero => simp
  | succ m ih =>
    change _ = C^(m+1) * _
    rw [show fourierCoeffOn hab f n = C^m * fourierCoeffOn hab (iteratedDeriv m f) n from ih,
      hs m,pow_succ,mul_assoc]

private theorem norm_fourierCoeffOn_polynomialDecay {a b : ℝ} (hab : a < b)
    {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hz : ∀ j : ℕ, iteratedDeriv j f a = iteratedDeriv j f b)
    {B : ℝ} (hB : 0 ≤ B) (m : ℕ)
    (h₀ : ∀ t ∈ Icc a b, ‖f t‖ ≤ B)
    (hₘ : ∀ t ∈ Icc a b, ‖iteratedDeriv m f t‖ ≤ B) (n : ℤ) :
    ‖fourierCoeffOn hab f n‖ ≤
      (1+((b-a)/Real.pi)^m)*B / (1+|(n:ℝ)|)^m := by
  have hL : 0 < b-a := sub_pos.mpr hab
  have hT : 0 < (b-a)/Real.pi := div_pos hL Real.pi_pos
  by_cases hn : n = 0
  · subst n
    simpa only [Int.cast_zero,abs_zero,add_zero,one_pow,div_one] using
      (norm_fourierCoeffOn_le hab h₀ 0).trans
        (le_mul_of_one_le_left hB (le_add_of_nonneg_right (pow_nonneg hT.le _)))
  rw [fourierCoeffOn_iteratedDeriv hab hf hz hn,norm_mul,norm_pow,norm_div,
    show ‖((b-a:ℝ):ℂ)‖ = b-a by rw [Complex.norm_real, Real.norm_eq_abs,abs_of_pos hL]]
  have hnR : 1 ≤ |(n:ℝ)| := by
    have h' : (1:ℤ) ≤ |n| := by have := abs_pos.mpr hn; omega
    exact_mod_cast h'
  have hnD : ‖(2:ℂ)*Real.pi*Complex.I*n‖ = 2*Real.pi*|(n:ℝ)| := by
    simp [Complex.norm_real,Real.norm_eq_abs]
  rw [hnD]
  have he : (b-a)/(2*Real.pi*|(n:ℝ)|) ≤ ((b-a)/Real.pi)/(1+|(n:ℝ)|) := by
    apply (div_le_div_iff₀ (by positivity [Real.pi_pos]) (by positivity)).mpr
    have h₂ : b-a = ((b-a)/Real.pi)*Real.pi := (div_mul_cancel₀ _ Real.pi_pos.ne').symm
    conv_lhs => rw [h₂]
    have hP : 0 ≤ (b-a)/Real.pi*Real.pi := by positivity [Real.pi_pos]
    nlinarith [mul_nonneg hP (sub_nonneg.mpr hnR)]
  calc
    _ ≤ (((b-a)/Real.pi)/(1+|(n:ℝ)|))^m * B :=
      mul_le_mul (pow_le_pow_left₀ (by positivity [Real.pi_pos]) he _)
        (norm_fourierCoeffOn_le hab hₘ n) (norm_nonneg _) (by positivity)
    _ = ((b-a)/Real.pi)^m*B / (1+|(n:ℝ)|)^m := by rw [div_pow,div_mul_eq_mul_div]
    _ ≤ _ := by gcongr; linarith

noncomputable def residualWindow {L T : ℝ} (hL : 0 ≤ L) (hLT : 4*(L+1) < T) :
    ContDiffBump (0 : ℝ) :=
  ⟨L+1,T/3,by linarith,by linarith⟩

noncomputable def residualProfile {L T : ℝ} (hL : 0 ≤ L) (hLT : 4*(L+1) < T)
    (subtractOne : Bool) (q : ℝ × Plane) : ℂ :=
  Complex.ofReal (residualWindow hL hLT q.1) *
    (quadraticCharacter (q.2.1*q.1+q.2.2*q.1^2) - if subtractOne then 1 else 0)

private theorem residualProfile_contDiff {L T : ℝ} (hL : 0 ≤ L) (hLT : 4*(L+1) < T)
    (subtractOne : Bool) : ContDiff ℝ (⊤ : ℕ∞) (residualProfile hL hLT subtractOne) := by
  have hχ : ContDiff ℝ (⊤ : ℕ∞) quadraticCharacter := by
    unfold quadraticCharacter
    have h : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => Complex.ofReal (2*Real.pi*x)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
    exact (Complex.contDiff_exp (𝕜 := ℝ)).comp (h.mul contDiff_const)
  unfold residualProfile
  exact (Complex.ofRealCLM.contDiff.comp ((residualWindow hL hLT).contDiff.comp contDiff_fst)).mul
    ((hχ.comp (by fun_prop)).sub contDiff_const)

private theorem residualProfile_time_contDiff {L T : ℝ} (hL : 0 ≤ L) (hLT : 4*(L+1) < T)
    (subtractOne : Bool) (p : Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => residualProfile hL hLT subtractOne (t,p)) :=
  (residualProfile_contDiff hL hLT subtractOne).comp (contDiff_id.prodMk contDiff_const)

private theorem residualProfile_zero_large {L T : ℝ} (hL : 0 ≤ L) (hLT : 4*(L+1) < T)
    (subtractOne : Bool) (p : Plane) {t : ℝ} (ht : T/3 ≤ |t|) :
    residualProfile hL hLT subtractOne (t,p) = 0 := by
  have h0 : residualWindow hL hLT t = 0 := (residualWindow hL hLT).zero_of_le_dist (by
    change T/3 ≤ dist t 0
    rwa [Real.dist_eq,sub_zero])
  simp [residualProfile,h0]

private theorem iteratedDeriv_residualProfile_zero_large {L T : ℝ} (hL : 0 ≤ L)
    (hLT : 4*(L+1) < T) (subtractOne : Bool) (p : Plane) (m : ℕ) {t : ℝ} (ht : T/3 < |t|) :
    iteratedDeriv m (fun v => residualProfile hL hLT subtractOne (v,p)) t = 0 := by
  let F (v : ℝ) := residualProfile hL hLT subtractOne (v,p)
  have hs : tsupport F ⊆ Metric.closedBall (0:ℝ) (T/3) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    by_contra h
    apply Function.mem_support.mp hx
    apply residualProfile_zero_large
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at h
    exact (lt_of_not_ge h).le
  have ht' : t ∉ tsupport F := fun h => by
    have hx := hs h
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at hx
    exact (not_le_of_gt ht) hx
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have h : iteratedFDeriv ℝ m F t = 0 := image_eq_zero_of_notMem_tsupport
    (fun hm => ht' (tsupport_iteratedFDeriv_subset m hm))
  change iteratedFDeriv ℝ m F t (fun _ => 1) = 0
  rw [h,zero_apply]

theorem residualProfile_period_pos {L T : ℝ} (hL : 0 ≤ L) (hLT : 4*(L+1) < T) :
    -T/2 < T/2 := by linarith

/-- Fourier coefficient of the cutoff residual on one period.
    The Boolean argument selects subtraction of the constant one. -/
noncomputable def residualCoefficient {L T : ℝ} (hL : 0 ≤ L) (hLT : 4*(L+1) < T)
    (subtractOne : Bool) (p : Plane) (n : ℤ) : ℂ :=
  fourierCoeffOn (residualProfile_period_pos hL hLT) (fun t => residualProfile hL hLT subtractOne (t,p)) n

theorem residualCoefficient_measurable {L T : ℝ} (hL : 0 ≤ L) (hLT : 4*(L+1) < T)
    (subtractOne : Bool) (n : ℤ) :
    Measurable (fun p : Plane => residualCoefficient hL hLT subtractOne p n) := by
  let a := -T/2
  let b := T/2
  have hab : a < b := residualProfile_period_pos hL hLT
  let D := b-a
  let H (q : Plane × ℝ) := fourier (-n) (q.2 : AddCircle D) • residualProfile hL hLT subtractOne (q.2,q.1)
  have hF : Measurable (fun q : Plane × ℝ => residualProfile hL hLT subtractOne (q.2,q.1)) :=
    (residualProfile_contDiff hL hLT subtractOne).continuous.measurable.comp (measurable_snd.prodMk measurable_fst)
  have hH : Measurable H := ((map_continuous (fourier (-n) : C(AddCircle D,ℂ))).measurable.comp
    ((AddCircle.continuous_mk' D).measurable.comp measurable_snd)).smul hF
  have hI : Measurable (fun p : Plane => ∫ t in Ioc a b, H (p,t)) :=
    (hH.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc a b))).measurable
  have he (p : Plane) : residualCoefficient hL hLT subtractOne p n =
      (1/D) • ∫ t in Ioc a b, H (p,t) := by
    unfold residualCoefficient
    rw [fourierCoeffOn_eq_integral,intervalIntegral.integral_of_le hab.le]
  simp_rw [he]
  exact hI.const_smul (1/D : ℝ)

theorem residualCoefficient_decay {L T C₀ : ℝ} (hL : 0 ≤ L) (hLT : 4*(L+1) < T)
    (hC₀ : 0 ≤ C₀) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (subtractOne : Bool) {p : Plane}, ‖p‖ ≤ C₀ → ∀ n : ℤ,
      ‖residualCoefficient hL hLT subtractOne p n‖ ≤
        C*(if subtractOne then ‖p‖ else 1)/(1+|(n:ℝ)|)^m := by
  let F := residualProfile hL hLT false
  have hF := residualProfile_contDiff hL hLT false
  have hT : 0 < T := by linarith
  obtain ⟨A₀,hA₀,hU₀⟩ := profileTimeDerivative_uniform hF 0 (T := T/2) (by positivity) hC₀
  obtain ⟨Aₘ,hAₘ,hUₘ⟩ := profileTimeDerivative_uniform hF m (T := T/2) (by positivity) hC₀
  let A := A₀+Aₘ
  let C := (1+(T/Real.pi)^m)*A
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨C,by dsimp [C]; positivity [Real.pi_pos],?_⟩
  intro ε p hp n
  let G (t : ℝ) := residualProfile hL hLT ε (t,p)
  let B := A * (if ε then ‖p‖ else 1)
  have hB : 0 ≤ B := by unfold B; split <;> positivity
  have hG := residualProfile_time_contDiff hL hLT ε p
  have hdiff (t : ℝ) : residualProfile hL hLT true (t,p) = F (t,p)-F (t,0) := by
    have hzero : quadraticCharacter 0 = 1 := by simp [quadraticCharacter]
    simp [F,residualProfile,hzero]
    ring
  have hz (j : ℕ) : iteratedDeriv j G (-T/2) = iteratedDeriv j G (T/2) := by
    rw [iteratedDeriv_residualProfile_zero_large hL hLT ε p j (by rw [abs_of_neg (by linarith)]; linarith),
      iteratedDeriv_residualProfile_zero_large hL hLT ε p j (by rw [abs_of_pos (by positivity)]; linarith)]
  have hmain (t : ℝ) (ht : t ∈ Icc (-T/2) (T/2)) (j : ℕ) {D : ℝ} (hDA : D ≤ A)
      (hU : ‖iteratedDeriv j (fun v => F (v,p)) t‖ ≤ D ∧
        ‖iteratedDeriv j (fun v => F (v,p)) t - iteratedDeriv j (fun v => F (v,0)) t‖ ≤ D*‖p‖) :
      ‖iteratedDeriv j G t‖ ≤ B := by
    cases ε
    · change ‖iteratedDeriv j (fun v => F (v,p)) t‖ ≤ A*1
      simpa only [mul_one] using hU.1.trans hDA
    · change ‖iteratedDeriv j (fun v => residualProfile hL hLT true (v,p)) t‖ ≤ A*‖p‖
      simp_rw [hdiff]
      have he : (fun v => F (v,p)-F (v,0)) = (fun v => F (v,p)) - (fun v => F (v,0)) := rfl
      rw [he,iteratedDeriv_sub
        (show ContDiffAt ℝ j (fun v => F (v,p)) t from
          (residualProfile_time_contDiff hL hLT false p).contDiffAt.of_le (by simp))
        (show ContDiffAt ℝ j (fun v => F (v,0)) t from
          (residualProfile_time_contDiff hL hLT false 0).contDiffAt.of_le (by simp))]
      exact hU.2.trans (mul_le_mul_of_nonneg_right hDA (norm_nonneg _))
  have hab := residualProfile_period_pos hL hLT
  have hco := norm_fourierCoeffOn_polynomialDecay hab hG hz hB m
    (fun t ht => by
      simpa only [iteratedDeriv_zero] using hmain t ht 0 (by dsimp [A]; linarith) (hU₀ (abs_le.mpr ⟨by linarith [ht.1],ht.2⟩) hp))
    (fun t ht => hmain t ht m (by dsimp [A]; linarith) (hUₘ (abs_le.mpr ⟨by linarith [ht.1],ht.2⟩) hp)) n
  unfold residualCoefficient
  change _ ≤ C*(if ε then ‖p‖ else 1)/_
  rw [show C*(if ε then ‖p‖ else 1) = (1+(T/Real.pi)^m)*B by unfold C B; ring]
  simpa only [show T/2-(-T/2)=T by ring] using hco

theorem summable_integer_decay {m : ℕ} (hm : 1 < m) :
    Summable (fun n : ℤ => 1/(1+|(n:ℝ)|)^m) := by
  have hbase := (Real.summable_one_div_nat_add_rpow 1 m).mpr (by exact_mod_cast hm)
  have habs (i : ℕ) : |(i:ℝ)+1| = (i:ℝ)+1 := abs_of_nonneg (by positivity)
  have hn : Summable (fun n : ℕ => 1/(1+(n:ℝ))^m) := by
    simpa only [habs,Real.rpow_natCast,add_comm (1:ℝ)] using hbase
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa using hn,by simpa using hn⟩

private theorem fourier_coe_eq_quadraticCharacter {T : ℝ} (n : ℤ) (t : ℝ) :
    fourier n (t : AddCircle T) = quadraticCharacter ((n:ℝ)*t/T) := by
  rw [fourier_coe_apply]
  unfold quadraticCharacter
  congr 1
  push_cast
  ring

theorem residualCoefficient_hasSum {L T C₀ : ℝ} (hL : 0 ≤ L) (hLT : 4*(L+1) < T)
    (hC₀ : 0 ≤ C₀) (subtractOne : Bool) {p : Plane} (hp : ‖p‖ ≤ C₀)
    {t : ℝ} (ht : |t| ≤ L) :
    HasSum (fun n : ℤ => residualCoefficient hL hLT subtractOne p n *
        quadraticCharacter ((n:ℝ)*t/T))
      (quadraticCharacter (p.1*t+p.2*t^2) - if subtractOne then 1 else 0) := by
  let F (x : ℝ) := residualProfile hL hLT subtractOne (x,p)
  let a := -T/2
  have hT : 0 < T := by linarith
  let : Fact (0 < T) := ⟨hT⟩
  have hab : a+T = T/2 := by dsimp [a]; ring
  have hF0 : F a = 0 := residualProfile_zero_large hL hLT subtractOne p (by
    unfold a
    rw [abs_of_neg (by linarith)]
    linarith)
  have hF1 : F (a+T) = 0 := by
    rw [hab]
    exact residualProfile_zero_large hL hLT subtractOne p (by rw [abs_of_pos (by positivity)]; linarith)
  let G : C(AddCircle T,ℂ) :=
    ⟨AddCircle.liftIoc T a F, AddCircle.liftIoc_continuous (hF0.trans hF1.symm)
      (residualProfile_time_contDiff hL hLT subtractOne p).continuous.continuousOn⟩
  have hC (n : ℤ) : fourierCoeff G n = residualCoefficient hL hLT subtractOne p n := by
    change fourierCoeff (AddCircle.liftIoc T a F) n = _
    rw [fourierCoeff_liftIoc_eq]
    unfold residualCoefficient
    rw [fourierCoeffOn_eq_integral,fourierCoeffOn_eq_integral,hab]
  obtain ⟨C,hC₀',hD⟩ := residualCoefficient_decay hL hLT hC₀ 2
  let M := C*(if subtractOne then ‖p‖ else 1)
  have hM (n : ℤ) : ‖fourierCoeff G n‖ ≤ M*(1/(1+|(n:ℝ)|)^2) := by
    rw [hC,mul_one_div]
    exact hD subtractOne hp n
  have hsum : Summable (fourierCoeff G) :=
    ((summable_integer_decay (by decide : 1 < 2)).mul_left M).of_norm_bounded hM
  have h := has_pointwise_sum_fourier_series_of_summable hsum (t : AddCircle T)
  have hg : G (t : AddCircle T) = F t := by
    change AddCircle.liftIoc T a F (t : AddCircle T) = F t
    apply AddCircle.liftIoc_coe_apply
    rw [hab]
    have h := abs_le.mp ht
    exact ⟨by dsimp [a]; linarith,by linarith⟩
  have hW : residualWindow hL hLT t = 1 := (residualWindow hL hLT).one_of_mem_closedBall (by
    change dist t 0 ≤ L+1
    rw [Real.dist_eq,sub_zero]
    linarith)
  rw [hg] at h
  unfold F residualProfile at h
  simpa only [hC,fourier_coe_eq_quadraticCharacter,smul_eq_mul,hW,Complex.ofReal_one,one_mul] using h

private theorem norm_residualParameters_le {r u a b C₀ : ℝ} (hr : 0 < r) (hru : r ≤ u)
    (hC₀ : 0 ≤ C₀) (h : u*|a|+u^2*|b| ≤ C₀) :
    ‖((r*a,r^2*b):Plane)‖ ≤ (r/u)*C₀ := by
  have hu := hr.trans_le hru
  let δ := r/u
  have hδ : 0 ≤ δ := (div_pos hr hu).le
  have hδ' : δ ≤ 1 := (div_le_one₀ hu).mpr hru
  have h₀ : 0 ≤ u*|a| := by positivity
  have h₁ : 0 ≤ u^2*|b| := by positivity
  have ha : u*|a| ≤ C₀ := by linarith
  have hb : u^2*|b| ≤ C₀ := by linarith
  rw [norm_prod_le_iff]
  constructor
  · change ‖r*a‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hr]
    have he : r*|a| = δ*(u*|a|) := by dsimp [δ]; field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_left ha hδ
  · change ‖r^2*b‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg r)]
    have he : r^2*|b| = δ^2*(u^2*|b|) := by dsimp [δ]; field_simp
    rw [he]
    have hδ₂ : δ^2 ≤ δ := by nlinarith [mul_nonneg hδ (sub_nonneg.mpr hδ')]
    exact (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right hδ₂ hC₀)

/-- Fourier expansion of a bounded residual selector, with the additional r/u
    gain after subtracting the constant term (bp:an:series). -/
theorem residualFourierExpansion {L T C₀ : ℝ} (hL : 0 ≤ L) (hLT : 4*(L+1) < T) (hC₀ : 0 ≤ C₀) :
    (∀ ε n, Measurable (fun p => residualCoefficient hL hLT ε p n)) ∧
    (∀ {r u a b : ℝ}, 0 < r → r ≤ u → u*|a|+u^2*|b| ≤ C₀ → ∀ ε (t : ℝ), |t| ≤ L →
      HasSum (fun n : ℤ => residualCoefficient hL hLT ε (r*a,r^2*b) n *
          quadraticCharacter ((n:ℝ)*t/T))
        (quadraticCharacter (r*a*t+r^2*b*t^2)-if ε then 1 else 0)) ∧
    (∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {r u a b : ℝ}, 0 < r → r ≤ u →
      u*|a|+u^2*|b| ≤ C₀ → ∀ ε (n : ℤ),
        ‖residualCoefficient hL hLT ε (r*a,r^2*b) n‖ ≤
          C*(if ε then r/u else 1)/(1+|(n:ℝ)|)^m) := by
  refine ⟨residualCoefficient_measurable hL hLT, ?_, ?_⟩
  · intro r u a b hr hru hab ε t ht
    have hδ : r/u ≤ 1 := (div_le_one₀ (hr.trans_le hru)).mpr hru
    have hp := (norm_residualParameters_le hr hru hC₀ hab).trans
      (mul_le_of_le_one_left hC₀ hδ)
    exact residualCoefficient_hasSum hL hLT hC₀ ε hp ht
  · intro m
    obtain ⟨C,hC,h⟩ := residualCoefficient_decay hL hLT hC₀ m
    let D := C*(1+C₀)
    have hD : 0 < D := by dsimp [D]; positivity
    refine ⟨D,hD,?_⟩
    intro r u a b hr hru hab ε n
    have hδ : r/u ≤ 1 := (div_le_one₀ (hr.trans_le hru)).mpr hru
    have hp' := norm_residualParameters_le hr hru hC₀ hab
    have hp := hp'.trans (mul_le_of_le_one_left hC₀ hδ)
    refine (h ε hp n).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    cases ε
    · simp only [Bool.false_eq_true,ite_false,mul_one]
      unfold D
      nlinarith [mul_nonneg hC.le hC₀]
    · simp only [ite_true]
      have h₁ := mul_le_mul_of_nonneg_left hp' hC.le
      have h₂ : 0 ≤ r/u := div_nonneg hr.le (hr.trans_le hru).le
      unfold D
      nlinarith [mul_nonneg h₂ hC.le]

/-- Conjugation of the translated adjoint by the same quadratic phase. -/
theorem selectedAnnulusAdjoint_conjugation (k : ℝ → ℂ) (r : ℝ) (V : Set Plane)
    (a b : Plane → ℝ) (u : PhasePolynomial) (g : Plane → ℂ) (w : Plane) :
    selectedAnnulusAdjoint k r V a b g w =
      quadraticCharacter (u.eval w) *
        selectedAnnulusAdjoint k r V (fun z => a z-u.linearJet z) (fun z => b z-u.quadraticJet z)
          (fun z => quadraticCharacter (-u.eval z)*g z) w := by
  unfold selectedAnnulusAdjoint selectedAnnulusWeight
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  let z := w+annulusDisplacement r t
  have he : z-parabola (r*t) = w := by simp [z,annulusDisplacement]
  have hjet := u.eval_sub_parabola z (r*t)
  rw [he] at hjet
  have hphase : -(r*a z*t+r^2*b z*t^2) = u.eval w +
      (-(r*(a z-u.linearJet z)*t+r^2*(b z-u.quadraticJet z)*t^2)) + (-u.eval z) := by
    nlinarith only [hjet]
  change
    star (k t * V.indicator (fun _ => (1:ℂ)) z * quadraticCharacter (r*a z*t+r^2*b z*t^2)) * g z =
      quadraticCharacter (u.eval w) *
        (star (k t * V.indicator (fun _ => (1:ℂ)) z *
          quadraticCharacter (r*(a z-u.linearJet z)*t+r^2*(b z-u.quadraticJet z)*t^2)) *
          (quadraticCharacter (-u.eval z)*g z))
  simp only [star_mul,star_quadraticCharacter]
  rw [hphase,quadraticCharacter_add,quadraticCharacter_add]
  ring

/-- Weighted discrepancy between a selector and a reference phase, at width r. -/
def annulusResidualDistance (r : ℝ) (a b : Plane → ℝ) (u : PhasePolynomial) (z : Plane) : ℝ :=
  r*|a z-u.linearJet z| + r^2*|b z-u.quadraticJet z|

private theorem phaseEval_continuous (u : PhasePolynomial) : Continuous u.eval := by
  unfold PhasePolynomial.eval
  fun_prop

private theorem phaseJets_continuous (u : PhasePolynomial) :
    Continuous u.linearJet ∧ Continuous u.quadraticJet := by
  constructor
  · unfold PhasePolynomial.linearJet
    fun_prop
  · unfold PhasePolynomial.quadraticJet
    fun_prop

private theorem bound_of_indicator_enorm_le {f : Plane → ℂ} {P : Set Plane}
    (hf : ∀ z, ‖f z‖ₑ ≤ P.indicator (fun _ => (1:ℝ≥0∞)) z) :
    (∀ z, ‖f z‖ ≤ 1) ∧ (∀ z ∉ P, f z = 0) := by
  constructor
  · intro z
    have hi : P.indicator (fun _ => (1:ℝ≥0∞)) z ≤ 1 := by
      by_cases hz : z ∈ P <;> simp [hz]
    have h := (hf z).trans hi
    rw [← ofReal_norm,← ENNReal.ofReal_one,ENNReal.ofReal_le_ofReal_iff zero_le_one] at h
    exact h
  · intro z hz
    have h := hf z
    rw [Set.indicator_of_notMem hz] at h
    exact enorm_eq_zero.mp (le_antisymm h zero_le)

private theorem annularModeAdjoint_norm_le {k : ℝ → ℂ} (hki : Integrable k) (T r : ℝ)
    (n : ℤ) {f : Plane → ℂ} {B : ℝ} (hB : ∀ z, ‖f z‖ ≤ B) (z : Plane) :
    ‖annularModeAdjoint k T r n f z‖ ≤ (∫ t : ℝ, ‖k t‖)*B := by
  unfold annularModeAdjoint
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (hki.norm.mul_const _)
  filter_upwards with t
  simp only [annularMode,norm_mul,norm_star,norm_quadraticCharacter,mul_one]
  exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

private theorem hasSum_selectedAnnulusAdjoint_modes
    {k : ℝ → ℂ} (hk : Measurable k) (hki : Integrable k) {r L T C₀ : ℝ}
    (hr : 0 < r) (hL : 0 ≤ L) (hLT : 4*(L+1) < T) (hC₀ : 0 ≤ C₀)
    (hks : ∀ t, L < |t| → k t = 0) (P : Set Plane) {a b : Plane → ℝ}
    (ha : Measurable a) (hb : Measurable b)
    (hab : ∀ z ∈ P, r*|a z|+r^2*|b z| ≤ C₀)
    {g : Plane → ℂ} (hg : Measurable g) (hgn : ∀ z, ‖g z‖ₑ ≤ P.indicator (fun _ => (1:ℝ≥0∞)) z)
    {B : ℝ} (hB : 0 < B)
    (hCoeff : ∀ z ∈ P, ∀ n : ℤ,
      ‖residualCoefficient hL hLT false (r*a z,r^2*b z) n‖ ≤ B/(1+|(n:ℝ)|)^5)
    (w : Plane) :
    HasSum (fun n : ℤ => annularModeAdjoint k T r n
      (fun z => star (residualCoefficient hL hLT false (r*a z,r^2*b z) n)*g z) w)
      (selectedAnnulusAdjoint k r P a b g w) := by
  let p (z : Plane) : Plane := (r*a z,r^2*b z)
  let c (n : ℤ) (z : Plane) := residualCoefficient hL hLT false (p z) n
  let q (n : ℤ) (z : Plane) := star (c n z)*g z
  let β (n : ℤ) := B/(1+|(n:ℝ)|)^5
  let z (t : ℝ) := w+annulusDisplacement r t
  have hzm : Measurable z := measurable_const.add (continuous_annulusDisplacement r).measurable
  have hqm (n : ℤ) : Measurable (q n) :=
    (continuous_star.measurable.comp ((residualCoefficient_measurable hL hLT false n).comp
      ((ha.const_mul _).prodMk (hb.const_mul _)))).mul hg
  obtain ⟨hgn₁,hgn₀⟩ := bound_of_indicator_enorm_le hgn
  have hβ₀ (n : ℤ) : 0 ≤ β n := by dsimp [β]; positivity
  have hβs : Summable β := by
    simp_rw [β,div_eq_mul_inv]
    exact ((summable_integer_decay (by decide : 1 < 5)).mul_left B).congr (fun n => by rw [one_div])
  have hq (n : ℤ) (z : Plane) : ‖q n z‖ ≤ β n := by
    by_cases hz : z ∈ P
    · have h := hCoeff z hz n
      change ‖c n z‖ ≤ β n at h
      simp only [q,norm_mul,norm_star]
      exact (mul_le_mul_of_nonneg_left (hgn₁ z) (norm_nonneg _)).trans (by simpa using h)
    · simp [q,hgn₀ _ hz,hβ₀]
  let A (n : ℤ) (t : ℝ) := star (annularMode k T n t)*q n (z t)
  let F (t : ℝ) := star (selectedAnnulusWeight k r P a b (z t) t)*g (z t)
  change HasSum (fun n => ∫ t : ℝ, A n t) (∫ t : ℝ, F t)
  apply hasSum_integral_of_dominated_convergence (fun n t => β n*‖k t‖)
  · intro n
    exact ((continuous_star.measurable.comp (annularMode_measurable hk T n)).mul
      ((hqm n).comp hzm)).aestronglyMeasurable
  · intro n
    exact Filter.Eventually.of_forall fun t => by
      simp only [A,norm_mul,norm_star,annularMode,norm_quadraticCharacter,mul_one]
      rw [mul_comm (β n)]
      exact mul_le_mul_of_nonneg_left (hq n (z t)) (norm_nonneg _)
  · exact Filter.Eventually.of_forall fun t => hβs.mul_right ‖k t‖
  · simp_rw [hβs.tsum_mul_right]
    exact hki.norm.const_mul _
  · filter_upwards with t
    by_cases ht : |t| ≤ L
    · by_cases hzt : z t ∈ P
      · have h := (residualFourierExpansion hL hLT hC₀).2.1 hr (le_refl r) (hab _ hzt) false t ht
        change HasSum (fun n => c n (z t)*quadraticCharacter ((n:ℝ)*t/T))
          (quadraticCharacter (r*a (z t)*t+r^2*b (z t)*t^2)-if false then 1 else 0) at h
        simp only [Bool.false_eq_true,ite_false,sub_zero] at h
        have hs := (h.star.mul_left (star (k t))).mul_right (g (z t))
        convert hs using 1
        · funext n
          simp only [A,q,annularMode,star_mul]
          ring
        · simp only [F,selectedAnnulusWeight,hzt,Set.indicator_of_mem,star_mul,star_one]
          ring
      · have he : (fun n => A n t) = 0 := funext fun n => by simp [A,q,hgn₀ _ hzt]
        rw [he,show F t=0 by simp [F,hgn₀ _ hzt]]
        exact hasSum_zero
    · have ht' := hks t (lt_of_not_ge ht)
      have he : (fun n => A n t) = 0 := funext fun n => by simp [A,annularMode,ht']
      rw [he,show F t=0 by simp [F,selectedAnnulusWeight,ht']]
      exact hasSum_zero

theorem selectedAnnulusAdjoint_measurable {k : ℝ → ℂ} (hk : Measurable k) (r : ℝ)
    {V : Set Plane} (hV : MeasurableSet V) {a b : Plane → ℝ}
    (ha : Measurable a) (hb : Measurable b) {g : Plane → ℂ} (hg : Measurable g) :
    Measurable (selectedAnnulusAdjoint k r V a b g) := by
  let S (p : Plane × ℝ) := p.1+annulusDisplacement r p.2
  have hS : Measurable S := measurable_fst.add ((continuous_annulusDisplacement r).measurable.comp measurable_snd)
  have hW := (measurable_selectedAnnulusWeight hk r hV ha hb).comp (hS.prodMk measurable_snd)
  have h := (continuous_star.measurable.comp hW).mul (hg.comp hS)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable

private theorem eLpNorm_two_le_of_indicator_bound {f : Plane → ℂ} (hf : Measurable f)
    {P : Set Plane} (hP : MeasurableSet P) {B : ℝ} (hB : 0 ≤ B)
    (hn : ∀ z, ‖f z‖ ≤ B) (hz : ∀ z ∉ P, f z = 0) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal B * volume P ^ (1/2:ℝ) := by
  have hle (z : Plane) : ‖f z‖ ≤ ‖P.indicator (fun _ => Complex.ofReal B) z‖ := by
    by_cases hp : z ∈ P
    · rw [indicator_of_mem hp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hB]
      exact hn z
    · simp [indicator_of_notMem hp,hz z hp]
  refine (eLpNorm_mono hf.aestronglyMeasurable hle).trans_eq ?_
  rw [eLpNorm_indicator_const hP.nullMeasurableSet (by norm_num) (by norm_num),
    ← ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hB]
  norm_num

private theorem hasSum_planeConvolution_of_bound {K : Plane → ℂ} (hKm : Measurable K)
    (hKi : Integrable K) {F : ℤ → Plane → ℂ} (hF : ∀ n, Measurable (F n))
    {G : Plane → ℂ} (hG : ∀ y, HasSum (fun n => F n y) (G y))
    {a : ℤ → ℝ} (ha : Summable a) (hn : ∀ n y, ‖F n y‖ ≤ a n) (z : Plane) :
    HasSum (fun n => planeConvolution K (F n) z) (planeConvolution K G z) := by
  let V (y : Plane) := K (z-y)
  have hVm : Measurable V := hKm.comp (measurable_const.sub measurable_id)
  have hVi := ((volume : Measure Plane).measurePreserving_sub_left z).integrable_comp_of_integrable hKi
  change Integrable V at hVi
  unfold planeConvolution
  apply hasSum_integral_of_dominated_convergence (fun n y => a n*‖V y‖)
  · exact fun n => ((hF n).mul hVm).aestronglyMeasurable
  · intro n
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hn n y) (norm_nonneg _)
  · exact Filter.Eventually.of_forall fun y => ha.mul_right _
  · simp_rw [ha.tsum_mul_right]
    exact hVi.norm.const_mul _
  · exact Filter.Eventually.of_forall fun y => (hG y).mul_right (V y)

private theorem eLpNorm_two_hasSum_le {F : ℤ → Plane → ℂ} (hF : ∀ n, Measurable (F n))
    {G : Plane → ℂ} (hG : Measurable G) (hS : ∀ z, HasSum (fun n => F n z) (G z))
    {C : ℝ≥0∞} (hC : ∑' n, eLpNorm (F n) 2 volume ≤ C) :
    eLpNorm G 2 volume ≤ C := by
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun I : Finset ℤ => ∑ n ∈ I, F n)
    (Filter.Eventually.of_forall fun I => (eLpNorm_sum_le (by norm_num)).trans
      ((ENNReal.sum_le_tsum I).trans hC)) (fun I => ?_) hG.aestronglyMeasurable ?_
  · have he : (∑ n ∈ I, F n) = fun z => ∑ n ∈ I, F n z := by funext z; exact Finset.sum_apply _ _ _
    rw [he]
    exact (Finset.measurable_sum _ fun n _ => hF n).aestronglyMeasurable
  · filter_upwards with z
    have h := hS z
    unfold HasSum at h
    simpa only [Finset.sum_apply,SummationFilter.unconditional_filter] using h

/-- A single demodulated adjoint has small high-pass tail, finite mass, and local support. -/
theorem singleAdjointTail (k : ℝ → ℂ) (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k)
    {L C₀ : ℝ} (hL : 0 ≤ L) (hC₀ : 0 ≤ C₀) (hks : ∀ t, L < |t| → k t = 0)
    (ψ : 𝓢(Plane,ℂ)) (hψ : HasCompactSupport ψ) (hψ₁ : (∫ z : Plane, ψ z) = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 0 < R → ∀ {c : Plane} {P : Set Plane},
      MeasurableSet P → P ⊆ parabolicBox c R → ∀ {a b : Plane → ℝ}, Measurable a → Measurable b →
      ∀ (u : PhasePolynomial), (∀ z ∈ P, annulusResidualDistance R a b u z ≤ C₀) →
      ∀ {g : Plane → ℂ}, Measurable g →
      (∀ z, ‖g z‖ₑ ≤ P.indicator (fun _ => (1:ℝ≥0∞)) z) →
      ∃ G : Plane → ℂ, Measurable G ∧
        (∀ w, selectedAnnulusAdjoint k R P a b g w = quadraticCharacter (u.eval w)*G w) ∧
        (∀ w ∉ parabolicBox c ((1+L)*R), G w = 0) ∧
        ((∫⁻ w : Plane, ‖G w‖ₑ) ≤ (∫⁻ t : ℝ, ‖k t‖ₑ)*volume P) ∧
        ∀ {A : ℝ}, 2 ≤ A →
          eLpNorm (G-planeConvolution (parabolicScaledKernel ψ (R/A)) G) 2 volume ≤
            ENNReal.ofReal (C*(Real.sqrt A)⁻¹) * volume P ^ (1/2:ℝ) := by
  let T := 4*(L+1)+1
  have hLT : 4*(L+1) < T := by dsimp [T]; linarith
  have hT : 0 < T := by linarith
  have hki : Integrable k := hk.continuous.integrable_of_hasCompactSupport hkc
  obtain ⟨C₁,hC₁,hTail⟩ := annularMultiplierTail k hk hkc hT ψ hψ hψ₁
  obtain ⟨C₂,hC₂,hCoeff⟩ := (residualFourierExpansion hL hLT hC₀).2.2 5
  let e (n : ℤ) : ℝ := 1/(1+|(n:ℝ)|)^3
  let S := ∑' n, e n
  have he : Summable e := summable_integer_decay (by decide : 1 < 3)
  have he₀ (n : ℤ) : 0 ≤ e n := by dsimp [e]; positivity
  have hS₀ : 0 ≤ S := tsum_nonneg he₀
  let C := C₁*C₂*(1+S)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro R hR c P hP hPc a b ha hb u hres g hg hgn
  let a' (z : Plane) := a z-u.linearJet z
  let b' (z : Plane) := b z-u.quadraticJet z
  let g' (z : Plane) := quadraticCharacter (-u.eval z)*g z
  let G := selectedAnnulusAdjoint k R P a' b' g'
  have hχ : Continuous quadraticCharacter := by unfold quadraticCharacter; fun_prop
  have ha' : Measurable a' := ha.sub (phaseJets_continuous u).1.measurable
  have hb' : Measurable b' := hb.sub (phaseJets_continuous u).2.measurable
  have hg' : Measurable g' := (hχ.comp (phaseEval_continuous u).neg).measurable.mul hg
  have hgn' (z : Plane) : ‖g' z‖ₑ ≤ P.indicator (fun _ => (1:ℝ≥0∞)) z := by
    simpa only [g',← ofReal_norm,norm_mul,norm_quadraticCharacter,one_mul] using hgn z
  have hG := selectedAnnulusAdjoint_measurable hk.continuous.measurable R hP ha' hb' hg'
  refine ⟨G,hG,selectedAnnulusAdjoint_conjugation k R P a b u g,
    fun w hw => selectedAnnulusAdjoint_eq_zero_of_notMem hR hL hks hPc a' b' g' hw,
    selectedAnnulusAdjoint_lintegral_enorm_le hk.continuous.measurable R P a' b' hP hgn',?_⟩
  intro A hA
  have hA' : 0 < A := by linarith
  let K := parabolicScaledKernel ψ (R/A)
  have hKi : Integrable K := integrable_parabolicScaledKernel ψ (div_pos hR hA')
  have hKm : Measurable K := (parabolicKernel_contDiff ψ (R/A)).continuous.measurable
  let β (n : ℤ) := C₂/(1+|(n:ℝ)|)^5
  let q (n : ℤ) (z : Plane) := star (residualCoefficient hL hLT false (R*a' z,R^2*b' z) n)*g' z
  let F (n : ℤ) := annularModeAdjoint k T R n (q n)
  let W (n : ℤ) := F n-planeConvolution K (F n)
  have hPfin : volume P < ⊤ := (measure_mono hPc).trans_lt (by
    rw [volume_parabolicBox c hR.le]; exact ENNReal.ofReal_lt_top)
  have hβ₀ (n : ℤ) : 0 ≤ β n := by dsimp [β]; positivity
  have hβs : Summable β := ((summable_integer_decay (by decide : 1 < 5)).mul_left C₂).congr
    (fun n => by simp [β,div_eq_mul_inv])
  have hCoeff' (z : Plane) (hz : z ∈ P) (n : ℤ) :
      ‖residualCoefficient hL hLT false (R*a' z,R^2*b' z) n‖ ≤ β n := by
    simpa only [β,Bool.false_eq_true,ite_false,mul_one] using hCoeff hR (le_refl R) (hres z hz) false n
  have hqm (n : ℤ) : Measurable (q n) :=
    (continuous_star.measurable.comp ((residualCoefficient_measurable hL hLT false n).comp
      ((ha'.const_mul _).prodMk (hb'.const_mul _)))).mul hg'
  obtain ⟨hg'₁,hg'₀⟩ := bound_of_indicator_enorm_le hgn'
  have hqn (n : ℤ) (z : Plane) : ‖q n z‖ ≤ β n := by
    by_cases hz : z ∈ P
    · simp only [q,norm_mul,norm_star]
      exact (mul_le_mul_of_nonneg_left (hg'₁ z) (norm_nonneg _)).trans (by simpa only [mul_one] using hCoeff' z hz n)
    · simpa [q,hg'₀ z hz] using hβ₀ n
  have hq₂ (n : ℤ) : eLpNorm (q n) 2 volume ≤ ENNReal.ofReal (β n)*volume P^(1/2:ℝ) :=
    eLpNorm_two_le_of_indicator_bound (hqm n) hP (hβ₀ n) (hqn n)
      (fun z hz => by simp [q,hg'₀ z hz])
  have hqmem (n : ℤ) : MemLp (q n) 2 volume :=
    (hq₂ n).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hPfin.ne))
  have hFm (n : ℤ) : Measurable (F n) := measurable_annularModeAdjoint hk.continuous.measurable T R n (hqm n)
  have hWm (n : ℤ) : Measurable (W n) := (hFm n).sub (planeConvolution_measurable hKm (hFm n))
  have hF (z : Plane) : HasSum (fun n => F n z) (G z) :=
    hasSum_selectedAnnulusAdjoint_modes hk.continuous.measurable hki hR hL hLT hC₀ hks P ha' hb'
      hres hg' hgn' hC₂ hCoeff' z
  let M := ∫ t : ℝ, ‖k t‖
  have hPsum (z : Plane) : HasSum (fun n => planeConvolution K (F n) z) (planeConvolution K G z) :=
    hasSum_planeConvolution_of_bound hKm hKi hFm hF (hβs.mul_left M)
      (fun n y => annularModeAdjoint_norm_le hki T R n (hqn n) y) z
  let D := C₁*C₂*(Real.sqrt A)⁻¹
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hWn (n : ℤ) : eLpNorm (W n) 2 volume ≤ ENNReal.ofReal (D*e n)*volume P^(1/2:ℝ) := by
    have h := hTail hR hA' n (hqm n) (hqmem n)
    refine h.trans ((mul_le_mul_right (hq₂ n) _).trans_eq ?_)
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    congr 2
    unfold D e β
    have hn : 1+|(n:ℝ)| ≠ 0 := by positivity
    field_simp
  have hsum : (∑' n, eLpNorm (W n) 2 volume) ≤ ENNReal.ofReal (C*(Real.sqrt A)⁻¹)*volume P^(1/2:ℝ) := by
    refine (ENNReal.tsum_le_tsum hWn).trans ?_
    rw [ENNReal.tsum_mul_right,← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hD (he₀ n)) (he.mul_left D),
      he.tsum_mul_left]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    change D*S ≤ _
    have hle := mul_le_mul_of_nonneg_left (by linarith : S ≤ 1+S) hD
    refine hle.trans_eq ?_
    unfold D C
    ring
  exact eLpNorm_two_hasSum_le hWm (hG.sub (planeConvolution_measurable hKm hG))
    (fun z => (hF z).sub (hPsum z)) hsum

/-- Points in an output mask matched within a given tolerance by a reference phase. -/
def annulusMatchingSet (r C : ℝ) (a b : Plane → ℝ) (S : Set Plane)
    (u : PhasePolynomial) : Set Plane :=
  {z ∈ S | annulusResidualDistance r a b u z ≤ C}

theorem measurableSet_annulusMatchingSet (r C : ℝ) {a b : Plane → ℝ}
    (ha : Measurable a) (hb : Measurable b) {S : Set Plane} (hS : MeasurableSet S)
    (u : PhasePolynomial) : MeasurableSet (annulusMatchingSet r C a b S u) := by
  have he := phaseJets_continuous u
  apply hS.inter
  have hm : Measurable (annulusResidualDistance r a b u) := by
    unfold annulusResidualDistance
    exact ((continuous_abs.measurable.comp (ha.sub he.1.measurable)).const_mul r).add
      ((continuous_abs.measurable.comp (hb.sub he.2.measurable)).const_mul (r^2))
  exact measurableSet_le hm measurable_const

private theorem annulusMatchingSet_mono {S S' : Set Plane} (h : S ⊆ S')
    (r C : ℝ) (a b : Plane → ℝ) (u : PhasePolynomial) :
    annulusMatchingSet r C a b S u ⊆ annulusMatchingSet r C a b S' u :=
  fun _ hz => ⟨h hz.1,hz.2⟩

private structure FiniteAnnulusPass (r C τ : ℝ) (a b : Plane → ℝ) (S : Set Plane) (N : ℕ) where
  remaining : Set Plane
  part : Fin N → Set Plane
  phase : Fin N → PhasePolynomial
  remaining_measurable : MeasurableSet remaining
  part_measurable : ∀ i, MeasurableSet (part i)
  remaining_subset : remaining ⊆ S
  part_subset : ∀ i, part i ⊆ annulusMatchingSet r C a b S (phase i)
  part_mass : ∀ i, (part i).Nonempty → τ ≤ volume.real (part i)
  disjoint_parts : Pairwise (fun i j => Disjoint (part i) (part j))
  disjoint_remaining : ∀ i, Disjoint remaining (part i)
  cover : S = remaining ∪ ⋃ i, part i
  terminal : ∀ u, volume.real (annulusMatchingSet r C a b remaining u) < τ

private def emptyAnnulusPass {r C τ : ℝ} {a b : Plane → ℝ} {S : Set Plane} {N : ℕ}
    (hS : MeasurableSet S) (hterm : ∀ u, volume.real (annulusMatchingSet r C a b S u) < τ) :
    FiniteAnnulusPass r C τ a b S N where
  remaining := S
  part := fun _ => ∅
  phase := fun _ => ⟨0,0,0,0,0⟩
  remaining_measurable := hS
  part_measurable := fun _ => MeasurableSet.empty
  remaining_subset := Subset.rfl
  part_subset := fun _ => empty_subset _
  part_mass := fun _ h => h.elim (fun _ h => h.elim)
  disjoint_parts := fun _ _ _ => by simp
  disjoint_remaining := fun _ => by simp
  cover := by simp
  terminal := hterm

private theorem exists_finiteAnnulusPass {r C τ : ℝ} (_hτ : 0 < τ)
    {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b) (N : ℕ)
    {S : Set Plane} (hS : MeasurableSet S) (hSf : volume S ≠ ⊤)
    (hN : volume.real S < ((N:ℝ)+1)*τ) :
    Nonempty (FiniteAnnulusPass r C τ a b S N) := by
  induction N generalizing S with
  | zero =>
    refine ⟨emptyAnnulusPass hS (fun u => ?_)⟩
    exact (measureReal_mono (fun _ hz => hz.1) hSf).trans_lt (by simpa using hN)
  | succ N ih =>
    by_cases hterm : ∀ u, volume.real (annulusMatchingSet r C a b S u) < τ
    · exact ⟨emptyAnnulusPass hS hterm⟩
    push Not at hterm
    obtain ⟨u,hu⟩ := hterm
    let P := annulusMatchingSet r C a b S u
    have hPsub : P ⊆ S := fun _ hz => hz.1
    have hP := measurableSet_annulusMatchingSet r C ha hb hS u
    have hFin : volume (S \ P) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset hSf
    have hR : volume.real (S \ P) < ((N:ℝ)+1)*τ := by
      rw [measureReal_sdiff hPsub hP hSf]
      rw [Nat.cast_succ] at hN
      nlinarith only [hN,hu]
    obtain ⟨D⟩ := ih (hS.diff hP) hFin hR
    let parts : Fin (N+1) → Set Plane := Fin.cases P D.part
    let phases : Fin (N+1) → PhasePolynomial := Fin.cases u D.phase
    refine ⟨⟨D.remaining,parts,phases,D.remaining_measurable,?_,D.remaining_subset.trans sdiff_subset,
      ?_,?_,?_,?_,?_,D.terminal⟩⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [parts] using hP
      · simpa [parts] using D.part_measurable j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Subset.rfl
      · exact (D.part_subset j).trans (annulusMatchingSet_mono sdiff_subset r C a b (D.phase j))
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact fun _ => hu
      · exact D.part_mass j
    · intro i j hij
      revert j
      refine Fin.cases ?_ (fun i' => ?_) i
      · intro j
        refine Fin.cases (fun h => False.elim (h rfl)) (fun j' _ => ?_) j
        exact disjoint_sdiff_right.mono_right ((D.part_subset j').trans (fun _ hz => hz.1))
      · intro j
        refine Fin.cases (fun _ => ?_) (fun j' h => ?_) j
        · exact disjoint_sdiff_left.mono_left ((D.part_subset i').trans (fun _ hz => hz.1))
        · exact D.disjoint_parts (fun he => h (congr_arg Fin.succ he))
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact disjoint_sdiff_left.mono_left D.remaining_subset
      · exact D.disjoint_remaining j
    · have hUnion : (⋃ i, parts i) = P ∪ ⋃ j, D.part j := by
        ext z
        simp only [mem_iUnion,mem_union]
        constructor
        · rintro ⟨i,hi⟩
          exact Fin.cases (fun hi => Or.inl hi) (fun j hj => Or.inr ⟨j,hj⟩) i hi
        · rintro (hz | ⟨j,hj⟩)
          · exact ⟨0,hz⟩
          · exact ⟨j.succ,hj⟩
      rw [hUnion]
      have he : S = P ∪ (S \ P) := by rw [union_sdiff_self,union_eq_self_of_subset_left hPsub]
      calc
        S = P ∪ (S \ P) := he
        _ = P ∪ (D.remaining ∪ ⋃ j, D.part j) := congrArg (fun S' : Set Plane => P ∪ S') D.cover
        _ = _ := by ac_rfl

private def constantJetPhase (α β : ℝ) : PhasePolynomial :=
  ⟨α,β,-β,0,0⟩

private theorem constantJetPhase_jets (α β : ℝ) (z : Plane) :
    (constantJetPhase α β).linearJet z = α ∧ (constantJetPhase α β).quadraticJet z = β := by
  constructor <;> simp [constantJetPhase,PhasePolynomial.linearJet,PhasePolynomial.quadraticJet]; ring

private theorem exists_rational_matching_phase {r C : ℝ} (hr : 0 < r) (hC : 1 ≤ C)
    (a b : Plane → ℝ) (z : Plane) :
    ∃ q : ℚ × ℚ, annulusResidualDistance r a b (constantJetPhase q.1 q.2) z ≤ C := by
  have h₁ : 0 < 1/(4*r) := by positivity
  have h₂ : 0 < 1/(4*r^2) := by positivity
  obtain ⟨α,hα₁,hα₂⟩ := exists_rat_btwn (show a z-1/(4*r) < a z+1/(4*r) by linarith)
  obtain ⟨β,hβ₁,hβ₂⟩ := exists_rat_btwn (show b z-1/(4*r^2) < b z+1/(4*r^2) by linarith)
  refine ⟨(α,β),?_⟩
  unfold annulusResidualDistance
  rw [(constantJetPhase_jets (α:ℝ) (β:ℝ) z).1,(constantJetPhase_jets (α:ℝ) (β:ℝ) z).2]
  have ha : |a z-(α:ℝ)| ≤ 1/(4*r) := abs_le.mpr ⟨by linarith,by linarith⟩
  have hb : |b z-(β:ℝ)| ≤ 1/(4*r^2) := abs_le.mpr ⟨by linarith,by linarith⟩
  calc
    _ ≤ r*(1/(4*r))+r^2*(1/(4*r^2)) :=
      add_le_add (mul_le_mul_of_nonneg_left ha hr.le) (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
    _ = 1/2 := by field_simp; norm_num
    _ ≤ C := by linarith

/-- Countable passes at one rectangle, with finitely many matched parts per pass.
    Empty slots permit a uniform bound of 2^j on the number of parts. -/
structure AnnulusMassPartition (r C : ℝ) (a b : Plane → ℝ) (E : Set Plane) where
  remaining : ℕ → Set Plane
  part : (j : ℕ) → Fin (2^j) → Set Plane
  phase : (j : ℕ) → Fin (2^j) → PhasePolynomial
  remaining_zero : remaining 0 = E
  remaining_measurable : ∀ j, MeasurableSet (remaining j)
  part_measurable : ∀ j i, MeasurableSet (part j i)
  remaining_antitone : Antitone remaining
  split : ∀ j, remaining j = remaining (j+1) ∪ ⋃ i, part j i
  part_subset : ∀ j i, part j i ⊆ annulusMatchingSet r C a b (remaining j) (phase j i)
  part_mass : ∀ j i, (part j i).Nonempty → r^3/(2:ℝ)^j ≤ volume.real (part j i)
  disjoint_parts : Pairwise (fun i j : Σ j : ℕ, Fin (2^j) => Disjoint (part i.1 i.2) (part j.1 j.2))
  terminal : ∀ j u, volume.real (annulusMatchingSet r C a b (remaining (j+1)) u) < r^3/(2:ℝ)^j
  null_remainder : volume (⋂ j, remaining j) = 0

theorem exists_annulusMassPartition {r C : ℝ} (hr : 0 < r) (hC : 1 ≤ C)
    {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b) {E : Set Plane}
    (hE : MeasurableSet E) (hEf : volume E ≠ ⊤) (hEV : volume.real E ≤ r^3) :
    Nonempty (AnnulusMassPartition r C a b E) := by
  let τ (j : ℕ) : ℝ := r^3/(2:ℝ)^j
  have hτ (j : ℕ) : 0 < τ j := by dsimp [τ]; positivity
  let B := {S : Set Plane // MeasurableSet S ∧ S ⊆ E}
  have finitePass (j : ℕ) (s : B) : Nonempty (FiniteAnnulusPass r C (τ j) a b s.1 (2^j)) := by
    apply exists_finiteAnnulusPass (hτ j) ha hb _ s.2.1 (measure_ne_top_of_subset s.2.2 hEf)
    have hμ := (measureReal_mono s.2.2 hEf).trans hEV
    have he : (((2^j:ℕ):ℝ)+1)*τ j = r^3+τ j := by
      push_cast
      rw [add_mul,one_mul]
      congr 1
      dsimp [τ]
      field_simp
    rw [he]
    linarith [hτ j]
  let D₀ (j : ℕ) (s : B) := Classical.choice (finitePass j s)
  let s : ℕ → B := fun j => Nat.rec ⟨E,hE,Subset.rfl⟩
    (fun n S => ⟨(D₀ n S).remaining,(D₀ n S).remaining_measurable,
      (D₀ n S).remaining_subset.trans S.2.2⟩) j
  let R (j : ℕ) := (s j).1
  let D (j : ℕ) := D₀ j (s j)
  let P (j : ℕ) := (D j).part
  let U (j : ℕ) := (D j).phase
  have hR₀ : R 0 = E := rfl
  have hRs (j : ℕ) : R (j+1) = (D j).remaining := rfl
  have hRm (j : ℕ) : MeasurableSet (R j) := (s j).2.1
  have hRA : Antitone R := antitone_nat_of_succ_le fun j => (D j).remaining_subset
  have hP₀ (j : ℕ) (i : Fin (2^j)) : P j i ⊆ R j :=
    (D j).part_subset i |>.trans (fun _ hz => hz.1)
  have hterm (j : ℕ) (u : PhasePolynomial) :
      volume.real (annulusMatchingSet r C a b (R (j+1)) u) < τ j := (D j).terminal u
  have hdisj : Pairwise (fun i j : Σ j : ℕ, Fin (2^j) => Disjoint (P i.1 i.2) (P j.1 j.2)) := by
    have hcross {j k : ℕ} (h : j < k) (i : Fin (2^j)) (l : Fin (2^k)) : Disjoint (P j i) (P k l) :=
      ((D j).disjoint_remaining i).symm.mono_right ((hP₀ k l).trans (hRA h))
    rintro ⟨j,i⟩ ⟨k,l⟩ hne
    rcases lt_trichotomy j k with h | h | h
    · exact hcross h i l
    · subst k
      exact (D j).disjoint_parts (fun he => hne (by cases he; rfl))
    · exact (hcross h l i).symm
  let F := ⋂ j, R j
  have hF : ∀ j, F ⊆ R j := subset_iInter_iff.mp Subset.rfl
  have hτt : Tendsto τ atTop (𝓝 0) := by
    simpa only [τ,div_eq_mul_inv,← inv_pow, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
        (by norm_num : (2:ℝ)⁻¹ < 1)).const_mul (r^3)
  have hnull (u : PhasePolynomial) : volume (annulusMatchingSet r C a b F u) = 0 := by
    have hfin (j : ℕ) : volume (R j) ≠ ⊤ := measure_ne_top_of_subset (s j).2.2 hEf
    have hm (j : ℕ) : volume.real (annulusMatchingSet r C a b F u) ≤ τ j := by
      have hsub := annulusMatchingSet_mono (hF (j+1)) r C a b u
      exact (measureReal_mono hsub (measure_ne_top_of_subset (fun _ hz => hz.1) (hfin (j+1)))).trans (hterm j u).le
    have hzero : volume.real (annulusMatchingSet r C a b F u) = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hτt hm) ENNReal.toReal_nonneg
    exact ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right
      (measure_ne_top_of_subset (fun z hz => (s 0).2.2 (hF 0 hz.1)) hEf)
  have hFn : volume F = 0 := by
    have hc : F ⊆ ⋃ q : ℚ × ℚ, annulusMatchingSet r C a b F (constantJetPhase q.1 q.2) := by
      intro z hz
      obtain ⟨q,hq⟩ := exists_rational_matching_phase hr hC a b z
      exact mem_iUnion.mpr ⟨q,hz,hq⟩
    exact le_antisymm ((measure_mono hc).trans_eq (measure_iUnion_null fun q => hnull (constantJetPhase q.1 q.2))) zero_le
  exact ⟨⟨R,P,U,hR₀,hRm,fun j => (D j).part_measurable,hRA,fun j => (D j).cover,
    fun j => (D j).part_subset,fun j => (D j).part_mass,hdisj,hterm,hFn⟩⟩

theorem dyadicRectangle_eq_physical (i : ℤ) (u : ℤ × ℤ) :
    dyadicRectangle i u.1 u.2 = physicalRectangle (dyadicCorner i u.1 u.2) ((2:ℝ)^i) := by
  unfold dyadicRectangle physicalRectangle dyadicCorner gridInterval
  congr 2 <;> ring

private theorem dyadicRectangle_disjoint (i : ℤ) :
    Pairwise (fun u v : ℤ × ℤ => Disjoint (dyadicRectangle i u.1 u.2) (dyadicRectangle i v.1 v.2)) := by
  intro u v hn
  apply Set.disjoint_left.mpr
  intro z hu hv
  obtain ⟨w,hw,huni⟩ := dyadicRectangle_partition i z
  exact hn ((huni u hu).trans (huni v hv).symm)

private theorem enlargedDyadic_overlap_le (L : ℝ) (hL : 1 ≤ L) :
    ∃ N : ℕ, ∀ (i : ℤ) (z : Plane),
      (∑' u : ℤ × ℤ, (enlargedPhysicalRectangle L (dyadicCorner i u.1 u.2) ((2:ℝ)^i)).indicator
        (fun _ => (1:ℝ≥0∞)) z) ≤ N := by
  let M : ℤ := ⌈L+L^2+3⌉
  let N := ((2*M+1).toNat)^2
  refine ⟨N,?_⟩
  intro i z
  let r : ℝ := (2:ℝ)^i
  have hr : 0 < r := by dsimp [r]; positivity
  let a : ℤ := ⌊z.1/r⌋
  let b : ℤ := ⌊z.2/r^2⌋
  let I := Finset.Icc (a-M) (a+M)
  let J := Finset.Icc (b-M) (b+M)
  let U := I.product J
  let S (u : ℤ × ℤ) := enlargedPhysicalRectangle L (dyadicCorner i u.1 u.2) r
  have hM : L+L^2+3 ≤ (M:ℝ) := Int.le_ceil _
  have hM₀ : 0 ≤ M := by exact_mod_cast (show 0 ≤ (M:ℝ) by nlinarith)
  have hcard : U.card = N := by
    change (I ×ˢ J).card = N
    unfold I J N
    rw [Finset.card_product,Int.card_Icc,Int.card_Icc]
    rw [show a+M+1-(a-M)=2*M+1 by omega,show b+M+1-(b-M)=2*M+1 by omega,pow_two]
  have hsub (u : ℤ × ℤ) (hz : z ∈ S u) : u ∈ U := by
    obtain ⟨hx,hy⟩ := hz
    change (u.1:ℝ)*r-r*L ≤ z.1 ∧ z.1 ≤ (u.1:ℝ)*r+r*(1+L) at hx
    change (u.2:ℝ)*r^2-r^2*L^2 ≤ z.2 ∧ z.2 ≤ (u.2:ℝ)*r^2+r^2*(1+L^2) at hy
    have hx₁ : (u.1:ℝ)-L ≤ z.1/r := (le_div_iff₀ hr).mpr (by linarith [hx.1])
    have hx₂ : z.1/r ≤ (u.1:ℝ)+1+L := (div_le_iff₀ hr).mpr (by linarith [hx.2])
    have hy₁ : (u.2:ℝ)-L^2 ≤ z.2/r^2 := (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by linarith [hy.1])
    have hy₂ : z.2/r^2 ≤ (u.2:ℝ)+1+L^2 := (div_le_iff₀ (sq_pos_of_pos hr)).mpr (by linarith [hy.2])
    have ha₁ : (a:ℝ) ≤ z.1/r := Int.floor_le _
    have ha₂ : z.1/r < (a:ℝ)+1 := Int.lt_floor_add_one _
    have hb₁ : (b:ℝ) ≤ z.2/r^2 := Int.floor_le _
    have hb₂ : z.2/r^2 < (b:ℝ)+1 := Int.lt_floor_add_one _
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast (show (a:ℝ)-M ≤ (u.1:ℝ) by nlinarith),
        by exact_mod_cast (show (u.1:ℝ) ≤ (a:ℝ)+M by nlinarith)⟩,
      Finset.mem_Icc.mpr ⟨by exact_mod_cast (show (b:ℝ)-M ≤ (u.2:ℝ) by nlinarith),
        by exact_mod_cast (show (u.2:ℝ) ≤ (b:ℝ)+M by nlinarith)⟩⟩
  change (∑' u, (S u).indicator (fun _ => (1:ℝ≥0∞)) z) ≤ N
  have hzero (u : ℤ × ℤ) (hu : u ∉ U) :
      (S u).indicator (fun _ => (1:ℝ≥0∞)) z = 0 :=
    Set.indicator_of_notMem (mt (hsub u) hu) _
  rw [tsum_eq_sum hzero,← hcard]
  calc
    _ ≤ ∑ u ∈ U, (1:ℝ≥0∞) := Finset.sum_le_sum fun u _ => by
      by_cases hu : z ∈ S u <;> simp [hu]
    _ = _ := by simp

theorem selectedAnnulus_eq_localizedAnnulusTransform (k : ℝ → ℂ) (r : ℝ)
    (E : Set Plane) (a b : Plane → ℝ) (f : Plane → ℂ) :
    selectedAnnulus k r E a b f = localizedAnnulusTransform k r E a b f := by
  funext z
  by_cases hz : z ∈ E
  · unfold selectedAnnulus selectedAnnulusWeight localizedAnnulusTransform annulusDisplacement
    simp only [indicator_of_mem hz,mul_one]
    apply integral_congr_ae
    filter_upwards with t
    congr 3
    ring
  · simp [selectedAnnulus,selectedAnnulusWeight,localizedAnnulusTransform,hz]

theorem selectedAnnulus_measurable {k : ℝ → ℂ} (hk : Measurable k) (r : ℝ)
    {E : Set Plane} (hE : MeasurableSet E) {a b : Plane → ℝ} (ha : Measurable a)
    (hb : Measurable b) {f : Plane → ℂ} (hf : Measurable f) :
    Measurable (selectedAnnulus k r E a b f) := by
  have hm := (measurable_selectedAnnulusWeight hk r hE ha hb).mul
    (hf.comp (measurable_fst.sub ((continuous_annulusDisplacement r).measurable.comp measurable_snd)))
  exact hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ)) |>.measurable

private theorem selectedAnnulus_mask_inter (k : ℝ → ℂ) (r : ℝ) (E B : Set Plane)
    (a b : Plane → ℝ) (f : Plane → ℂ) :
    selectedAnnulus k r (E∩B) a b f = B.indicator (selectedAnnulus k r E a b f) := by
  simp_rw [selectedAnnulus_eq_localizedAnnulusTransform,localizedAnnulusTransform]
  rw [Set.indicator_indicator,inter_comm]

private theorem eLpNorm_two_sq_eq_lintegral {f : Plane → ℂ} (hf : Measurable f) :
    (eLpNorm f 2 volume)^2 = ∫⁻ z : Plane, ‖f z‖ₑ ^ (2:ℕ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num

private theorem eLpNorm_two_sq_indicator {f : Plane → ℂ} (hf : Measurable f)
    {S : Set Plane} (hS : MeasurableSet S) :
    (eLpNorm (S.indicator f) 2 volume)^2 = ∫⁻ z in S, ‖f z‖ₑ ^ (2:ℕ) := by
  rw [eLpNorm_two_sq_eq_lintegral (hf.indicator hS),← lintegral_indicator hS]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ S <;> simp [hz]

/-- Fixed-width selected operators with small phase agreement on each grid
    rectangle have small L² norm uniformly in the width. -/
theorem fixedWidthAnnulus_matching_le (k : ℝ → ℂ) (hk : ContDiff ℝ (⊤ : ℕ∞) k)
    (hkc : HasCompactSupport k) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧
      ∀ (i : ℤ) {E : Set Plane}, MeasurableSet E → ∀ {a b : Plane → ℝ}, Measurable a → Measurable b →
      ∀ {η : ℝ}, 0 ≤ η →
        (∀ (u : ℤ × ℤ) (q : PhasePolynomial),
          volume.real (annulusMatchingSet ((2:ℝ)^i) C₀ a b (E∩dyadicRectangle i u.1 u.2) q) ≤
            η*((2:ℝ)^i)^3) →
        ∀ {f : Plane → ℂ}, Measurable f → MemLp f 2 volume →
        eLpNorm (selectedAnnulus k ((2:ℝ)^i) E a b f) 2 volume ≤
          ENNReal.ofReal (C*η^θ)*eLpNorm f 2 volume := by
  obtain ⟨C,θ,L,hC,hθ,hL,hloc⟩ := localizedAnnulusInverse hk hkc
  obtain ⟨N,hN⟩ := enlargedDyadic_overlap_le L hL
  let D := C*((N:ℝ)+1)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,θ,hD,hθ,?_⟩
  intro i E hE a b ha hb η hη hmatch f hf hf₂
  let r : ℝ := (2:ℝ)^i
  have hr : 0 < r := by dsimp [r]; positivity
  let B (u : ℤ × ℤ) := dyadicRectangle i u.1 u.2
  let S (u : ℤ × ℤ) := enlargedPhysicalRectangle L (dyadicCorner i u.1 u.2) r
  let E' (u : ℤ × ℤ) := E∩B u
  let F := selectedAnnulus k r E a b f
  let F' (u : ℤ × ℤ) := selectedAnnulus k r (E' u) a b f
  let Q := ENNReal.ofReal (C*η^θ)
  have hQ : 0 ≤ C*η^θ := mul_nonneg hC.le (Real.rpow_nonneg hη _)
  have hBm (u : ℤ × ℤ) : MeasurableSet (B u) := measurableSet_Ico.prod measurableSet_Ico
  have hSm (u : ℤ × ℤ) : MeasurableSet (S u) := measurableSet_Icc.prod measurableSet_Icc
  have hEm (u : ℤ × ℤ) : MeasurableSet (E' u) := hE.inter (hBm u)
  have hF : Measurable F := selectedAnnulus_measurable hk.continuous.measurable r hE ha hb hf
  have hBfin (u : ℤ × ℤ) : volume (B u) ≠ ⊤ := by
    unfold B
    rw [dyadicRectangle_eq_physical i u,volume_physicalRectangle _ hr.le]
    exact ENNReal.ofReal_ne_top
  have hloc₂ (u : ℤ × ℤ) :
      (eLpNorm (F' u) 2 volume)^2 ≤ Q^2*(∫⁻ z in S u, ‖f z‖ₑ ^ (2:ℕ)) := by
    have hefin := measure_ne_top_of_subset (inter_subset_right : E' u ⊆ B u) (hBfin u)
    have hfrac : annulusPhaseFraction r (E' u) a b ≤ η := by
      unfold annulusPhaseFraction
      let : Nonempty PhasePolynomial := ⟨constantJetPhase 0 0⟩
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨q,rfl⟩
      apply (div_le_iff₀ (by positivity : 0 < r^3)).mpr
      have hsub : annulusPhaseCell r (E' u) a b q ⊆ annulusMatchingSet r C₀ a b (E' u) q :=
        fun _ hz => ⟨hz.1,hz.2.trans hC₀⟩
      exact (measureReal_mono hsub (measure_ne_top_of_subset (fun _ hz => hz.1) hefin)).trans (hmatch u q)
    have hloc' := hloc (dyadicCorner i u.1 u.2) r hr (E' u) (hEm u)
      (inter_subset_right.trans (dyadicRectangle_eq_physical i u).le) a b
      ha.aemeasurable hb.aemeasurable f hf (hf₂.mono_measure Measure.restrict_le_self)
    have hNrm : eLpNorm (F' u) 2 volume ≤ Q*eLpNorm ((S u).indicator f) 2 volume := by
      unfold F'
      rw [selectedAnnulus_eq_localizedAnnulusTransform]
      refine hloc'.trans (mul_le_mul_left ?_ _)
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (Real.sSup_nonneg (by rintro _ ⟨q,rfl⟩; positivity)) hfrac hθ.le) hC.le
    simpa only [mul_pow,eLpNorm_two_sq_indicator hf (hSm u)] using
      (pow_le_pow_left' hNrm (2:ℕ))
  have hBu : (⋃ u, B u) = univ := by
    ext z
    simp only [mem_iUnion,mem_univ,iff_true]
    exact (dyadicRectangle_partition i z).exists
  have henergy :
      (eLpNorm F 2 volume)^2 = ∑' u, (eLpNorm (F' u) 2 volume)^2 := by
    rw [eLpNorm_two_sq_eq_lintegral hF]
    calc
      _ = ∫⁻ z in ⋃ u, B u, ‖F z‖ₑ ^ (2:ℕ) := by rw [hBu,Measure.restrict_univ]
      _ = ∑' u, ∫⁻ z in B u, ‖F z‖ₑ ^ (2:ℕ) :=
        lintegral_iUnion hBm (dyadicRectangle_disjoint i) _
      _ = _ := by
        congr 1
        funext u
        unfold F' E'
        rw [selectedAnnulus_mask_inter, eLpNorm_two_sq_indicator hF (hBm u)]
  have hSsum : (∑' u, ∫⁻ z in S u, ‖f z‖ₑ ^ (2:ℕ)) ≤ (N:ℝ≥0∞)*(eLpNorm f 2 volume)^2 := by
    let G (u : ℤ × ℤ) (z : Plane) := (S u).indicator (fun _ => (1:ℝ≥0∞)) z*‖f z‖ₑ ^ (2:ℕ)
    have hG (u : ℤ × ℤ) : Measurable (G u) :=
      (measurable_const.indicator (hSm u)).mul (hf.enorm.pow_const _)
    have he (u : ℤ × ℤ) : (∫⁻ z in S u, ‖f z‖ₑ ^ (2:ℕ)) = ∫⁻ z : Plane, G u z := by
      rw [← lintegral_indicator (hSm u)]
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ S u <;> simp [G,hz]
    simp_rw [he]
    rw [← lintegral_tsum (fun u => (hG u).aemeasurable),eLpNorm_two_sq_eq_lintegral hf,
      ← lintegral_const_mul'' _ (hf.enorm.pow_const (2:ℕ)).aemeasurable]
    apply lintegral_mono
    intro z
    change (∑' u, (S u).indicator (fun _ => (1:ℝ≥0∞)) z * ‖f z‖ₑ ^ (2:ℕ)) ≤ N * ‖f z‖ₑ ^ (2:ℕ)
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul_left (hN i z) _
  have hresult : (eLpNorm F 2 volume)^2 ≤
      (ENNReal.ofReal (D*η^θ)*eLpNorm f 2 volume)^2 := by
    rw [henergy]
    refine (ENNReal.tsum_le_tsum hloc₂).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right hSsum _).trans ?_
    have he : ENNReal.ofReal (D*η^θ) = Q*ENNReal.ofReal ((N:ℝ)+1) := by
      unfold D Q
      rw [show C*((N:ℝ)+1)*η^θ = (C*η^θ)*((N:ℝ)+1) by ring,
        ENNReal.ofReal_mul hQ]
    rw [he,mul_pow,mul_pow,mul_assoc]
    apply mul_le_mul_right
    apply mul_le_mul_left
    have hN' : (N:ℝ≥0∞) ≤ ENNReal.ofReal ((N:ℝ)+1)^2 := by
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (N:ℝ)])
    exact hN'
  have h := ENNReal.rpow_le_rpow hresult (by norm_num : (0:ℝ) ≤ 1/2)
  simp only [← ENNReal.rpow_natCast,← ENNReal.rpow_mul] at h
  norm_num at h
  exact h

/-- Greedy mass passes on all the grid rectangles at a fixed width. The
    pieces are disjoint and exhaust the mask up to a null set. -/
theorem massPasses (k : ℝ → ℂ) (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hkc : HasCompactSupport k)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ ∀ (i : ℤ) {E : Set Plane}, MeasurableSet E →
      ∀ {a b : Plane → ℝ}, Measurable a → Measurable b →
      ∃ D : ∀ u : ℤ × ℤ, AnnulusMassPartition ((2:ℝ)^i) C₀ a b (E∩dyadicRectangle i u.1 u.2),
        let V (j : ℕ) := ⋃ u : ℤ × ℤ, ⋃ l : Fin (2^j), (D u).part j l
        (Pairwise (fun v w : Σ _u : ℤ × ℤ, Σ j : ℕ, Fin (2^j) =>
          Disjoint ((D v.1).part v.2.1 v.2.2) ((D w.1).part w.2.1 w.2.2))) ∧
        volume (E \ ⋃ j, V j) = 0 ∧
        ∀ j : ℕ, MeasurableSet (V j) ∧
          ∀ {f : Plane → ℂ}, Measurable f → MemLp f 2 volume →
          eLpNorm (selectedAnnulus k ((2:ℝ)^i) (V j) a b f) 2 volume ≤
            ENNReal.ofReal (C*(2:ℝ)^(-θ*(j:ℝ)))*eLpNorm f 2 volume := by
  obtain ⟨C,θ,hC,hθ,hmatch⟩ := fixedWidthAnnulus_matching_le k hk hkc hC₀
  refine ⟨C*(2:ℝ)^θ,θ,by positivity,hθ,?_⟩
  intro i E hE a b ha hb
  let r : ℝ := (2:ℝ)^i
  have hr : 0 < r := by dsimp [r]; positivity
  let B (u : ℤ × ℤ) := dyadicRectangle i u.1 u.2
  let F (u : ℤ × ℤ) := E∩B u
  have hBm (u : ℤ × ℤ) : MeasurableSet (B u) := measurableSet_Ico.prod measurableSet_Ico
  have hBV (u : ℤ × ℤ) : volume (B u) = ENNReal.ofReal (r^3) :=
    (congrArg volume (dyadicRectangle_eq_physical i u)).trans (volume_physicalRectangle _ hr.le)
  have hBfin (u : ℤ × ℤ) : volume (B u) ≠ ⊤ := (hBV u).trans_ne ENNReal.ofReal_ne_top
  have hFpart (u : ℤ × ℤ) : Nonempty (AnnulusMassPartition r C₀ a b (F u)) := by
    refine exists_annulusMassPartition hr hC₀ ha hb (hE.inter (hBm u))
      (measure_ne_top_of_subset inter_subset_right (hBfin u)) ?_
    refine (measureReal_mono inter_subset_right (hBfin u)).trans_eq ?_
    unfold Measure.real
    rw [hBV,ENNReal.toReal_ofReal (by positivity)]
  let D (u : ℤ × ℤ) := Classical.choice (hFpart u)
  let V (j : ℕ) : Set Plane := ⋃ u : ℤ × ℤ, ⋃ l : Fin (2^j), (D u).part j l
  have hDsub (u : ℤ × ℤ) (j : ℕ) : (D u).remaining j ⊆ F u := by
    exact ((D u).remaining_antitone (Nat.zero_le j)).trans (D u).remaining_zero.le
  have hPsub (u : ℤ × ℤ) (j : ℕ) (l : Fin (2^j)) : (D u).part j l ⊆ B u :=
    ((D u).part_subset j l).trans (fun _ hz => (hDsub u j hz.1).2)
  refine ⟨D, ?_, ?_, ?_⟩
  · rintro ⟨v,j,l⟩ ⟨w,j',l'⟩ hne
    by_cases h : v = w
    · subst w
      exact (D v).disjoint_parts (fun h => hne (by cases h; rfl))
    · exact (dyadicRectangle_disjoint i h).mono (hPsub v j l) (hPsub w j' l')
  · have hsubset : E \ (⋃ j, V j) ⊆ ⋃ u : ℤ × ℤ, ⋂ j, (D u).remaining j := by
      intro z hz
      obtain ⟨u,hu,_⟩ := dyadicRectangle_partition i z
      refine mem_iUnion.mpr ⟨u,mem_iInter.mpr ?_⟩
      intro j
      induction j with
      | zero =>
        rw [(D u).remaining_zero]
        exact ⟨hz.1,hu⟩
      | succ j ih =>
        rw [(D u).split j] at ih
        rcases ih with hi | hi
        · exact hi
        · obtain ⟨l,hl⟩ := mem_iUnion.mp hi
          exact False.elim (hz.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨l,hl⟩⟩⟩))
    exact le_antisymm ((measure_mono hsubset).trans_eq
      (measure_iUnion_null fun u => (D u).null_remainder)) zero_le
  · intro j
    have hVm : MeasurableSet (V j) := MeasurableSet.iUnion fun u =>
      MeasurableSet.iUnion fun l => (D u).part_measurable j l
    refine ⟨hVm,?_⟩
    intro f hf hf₂
    let η := 2/(2:ℝ)^j
    have hη : 0 ≤ η := by dsimp [η]; positivity
    have hVr (u : ℤ × ℤ) : V j∩B u ⊆ (D u).remaining j := by
      rintro z ⟨hz,hzu⟩
      obtain ⟨v,hv⟩ := mem_iUnion.mp hz
      obtain ⟨l,hl⟩ := mem_iUnion.mp hv
      have h : v = u := by
        by_contra hne
        exact (Set.disjoint_left.mp (dyadicRectangle_disjoint i hne)) (hPsub v j l hl) hzu
      subst v
      exact ((D u).part_subset j l hl).1
    have hdensity (u : ℤ × ℤ) (q : PhasePolynomial) :
        volume.real (annulusMatchingSet r C₀ a b (V j∩B u) q) ≤ η*r^3 := by
      have hn : volume ((D u).remaining j) ≠ ⊤ :=
        measure_ne_top_of_subset ((hDsub u j).trans inter_subset_right) (hBfin u)
      have hle := measureReal_mono (annulusMatchingSet_mono (hVr u) r C₀ a b q)
        (measure_ne_top_of_subset (fun _ hz => hz.1) hn)
      cases j with
      | zero =>
        have hsub : annulusMatchingSet r C₀ a b ((D u).remaining 0) q ⊆ B u :=
          fun z hz => (hDsub u 0 hz.1).2
        have hh := measureReal_mono hsub (hBfin u)
        have he : volume.real (B u) = r^3 := by unfold Measure.real; rw [hBV,ENNReal.toReal_ofReal (by positivity)]
        have hη' : η = 2 := by simp [η]
        rw [hη']
        linarith [hle,hh,he,pow_nonneg hr.le 3]
      | succ j =>
        refine hle.trans (le_of_lt ((D u).terminal j q) |>.trans_eq ?_)
        unfold η
        rw [pow_succ]
        ring
    have h := hmatch i hVm ha hb hη hdensity hf hf₂
    have he : C*η^θ = C*(2:ℝ)^θ*(2:ℝ)^(-θ*(j:ℝ)) := by
      unfold η
      rw [Real.div_rpow (by norm_num) (by positivity),← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      rw [show -θ*(j:ℝ) = -((j:ℝ)*θ) by ring,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      ring
    simpa only [he] using h

/-- The part of an output mask assigned to one dyadic width. -/
def chosenWidthMask (E : Set Plane) (w : Plane → ℤ) (i : ℤ) : Set Plane :=
  E ∩ w ⁻¹' {i}

theorem chosenWidthMask_measurable {E : Set Plane} (hE : MeasurableSet E)
    {w : Plane → ℤ} (hw : Measurable w) (i : ℤ) : MeasurableSet (chosenWidthMask E w i) :=
  hE.inter (hw (measurableSet_singleton i))

/-- Curve shell with one dyadically chosen width at each active output. -/
noncomputable def selectedWidthAnnulus (k : ℝ → ℂ) (I : Finset ℤ) (E : Set Plane)
    (w : Plane → ℤ) (a b : Plane → ℝ) (f : Plane → ℂ) (z : Plane) : ℂ :=
  ∑ i ∈ I, selectedAnnulus k ((2:ℝ)^i) (chosenWidthMask E w i) a b f z

private theorem selectedAnnulus_zero_of_notMem (k : ℝ → ℂ) (r : ℝ) {E : Set Plane}
    (a b : Plane → ℝ) (f : Plane → ℂ) {z : Plane} (hz : z ∉ E) :
    selectedAnnulus k r E a b f z = 0 := by simp [selectedAnnulus,selectedAnnulusWeight,hz]

open Classical in
theorem selectedWidthAnnulus_apply (k : ℝ → ℂ) (I : Finset ℤ) (E : Set Plane)
    (w : Plane → ℤ) (a b : Plane → ℝ) (f : Plane → ℂ) (z : Plane) :
    selectedWidthAnnulus k I E w a b f z =
      if z ∈ E ∧ w z ∈ I then selectedAnnulus k ((2:ℝ)^w z) univ a b f z else 0 := by
  classical
  unfold selectedWidthAnnulus
  by_cases hz : z ∈ E
  · by_cases hi : w z ∈ I
    · rw [ite_eq_left ⟨hz,hi⟩,Finset.sum_eq_single_of_mem (w z) hi]
      · simp [selectedAnnulus,selectedAnnulusWeight,chosenWidthMask,hz]
      · intro i hi hn
        exact selectedAnnulus_zero_of_notMem k _ a b f (by simp [chosenWidthMask,hn.symm])
    · rw [ite_eq_right (fun h => hi h.2)]
      exact Finset.sum_eq_zero fun i hi' => selectedAnnulus_zero_of_notMem k _ a b f (by
        have hne : w z ≠ i := fun h => hi (h ▸ hi')
        simp [chosenWidthMask,hne])
  · rw [ite_eq_right (fun h => hz h.1)]
    exact Finset.sum_eq_zero fun i _ => selectedAnnulus_zero_of_notMem k _ a b f (by
      simp [chosenWidthMask,hz])

theorem selectedWidthAnnulus_measurable {k : ℝ → ℂ} (hk : Measurable k) (I : Finset ℤ)
    {E : Set Plane} (hE : MeasurableSet E) {w : Plane → ℤ} (hw : Measurable w)
    {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b) {f : Plane → ℂ} (hf : Measurable f) :
    Measurable (selectedWidthAnnulus k I E w a b f) :=
  Finset.measurable_sum _ fun i _ =>
    selectedAnnulus_measurable hk _ (chosenWidthMask_measurable hE hw i) ha hb hf

theorem exists_positive_annularMajorant (k : ℝ → ℂ) (hk : Continuous k)
    (hkc : HasCompactSupport k) :
    ∃ b : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) b ∧ HasCompactSupport b ∧ ∀ t, ‖k t‖ ≤ b t := by
  obtain ⟨R,hR,hzero⟩ := exists_curve_support_radius hkc
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hk.continuousOn
  let A := max 1 C
  have hA : 0 ≤ A := zero_le_one.trans (le_max_left ..)
  let B : ContDiffBump (0:ℝ) := ⟨R,R+1,by linarith,by linarith⟩
  refine ⟨fun t => A*B t,contDiff_const.mul B.contDiff,
    B.hasCompactSupport.mono (fun t => mt (fun h => by change A*B t = 0; rw [h,mul_zero])),?_⟩
  intro t
  change ‖k t‖ ≤ A*B t
  by_cases ht : t ∈ Icc (-R) R
  · have h := B.one_of_mem_closedBall (x := t) (by
      change dist t 0 ≤ R
      rw [Real.dist_eq,sub_zero]
      exact abs_le.mpr ht)
    rw [h,mul_one]
    exact (hC t ht).trans (le_max_right ..)
  · rw [hzero t ht,norm_zero]
    exact mul_nonneg hA B.nonneg

theorem selectedWidthAnnulus_enorm_le_positive (k : ℝ → ℂ) {b₀ : ℝ → ℝ}
    (hb₀ : ∀ t, ‖k t‖ ≤ b₀ t) (I : Finset ℤ) (E : Set Plane) (w : Plane → ℤ)
    (a b : Plane → ℝ) (f : Plane → ℂ) (z : Plane) :
    ‖selectedWidthAnnulus k I E w a b f z‖ₑ ≤ parabolaPositiveMaximal b₀ f z := by
  classical
  rw [selectedWidthAnnulus_apply]
  split
  · unfold selectedAnnulus
    calc
      _ ≤ ∫⁻ t : ℝ, ‖selectedAnnulusWeight k ((2:ℝ)^w z) univ a b z t *
          f (z-annulusDisplacement ((2:ℝ)^w z) t)‖ₑ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (b₀ t)*‖f (z-annulusDisplacement ((2:ℝ)^w z) t)‖ₑ := by
        apply lintegral_mono
        intro t
        change ‖selectedAnnulusWeight k ((2:ℝ)^w z) univ a b z t *
          f (z-annulusDisplacement ((2:ℝ)^w z) t)‖ₑ ≤
          ENNReal.ofReal (b₀ t)*‖f (z-annulusDisplacement ((2:ℝ)^w z) t)‖ₑ
        rw [enorm_mul,← ofReal_norm (selectedAnnulusWeight k ((2:ℝ)^w z) univ a b z t)]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
          ((norm_selectedAnnulusWeight_le k _ univ a b z t).trans (hb₀ t))) _
      _ ≤ _ := le_iSup (fun i : ℤ => ∫⁻ t : ℝ,
        ENNReal.ofReal (b₀ t)*‖f (z-annulusDisplacement ((2:ℝ)^i) t)‖ₑ) (w z)
  · simp

theorem selectedWidthAnnulus_eLpNorm_le (k : ℝ → ℂ) (hk : Continuous k)
    (hkc : HasCompactSupport k) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Finset ℤ) {E : Set Plane}, MeasurableSet E →
      ∀ {w : Plane → ℤ}, Measurable w → ∀ {a b : Plane → ℝ}, Measurable a → Measurable b →
      ∀ {f : Plane → ℂ}, Measurable f → MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (selectedWidthAnnulus k I E w a b f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨B,hB,hBc,hBk⟩ := exists_positive_annularMajorant k hk hkc
  obtain ⟨C,hC,h⟩ := parabolaPositiveMaximal_Lp B hB hBc (fun t => (norm_nonneg _).trans (hBk t)) hp
  refine ⟨C,hC,?_⟩
  intro I E hE w hw a b ha hb f hf hfLp
  exact (eLpNorm_mono_enorm_ae
    (selectedWidthAnnulus_measurable hk.measurable I hE hw ha hb hf).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by
      simpa only [enorm_eq_self] using selectedWidthAnnulus_enorm_le_positive k hBk I E w a b f z)).trans (h hf hfLp)

private theorem parabolicBox_sub_radius {c z v : Plane} {R S : ℝ}
    (hR : 0 < R) (hS : 0 ≤ S) (hz : z ∈ parabolicBox c R)
    (hv₁ : |v.1| ≤ S) (hv₂ : |v.2| ≤ S^2) :
    z-v ∈ parabolicBox c (R+S) := by
  obtain ⟨h₁,h₂⟩ := mem_parabolicBox_iff.mp hz
  apply mem_parabolicBox_iff.mpr
  constructor
  · change |z.1-v.1-c.1| < R+S
    rw [show z.1-v.1-c.1 = (z.1-c.1)-v.1 by ring]
    exact (abs_sub _ _).trans_lt (by linarith)
  · change |z.2-v.2-c.2| < (R+S)^2
    rw [show z.2-v.2-c.2 = (z.2-c.2)-v.2 by ring]
    exact (abs_sub _ _).trans_lt (by nlinarith [mul_nonneg hR.le hS])

private theorem annulusDisplacement_bounds {r R L t : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (_hL : 0 ≤ L) (ht : |t| ≤ L) :
    |(annulusDisplacement r t).1| ≤ L*R ∧ |(annulusDisplacement r t).2| ≤ (L*R)^2 := by
  have h : |r*t| ≤ L*R := by
    rw [abs_mul,abs_of_pos hr]
    exact (mul_le_mul hrR ht (abs_nonneg _) (hr.trans_le hrR).le).trans_eq (mul_comm ..)
  refine ⟨h,?_⟩
  change |(r*t)^2| ≤ (L*R)^2
  rw [abs_of_nonneg (sq_nonneg _),← sq_abs (r*t)]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

private theorem selectedWidthAnnulus_support_of_input (k : ℝ → ℂ)
    {L R S : ℝ} (hL : 0 ≤ L) (hks : ∀ t, L < |t| → k t = 0) (hR : 0 ≤ R) (hS : 0 < S)
    (I : Finset ℤ) (hI : ∀ i ∈ I, (2:ℝ)^i ≤ R) (E : Set Plane) (w : Plane → ℤ)
    (a b : Plane → ℝ) {f : Plane → ℂ} {c : Plane} (hf : ∀ z ∉ parabolicBox c S, f z = 0)
    {z : Plane} (hz : z ∉ parabolicBox c (S+L*R)) :
    selectedWidthAnnulus k I E w a b f z = 0 := by
  classical
  rw [selectedWidthAnnulus_apply]
  split
  · rename_i h
    unfold selectedAnnulus
    have he (t : ℝ) : selectedAnnulusWeight k ((2:ℝ)^w z) univ a b z t *
        f (z-annulusDisplacement ((2:ℝ)^w z) t) = 0 := by
      by_cases ht : |t| ≤ L
      · obtain ⟨h₁,h₂⟩ := annulusDisplacement_bounds (by positivity) (hI (w z) h.2) hL ht
        have h' : z-annulusDisplacement ((2:ℝ)^w z) t ∉ parabolicBox c S := by
          intro ht'
          apply hz
          have hbox := parabolicBox_sub_radius hS (mul_nonneg hL hR) ht' (v := -annulusDisplacement ((2:ℝ)^w z) t)
            (by simpa using h₁) (by simpa using h₂)
          simpa using hbox
        rw [hf _ h',mul_zero]
      · simp [selectedAnnulusWeight,hks t (lt_of_not_ge ht)]
    simp_rw [he,integral_zero]
  · rfl

private theorem compactSchwartz_scaled_support (ψ : 𝓢(Plane,ℂ)) (hψ : HasCompactSupport ψ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {s : ℝ}, 0 < s → ∀ z ∉ parabolicBox 0 (L*s), parabolicScaledKernel ψ s z = 0 := by
  obtain ⟨R,hR⟩ := hψ.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  let L := max 1 R+1
  have hL : 1 ≤ L := (le_max_left ..).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨L,hL,?_⟩
  intro s hs z hz
  change s⁻¹^3 • ψ (parabolicDilation s⁻¹ z) = 0
  suffices he : ψ (parabolicDilation s⁻¹ z) = 0 by rw [he,smul_zero]
  apply image_eq_zero_of_notMem_tsupport
  intro hz'
  apply hz
  obtain ⟨h₁,h₂⟩ := norm_prod_le_iff.mp (hR _ hz')
  simp only [id_eq,parabolicDilation_apply,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hs)] at h₁ h₂
  apply mem_parabolicBox_iff.mpr
  simp only [Prod.fst_zero,Prod.snd_zero,sub_zero]
  have hLR : R < L := (le_max_right ..).trans_lt (by dsimp [L]; linarith)
  constructor
  · have ht := mul_lt_mul_of_pos_right (h₁.trans_lt hLR) hs
    rw [show s⁻¹ * |z.1| * s = |z.1| by field_simp] at ht
    exact ht
  · rw [abs_of_nonneg (sq_nonneg s⁻¹)] at h₂
    have hR₂ : R < L^2 := hLR.trans_le (by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (zero_le_one.trans hL)])
    have ht := mul_lt_mul_of_pos_right (h₂.trans_lt hR₂) (sq_pos_of_pos hs)
    rw [show (s⁻¹)^2 * |z.2| * s^2 = |z.2| by field_simp] at ht
    simpa only [mul_pow] using ht

private theorem planeConvolution_support_of_boxes {K G : Plane → ℂ} {c z : Plane}
    {S V : ℝ} (hS : 0 < S) (hV : 0 ≤ V) (hK : ∀ y ∉ parabolicBox 0 V, K y = 0)
    (hG : ∀ y ∉ parabolicBox c S, G y = 0) (hz : z ∉ parabolicBox c (S+V)) :
    planeConvolution K G z = 0 := by
  have he (y : Plane) : G y * K (z-y) = 0 := by
    by_cases hy : y ∈ parabolicBox c S
    · have h' : z-y ∉ parabolicBox 0 V := by
        intro h
        apply hz
        obtain ⟨h₁,h₂⟩ := mem_parabolicBox_iff.mp h
        have h₃ : |(-(z-y)).1| ≤ V := by simpa [abs_sub_comm] using h₁.le
        have h₄ : |(-(z-y)).2| ≤ V^2 := by simpa [abs_sub_comm] using h₂.le
        have hbox := parabolicBox_sub_radius hS hV hy h₃ h₄
        simpa using hbox
      rw [hK _ h',mul_zero]
    · rw [hG _ hy,zero_mul]
  simp [planeConvolution,he]

private theorem lintegral_planeConvolution_restrict_le {K G : Plane → ℂ}
    (hKm : Measurable K) (hGm : Measurable G) {E : Set Plane} {D : ℝ≥0∞}
    (hD : ∀ w : Plane, (∫⁻ z in E, ‖K (z-w)‖ₑ) ≤ D) :
    (∫⁻ z in E, ‖planeConvolution K G z‖ₑ) ≤ D * ∫⁻ w : Plane, ‖G w‖ₑ := by
  let F (z w : Plane) := ‖G w‖ₑ * ‖K (z-w)‖ₑ
  have hF : Measurable (Function.uncurry F) :=
    (hGm.enorm.comp measurable_snd).mul (hKm.enorm.comp (measurable_fst.sub measurable_snd))
  calc
    _ ≤ ∫⁻ z in E, ∫⁻ w : Plane, F z w := by
      apply lintegral_mono
      intro z
      unfold planeConvolution
      exact (enorm_integral_le_lintegral_enorm _).trans_eq (by simp_rw [F,enorm_mul])
    _ = ∫⁻ w : Plane, ∫⁻ z in E, F z w :=
      lintegral_lintegral_swap hF.aemeasurable
    _ ≤ _ := by
      have hm (w : Plane) : Measurable (fun z => ‖K (z-w)‖ₑ) :=
        hKm.enorm.comp (measurable_id.sub measurable_const)
      have he (w : Plane) : (∫⁻ z in E, F z w) =
          ‖G w‖ₑ * ∫⁻ z in E, ‖K (z-w)‖ₑ := by
        unfold F
        exact lintegral_const_mul'' _ (hm w).aemeasurable
      simp_rw [he]
      rw [← lintegral_const_mul'' D hGm.enorm.aemeasurable]
      exact lintegral_mono fun w => (mul_le_mul_right (hD w) _).trans_eq (mul_comm ..)

private theorem lintegral_enorm_support_le {f : Plane → ℂ} (hf : Measurable f) {B : Set Plane}
    (hB : MeasurableSet B) (hz : ∀ z ∉ B, f z = 0) :
    (∫⁻ z : Plane, ‖f z‖ₑ) ≤ eLpNorm f 2 volume * volume B ^ (1/2:ℝ) := by
  have he : (∫⁻ z : Plane, ‖f z‖ₑ) = ∫⁻ z in B, ‖f z‖ₑ := by
    rw [← lintegral_indicator hB]
    apply lintegral_congr
    intro z
    by_cases h : z ∈ B <;> simp [h,hz]
  rw [he]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B) Real.HolderConjugate.two_two
    (f := fun z => ‖f z‖ₑ) (g := fun _ => 1) hf.enorm.aemeasurable aemeasurable_const
  simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_const,one_mul,
    Measure.restrict_apply MeasurableSet.univ,univ_inter] at h
  refine h.trans (mul_le_mul_left ?_ _)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num) hf.aestronglyMeasurable,ENNReal.toReal_ofNat]
  exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral B _) (by norm_num)

private theorem enlargedPhysicalRectangle_of_near {h z w : Plane} {L s : ℝ}
    (_hL : 1 ≤ L) (_hs : 0 < s) (hz : z ∈ physicalRectangle h s)
    (hn : z-w ∈ parabolicBox 0 (L*s)) :
    w ∈ enlargedPhysicalRectangle L h s := by
  obtain ⟨hn₁,hn₂⟩ := mem_parabolicBox_iff.mp hn
  have hx : |z.1-w.1| < L*s := by simpa only [Prod.fst_sub,Prod.fst_zero,sub_zero] using hn₁
  have hy : |z.2-w.2| < (L*s)^2 := by simpa only [Prod.snd_sub,Prod.snd_zero,sub_zero] using hn₂
  obtain ⟨hx₁,hx₂⟩ := abs_lt.mp hx
  obtain ⟨hy₁,hy₂⟩ := abs_lt.mp hy
  refine ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,
    ⟨by nlinarith [hz.2.1],by nlinarith [hz.2.2]⟩⟩

private theorem scaledKernel_restrict_of_gridDensity (ψ : 𝓢(Plane,ℂ)) (hψ : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : ℤ) {D : Set Plane}, MeasurableSet D → ∀ {η : ℝ}, 0 ≤ η →
      (∀ u : ℤ × ℤ, volume (D∩dyadicRectangle i u.1 u.2) ≤ ENNReal.ofReal (η*((2:ℝ)^i)^3)) →
      ∀ w : Plane,
      (∫⁻ z in D, ‖parabolicScaledKernel ψ ((2:ℝ)^i) (z-w)‖ₑ) ≤ ENNReal.ofReal (C*η) := by
  obtain ⟨L,hL,hKs⟩ := compactSchwartz_scaled_support ψ hψ
  obtain ⟨N,hN⟩ := enlargedDyadic_overlap_le L hL
  let B := 1+SchwartzMap.seminorm ℝ 0 0 ψ
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B*((N:ℝ)+1),by positivity,?_⟩
  intro i D hD η hη hδ w
  let s : ℝ := (2:ℝ)^i
  have hs : 0 < s := by dsimp [s]; positivity
  let Q (u : ℤ × ℤ) := dyadicRectangle i u.1 u.2
  let S (u : ℤ × ℤ) := enlargedPhysicalRectangle L (dyadicCorner i u.1 u.2) s
  let F (z : Plane) := ‖parabolicScaledKernel ψ s (z-w)‖ₑ
  let c := ENNReal.ofReal (B*η)
  have hQu : (⋃ u, Q u) = univ := by
    ext z
    simp only [mem_iUnion,mem_univ,iff_true]
    exact (dyadicRectangle_partition i z).exists
  have hQm (u : ℤ × ℤ) : MeasurableSet (Q u) := measurableSet_Ico.prod measurableSet_Ico
  have hpiece (u : ℤ × ℤ) :
      (∫⁻ z in Q u, F z ∂(volume.restrict D)) ≤ c*(S u).indicator (fun _ => (1:ℝ≥0∞)) w := by
    rw [Measure.restrict_restrict (hQm u),inter_comm]
    by_cases hw : w ∈ S u
    · rw [indicator_of_mem hw,mul_one]
      have hF (z : Plane) : F z ≤ ENNReal.ofReal (B*s⁻¹^3) := by
        unfold F
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        exact (norm_parabolicScaledKernel_le ψ hs _).trans (by
          unfold B
          nlinarith [pow_nonneg (inv_nonneg.mpr hs.le) 3])
      refine (lintegral_mono hF).trans ?_
      rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
      refine (mul_le_mul_right (hδ u) _).trans_eq ?_
      unfold c
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      unfold s
      ring
    · rw [indicator_of_notMem hw,mul_zero]
      apply le_of_eq
      rw [lintegral_eq_zero_iff (by
        exact ((parabolicKernel_contDiff ψ s).continuous.measurable.comp (measurable_id.sub measurable_const)).enorm)]
      filter_upwards [ae_restrict_mem (hD.inter (hQm u))] with z hz
      have hzn : z-w ∉ parabolicBox 0 (L*s) := by
        intro hn
        apply hw
        have hzQ : z ∈ physicalRectangle (dyadicCorner i u.1 u.2) s := (dyadicRectangle_eq_physical i u).le hz.2
        exact enlargedPhysicalRectangle_of_near hL hs hzQ hn
      simp [F,hKs hs _ hzn]
  calc
    _ = ∫⁻ z in ⋃ u, Q u, F z ∂(volume.restrict D) := by rw [hQu,Measure.restrict_univ]
    _ = ∑' u, ∫⁻ z in Q u, F z ∂(volume.restrict D) :=
      lintegral_iUnion hQm (dyadicRectangle_disjoint i) _
    _ ≤ ∑' u, c*(S u).indicator (fun _ => (1:ℝ≥0∞)) w := ENNReal.tsum_le_tsum hpiece
    _ ≤ c*N := by rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right (hN i w) _
    _ ≤ _ := by
      unfold c
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [mul_nonneg hB.le hη]

private noncomputable def annularPhaseIntegral (k : ℝ → ℂ) (α β : ℝ) : ℂ :=
  ∫ t : ℝ, k t * quadraticCharacter (α*t+β*t^2)

private theorem annularPhaseIntegral_norm_le {k : ℝ → ℂ} (hk : Integrable k) (α β : ℝ) :
    ‖annularPhaseIntegral k α β‖ ≤ ∫ t : ℝ, ‖k t‖ := by
  unfold annularPhaseIntegral
  refine norm_integral_le_of_norm_le hk.norm (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_mul,norm_quadraticCharacter,mul_one]

private theorem annularPhaseIntegral_large_le (k : ℝ → ℂ) (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L α β : ℝ}, 0 < L → L ≤ |α|+|β| →
      ‖annularPhaseIntegral k α β‖ ≤ C*(Real.sqrt L)⁻¹ := by
  obtain ⟨R,hR,hzero⟩ := exists_curve_support_radius hkc
  have hR₁ : 1 ≤ R := by linarith
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R)
    hk.continuous.continuousOn
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R)
    (hk.continuous_deriv (by norm_num)).continuousOn
  let C := 16*(1+R)*((1+|M|)+2*R*(1+|N|))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨2*C,by positivity,?_⟩
  intro L α β hL h
  let B := 1+max |β| |α|
  have hB : 0 < B := by dsimp [B]; positivity
  have ho := quadraticCompactOscillation_line hR₁ β α 0 hk hzero
    (M := 1+|M|) (N := 1+|N|) (fun t ht => (hM t ht).trans (by linarith [le_abs_self M]))
    (fun t ht => (hN t ht).trans (by linarith [le_abs_self N]))
  have hA : ‖annularPhaseIntegral k α β‖ ≤ C / Real.sqrt B := by
    unfold annularPhaseIntegral
    simpa only [add_zero,add_comm (α * _),C,B,div_mul_eq_mul_div] using ho
  have hL' : L ≤ 2*B := by dsimp [B]; linarith [le_max_left |β| |α|,le_max_right |β| |α|]
  have hs := Real.sqrt_le_sqrt hL'
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at hs
  have hs₂ : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hs₃ := hs.trans (mul_le_mul_of_nonneg_right hs₂ (Real.sqrt_nonneg _))
  refine hA.trans ?_
  rw [← div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hB) (Real.sqrt_pos.mpr hL)).mpr
  calc
    _ ≤ C*(2*Real.sqrt B) := mul_le_mul_of_nonneg_left hs₃ hC.le
    _ = _ := by ring

private theorem selectedAnnulus_demodulated_enorm_le {k : ℝ → ℂ}
    (hkm : Measurable k) (hk : Integrable k) {r L : ℝ}
    (hks : ∀ t, L < |t| → k t = 0) (a b : Plane → ℝ) (u : PhasePolynomial)
    {H : Plane → ℂ} (hH : Measurable H) {B : ℝ} (hB : ∀ z, ‖H z‖ ≤ B)
    (z : Plane) {D : ℝ≥0∞} (hD : ∀ t : ℝ, |t| ≤ L →
      ‖H (z-annulusDisplacement r t)-H z‖ₑ ≤ D) :
    ‖selectedAnnulus k r univ a b (fun w => quadraticCharacter (u.eval w)*H w) z‖ₑ ≤
      ‖annularPhaseIntegral k (r*(a z-u.linearJet z)) (r^2*(b z-u.quadraticJet z))‖ₑ * ‖H z‖ₑ +
        (∫⁻ t : ℝ, ‖k t‖ₑ)*D := by
  let a' (z : Plane) := a z-u.linearJet z
  let b' (z : Plane) := b z-u.quadraticJet z
  let K (t : ℝ) := k t * quadraticCharacter (r*a' z*t+r^2*b' z*t^2)
  have hχ : Measurable quadraticCharacter := by unfold quadraticCharacter; fun_prop
  have hqm : Measurable (fun t : ℝ => r*a' z*t+r^2*b' z*t^2) := by fun_prop
  have hKm : Measurable K := hkm.mul (hχ.comp hqm)
  have hKI : Integrable K := hk.norm.mono' hKm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => by
    rw [show K t=k t*quadraticCharacter (r*a' z*t+r^2*b' z*t^2) from rfl,
      norm_mul,norm_quadraticCharacter,mul_one])
  let H₀ (t : ℝ) := H (z-annulusDisplacement r t)
  have hHm : Measurable H₀ := hH.comp (measurable_const.sub (continuous_annulusDisplacement r).measurable)
  have hKI₁ : Integrable (fun t => K t*H₀ t) := by
    refine (hKI.norm.mul_const B).mono' (hKm.mul hHm).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun t => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  have hKI₂ := hKI.mul_const (H z)
  have hcancel : (fun w => quadraticCharacter (-u.eval w) * (quadraticCharacter (u.eval w)*H w)) = H := by
    funext w
    rw [← mul_assoc,← quadraticCharacter_add,neg_add_cancel]
    simp [quadraticCharacter]
  rw [selectedAnnulus_conjugation k r univ a b u _ z,hcancel,enorm_mul]
  have hUnit : ‖quadraticCharacter (u.eval z)‖ₑ = 1 := by simp [← ofReal_norm,norm_quadraticCharacter]
  rw [hUnit,one_mul]
  have hEq : selectedAnnulus k r univ a' b' H z = (∫ t : ℝ, K t)*H z +
      ∫ t : ℝ, K t*(H₀ t-H z) := by
    rw [← integral_mul_const]
    simp_rw [mul_sub, integral_sub hKI₁ hKI₂]
    have he : (∫ t : ℝ, K t*H z)+(∫ t : ℝ, K t*H₀ t)-(∫ t : ℝ, K t*H z) = (∫ t : ℝ, K t*H₀ t) := by abel
    rw [← add_sub_assoc,he]
    unfold selectedAnnulus selectedAnnulusWeight K H₀
    simp
  rw [hEq]
  refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [enorm_mul]
    exact le_rfl
  · refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_mul_const'' _ hkm.enorm.aemeasurable]
    apply lintegral_mono
    intro t
    change ‖K t*(H₀ t-H z)‖ₑ ≤ ‖k t‖ₑ*D
    rw [enorm_mul]
    have hK : ‖K t‖ₑ = ‖k t‖ₑ := by simp [K,← ofReal_norm,norm_quadraticCharacter]
    rw [hK]
    by_cases ht : |t| ≤ L
    · exact mul_le_mul_right (hD t ht) _
    · simp [hks t (lt_of_not_ge ht)]

private theorem lintegral_scaledPositiveConvolution {Φ : Plane → ℝ} (hΦ : Measurable Φ)
    {G : Plane → ℂ} (hG : Measurable G) {s : ℝ} (hs : 0 < s) :
    (∫⁻ z : Plane, ∫⁻ y : Plane, ENNReal.ofReal (s⁻¹^3 * Φ (parabolicDilation s⁻¹ (z-y))) * ‖G y‖ₑ) =
      (∫⁻ z : Plane, ENNReal.ofReal (Φ z)) * (∫⁻ y : Plane, ‖G y‖ₑ) := by
  let K (z : Plane) := ENNReal.ofReal (s⁻¹^3 * Φ (parabolicDilation s⁻¹ z))
  have hK : Measurable K :=
    ((hΦ.comp (parabolicDilation s⁻¹).continuous.measurable).const_mul _).ennreal_ofReal
  have hF : Measurable (fun p : Plane × Plane => K (p.1-p.2) * ‖G p.2‖ₑ) :=
    (hK.comp (measurable_fst.sub measurable_snd)).mul (hG.enorm.comp measurable_snd)
  change (∫⁻ z : Plane, ∫⁻ y : Plane, K (z-y) * ‖G y‖ₑ) = _
  rw [lintegral_lintegral_swap (f := fun z y => K (z-y) * ‖G y‖ₑ) hF.aemeasurable]
  have he (y : Plane) : (∫⁻ z : Plane, K (z-y) * ‖G y‖ₑ) =
      (∫⁻ z : Plane, ENNReal.ofReal (Φ z)) * ‖G y‖ₑ := by
    have hm : Measurable (fun z => K (z-y)) := hK.comp (measurable_id.sub measurable_const)
    rw [lintegral_mul_const'' _ hm.aemeasurable]
    have htr : (∫⁻ z : Plane, K (z-y)) = ∫⁻ z : Plane, K z :=
      (measurePreserving_add_right (volume : Measure Plane) (-y)).lintegral_comp hK
    rw [htr]
    unfold K
    simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ s⁻¹^3)]
    rw [scaled_lintegral_cancel hΦ.ennreal_ofReal hs]
  simp_rw [he]
  exact lintegral_const_mul'' _ hG.enorm.aemeasurable

private theorem scaledKernel_translate_lintegral_enorm (ψ : 𝓢(Plane,ℂ)) {s : ℝ} (hs : 0 < s) (w : Plane) :
    (∫⁻ z : Plane, ‖parabolicScaledKernel ψ s (z-w)‖ₑ) = ∫⁻ z : Plane, ‖ψ z‖ₑ := by
  have hm := (parabolicKernel_contDiff ψ s).continuous.measurable.enorm
  calc
    _ = ∫⁻ z : Plane, ‖parabolicScaledKernel ψ s z‖ₑ :=
      (measurePreserving_add_right (volume : Measure Plane) (-w)).lintegral_comp hm
    _ = _ := lintegral_parabolicScaledKernel_enorm ψ hs

/-- The fine outputs whose selected width and reference jet meet the chosen cutoffs. -/
def chosenWidthMatch (I : Finset ℤ) (E : Set Plane) (w : Plane → ℤ)
    (a b : Plane → ℝ) (u : PhasePolynomial) (L : ℝ) : Set Plane :=
  {z ∈ E | w z ∈ I ∧ annulusResidualDistance ((2:ℝ)^w z) a b u z ≤ L}

theorem chosenWidthMatch_measurable (I : Finset ℤ) {E : Set Plane} (hE : MeasurableSet E)
    {w : Plane → ℤ} (hw : Measurable w) {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b)
    (u : PhasePolynomial) (L : ℝ) : MeasurableSet (chosenWidthMatch I E w a b u L) := by
  have hI : MeasurableSet (w ⁻¹' (I : Set ℤ)) := hw (I.finite_toSet.measurableSet)
  have hW : Measurable (fun z => (2:ℝ)^w z) := (measurable_of_countable (fun i : ℤ => (2:ℝ)^i)).comp hw
  have h := phaseJets_continuous u
  have hD : Measurable (fun z => annulusResidualDistance ((2:ℝ)^w z) a b u z) :=
    (hW.mul (continuous_abs.measurable.comp (ha.sub h.1.measurable))).add
      ((hW.pow_const _).mul (continuous_abs.measurable.comp (hb.sub h.2.measurable)))
  exact hE.inter (hI.inter (measurableSet_le hD measurable_const))

private theorem selectedWidth_smoothed_lintegral_le (k : ℝ → ℂ) (hk : ContDiff ℝ 1 k)
    (hkc : HasCompactSupport k) {L₀ : ℝ} (hL₀ : 0 ≤ L₀) (hks : ∀ t, L₀ < |t| → k t = 0)
    (ψ : 𝓢(Plane,ℂ)) (hψ : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : ℤ) (I : Finset ℤ) {E : Set Plane}, MeasurableSet E →
      ∀ {w : Plane → ℤ}, Measurable w → ∀ {a b : Plane → ℝ}, Measurable a → Measurable b →
      ∀ (u : PhasePolynomial) {ε η L : ℝ}, 0 ≤ ε → ε ≤ 1 → 0 ≤ η → 0 < L →
        (∀ j ∈ I, (2:ℝ)^j ≤ ε*(2:ℝ)^i) →
        (∀ q : ℤ × ℤ, volume (chosenWidthMatch I E w a b u L ∩ dyadicRectangle i q.1 q.2) ≤
          ENNReal.ofReal (η*((2:ℝ)^i)^3)) →
        ∀ {G : Plane → ℂ}, Measurable G → Integrable G →
        let H := planeConvolution (parabolicScaledKernel ψ ((2:ℝ)^i)) G
        (∫⁻ z : Plane, ‖selectedWidthAnnulus k I E w a b
          (fun v => quadraticCharacter (u.eval v)*H v) z‖ₑ) ≤
          ENNReal.ofReal (C*(ε+η+(Real.sqrt L)⁻¹)) * (∫⁻ y : Plane, ‖G y‖ₑ) := by
  obtain ⟨Φ,hΦc,hΦs,hΦ₀,Cd,hCd,hd⟩ := parabolicMollifier_translate_le ψ hψ hL₀
  obtain ⟨Ck,hCk,hkL⟩ := annularPhaseIntegral_large_le k hk hkc
  obtain ⟨Cψ,hCψ,hψdens⟩ := scaledKernel_restrict_of_gridDensity ψ hψ
  have hki : Integrable k := hk.continuous.integrable_of_hasCompactSupport hkc
  have hΦm := hΦs.continuous.measurable
  have hΦi := hΦs.continuous.integrable_of_hasCompactSupport hΦc (μ := volume)
  let K₀ := ∫ t : ℝ, ‖k t‖
  let Bψ := ∫ y : Plane, ‖ψ y‖
  let BΦ := ∫ y : Plane, Φ y
  have hK₀ : 0 ≤ K₀ := integral_nonneg fun _ => norm_nonneg _
  have hBψ : 0 ≤ Bψ := integral_nonneg fun _ => norm_nonneg _
  have hBΦ : 0 ≤ BΦ := integral_nonneg hΦ₀
  let C := 1+K₀*Cd*BΦ+K₀*Cψ+Ck*Bψ
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro i I E hE w hw a b ha hb u ε η L hε hε₁ hη hL hi hDensity G hG hGi
  let s : ℝ := (2:ℝ)^i
  have hs : 0 < s := by dsimp [s]; positivity
  let K := parabolicScaledKernel ψ s
  let H := planeConvolution K G
  let D := chosenWidthMatch I E w a b u L
  let Q (z : Plane) := ∫⁻ y : Plane, ENNReal.ofReal (s⁻¹^3*Φ (parabolicDilation s⁻¹ (z-y))) * ‖G y‖ₑ
  let U (z : Plane) := quadraticCharacter (u.eval z)*H z
  have hKm := (parabolicKernel_contDiff ψ s).continuous.measurable
  have hH : Measurable H := planeConvolution_measurable hKm hG
  have hD : MeasurableSet D := chosenWidthMatch_measurable I hE hw ha hb u L
  have hQ : Measurable Q := by
    have hF : Measurable (fun p : Plane × Plane =>
        ENNReal.ofReal (s⁻¹^3*Φ (parabolicDilation s⁻¹ (p.1-p.2)))*‖G p.2‖ₑ) :=
      (((hΦm.comp ((parabolicDilation s⁻¹).continuous.measurable.comp
        (measurable_fst.sub measurable_snd))).const_mul _).ennreal_ofReal).mul (hG.enorm.comp measurable_snd)
    exact hF.lintegral_prod_right
  have hHb : ∃ B : ℝ, ∀ z, ‖H z‖ ≤ B := by
    let B := s⁻¹^3*SchwartzMap.seminorm ℝ 0 0 ψ
    refine ⟨B*(∫ y : Plane, ‖G y‖),fun z => ?_⟩
    unfold H planeConvolution
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hGi.norm.const_mul B)
    filter_upwards with y
    rw [norm_mul,mul_comm B]
    exact mul_le_mul_of_nonneg_left (norm_parabolicScaledKernel_le ψ hs _) (norm_nonneg _)
  obtain ⟨B,hHb⟩ := hHb
  have hKint : (∫⁻ t : ℝ, ‖k t‖ₑ) = ENNReal.ofReal K₀ := (ofReal_integral_norm_eq_lintegral_enorm hki).symm
  have hψint : (∫⁻ y : Plane, ‖ψ y‖ₑ) = ENNReal.ofReal Bψ :=
    (ofReal_integral_norm_eq_lintegral_enorm ψ.integrable).symm
  have hΦint : (∫⁻ y : Plane, ENNReal.ofReal (Φ y)) = ENNReal.ofReal BΦ :=
    (ofReal_integral_eq_lintegral_ofReal hΦi (Filter.Eventually.of_forall hΦ₀)).symm
  have hKD : (∫⁻ z in D, ‖H z‖ₑ) ≤ ENNReal.ofReal (Cψ*η)*(∫⁻ y : Plane, ‖G y‖ₑ) :=
    lintegral_planeConvolution_restrict_le hKm hG (hψdens i hD hη hDensity)
  have hKU : (∫⁻ z : Plane, ‖H z‖ₑ) ≤ ENNReal.ofReal Bψ*(∫⁻ y : Plane, ‖G y‖ₑ) := by
    have h := lintegral_planeConvolution_restrict_le hKm hG (E := univ) (D := ENNReal.ofReal Bψ)
      (fun y => by rw [Measure.restrict_univ,scaledKernel_translate_lintegral_enorm ψ hs,hψint])
    simpa only [Measure.restrict_univ] using h
  have hQI : (∫⁻ z : Plane, Q z) = ENNReal.ofReal BΦ*(∫⁻ y : Plane, ‖G y‖ₑ) := by
    unfold Q
    rw [lintegral_scaledPositiveConvolution hΦm hG hs,hΦint]
  let Cₐ := ENNReal.ofReal (K₀*Cd*ε)
  let Cᵦ := ENNReal.ofReal K₀
  let Cγ := ENNReal.ofReal (Ck*(Real.sqrt L)⁻¹)
  have hpt (z : Plane) : ‖selectedWidthAnnulus k I E w a b U z‖ₑ ≤
      Cₐ*Q z + Cᵦ*D.indicator (fun z => ‖H z‖ₑ) z + Cγ*‖H z‖ₑ := by
    classical
    rw [selectedWidthAnnulus_apply]
    split
    · rename_i h
      let r : ℝ := (2:ℝ)^w z
      have hr : 0 < r := by dsimp [r]; positivity
      have hre : r ≤ ε*s := hi (w z) h.2
      have hrs : r ≤ s := hre.trans (mul_le_of_le_one_left hs.le hε₁)
      have hrf : r/s ≤ ε := (div_le_iff₀ hs).mpr hre
      have hdiff (t : ℝ) (ht : |t| ≤ L₀) :
          ‖H (z-annulusDisplacement r t)-H z‖ₑ ≤ ENNReal.ofReal (Cd*ε)*Q z :=
        (hd hr hrs ht hGi.locallyIntegrable z).trans
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrf hCd.le)) _)
      let α := r*(a z-u.linearJet z)
      let β := r^2*(b z-u.quadraticJet z)
      have hold := selectedAnnulus_demodulated_enorm_le hk.continuous.measurable hki hks a b u hH hHb z hdiff
      change ‖selectedAnnulus k r univ a b U z‖ₑ ≤ _
      refine hold.trans ?_
      rw [hKint,← mul_assoc,← ENNReal.ofReal_mul hK₀,show K₀*(Cd*ε)=K₀*Cd*ε by ring]
      change ‖annularPhaseIntegral k α β‖ₑ * ‖H z‖ₑ + Cₐ*Q z ≤ _
      by_cases hz : z ∈ D
      · rw [indicator_of_mem hz]
        have hb : ‖annularPhaseIntegral k α β‖ₑ ≤ Cᵦ := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (annularPhaseIntegral_norm_le hki α β)
        calc
          _ ≤ Cᵦ*‖H z‖ₑ + Cₐ*Q z := add_le_add (mul_le_mul_left hb _) (le_refl _)
          _ ≤ _ := (le_of_eq (add_comm _ _)).trans le_self_add
      · rw [indicator_of_notMem hz,mul_zero,add_zero]
        have hlarge : L ≤ |α|+|β| := by
          have hd : L < annulusResidualDistance r a b u z :=
            lt_of_not_ge (fun hd => hz ⟨h.1,h.2,hd⟩)
          unfold α β
          rw [abs_mul,abs_mul,abs_of_pos hr,abs_of_nonneg (sq_nonneg r)]
          exact hd.le
        rw [add_comm]
        apply add_le_add (le_refl _)
        apply mul_le_mul_left
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hkL hL hlarge)
    · simp
  let M := ∫⁻ y : Plane, ‖G y‖ₑ
  refine (lintegral_mono hpt).trans ?_
  have h₁ : Measurable (fun z => Cₐ*Q z) := hQ.const_mul _
  have h₂ : Measurable (fun z => Cᵦ*D.indicator (fun z => ‖H z‖ₑ) z) := (hH.enorm.indicator hD).const_mul _
  have h₁₂ : Measurable (fun z => Cₐ*Q z+Cᵦ*D.indicator (fun z => ‖H z‖ₑ) z) := h₁.add h₂
  rw [lintegral_add_left h₁₂ (fun z => Cγ*‖H z‖ₑ),
    lintegral_add_left h₁ (fun z => Cᵦ*D.indicator (fun z => ‖H z‖ₑ) z),
    lintegral_const_mul'' _ hQ.aemeasurable,hQI,
    lintegral_const_mul'' _ (hH.enorm.indicator hD).aemeasurable,lintegral_indicator hD,
    lintegral_const_mul'' _ hH.enorm.aemeasurable]
  refine (add_le_add (add_le_add (le_refl _) (mul_le_mul_right hKD _)) (mul_le_mul_right hKU _)).trans ?_
  change Cₐ*(ENNReal.ofReal BΦ*M)+Cᵦ*(ENNReal.ofReal (Cψ*η)*M)+Cγ*(ENNReal.ofReal Bψ*M) ≤ _
  simp only [← mul_assoc,← add_mul]
  apply mul_le_mul_left
  unfold Cₐ Cᵦ Cγ
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h₀ : K₀*Cd*BΦ ≤ C := by dsimp [C]; linarith [mul_nonneg hK₀ hCψ.le,mul_nonneg hCk.le hBψ]
  have h₁ : K₀*Cψ ≤ C := by dsimp [C]; linarith [mul_nonneg (mul_nonneg hK₀ hCd.le) hBΦ,mul_nonneg hCk.le hBψ]
  have h₂ : Ck*Bψ ≤ C := by dsimp [C]; linarith [mul_nonneg (mul_nonneg hK₀ hCd.le) hBΦ,mul_nonneg hK₀ hCψ.le]
  calc
    _ = (K₀*Cd*BΦ)*ε+(K₀*Cψ)*η+(Ck*Bψ)*(Real.sqrt L)⁻¹ := by ring
    _ ≤ C*ε+C*η+C*(Real.sqrt L)⁻¹ :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₀ hε) (mul_le_mul_of_nonneg_right h₁ hη))
        (mul_le_mul_of_nonneg_right h₂ (inv_nonneg.mpr (Real.sqrt_nonneg L)))
    _ = _ := by ring

private theorem parabolicBox_radius_mono (c : Plane) {r R : ℝ} (hr : 0 ≤ r) (h : r ≤ R) :
    parabolicBox c r ⊆ parabolicBox c R := fun _ hz =>
  mem_parabolicBox_iff.mpr ⟨(mem_parabolicBox_iff.mp hz).1.trans_le h,
    (mem_parabolicBox_iff.mp hz).2.trans_le (pow_le_pow_left₀ hr h _)⟩

private theorem eLpNorm_modulation_eq (u : PhasePolynomial) {f : Plane → ℂ}
    (hf : Measurable f) (p : ℝ≥0∞) :
    eLpNorm (fun z => quadraticCharacter (u.eval z)*f z) p volume = eLpNorm f p volume := by
  have hχ : Continuous quadraticCharacter := by unfold quadraticCharacter; fun_prop
  refine eLpNorm_congr_norm_ae ((hχ.comp (phaseEval_continuous u)).measurable.mul hf).aestronglyMeasurable
    hf.aestronglyMeasurable ?_
  filter_upwards with z
  rw [norm_mul,norm_quadraticCharacter,one_mul]

theorem selectedWidthAnnulus_add_ae {k : ℝ → ℂ} (hk : Measurable k) (hki : Integrable k)
    (I : Finset ℤ) {E : Set Plane} (hE : MeasurableSet E) {w : Plane → ℤ} (hw : Measurable w)
    {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b)
    {f g : Plane → ℂ} (hf : Measurable f) (hg : Measurable g) {p : ℝ}
    (hp : 1 < p) (hfLp : MemLp f (ENNReal.ofReal p) volume) (hgLp : MemLp g (ENNReal.ofReal p) volume) :
    selectedWidthAnnulus k I E w a b (f+g) =ᵐ[volume]
      selectedWidthAnnulus k I E w a b f + selectedWidthAnnulus k I E w a b g := by
  let V := chosenWidthMask E w
  have hV := chosenWidthMask_measurable hE hw
  have hFi := ae_all_iff.2 fun i : ℤ =>
    (selectedAnnulus_eLpNorm_le hk hki ((2:ℝ)^i) (hV i) ha hb hf hp hfLp).1
  have hGi := ae_all_iff.2 fun i : ℤ =>
    (selectedAnnulus_eLpNorm_le hk hki ((2:ℝ)^i) (hV i) ha hb hg hp hgLp).1
  filter_upwards [hFi,hGi] with z hzF hzG
  unfold selectedWidthAnnulus
  rw [Pi.add_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  unfold selectedAnnulus
  simp only [Pi.add_apply,mul_add,integral_add (hzF i) (hzG i)]

private theorem selectedWidth_highPass_lintegral_le (k : ℝ → ℂ) (hk : Continuous k)
    (hkc : HasCompactSupport k) {L : ℝ} (hL : 0 ≤ L) (hks : ∀ t, L < |t| → k t = 0)
    (ψ : 𝓢(Plane,ℂ)) (hψ : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R s : ℝ}, 0 < s → s ≤ R → ∀ c : Plane,
      ∀ (I : Finset ℤ), (∀ i ∈ I, (2:ℝ)^i ≤ R) →
      ∀ {E : Set Plane}, MeasurableSet E → ∀ {w : Plane → ℤ}, Measurable w →
      ∀ {a b : Plane → ℝ}, Measurable a → Measurable b → ∀ (u : PhasePolynomial) {G : Plane → ℂ},
        Measurable G → (∀ y ∉ parabolicBox c ((1+L)*R), G y = 0) →
        let F := G-planeConvolution (parabolicScaledKernel ψ s) G
        MemLp F 2 volume →
        (∫⁻ z : Plane, ‖selectedWidthAnnulus k I E w a b
          (fun y => quadraticCharacter (u.eval y)*F y) z‖ₑ) ≤
          ENNReal.ofReal C * (ENNReal.ofReal (R^3))^(1/2:ℝ) * eLpNorm F 2 volume := by
  obtain ⟨B,hB,hKs⟩ := compactSchwartz_scaled_support ψ hψ
  obtain ⟨C,hC,hA⟩ := selectedWidthAnnulus_eLpNorm_le k hk hkc (by norm_num : (1:ℝ)<2)
  let W := 1+L+B+L
  have hW : 0 < W := by unfold W; linarith
  refine ⟨C*(4*W^3)^(1/2:ℝ),by positivity,?_⟩
  intro R s hs hsR c I hIR E hE w hw a b ha hb u G hG hGs F hF₂
  have hR := hs.trans_le hsR
  let S := (1+L+B)*R
  have hS : 0 < S := by dsimp [S]; positivity
  have hK := (parabolicKernel_contDiff ψ s).continuous.measurable
  have hF : Measurable F := hG.sub (planeConvolution_measurable hK hG)
  let U (z : Plane) := quadraticCharacter (u.eval z)*F z
  have hχ : Continuous quadraticCharacter := by unfold quadraticCharacter; fun_prop
  have hU : Measurable U := (hχ.comp (phaseEval_continuous u)).measurable.mul hF
  have hUn : eLpNorm U 2 volume = eLpNorm F 2 volume := eLpNorm_modulation_eq u hF 2
  have hU₂ : MemLp U 2 volume := by
    change eLpNorm U 2 volume < ⊤
    rwa [hUn]
  have hUs (z : Plane) (hz : z ∉ parabolicBox c S) : U z = 0 := by
    have h₁ : z ∉ parabolicBox c ((1+L)*R) := by
      intro h
      apply hz
      exact parabolicBox_radius_mono c (by positivity : 0 ≤ (1+L)*R)
        (show (1+L)*R ≤ S by dsimp [S]; nlinarith) h
    have h₂ : z ∉ parabolicBox c ((1+L)*R+B*s) := by
      intro h
      apply hz
      exact parabolicBox_radius_mono c (by positivity : 0 ≤ (1+L)*R+B*s)
        (show (1+L)*R+B*s ≤ S by
          dsimp [S]
          nlinarith [mul_le_mul_of_nonneg_left hsR (zero_le_one.trans hB)]) h
    have hK' := planeConvolution_support_of_boxes (by positivity : 0 < (1+L)*R)
      (by positivity : 0 ≤ B*s) (hKs hs) hGs h₂
    unfold U F
    rw [Pi.sub_apply,hGs z h₁,hK',sub_self,mul_zero]
  let A := selectedWidthAnnulus k I E w a b U
  have hAm := selectedWidthAnnulus_measurable hk.measurable I hE hw ha hb hU
  have hAs (z : Plane) (hz : z ∉ parabolicBox c (W*R)) : A z = 0 := by
    apply selectedWidthAnnulus_support_of_input k hL hks hR.le hS I hIR E w a b hUs
    simpa only [show S+L*R = W*R by unfold S W; ring] using hz
  have hAn : eLpNorm A 2 volume ≤ ENNReal.ofReal C*eLpNorm F 2 volume := by
    simpa only [A,ENNReal.ofReal_ofNat,hUn] using hA I hE hw ha hb hU (by simpa using hU₂)
  have hV : volume (parabolicBox c (W*R))^(1/2:ℝ) =
      ENNReal.ofReal ((4*W^3)^(1/2:ℝ)) * ENNReal.ofReal (R^3)^(1/2:ℝ) := by
    rw [volume_parabolicBox c (by positivity),
      show 4*(W*R)^3 = (4*W^3)*(R^3) by ring, ENNReal.ofReal_mul (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  refine (lintegral_enorm_support_le hAm (isOpen_parabolicBox ..).measurableSet hAs).trans ?_
  rw [hV,ENNReal.ofReal_mul (by positivity)]
  exact (mul_le_mul_left hAn _).trans_eq (by ac_rfl)

private theorem eLpNorm_mass_root_le {R : ℝ} (hR : 0 < R) {P : Set Plane} (hPfin : volume P ≠ ⊤)
    (j : ℕ) (hPmass : R^3/(2:ℝ)^j ≤ volume.real P) :
    ENNReal.ofReal (R^3)^(1/2:ℝ) * volume P^(1/2:ℝ) ≤
      ENNReal.ofReal (Real.sqrt ((2:ℝ)^j))*volume P := by
  let V := volume.real P
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hV' : ENNReal.ofReal V = volume P := ENNReal.ofReal_toReal hPfin
  have hv : R^3 ≤ ((2:ℝ)^j)*V := by
    have h := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^j)).mp hPmass
    simpa only [mul_comm] using h
  rw [← hV',ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hV (by norm_num),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
  calc
    _ ≤ Real.sqrt (((2:ℝ)^j)*V)*Real.sqrt V :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hv) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul (by positivity),mul_assoc,Real.mul_self_sqrt hV]

/-- Total off-diagonal pairing cost attached to a single coarse matched part,
    expressed as an L¹ norm over the selected fine outputs. -/
private theorem farAdjointPart_lintegral_le (k : ℝ → ℂ) (hk : ContDiff ℝ 1 k)
    (hkc : HasCompactSupport k) {L₀ C₀ : ℝ} (hL₀ : 0 ≤ L₀) (hC₀ : 0 ≤ C₀)
    (hks : ∀ t, L₀ < |t| → k t = 0) (ψ : 𝓢(Plane,ℂ)) (hψ : HasCompactSupport ψ)
    (hψ₁ : (∫ z : Plane, ψ z) = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 0 < R → ∀ (i : ℤ), 2 ≤ R/(2:ℝ)^i →
      ∀ (j : ℕ) {η L : ℝ}, 0 ≤ η → η ≤ 1 → 0 < L →
        Real.sqrt ((2:ℝ)^j) / Real.sqrt (R/(2:ℝ)^i) ≤ η →
        ∀ {c : Plane} {P E : Set Plane}, MeasurableSet P → P ⊆ parabolicBox c R →
        R^3/(2:ℝ)^j ≤ volume.real P → MeasurableSet E →
        ∀ {w : Plane → ℤ}, Measurable w → ∀ {a b : Plane → ℝ}, Measurable a → Measurable b →
        ∀ (u : PhasePolynomial), (∀ z ∈ P, annulusResidualDistance R a b u z ≤ C₀) →
        ∀ (I : Finset ℤ), (∀ l ∈ I, (2:ℝ)^l ≤ η*(2:ℝ)^i) →
        (∀ q : ℤ × ℤ, volume (chosenWidthMatch I E w a b u L∩dyadicRectangle i q.1 q.2) ≤
          ENNReal.ofReal (η*((2:ℝ)^i)^3)) →
        ∀ {g : Plane → ℂ}, Measurable g → (∀ z, ‖g z‖ₑ ≤ P.indicator (fun _ => (1:ℝ≥0∞)) z) →
        (∫⁻ z : Plane, ‖selectedWidthAnnulus k I E w a b (selectedAnnulusAdjoint k R P a b g) z‖ₑ) ≤
          ENNReal.ofReal (C*(η+(Real.sqrt L)⁻¹))*volume P := by
  obtain ⟨C₁,hC₁,hSingle⟩ := singleAdjointTail k hk hkc hL₀ hC₀ hks ψ hψ hψ₁
  obtain ⟨C₂,hC₂,hHigh⟩ := selectedWidth_highPass_lintegral_le k hk.continuous hkc hL₀ hks ψ hψ
  obtain ⟨C₃,hC₃,hSmooth⟩ := selectedWidth_smoothed_lintegral_le k hk hkc hL₀ hks ψ hψ
  have hki : Integrable k := hk.continuous.integrable_of_hasCompactSupport hkc
  let K₀ := ∫ t : ℝ, ‖k t‖
  have hK₀ : 0 ≤ K₀ := integral_nonneg fun _ => norm_nonneg _
  have hKi : (∫⁻ t : ℝ, ‖k t‖ₑ) = ENNReal.ofReal K₀ := (ofReal_integral_norm_eq_lintegral_enorm hki).symm
  let C := C₂*C₁+2*C₃*K₀
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro R hR i hM j η L hη hη₁ hL hratio c P E hP hPc hPm hE w hw a b ha hb u hu I hI hD g hg hgn
  let s : ℝ := (2:ℝ)^i
  let M := R/s
  have hs : 0 < s := by dsimp [s]; positivity
  have hM' : 0 < M := by change 2 ≤ M at hM; linarith
  have hsR : s ≤ R := by
    have hh := (le_div_iff₀ hs).mp hM
    linarith
  have hIR (l : ℤ) (hl : l ∈ I) : (2:ℝ)^l ≤ R := (hI l hl).trans
    ((mul_le_of_le_one_left hs.le hη₁).trans hsR)
  have hPfin : volume P ≠ ⊤ := measure_ne_top_of_subset hPc
    (by rw [volume_parabolicBox c hR.le]; exact ENNReal.ofReal_ne_top)
  obtain ⟨G,hG,hGφ,hGs,hGn,hGt⟩ := hSingle hR hP hPc ha hb u hu hg hgn
  have hGi : Integrable G := ⟨hG.aestronglyMeasurable,
    hGn.trans_lt (by rw [hKi]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hPfin.lt_top)⟩
  let H := planeConvolution (parabolicScaledKernel ψ s) G
  let F := G-H
  have hH : Measurable H := planeConvolution_measurable (parabolicKernel_contDiff ψ s).continuous.measurable hG
  have hF : Measurable F := hG.sub hH
  have hFor : eLpNorm F 2 volume ≤ ENNReal.ofReal (C₁*(Real.sqrt M)⁻¹)*volume P^(1/2:ℝ) := by
    have hsM : R/M = s := by unfold M; field_simp
    have h := hGt (A := M) hM
    rw [hsM] at h
    exact h
  have hF₂ : MemLp F 2 volume := hFor.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hPfin))
  let A := selectedAnnulusAdjoint k R P a b g
  have hAm : Measurable A := selectedAnnulusAdjoint_measurable hk.continuous.measurable R hP ha hb hg
  have hgn₂ : MemLp g 2 volume := by
    obtain ⟨hn,hz⟩ := bound_of_indicator_enorm_le hgn
    exact (eLpNorm_two_le_of_indicator_bound hg hP zero_le_one hn hz).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hPfin))
  have hA₂ : MemLp A 2 volume := by
    have h := (selectedAnnulusAdjoint_eLpNorm_le hk.continuous.measurable hki R hP ha hb hg
      (by norm_num : (1:ℝ)<2) (by simpa using hgn₂)).2
    rw [ENNReal.ofReal_ofNat] at h
    exact h.trans_lt (ENNReal.mul_lt_top hki.hasFiniteIntegral hgn₂.eLpNorm_lt_top)
  have he : eLpNorm A 2 volume = eLpNorm G 2 volume := by
    rw [show A = fun z => quadraticCharacter (u.eval z)*G z from funext hGφ]
    exact eLpNorm_modulation_eq u hG 2
  have hG₂ : MemLp G 2 volume := by
    change eLpNorm G 2 volume < ⊤
    rw [← he]
    exact hA₂.eLpNorm_lt_top
  have hH₂ : MemLp H 2 volume := by
    have he : H = G-F := by unfold F; abel
    rw [he]
    exact hG₂.sub hF₂
  let U (x : Plane) (h : Plane → ℂ) := quadraticCharacter (u.eval x)*h x
  have hχ : Continuous quadraticCharacter := by unfold quadraticCharacter; fun_prop
  have hUm {h : Plane → ℂ} (hh : Measurable h) : Measurable (fun x => U x h) :=
    (hχ.comp (phaseEval_continuous u)).measurable.mul hh
  have hU₂ {h : Plane → ℂ} (hm : Measurable h) (hn : MemLp h 2 volume) :
      MemLp (fun x => U x h) (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat]
    change eLpNorm (fun x => U x h) 2 volume < ⊤
    unfold U
    rw [eLpNorm_modulation_eq u hm 2]
    exact hn.eLpNorm_lt_top
  have hpointA : A = (fun x => U x F)+(fun x => U x H) := by
    funext x
    rw [show A x = U x G from hGφ x,Pi.add_apply]
    unfold U F
    simp only [Pi.sub_apply,mul_sub]
    abel
  let T := selectedWidthAnnulus k I E w a b
  have hsum : T A =ᵐ[volume] T (fun x => U x F) + T (fun x => U x H) := by
    rw [hpointA]
    exact selectedWidthAnnulus_add_ae hk.continuous.measurable hki I hE hw ha hb
      (hUm hF) (hUm hH) (by norm_num : (1:ℝ)<2) (hU₂ hF hF₂) (hU₂ hH hH₂)
  have hHigh' := hHigh hs hsR c I hIR hE hw ha hb u hG hGs hF₂
  have hGain : (∫⁻ z : Plane, ‖T (fun x => U x F) z‖ₑ) ≤
      ENNReal.ofReal (C₂*C₁*η)*volume P := by
    refine hHigh'.trans ?_
    refine (mul_le_mul_right hFor _).trans ?_
    have hmass := eLpNorm_mass_root_le hR hPfin j hPm
    calc
      _ = ENNReal.ofReal (C₂*(C₁*(Real.sqrt M)⁻¹)) *
          (ENNReal.ofReal (R^3)^(1/2:ℝ)*volume P^(1/2:ℝ)) := by
        rw [ENNReal.ofReal_mul hC₂.le]
        ac_rfl
      _ ≤ ENNReal.ofReal (C₂*(C₁*(Real.sqrt M)⁻¹)) *
          (ENNReal.ofReal (Real.sqrt ((2:ℝ)^j))*volume P) :=
        mul_le_mul_right hmass _
      _ ≤ _ := by
        rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
        apply mul_le_mul_left
        apply ENNReal.ofReal_le_ofReal
        have hh : Real.sqrt ((2:ℝ)^j)*(Real.sqrt M)⁻¹ ≤ η := by
          rw [← div_eq_mul_inv]
          exact hratio
        calc
          _ = (C₂*C₁)*(Real.sqrt ((2:ℝ)^j)*(Real.sqrt M)⁻¹) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
  have hSm := hSmooth i I hE hw ha hb u hη hη₁ hη hL hI hD hG hGi
  have hSm' : (∫⁻ z : Plane, ‖T (fun x => U x H) z‖ₑ) ≤
      ENNReal.ofReal (C₃*(η+η+(Real.sqrt L)⁻¹)*K₀)*volume P := by
    refine hSm.trans ?_
    rw [hKi] at hGn
    exact (mul_le_mul_right hGn _).trans_eq (by rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)])
  have hTf : Measurable (T (fun x => U x F)) :=
    selectedWidthAnnulus_measurable hk.continuous.measurable I hE hw ha hb (hUm hF)
  calc
    _ = ∫⁻ z : Plane, ‖(T (fun x => U x F)+T (fun x => U x H)) z‖ₑ :=
      lintegral_congr_ae (by
        filter_upwards [hsum] with z hz
        change ‖T A z‖ₑ = _
        rw [hz])
    _ ≤ (∫⁻ z : Plane, ‖T (fun x => U x F) z‖ₑ)+(∫⁻ z : Plane, ‖T (fun x => U x H) z‖ₑ) := by
      refine (lintegral_mono (fun z => enorm_add_le _ _)).trans_eq ?_
      exact lintegral_add_left hTf.enorm _
    _ ≤ ENNReal.ofReal (C₂*C₁*η)*volume P +
        ENNReal.ofReal (C₃*(η+η+(Real.sqrt L)⁻¹)*K₀)*volume P := add_le_add hGain hSm'
    _ ≤ _ := by
      rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      unfold C
      nlinarith [mul_nonneg (mul_nonneg hC₂.le hC₁.le) (inv_nonneg.mpr (Real.sqrt_nonneg L)),
        mul_nonneg (mul_nonneg hC₃.le hK₀) (inv_nonneg.mpr (Real.sqrt_nonneg L))]

/-- The bounded operator defined by a selected annulus on complex L². -/
noncomputable def selectedAnnulusL2 {k : ℝ → ℂ} (hk : Measurable k) (hki : Integrable k)
    (r : ℝ) {E : Set Plane} (hE : MeasurableSet E)
    {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b) : PlaneL2 →L[ℂ] PlaneL2 :=
  Classical.choose (annulusAdjoint hk hki r hE ha hb)

theorem coeFn_selectedAnnulusL2 {k : ℝ → ℂ} (hk : Measurable k) (hki : Integrable k)
    (r : ℝ) {E : Set Plane} (hE : MeasurableSet E)
    {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b) (f : PlaneL2) :
    ⇑(selectedAnnulusL2 hk hki r hE ha hb f) =ᵐ[volume] selectedAnnulus k r E a b f := by
  obtain ⟨A,hT,hA,hp⟩ := Classical.choose_spec (annulusAdjoint hk hki r hE ha hb)
  exact hT f

private theorem planeL2_inner_eq (f g : PlaneL2) :
    inner ℂ f g = ∫ z : Plane, g z * star (f z) := by
  rw [L2.inner_def]
  rfl

theorem coeFn_selectedAnnulusL2_adjoint {k : ℝ → ℂ} (hk : Measurable k) (hki : Integrable k)
    (r : ℝ) {E : Set Plane} (hE : MeasurableSet E)
    {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b) (g : PlaneL2) :
    ⇑((selectedAnnulusL2 hk hki r hE ha hb).adjoint g) =ᵐ[volume] selectedAnnulusAdjoint k r E a b g := by
  obtain ⟨A,hT,hA,hp⟩ := Classical.choose_spec (annulusAdjoint hk hki r hE ha hb)
  have he : A = (selectedAnnulusL2 hk hki r hE ha hb).adjoint := by
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro g f
    rw [planeL2_inner_eq,planeL2_inner_eq]
    exact (hp f g).symm
  rw [← he]
  exact hA g

private theorem selectedAnnulusL2_opNorm_le {k : ℝ → ℂ} (hk : Measurable k) (hki : Integrable k)
    (r : ℝ) {E : Set Plane} (hE : MeasurableSet E) {a b : Plane → ℝ}
    (ha : Measurable a) (hb : Measurable b) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ {f : Plane → ℂ}, Measurable f → MemLp f 2 volume →
      eLpNorm (selectedAnnulus k r E a b f) 2 volume ≤ ENNReal.ofReal C*eLpNorm f 2 volume) :
    ‖selectedAnnulusL2 hk hki r hE ha hb‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro f
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (coeFn_selectedAnnulusL2 hk hki r hE ha hb f)]
  have hf := h (Lp.stronglyMeasurable f).measurable (Lp.memLp f)
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) hf
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC] at hb

noncomputable def maskPlaneL2 (f : PlaneL2) {E : Set Plane} (hE : MeasurableSet E) : PlaneL2 :=
  ((Lp.memLp f).indicator hE).toLp (E.indicator f)

set_option maxHeartbeats 800000 in
theorem coeFn_maskPlaneL2 (f : PlaneL2) {E : Set Plane} (hE : MeasurableSet E) :
    ⇑(maskPlaneL2 f hE) =ᵐ[volume] E.indicator f := by
  have h : MemLp (E.indicator (fun z : Plane => f z)) 2 volume := (Lp.memLp f).indicator hE
  change ⇑(h.toLp (E.indicator (fun z : Plane => f z))) =ᵐ[volume] E.indicator (fun z : Plane => f z)
  exact MemLp.coeFn_toLp h

theorem adjoint_selectedAnnulusL2_mask_eq {k : ℝ → ℂ} (hk : Measurable k) (hki : Integrable k)
    (r : ℝ) {E : Set Plane} (hE : MeasurableSet E) {a b : Plane → ℝ}
    (ha : Measurable a) (hb : Measurable b) (g : PlaneL2) :
    (selectedAnnulusL2 hk hki r hE ha hb).adjoint g =
      (selectedAnnulusL2 hk hki r MeasurableSet.univ ha hb).adjoint (maskPlaneL2 g hE) := by
  apply Lp.ext
  filter_upwards [coeFn_selectedAnnulusL2_adjoint hk hki r hE ha hb g,
    coeFn_selectedAnnulusL2_adjoint hk hki r MeasurableSet.univ ha hb (maskPlaneL2 g hE),
    selectedAnnulusAdjoint_congr_ae (coeFn_maskPlaneL2 g hE) k r univ a b] with z hz₁ hz₂ hz₃
  rw [hz₁,hz₂,hz₃]
  unfold selectedAnnulusAdjoint
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : z + annulusDisplacement r t ∈ E <;> simp [selectedAnnulusWeight,h]

private noncomputable def selectedWidthAnnulusL2 {k : ℝ → ℂ} (hk : Measurable k) (hki : Integrable k)
    (I : Finset ℤ) {E : Set Plane} (hE : MeasurableSet E) {w : Plane → ℤ} (hw : Measurable w)
    {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b) : PlaneL2 →L[ℂ] PlaneL2 :=
  ∑ i ∈ I, selectedAnnulusL2 hk hki ((2:ℝ)^i) (chosenWidthMask_measurable hE hw i) ha hb

private theorem coeFn_selectedWidthAnnulusL2 {k : ℝ → ℂ} (hk : Measurable k) (hki : Integrable k)
    (I : Finset ℤ) {E : Set Plane} (hE : MeasurableSet E) {w : Plane → ℤ} (hw : Measurable w)
    {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b) (f : PlaneL2) :
    ⇑(selectedWidthAnnulusL2 hk hki I hE hw ha hb f) =ᵐ[volume] selectedWidthAnnulus k I E w a b f := by
  let T (i : ℤ) := selectedAnnulusL2 hk hki ((2:ℝ)^i) (chosenWidthMask_measurable hE hw i) ha hb f
  have h₁ := Lp.coeFn_finsetSum I T
  have h₂ := ae_all_iff.2 fun i : ℤ =>
    coeFn_selectedAnnulusL2 hk hki ((2:ℝ)^i) (chosenWidthMask_measurable hE hw i) ha hb f
  have he : selectedWidthAnnulusL2 hk hki I hE hw ha hb f = ∑ i ∈ I, T i := by
    unfold selectedWidthAnnulusL2 T
    rw [sum_apply]
  rw [he]
  filter_upwards [h₁,h₂] with z hz₁ hz₂
  rw [hz₁,Finset.sum_apply]
  simpa only [selectedWidthAnnulus] using Finset.sum_congr rfl fun i _ => hz₂ i

private theorem finsetSum_indicator_apply_of_mem {α : Type*} {A : α → Set Plane}
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) (v : Plane → ℂ)
    {I : Finset α} {z : Plane} {i : α} (hi : i ∈ I) (hz : z ∈ A i) :
    (∑ j ∈ I, (A j).indicator v z) = v z := by
  classical
  rw [Finset.sum_eq_single_of_mem i hi]
  · exact indicator_of_mem hz v
  · intro j _ hne
    exact indicator_of_notMem (fun hj => (Set.disjoint_left.mp (hd hne)) hj hz) v

private theorem finsetSum_indicator_apply_of_notMem {α : Type*} {A : α → Set Plane}
    (v : Plane → ℂ) {I : Finset α} {z : Plane} (hz : ∀ i ∈ I, z ∉ A i) :
    (∑ i ∈ I, (A i).indicator v z) = 0 :=
  Finset.sum_eq_zero fun i hi => indicator_of_notMem (hz i hi) v

private theorem hasSum_maskPlaneL2 {β : Type*} [Countable β]
    (g : PlaneL2) {A : β → Set Plane} (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) {E : Set Plane} (hE : MeasurableSet E)
    (hsub : ∀ i, A i ⊆ E) (hcover : volume (E \ ⋃ i, A i) = 0) :
    HasSum (fun i => maskPlaneL2 g (hA i)) (maskPlaneL2 g hE) := by
  unfold HasSum
  rw [SummationFilter.unconditional_filter]
  let V (i : β) := maskPlaneL2 g (hA i)
  let T (I : Finset β) (z : Plane) := (∑ i ∈ I, (A i).indicator g z)-(E.indicator g z)
  let U (I : Finset β) := ∑ i ∈ I, V i
  have hg := (Lp.stronglyMeasurable g).measurable
  have hT (I : Finset β) : Measurable (T I) :=
    (Finset.measurable_sum _ fun i _ => hg.indicator (hA i)).sub (hg.indicator hE)
  have hdom (I : Finset β) (z : Plane) : ‖T I z‖ₑ ≤ ‖g z‖ₑ := by
    classical
    by_cases hz : z ∈ E
    · by_cases h : ∃ i ∈ I, z ∈ A i
      · obtain ⟨i,hi,ha⟩ := h
        unfold T
        rw [finsetSum_indicator_apply_of_mem hd _ hi ha,indicator_of_mem hz,sub_self,enorm_zero]
        exact zero_le
      · unfold T
        rw [finsetSum_indicator_apply_of_notMem _ (fun i hi ha => h ⟨i,hi,ha⟩),
          indicator_of_mem hz,zero_sub,enorm_neg]
    · unfold T
      rw [finsetSum_indicator_apply_of_notMem _ (fun i _ hi => hz (hsub i hi)),indicator_of_notMem hz,sub_self,enorm_zero]
      exact zero_le
  have hPt : ∀ᵐ z : Plane ∂volume, ∀ᶠ I : Finset β in atTop, T I z = 0 := by
    have h : ∀ᵐ z : Plane ∂volume, z ∉ E \ ⋃ i, A i := by
      apply ae_iff.mpr
      simp only [not_not]
      exact hcover
    filter_upwards [h] with z h
    by_cases hz : z ∈ E
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (show z ∈ ⋃ i, A i from not_not.mp fun hh => h ⟨hz,hh⟩)
      filter_upwards [eventually_ge_atTop ({i} : Finset β)] with I hI
      unfold T
      rw [finsetSum_indicator_apply_of_mem hd _ (hI (Finset.mem_singleton_self i)) hi,
        indicator_of_mem hz,sub_self]
    · exact Filter.Eventually.of_forall fun I => by
        unfold T
        rw [finsetSum_indicator_apply_of_notMem _ (fun i _ hi => hz (hsub i hi)),
          indicator_of_notMem hz,sub_self]
  have hfin : (∫⁻ z : Plane, ‖g z‖ₑ ^ (2:ℕ)) ≠ ⊤ := by
    rw [← eLpNorm_two_sq_eq_lintegral hg]
    exact ENNReal.pow_ne_top (Lp.eLpNorm_ne_top g)
  have hlim : Tendsto (fun I : Finset β => ∫⁻ z : Plane, ‖T I z‖ₑ ^ (2:ℕ)) atTop (𝓝 0) := by
    have H := tendsto_lintegral_filter_of_dominated_convergence (μ := (volume : Measure Plane))
      (l := (atTop : Filter (Finset β))) (F := fun I z => ‖T I z‖ₑ ^ (2:ℕ)) (f := fun _ => 0)
      (fun z => ‖g z‖ₑ ^ (2:ℕ))
      (Filter.Eventually.of_forall fun I => (hT I).enorm.pow_const _)
      (Filter.Eventually.of_forall fun I => Filter.Eventually.of_forall fun z => pow_le_pow_left' (hdom I z) _)
      hfin ?_
    · simpa only [lintegral_zero] using H
    · filter_upwards [hPt] with z hz
      refine tendsto_const_nhds.congr' (hz.mono fun I h => ?_)
      change (0:ℝ≥0∞) = ‖T I z‖ₑ ^ (2:ℕ)
      rw [h,enorm_zero]
      norm_num
  have hN (I : Finset β) : eLpNorm (⇑(U I)-E.indicator g) 2 volume =
      (∫⁻ z : Plane, ‖T I z‖ₑ ^ (2:ℕ))^(1/2:ℝ) := by
    have h₁ := Lp.coeFn_finsetSum I V
    have h₂ := ae_all_iff.2 fun i => coeFn_maskPlaneL2 g (hA i)
    have he : (⇑(U I)-E.indicator g) =ᵐ[volume] T I := by
      filter_upwards [h₁,h₂] with z hz hz'
      change U I z-(E.indicator g z) = _
      rw [show U I z = (∑ i ∈ I, (V i : Plane → ℂ)) z from hz,Finset.sum_apply]
      unfold T
      congr 1
      exact Finset.sum_congr rfl fun i hi => hz' i
    rw [eLpNorm_congr_ae he,eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (by norm_num) (hT I).aestronglyMeasurable,ENNReal.toReal_ofNat]
    simp only [ENNReal.rpow_ofNat]
  change Tendsto U atTop (𝓝 (((Lp.memLp g).indicator hE).toLp (E.indicator g)))
  apply Lp.tendsto_Lp_of_tendsto_eLpNorm
  simp_rw [hN]
  simpa [Function.comp_def] using (ENNReal.continuous_rpow_const (y := (1/2:ℝ)).tendsto 0).comp hlim

theorem maskPlaneL2_norm_le (g : PlaneL2) {A : Set Plane} (hA : MeasurableSet A)
    (hAf : volume A ≠ ⊤) (hg : ∀ᵐ z : Plane ∂volume, ‖g z‖ₑ ≤ 1) :
    ‖maskPlaneL2 g hA‖ ≤ Real.sqrt (volume.real A) := by
  rw [Lp.norm_def,eLpNorm_congr_ae (coeFn_maskPlaneL2 g hA)]
  have hn : eLpNorm (A.indicator g) 2 volume ≤ eLpNorm (A.indicator (fun _ => (1:ℂ))) 2 volume := by
    apply eLpNorm_mono_enorm_ae ((Lp.stronglyMeasurable g).measurable.indicator hA).aestronglyMeasurable
    filter_upwards [hg] with z hz
    by_cases h : z ∈ A <;> simp [h,hz]
  rw [eLpNorm_indicator_const hA.nullMeasurableSet (by norm_num) (by norm_num)] at hn
  simp only [enorm_one,one_mul,ENNReal.toReal_ofNat] at hn
  have ht := ENNReal.toReal_mono (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hAf).ne hn
  rw [← ENNReal.toReal_rpow,← Real.sqrt_eq_rpow] at ht
  exact ht

private theorem measureReal_sum_le_of_disjoint {ι : Type*} (I : Finset ι)
    {A : ι → Set Plane} (hAm : ∀ i ∈ I, MeasurableSet (A i))
    (hAd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j))
    {E : Set Plane} (hE : volume E ≠ ⊤) (hsub : ∀ i ∈ I, A i ⊆ E) :
    (∑ i ∈ I, volume.real (A i)) ≤ volume.real E := by
  have hf (i : ι) (hi : i ∈ I) : volume (A i) ≠ ⊤ := measure_ne_top_of_subset (hsub i hi) hE
  rw [← measureReal_biUnion_finset (fun i hi j hj hij => hAd i hi j hj hij) hAm hf]
  apply measureReal_mono _ hE
  exact iUnion₂_subset hsub

private theorem exists_dyadic_smallness_index {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ q : ℕ, ((2:ℝ)⁻¹)^(q+1) < η ∧ η ≤ ((2:ℝ)⁻¹)^q := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹)
    (by norm_num : (2:ℝ)⁻¹ < 1)
  obtain ⟨n,hn⟩ := (tendsto_order.1 ht).2 η hη |>.exists
  have h : ∃ n : ℕ, ((2:ℝ)⁻¹)^n < η := ⟨n,hn⟩
  cases hq : Nat.find h with
  | zero =>
    have hh := Nat.find_spec h
    rw [hq,pow_zero] at hh
    linarith
  | succ q =>
    refine ⟨q,?_,?_⟩
    · simpa only [hq] using Nat.find_spec h
    · exact le_of_not_gt (Nat.find_min h (by omega : q < Nat.find h))

private theorem norm_sum_sq_le_triangular_pairing (I : Finset ℤ) (v : ℤ → PlaneL2) :
    ‖∑ i ∈ I, v i‖^2 ≤
      2*‖∑ i ∈ I, inner ℂ (∑ j ∈ I.filter (fun j => j ≤ i), v j) (v i)‖ := by
  let f (i j : ℤ) : ℝ := (inner ℂ (v j) (v i)).re
  let S (i : ℤ) := ∑ j ∈ I.filter (fun j => j ≤ i), v j
  have hRe : (∑ i ∈ I, inner ℂ (S i) (v i)).re =
      ∑ i ∈ I, ∑ j ∈ I.filter (fun j => j ≤ i), f i j := by
    simp only [S,sum_inner,f,Complex.re_sum]
  have hfull : ‖∑ i ∈ I, v i‖^2 = ∑ i ∈ I, ∑ j ∈ I, f i j := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),inner_sum]
    change Complex.re (∑ x ∈ I, inner ℂ (∑ j ∈ I, v j) (v x)) = _
    simp only [sum_inner,f,Complex.re_sum]
  have hswap : (∑ i ∈ I, ∑ j ∈ I.filter (fun j => ¬ j ≤ i), f i j) =
      ∑ i ∈ I, ∑ j ∈ I.filter (fun j => j < i), f i j := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : j < i
    · rw [ite_eq_left (not_le.mpr hlt),ite_eq_left hlt]
      unfold f
      have h := congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) (v i) (v j))
      simpa only [Complex.conj_re] using h.symm
    · simp [hlt,le_of_not_gt hlt]
  have hdiag (i : ℤ) : 0 ≤ f i i := by
    change 0 ≤ RCLike.re (inner ℂ (v i) (v i))
    rw [inner_self_eq_norm_sq]
    positivity
  have hlt : (∑ i ∈ I, ∑ j ∈ I.filter (fun j => j < i), f i j) ≤
      ∑ i ∈ I, ∑ j ∈ I.filter (fun j => j ≤ i), f i j := by
    simp_rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    rcases lt_trichotomy j i with h|rfl|h
    · simp [h,h.le]
    · simpa using hdiag j
    · simp [not_le_of_gt h,not_lt_of_gt h]
  have hsplit : (∑ i ∈ I, ∑ j ∈ I, f i j) =
      (∑ i ∈ I, ∑ j ∈ I.filter (fun j => j ≤ i), f i j)+
        (∑ i ∈ I, ∑ j ∈ I.filter (fun j => j < i), f i j) := by
    rw [← hswap,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  change ‖∑ i ∈ I, v i‖^2 ≤ 2*‖∑ i ∈ I, inner ℂ (S i) (v i)‖
  rw [hfull,hsplit,two_mul]
  have hle : (∑ i ∈ I, ∑ j ∈ I.filter (fun j => j ≤ i), f i j) ≤
      ‖∑ i ∈ I, inner ℂ (S i) (v i)‖ := by rw [← hRe]; exact Complex.re_le_norm _
  exact add_le_add hle (hlt.trans hle)

private theorem sum_near_eq_offsets (I : Finset ℤ) (v : ℤ → PlaneL2)
    (hv : ∀ i ∉ I, v i = 0) (i : ℤ) (n : ℕ) :
    (∑ l ∈ I.filter (fun l => i-(n:ℤ) < l ∧ l ≤ i), v l) =
      ∑ d ∈ Finset.range n, v (i-(d:ℤ)) := by
  let f (d : ℕ) : ℤ := i-(d:ℤ)
  let A := (Finset.range n).filter (fun d => f d ∈ I)
  have hinj : Function.Injective f := by intro a b hab; unfold f at hab; omega
  have he : A.image f = I.filter (fun l => i-(n:ℤ) < l ∧ l ≤ i) := by
    ext l
    simp only [Finset.mem_image, A,Finset.mem_filter,Finset.mem_range,f]
    constructor
    · rintro ⟨d,⟨hd,hI⟩,rfl⟩
      exact ⟨hI,by omega,by omega⟩
    · rintro ⟨hl,h₁,h₂⟩
      exact ⟨(i-l).toNat,⟨by omega,by simpa [show ((i-l).toNat:ℤ)=i-l by omega] using hl⟩,by omega⟩
  rw [← he,Finset.sum_image (fun _ _ _ _ h => hinj h)]
  unfold A
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun d _ => by by_cases h : f d ∈ I <;> simp [h,hv,f]

private theorem sqrt_mul_sqrt_le_half_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt x*Real.sqrt y ≤ (x+y)/2 := by
  have h := sq_nonneg (Real.sqrt x-Real.sqrt y)
  nlinarith [Real.sq_sqrt hx,Real.sq_sqrt hy]

private theorem sum_near_pairing_le (I : Finset ℤ) (n : ℕ) (v u : ℤ → PlaneL2)
    (hv : ∀ i ∉ I, v i = 0) (m : ℤ → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hm₀ : ∀ i ∉ I, m i = 0) {A B V : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hvNorm : ∀ i, ‖v i‖ ≤ A*Real.sqrt (m i))
    (huNorm : ∀ i ∈ I, ‖u i‖ ≤ B*Real.sqrt (m i))
    (hV : (∑ i ∈ I, m i) ≤ V) :
    ‖∑ i ∈ I, inner ℂ (∑ l ∈ I.filter (fun l => i-(n:ℤ) < l ∧ l ≤ i), v l) (u i)‖ ≤
      (n:ℝ)*A*B*V := by
  simp_rw [sum_near_eq_offsets I v hv _ n,sum_inner]
  rw [Finset.sum_comm]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ Finset.range n, A*B*V := by
      apply Finset.sum_le_sum
      intro d hd
      have hm_d : (∑ i ∈ I, m (i-(d:ℤ))) ≤ ∑ i ∈ I, m i := by
        let J := I.image (fun i => i-(d:ℤ))
        have hJ : (∑ i ∈ I, m (i-(d:ℤ))) = ∑ l ∈ J, m l := by
          unfold J
          rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
        rw [hJ,← Finset.sum_filter_of_ne (s := J) (p := fun l => l ∈ I)
          (fun l hl hne => by by_contra hp; exact hne (hm₀ l hp))]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => (Finset.mem_filter.mp hl).2) (fun _ _ _ => hm _)
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ i ∈ I, (A*B)*((m (i-(d:ℤ))+m i)/2) := by
          apply Finset.sum_le_sum
          intro i hi
          refine (norm_inner_le_norm _ _).trans ((mul_le_mul (hvNorm _) (huNorm _ hi) (norm_nonneg _) (by positivity)).trans ?_)
          have hh := sqrt_mul_sqrt_le_half_add (hm (i-(d:ℤ))) (hm i)
          rw [show A*Real.sqrt (m (i-(d:ℤ)))*(B*Real.sqrt (m i)) =
            (A*B)*(Real.sqrt (m (i-(d:ℤ)))*Real.sqrt (m i)) by ring]
          exact mul_le_mul_of_nonneg_left hh (mul_nonneg hA hB)
        _ ≤ _ := by
          rw [← Finset.mul_sum,← Finset.sum_div,Finset.sum_add_distrib]
          exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA hB)
    _ = _ := by simp; ring

private def smoothingOffset (q j : ℕ) : ℕ := 2*j+2*q+4
private def nearOffsetCount (q j : ℕ) : ℕ := 2*j+3*q+5

private theorem selectedWidth_far_scales {η : ℝ} {q : ℕ} (hη : ((2:ℝ)⁻¹)^(q+1) ≤ η)
    (i : ℤ) (j : ℕ) :
    let m := smoothingOffset q j
    let n := nearOffsetCount q j
    let s := (2:ℝ)^(i-(m:ℤ))
    let R := (2:ℝ)^i
    2 ≤ R/s ∧ Real.sqrt ((2:ℝ)^j)/Real.sqrt (R/s) ≤ η ∧
      ∀ l : ℤ, l ≤ i-(n:ℤ) → (2:ℝ)^l ≤ η*s := by
  let m := smoothingOffset q j
  let n := nearOffsetCount q j
  let s := (2:ℝ)^(i-(m:ℤ))
  let R := (2:ℝ)^i
  change 2 ≤ R/s ∧ Real.sqrt ((2:ℝ)^j)/Real.sqrt (R/s) ≤ η ∧ _
  have hM : R/s = (2:ℝ)^m := by
    unfold R s
    rw [← zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),show i-(i-(m:ℤ))=(m:ℤ) by omega,zpow_natCast]
  have hm : j+2*(q+1) ≤ m := by unfold m smoothingOffset; omega
  have hm₁ : 1 ≤ m := by omega
  have hq : n = m+(q+1) := by unfold n m nearOffsetCount smoothingOffset; omega
  refine ⟨?_,?_,?_⟩
  · rw [hM]
    simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm₁)
  · rw [hM,← Real.sqrt_div (by positivity)]
    refine le_trans ?_ hη
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [inv_pow,inv_pow,← pow_mul,div_eq_mul_inv (2^j:ℝ)]
    have he : (2:ℝ)^m ≠ 0 := by positivity
    have he' : (2:ℝ)^((q+1)*2) ≠ 0 := by positivity
    rw [← div_eq_mul_inv,← one_div ((2:ℝ)^((q+1)*2))]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    rw [one_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · intro l hl
    have h' : l ≤ (i-(m:ℤ))-((q+1:ℕ):ℤ) := by omega
    refine (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) h').trans ?_
    rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast,div_eq_mul_inv,← inv_pow]
    calc
      _ = ((2:ℝ)⁻¹)^(q+1)*s := by unfold s; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hη (by positivity : 0 ≤ s)

private theorem summable_polynomial_dyadic_weight {θ : ℝ} (hθ : 0 < θ) :
    Summable (fun j : ℕ => (1+(j:ℝ))*(2:ℝ)^(-θ*(j:ℝ))) := by
  let x := (2:ℝ)^(-θ)
  have hx : ‖x‖ < 1 := by
    rw [Real.norm_of_nonneg (by dsimp [x]; positivity)]
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) (neg_lt_zero.mpr hθ)
    simpa [x] using h
  have h (j : ℕ) : (2:ℝ)^(-θ*(j:ℝ)) = x^j := by
    rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
  simp_rw [h,add_mul,one_mul]
  exact (summable_geometric_of_norm_lt_one hx).add
    (by simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hx)

private theorem sum_nearOffset_budget {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {η : ℝ}, 0 < η → ∀ q : ℕ, η ≤ ((2:ℝ)⁻¹)^q →
      ∀ J : Finset ℕ,
        (∑ j ∈ J, (nearOffsetCount q j:ℝ)*η^α*(2:ℝ)^(-θ*(j:ℝ))) ≤ C*η^(α/2) := by
  let U (j : ℕ) := (1+(j:ℝ))*(2:ℝ)^(-θ*(j:ℝ))
  let V (j : ℕ) := (1+(j:ℝ))*(2:ℝ)^(-(α/2)*(j:ℝ))
  have hU : Summable U := summable_polynomial_dyadic_weight hθ
  have hV : Summable V := summable_polynomial_dyadic_weight (half_pos hα)
  have hU₀ (j : ℕ) : 0 ≤ U j := by dsimp [U]; positivity
  have hV₀ (j : ℕ) : 0 ≤ V j := by dsimp [V]; positivity
  let A := ∑' j, U j
  let B := ∑' j, V j
  have hA : 0 ≤ A := tsum_nonneg hU₀
  have hB : 0 ≤ B := tsum_nonneg hV₀
  refine ⟨5*(1+A)*(1+B),by positivity,?_⟩
  intro η hη q hq J
  have hηp : η^(α/2) ≤ (2:ℝ)^(-(α/2)*(q:ℝ)) := by
    refine (Real.rpow_le_rpow hη.le hq (half_pos hα).le).trans_eq ?_
    rw [inv_pow,Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2^q),
      ← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  have hB' : (1+(q:ℝ))*η^(α/2) ≤ B :=
    (mul_le_mul_of_nonneg_left hηp (by positivity)).trans (hV.le_tsum q (fun j _ => hV₀ j))
  have hcount (j : ℕ) : (nearOffsetCount q j:ℝ) ≤ 5*(1+(q:ℝ))*(1+(j:ℝ)) := by
    unfold nearOffsetCount
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (Nat.cast_nonneg (α := ℝ) j)]
  have hsplit : η^α = η^(α/2)*η^(α/2) := by
    rw [← Real.rpow_add hη]
    congr 1
    ring
  calc
    _ ≤ ∑ j ∈ J, (5*((1+(q:ℝ))*η^(α/2))*η^(α/2))*U j := by
      apply Finset.sum_le_sum
      intro j hj
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcount j) (by positivity)) (by positivity)).trans_eq ?_
      rw [hsplit]
      unfold U
      ring
    _ = (5*((1+(q:ℝ))*η^(α/2))*η^(α/2))*∑ j ∈ J, U j := (Finset.mul_sum ..).symm
    _ ≤ (5*B*η^(α/2))*A := mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB' (by norm_num)) (by positivity))
      (hU.sum_le_tsum J fun j _ => hU₀ j) (Finset.sum_nonneg fun j _ => hU₀ j) (by positivity)
    _ ≤ _ := by
      rw [show 5*B*η^(α/2)*A = (5*A*B)*η^(α/2) by ring]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith

private theorem physicalRectangle_subset_parabolicBox {h : Plane} {r : ℝ} (hr : 0 < r) :
    physicalRectangle h r ⊆ parabolicBox (h.1+r/2,h.2+r^2/2) r := by
  intro z hz
  apply mem_parabolicBox_iff.mpr
  have hr₂ := sq_pos_of_pos hr
  exact ⟨abs_lt.mpr ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,
    abs_lt.mpr ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩

private theorem exists_compactSpatialMollifier :
    ∃ ψ : 𝓢(Plane,ℂ), HasCompactSupport ψ ∧ (∫ z : Plane, ψ z) = 1 := by
  let B : ContDiffBump (0:Plane) := ⟨1,2,by norm_num,by norm_num⟩
  let f (z : Plane) := Complex.ofReal (B.normed volume z)
  have hfc : HasCompactSupport f :=
    (B.hasCompactSupport_normed (μ := volume)).comp_left (by norm_num : Complex.ofReal 0 = 0)
  let ψ : 𝓢(Plane,ℂ) := hfc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp B.contDiff_normed)
  refine ⟨ψ,hfc,?_⟩
  change (∫ z : Plane, Complex.ofReal (B.normed volume z)) = 1
  rw [integral_complex_ofReal,B.integral_normed]
  norm_num

theorem maskPlaneL2_nest (g : PlaneL2) {E F : Set Plane}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hsub : E ⊆ F) :
    maskPlaneL2 (maskPlaneL2 g hF) hE = maskPlaneL2 g hE := by
  apply Lp.ext
  filter_upwards [coeFn_maskPlaneL2 (maskPlaneL2 g hF) hE,coeFn_maskPlaneL2 g hF,
    coeFn_maskPlaneL2 g hE] with z h₁ h₂ h₃
  rw [h₁,h₃]
  by_cases hz : z ∈ E
  · rw [indicator_of_mem hz,indicator_of_mem hz,h₂,indicator_of_mem (hsub hz)]
  · simp [hz]

private theorem selectedAnnulusAdjointL2_mask_contains {k : ℝ → ℂ} (hk : Measurable k) (hki : Integrable k)
    (r : ℝ) {E F : Set Plane} (hE : MeasurableSet E) (hF : MeasurableSet F) (hsub : E ⊆ F)
    {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b) (g : PlaneL2) :
    (selectedAnnulusL2 hk hki r hE ha hb).adjoint g =
      (selectedAnnulusL2 hk hki r hE ha hb).adjoint (maskPlaneL2 g hF) := by
  rw [adjoint_selectedAnnulusL2_mask_eq hk hki r hE ha hb g,
    adjoint_selectedAnnulusL2_mask_eq hk hki r hE ha hb (maskPlaneL2 g hF),
    maskPlaneL2_nest g hE hF hsub]

private theorem selectedAnnulusAdjointL2_norm_le {k : ℝ → ℂ} (hk : Measurable k) (hki : Integrable k)
    (r : ℝ) {E F : Set Plane} (hE : MeasurableSet E) (hF : MeasurableSet F) (hsub : E ⊆ F)
    (hFf : volume F ≠ ⊤) {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b)
    (g : PlaneL2) (hg : ∀ᵐ z : Plane ∂volume, ‖g z‖ₑ ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ {f : Plane → ℂ}, Measurable f → MemLp f 2 volume →
      eLpNorm (selectedAnnulus k r E a b f) 2 volume ≤ ENNReal.ofReal C*eLpNorm f 2 volume) :
    ‖(selectedAnnulusL2 hk hki r hE ha hb).adjoint g‖ ≤ C*Real.sqrt (volume.real F) := by
  let T := selectedAnnulusL2 hk hki r hE ha hb
  have hT := selectedAnnulusL2_opNorm_le hk hki r hE ha hb hC h
  have hA : ‖T.adjoint‖ = ‖T‖ := ContinuousLinearMap.adjoint.norm_map _
  rw [selectedAnnulusAdjointL2_mask_contains hk hki r hE hF hsub ha hb g]
  change ‖T.adjoint (maskPlaneL2 g hF)‖ ≤ _
  refine (T.adjoint.le_opNorm _).trans ?_
  rw [hA]
  exact mul_le_mul hT (maskPlaneL2_norm_le g hF hFf hg) (norm_nonneg _) hC

private theorem selectedWidthAnnulus_congr_ae {f g : Plane → ℂ} (h : f =ᵐ[volume] g)
    (k : ℝ → ℂ) (I : Finset ℤ) (E : Set Plane) (w : Plane → ℤ) (a b : Plane → ℝ) :
    selectedWidthAnnulus k I E w a b f =ᵐ[volume] selectedWidthAnnulus k I E w a b g := by
  have he := ae_all_iff.2 fun i : ℤ => selectedAnnulus_congr_ae h k ((2:ℝ)^i) (chosenWidthMask E w i) a b
  filter_upwards [he] with z hz
  exact Finset.sum_congr rfl fun i _ => hz i

private theorem selectedWidthAnnulusL2_adjoint_sum {k : ℝ → ℂ} (hk : Measurable k) (hki : Integrable k)
    (I : Finset ℤ) {E : Set Plane} (hE : MeasurableSet E) {w : Plane → ℤ} (hw : Measurable w)
    {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b) (g : PlaneL2) :
    (selectedWidthAnnulusL2 hk hki I hE hw ha hb).adjoint g =
      ∑ i ∈ I, (selectedAnnulusL2 hk hki ((2:ℝ)^i) (chosenWidthMask_measurable hE hw i) ha hb).adjoint g := by
  unfold selectedWidthAnnulusL2
  rw [map_sum, sum_apply]

private theorem planeL2_inner_bound_of_lintegral (g f : PlaneL2) (hg : ∀ᵐ z : Plane ∂volume, ‖g z‖ₑ ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) (hf : (∫⁻ z : Plane, ‖f z‖ₑ) ≤ ENNReal.ofReal C) :
    ‖inner ℂ g f‖ ≤ C := by
  apply (ENNReal.ofReal_le_ofReal_iff hC).mp
  rw [ofReal_norm,planeL2_inner_eq]
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono_ae ?_).trans hf)
  filter_upwards [hg] with z hz
  rw [enorm_mul,show ‖star (g z)‖ₑ = ‖g z‖ₑ by simp [← ofReal_norm]]
  exact (mul_le_mul_right hz _).trans_eq (mul_one _)

private theorem selectedAnnulusAdjointL2_hasSum_masks {k : ℝ → ℂ}
    (hk : Measurable k) (hki : Integrable k) (r : ℝ) {a b : Plane → ℝ}
    (ha : Measurable a) (hb : Measurable b) (g : PlaneL2)
    {ι : Type*} [Countable ι] {A : ι → Set Plane} (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) {E : Set Plane} (hE : MeasurableSet E)
    (hsub : ∀ i, A i ⊆ E) (hcover : volume (E \ ⋃ i, A i) = 0) :
    HasSum (fun i => (selectedAnnulusL2 hk hki r (hA i) ha hb).adjoint g)
      ((selectedAnnulusL2 hk hki r hE ha hb).adjoint g) := by
  have hm := hasSum_maskPlaneL2 g hA hd hE hsub hcover
  simp_rw [adjoint_selectedAnnulusL2_mask_eq hk hki r _ ha hb g]
  exact ((selectedAnnulusL2 hk hki r MeasurableSet.univ ha hb).adjoint).hasSum hm

/-- Density of the outputs with a small chosen width and matching reference. -/
def chosenWidthDensity (I : Finset ℤ) (E : Set Plane) (w : Plane → ℤ)
    (a b : Plane → ℝ) (L η : ℝ) : Prop :=
  ∀ i ∈ I, ∀ (p : ℤ × ℤ) (u : PhasePolynomial),
    volume (chosenWidthMatch (I.filter fun j => j ≤ i) E w a b u L ∩ dyadicRectangle i p.1 p.2) ≤
      ENNReal.ofReal (η*((2:ℝ)^i)^3)

theorem selectedAnnulusAdjoint_indicator_self (k : ℝ → ℂ) (r : ℝ) (E : Set Plane)
    (a b : Plane → ℝ) (g : Plane → ℂ) :
    selectedAnnulusAdjoint k r E a b (E.indicator g) = selectedAnnulusAdjoint k r E a b g := by
  funext z
  unfold selectedAnnulusAdjoint
  apply integral_congr_ae
  filter_upwards with t
  by_cases hz : z+annulusDisplacement r t ∈ E <;> simp [selectedAnnulusWeight,hz]

private theorem farAdjointPart_pairing_le (k : ℝ → ℂ) (hk : ContDiff ℝ 1 k)
    (hkc : HasCompactSupport k) {L₀ C₀ : ℝ} (hL₀ : 0 ≤ L₀) (hC₀ : 0 ≤ C₀)
    (hks : ∀ t, L₀ < |t| → k t = 0) (ψ : 𝓢(Plane,ℂ)) (hψ : HasCompactSupport ψ)
    (hψ₁ : (∫ z : Plane, ψ z) = 1) :
    let hk₁ : Integrable k := hk.continuous.integrable_of_hasCompactSupport hkc
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 0 < R → ∀ (i : ℤ), 2 ≤ R/(2:ℝ)^i →
      ∀ (j : ℕ) {η L : ℝ}, 0 ≤ η → η ≤ 1 → 0 < L →
        Real.sqrt ((2:ℝ)^j) / Real.sqrt (R/(2:ℝ)^i) ≤ η →
        ∀ {c : Plane} {P F : Set Plane} (hP : MeasurableSet P), P ⊆ parabolicBox c R →
        ((P.Nonempty) → R^3/(2:ℝ)^j ≤ volume.real P) → ∀ (hF : MeasurableSet F)
        {w : Plane → ℤ} (hw : Measurable w) {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b)
        (u : PhasePolynomial), (∀ z ∈ P, annulusResidualDistance R a b u z ≤ C₀) →
        ∀ (I : Finset ℤ), (∀ l ∈ I, (2:ℝ)^l ≤ η*(2:ℝ)^i) →
        (∀ q : ℤ × ℤ, volume (chosenWidthMatch I F w a b u L∩dyadicRectangle i q.1 q.2) ≤
          ENNReal.ofReal (η*((2:ℝ)^i)^3)) →
        ∀ (g : PlaneL2) {g₀ : Plane → ℂ}, Measurable g₀ → ⇑g =ᵐ[volume] g₀ →
        (∀ z, ‖g₀ z‖ₑ ≤ 1) →
        ‖inner ℂ ((selectedWidthAnnulusL2 hk.continuous.measurable hk₁ I hF hw ha hb).adjoint g)
          ((selectedAnnulusL2 hk.continuous.measurable hk₁ R hP ha hb).adjoint g)‖ ≤
          C*(η+(Real.sqrt L)⁻¹)*volume.real P := by
  dsimp only
  let hki : Integrable k := hk.continuous.integrable_of_hasCompactSupport hkc
  let hkm := hk.continuous.measurable
  obtain ⟨C,hC,hfar⟩ := farAdjointPart_lintegral_le k hk hkc hL₀ hC₀ hks ψ hψ hψ₁
  refine ⟨C,hC,?_⟩
  intro R hR i hM j η L hη hη₁ hL hratio c P F hP hPc hmass hF w hw a b ha hb u hu I hI hD g g₀ hg₀ hgg hgBound
  let Q := (selectedAnnulusL2 hkm hki R hP ha hb).adjoint g
  let T := selectedWidthAnnulusL2 hkm hki I hF hw ha hb
  have hQ : ⇑Q =ᵐ[volume] selectedAnnulusAdjoint k R P a b g₀ :=
    (coeFn_selectedAnnulusL2_adjoint hkm hki R hP ha hb g).trans
      (selectedAnnulusAdjoint_congr_ae hgg k R P a b)
  have hcoef : 0 ≤ C*(η+(Real.sqrt L)⁻¹)*volume.real P :=
    mul_nonneg (mul_nonneg hC.le (add_nonneg hη (inv_nonneg.mpr (Real.sqrt_nonneg _)))) ENNReal.toReal_nonneg
  have hgB : ∀ᵐ z : Plane ∂volume, ‖g z‖ₑ ≤ 1 := by
    filter_upwards [hgg] with z hz
    rw [hz]
    exact hgBound z
  change ‖inner ℂ (T.adjoint g) Q‖ ≤ _
  rw [ContinuousLinearMap.adjoint_inner_left]
  apply planeL2_inner_bound_of_lintegral g _ hgB hcoef
  have hT : ⇑(T Q) =ᵐ[volume] selectedWidthAnnulus k I F w a b (selectedAnnulusAdjoint k R P a b g₀) :=
    (coeFn_selectedWidthAnnulusL2 hkm hki I hF hw ha hb Q).trans
      (selectedWidthAnnulus_congr_ae hQ k I F w a b)
  have he : (∫⁻ z : Plane, ‖T Q z‖ₑ) =
     ∫⁻ z : Plane, ‖selectedWidthAnnulus k I F w a b (selectedAnnulusAdjoint k R P a b g₀) z‖ₑ := by
    apply lintegral_congr_ae
    filter_upwards [hT] with z hz
    rw [hz]
  rw [he]
  by_cases hp : P.Nonempty
  · have hgP (z : Plane) : ‖P.indicator g₀ z‖ₑ ≤ P.indicator (fun _ => (1:ℝ≥0∞)) z := by
      by_cases hz : z ∈ P <;> simp [hz,hgBound]
    have h := hfar hR i hM j hη hη₁ hL hratio hP hPc (hmass hp) hF hw ha hb u hu I hI hD
      (hg₀.indicator hP) hgP
    rw [selectedAnnulusAdjoint_indicator_self] at h
    have hfin : volume P ≠ ⊤ := measure_ne_top_of_subset hPc
      (by rw [volume_parabolicBox c hR.le]; exact ENNReal.ofReal_ne_top)
    have he : ENNReal.ofReal (C*(η+(Real.sqrt L)⁻¹))*volume P =
        ENNReal.ofReal (C*(η+(Real.sqrt L)⁻¹)*volume.real P) := by
      conv_rhs => rw [ENNReal.ofReal_mul (by positivity), Measure.real, ENNReal.ofReal_toReal hfin]
    exact h.trans_eq he
  · rw [Set.not_nonempty_iff_eq_empty.mp hp]
    simp [selectedAnnulusAdjoint,selectedAnnulusWeight,selectedWidthAnnulus,selectedAnnulus]

private theorem pairwise_chosenWidthMask (F : Set Plane) (w : Plane → ℤ) :
    Pairwise (fun i j => Disjoint (chosenWidthMask F w i) (chosenWidthMask F w j)) := by
  intro i j h
  exact Set.disjoint_left.mpr fun z hi hj => h ((Set.mem_singleton_iff.mp hi.2).symm.trans (Set.mem_singleton_iff.mp hj.2))

private theorem norm_le_of_hasSum_finset_bound {ι : Type*} {v : ι → ℂ} {s : ℂ}
    (hs : HasSum v s) {B : ℝ} (h : ∀ J : Finset ι, ‖∑ j ∈ J, v j‖ ≤ B) :
    ‖s‖ ≤ B := by
  unfold HasSum at hs
  rw [SummationFilter.unconditional_filter] at hs
  exact le_of_tendsto hs.norm (Filter.Eventually.of_forall h)

private theorem sum_triangular_split (I : Finset ℤ) (v : ℤ → PlaneL2) (i : ℤ) (n : ℕ) :
    (∑ l ∈ I.filter (fun l => l ≤ i), v l) =
      (∑ l ∈ I.filter (fun l => i-(n:ℤ) < l ∧ l ≤ i), v l) +
        ∑ l ∈ I.filter (fun l => l ≤ i-(n:ℤ)), v l := by
  have h₁ : ((I.filter (fun l => l ≤ i)).filter (fun l => i-(n:ℤ) < l)) =
      I.filter (fun l => i-(n:ℤ) < l ∧ l ≤ i) := by simp only [Finset.filter_filter,and_comm]
  have h₂ : ((I.filter (fun l => l ≤ i)).filter (fun l => ¬ i-(n:ℤ) < l)) =
      I.filter (fun l => l ≤ i-(n:ℤ)) := by
    ext l
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hl,_⟩,hh⟩
      exact ⟨hl,by omega⟩
    · rintro ⟨hl,hh⟩
      exact ⟨⟨hl,by omega⟩,by omega⟩
  have h := Finset.sum_filter_add_sum_filter_not (I.filter (fun l => l ≤ i)) (fun l => i-(n:ℤ) < l) v
  simpa only [h₁,h₂] using h.symm

set_option maxHeartbeats 3000000 in
private theorem adaptiveAnnulus_restricted_adjoint (k : ℝ → ℂ) (hk : ContDiff ℝ (⊤ : ℕ∞) k)
    (hkc : HasCompactSupport k) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    let hki : Integrable k := hk.continuous.integrable_of_hasCompactSupport hkc
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (lo hi : ℤ) {E : Set Plane}
      {w : Plane → ℤ} (hw : Measurable w) {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b)
      {η L : ℝ}, 0 < η → η ≤ 1 → C₀ ≤ L → chosenWidthDensity (Finset.Icc lo hi) E w a b L η →
      ∀ {F : Set Plane} (hF : MeasurableSet F), F ⊆ E → volume F ≠ ⊤ →
      ∀ (g : PlaneL2) {g₀ : Plane → ℂ}, Measurable g₀ → ⇑g =ᵐ[volume] g₀ →
      (∀ z, ‖g₀ z‖ₑ ≤ 1) →
        ‖(selectedWidthAnnulusL2 hk.continuous.measurable hki (Finset.Icc lo hi) hF hw ha hb).adjoint g‖^2 ≤
          C*(η^c+(Real.sqrt L)⁻¹)*volume.real F := by
  dsimp only
  let hkm := hk.continuous.measurable
  let hki : Integrable k := hk.continuous.integrable_of_hasCompactSupport hkc
  obtain ⟨C₁,α,hC₁,hα,hWidth⟩ := fixedWidthAnnulus_matching_le k hk hkc hC₀
  obtain ⟨C₂,θ,hC₂,hθ,hPasses⟩ := massPasses k hk hkc hC₀
  obtain ⟨C₃,hC₃,hNearBudget⟩ := sum_nearOffset_budget hα hθ
  obtain ⟨L₀,hL₀,hk₀⟩ := exists_curve_support_radius hkc
  have hL₀' : 0 ≤ L₀ := by linarith
  have hks (t : ℝ) (ht : L₀ < |t|) : k t = 0 := hk₀ t (fun h => (abs_le.mpr h).not_gt ht)
  obtain ⟨ψ,hψ,hψ₁⟩ := exists_compactSpatialMollifier
  obtain ⟨C₄,hC₄,hFar⟩ := farAdjointPart_pairing_le k (hk.of_le (by simp)) hkc hL₀'
    (zero_le_one.trans hC₀) hks ψ hψ hψ₁
  let c := min (α/2) 1
  let C := 2*(C₁*C₂*C₃+C₄)
  have hc : 0 < c := lt_min (half_pos hα) zero_lt_one
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,c,hC,hc,?_⟩
  intro lo hi E w hw a b ha hb η L hη hη₁ hL₀C hDensity F hFm hFE hFfin g g₀ hg₀ hgg hgBound
  let I := Finset.Icc lo hi
  have hL : 0 < L := zero_lt_one.trans_le (hC₀.trans hL₀C)
  obtain ⟨q,hq₁,hq₂⟩ := exists_dyadic_smallness_index hη hη₁
  let F' (i : ℤ) := chosenWidthMask F w i
  have hFs (i : ℤ) : F' i ⊆ F := inter_subset_left
  have hF'm (i : ℤ) : MeasurableSet (F' i) := chosenWidthMask_measurable hFm hw i
  have hF'f (i : ℤ) : volume (F' i) ≠ ⊤ := measure_ne_top_of_subset (hFs i) hFfin
  have hgB : ∀ᵐ z : Plane ∂volume, ‖g z‖ₑ ≤ 1 := by
    filter_upwards [hgg] with z hz
    rw [hz]
    exact hgBound z
  have hmaskDensity (i : ℤ) (hi : i ∈ I) (v : ℤ × ℤ) (u : PhasePolynomial) :
      volume.real (annulusMatchingSet ((2:ℝ)^i) C₀ a b (F' i∩dyadicRectangle i v.1 v.2) u) ≤
        η*((2:ℝ)^i)^3 := by
    have hsub : annulusMatchingSet ((2:ℝ)^i) C₀ a b (F' i∩dyadicRectangle i v.1 v.2) u ⊆
        chosenWidthMatch (I.filter fun j => j ≤ i) E w a b u L ∩ dyadicRectangle i v.1 v.2 := by
      intro z hz
      have hwz : w z = i := hz.1.1.2
      exact ⟨⟨hFE hz.1.1.1,Finset.mem_filter.mpr ⟨hwz.symm ▸ hi,hwz.le⟩,
        by rw [hwz]; exact hz.2.trans hL₀C⟩,hz.1.2⟩
    have h := (measure_mono hsub).trans (hDensity i hi v u)
    have he : 0 ≤ η*((2:ℝ)^i)^3 := by positivity
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal he)
  let v0 (i : ℤ) : PlaneL2 := (selectedAnnulusL2 hkm hki ((2:ℝ)^i) (hF'm i) ha hb).adjoint g
  classical
  let v (i : ℤ) : PlaneL2 := if i ∈ I then v0 i else 0
  let m (i : ℤ) : ℝ := if i ∈ I then volume.real (F' i) else 0
  have hv (i : ℤ) (hi : i ∉ I) : v i = 0 := by simp [v,hi]
  have hv' (i : ℤ) (hi : i ∈ I) : v i = v0 i := by simp [v,hi]
  have hm (i : ℤ) : 0 ≤ m i := by by_cases hi : i ∈ I <;> simp [m,hi]
  have hm₀ (i : ℤ) (hi : i ∉ I) : m i = 0 := by simp [m,hi]
  have hmV : (∑ i ∈ I, m i) ≤ volume.real F := by
    have he : (∑ i ∈ I, m i) = ∑ i ∈ I, volume.real (F' i) :=
      Finset.sum_congr rfl fun i hi => by simp [m,hi]
    rw [he]
    exact measureReal_sum_le_of_disjoint I (fun i _ => hF'm i)
      (fun i _ j _ h => pairwise_chosenWidthMask F w h) hFfin (fun i _ => hFs i)
  have hvn (i : ℤ) : ‖v i‖ ≤ (C₁*η^α)*Real.sqrt (m i) := by
    by_cases hi : i ∈ I
    · rw [hv' i hi,show m i = volume.real (F' i) by simp [m,hi]]
      exact selectedAnnulusAdjointL2_norm_le hkm hki ((2:ℝ)^i) (hF'm i) (hF'm i)
        Subset.rfl (hF'f i) ha hb g hgB (by positivity)
        (fun hf hfp => hWidth i (hF'm i) ha hb hη.le (hmaskDensity i hi) hf hfp)
    · rw [hv i hi,hm₀ i hi,norm_zero,Real.sqrt_zero,mul_zero]
  have hSum : (selectedWidthAnnulusL2 hkm hki I hFm hw ha hb).adjoint g = ∑ i ∈ I, v i := by
    rw [selectedWidthAnnulusL2_adjoint_sum]
    exact Finset.sum_congr rfl fun i hi => (hv' i hi).symm
  choose D hD using (fun i : ℤ => hPasses i (hF'm i) ha hb)
  let V (i : ℤ) (j : ℕ) : Set Plane := ⋃ p : ℤ × ℤ, ⋃ l : Fin (2^j), (D i p).part j l
  let P (i : ℤ) (j : ℕ) (x : (ℤ × ℤ) × Fin (2^j)) : Set Plane := (D i x.1).part j x.2
  have hPm (i : ℤ) (j : ℕ) (x : (ℤ × ℤ) × Fin (2^j)) : MeasurableSet (P i j x) :=
    (D i x.1).part_measurable j x.2
  have hVm (i : ℤ) (j : ℕ) : MeasurableSet (V i j) := ((hD i).2.2 j).1
  have hPV (i : ℤ) (j : ℕ) (x : (ℤ × ℤ) × Fin (2^j)) : P i j x ⊆ V i j :=
    fun _ hz => mem_iUnion.mpr ⟨x.1,mem_iUnion.mpr ⟨x.2,hz⟩⟩
  have hPu (i : ℤ) (j : ℕ) : (⋃ x : (ℤ × ℤ) × Fin (2^j), P i j x) = V i j := by
    ext z
    simp only [V,P,mem_iUnion,Prod.exists]
  have hPsub (i : ℤ) (j : ℕ) (x : (ℤ × ℤ) × Fin (2^j)) :
      P i j x ⊆ F' i∩dyadicRectangle i x.1.1 x.1.2 := by
    intro z hz
    have h := ((D i x.1).part_subset j x.2 hz).1
    have he := (D i x.1).remaining_antitone (Nat.zero_le j) h
    simpa only [(D i x.1).remaining_zero] using he
  have hVsub (i : ℤ) (j : ℕ) : V i j ⊆ F' i := by
    rw [← hPu i j]
    exact iUnion_subset fun x z hz => (hPsub i j x hz).1
  have hPdisj (i : ℤ) (j : ℕ) :
      Pairwise (fun x y : (ℤ × ℤ) × Fin (2^j) => Disjoint (P i j x) (P i j y)) := by
    intro x y h
    apply (hD i).1 (i := ⟨x.1,j,x.2⟩) (j := ⟨y.1,j,y.2⟩)
    intro he
    exact h (by cases x; cases y; cases he; rfl)
  have hVdisj (i : ℤ) : Pairwise (fun j j' : ℕ => Disjoint (V i j) (V i j')) := by
    intro j j' h
    rw [← hPu i j,← hPu i j']
    apply disjoint_iUnion_left.mpr
    intro x
    apply disjoint_iUnion_right.mpr
    intro y
    apply (hD i).1 (i := ⟨x.1,j,x.2⟩) (j := ⟨y.1,j',y.2⟩)
    exact fun he => h (congrArg (fun z : Σ u : ℤ × ℤ, Σ j : ℕ, Fin (2^j) => z.2.1) he)
  let W (i : ℤ) (j : ℕ) : PlaneL2 := (selectedAnnulusL2 hkm hki ((2:ℝ)^i) (hVm i j) ha hb).adjoint g
  let Q (i : ℤ) (j : ℕ) (x : (ℤ × ℤ) × Fin (2^j)) : PlaneL2 :=
    (selectedAnnulusL2 hkm hki ((2:ℝ)^i) (hPm i j x) ha hb).adjoint g
  have hW (i : ℤ) (hi : i ∈ I) : HasSum (W i) (v i) := by
    rw [hv' i hi]
    exact selectedAnnulusAdjointL2_hasSum_masks hkm hki _ ha hb g (hVm i) (hVdisj i)
      (hF'm i) (hVsub i) (hD i).2.1
  have hQ (i : ℤ) (j : ℕ) : HasSum (Q i j) (W i j) :=
    selectedAnnulusAdjointL2_hasSum_masks hkm hki _ ha hb g (hPm i j) (hPdisj i j) (hVm i j)
      (hPV i j) (by rw [hPu i j,sdiff_self,measure_empty])
  have hWNorm (j : ℕ) (i : ℤ) (hi : i ∈ I) :
      ‖W i j‖ ≤ (C₂*(2:ℝ)^(-θ*(j:ℝ)))*Real.sqrt (m i) := by
    rw [show m i=volume.real (F' i) by simp [m,hi]]
    exact selectedAnnulusAdjointL2_norm_le hkm hki _ (hVm i j) (hF'm i) (hVsub i j)
      (hF'f i) ha hb g hgB (by positivity) (fun hf hf₂ => ((hD i).2.2 j).2 hf hf₂)
  let tri (i : ℤ) := ∑ l ∈ I.filter (fun l => l ≤ i), v l
  let ifar (i : ℤ) (j : ℕ) := I.filter (fun l => l ≤ i-((nearOffsetCount q j:ℕ):ℤ))
  let far (i : ℤ) (j : ℕ) := ∑ l ∈ ifar i j, v l
  let near (i : ℤ) (j : ℕ) := ∑ l ∈ I.filter (fun l => i-((nearOffsetCount q j:ℕ):ℤ) < l ∧ l ≤ i), v l
  have htri (i : ℤ) (j : ℕ) : tri i = near i j + far i j := sum_triangular_split I v i _
  let B := C₄*(η+(Real.sqrt L)⁻¹)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hFarPiece (i : ℤ) (hi : i ∈ I) (j : ℕ) (x : (ℤ × ℤ) × Fin (2^j)) :
      ‖inner ℂ (far i j) (Q i j x)‖ ≤ B*volume.real (P i j x) := by
    by_cases he : ifar i j = ∅
    · simp only [far,he,Finset.sum_empty,inner_zero_left,norm_zero]
      exact mul_nonneg hB ENNReal.toReal_nonneg
    have hn : (smoothingOffset q j : ℤ) ≤ (nearOffsetCount q j : ℤ) := by
      unfold smoothingOffset nearOffsetCount
      omega
    let sidx := i-(smoothingOffset q j : ℤ)
    obtain ⟨l,hl⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hl' := Finset.mem_filter.mp hl
    have hli := Finset.mem_Icc.mp hl'.1
    have hii := Finset.mem_Icc.mp hi
    have hsidx : sidx ∈ I := by
      apply Finset.mem_Icc.mpr
      have hcut : l ≤ i-(nearOffsetCount q j : ℤ) := hl'.2
      dsimp [sidx]
      omega
    obtain ⟨hM,hratio,hsmall⟩ := selectedWidth_far_scales hq₁.le i j
    have hIF (l : ℤ) (hl : l ∈ ifar i j) : (2:ℝ)^l ≤ η*(2:ℝ)^sidx :=
      hsmall l (Finset.mem_filter.mp hl).2
    let u := (D i x.1).phase j x.2
    have hDF (y : ℤ × ℤ) :
        volume (chosenWidthMatch (ifar i j) F w a b u L∩dyadicRectangle sidx y.1 y.2) ≤
          ENNReal.ofReal (η*((2:ℝ)^sidx)^3) := by
      refine (measure_mono ?_).trans (hDensity sidx hsidx y u)
      intro z hz
      have hh := Finset.mem_filter.mp hz.1.2.1
      exact ⟨⟨hFE hz.1.1, Finset.mem_filter.mpr ⟨hh.1,by
        have hcut : w z ≤ i-(nearOffsetCount q j : ℤ) := hh.2
        dsimp [sidx]
        omega⟩, hz.1.2.2⟩,hz.2⟩
    have hR : 0 < (2:ℝ)^i := by positivity
    have hPc := (hPsub i j x).trans (inter_subset_right.trans
      ((dyadicRectangle_eq_physical i x.1).le.trans (physicalRectangle_subset_parabolicBox hR)))
    have hEq : far i j = (selectedWidthAnnulusL2 hkm hki (ifar i j) hFm hw ha hb).adjoint g := by
      rw [selectedWidthAnnulusL2_adjoint_sum]
      exact Finset.sum_congr rfl fun l hl => hv' l (Finset.mem_filter.mp hl).1
    rw [hEq]
    exact hFar hR sidx hM j hη.le hη₁ hL hratio (hPm i j x) hPc
      ((D i x.1).part_mass j x.2) hFm hw ha hb u
      (fun z hz => ((D i x.1).part_subset j x.2 hz).2) _ hIF hDF g hg₀ hgg hgBound
  have hFarPass (i : ℤ) (hi : i ∈ I) (j : ℕ) :
      ‖inner ℂ (far i j) (W i j)‖ ≤ B*volume.real (V i j) := by
    apply norm_le_of_hasSum_finset_bound ((innerSL ℂ (far i j)).hasSum (hQ i j))
    intro J
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun x _ => hFarPiece i hi j x)).trans ?_)
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hB
    exact measureReal_sum_le_of_disjoint J (fun x _ => hPm i j x)
      (fun _ _ _ _ h => hPdisj i j h)
      (measure_ne_top_of_subset (hVsub i j) (hF'f i)) (fun x _ => hPV i j x)
  have hVArea (J : Finset ℕ) : (∑ j ∈ J, ∑ i ∈ I, volume.real (V i j)) ≤ volume.real F := by
    rw [← Finset.sum_product (f := fun x : ℕ × ℤ => volume.real (V x.2 x.1))]
    apply measureReal_sum_le_of_disjoint (J ×ˢ I) (fun x _ => hVm x.2 x.1) _ hFfin
      (fun x _ => (hVsub x.2 x.1).trans (hFs x.2))
    intro x hx y hy hxy
    by_cases hi : x.2 = y.2
    · rw [← hi]
      exact hVdisj _ (fun hj => hxy (Prod.ext hj hi))
    · exact (pairwise_chosenWidthMask F w hi).mono (hVsub _ _) (hVsub _ _)
  have hScalar : HasSum (fun j => ∑ i ∈ I, inner ℂ (tri i) (W i j))
      (∑ i ∈ I, inner ℂ (tri i) (v i)) := by
    apply hasSum_sum
    intro i hi
    exact (innerSL ℂ (tri i)).hasSum (hW i hi)
  have hTriangle : ‖∑ i ∈ I, inner ℂ (tri i) (v i)‖ ≤
      (C₁*C₂*C₃*η^(α/2)+B)*volume.real F := by
    apply norm_le_of_hasSum_finset_bound hScalar
    intro J
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ J, (
          C₁*C₂*((nearOffsetCount q j:ℝ)*η^α*(2:ℝ)^(-θ*(j:ℝ)))*volume.real F +
            B*(∑ i ∈ I, volume.real (V i j))) := by
        apply Finset.sum_le_sum
        intro j hj
        simp_rw [htri _ j,inner_add_left,Finset.sum_add_distrib]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · have h := sum_near_pairing_le I (nearOffsetCount q j) v (fun i => W i j) hv m hm hm₀
            (by positivity) (by positivity) hvn (hWNorm j) hmV
          change ‖∑ i ∈ I, inner ℂ (near i j) (W i j)‖ ≤ _ at h
          convert h using 1; ring
        · refine (norm_sum_le _ _).trans ?_
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum (fun i hi => hFarPass i hi j)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum,add_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hNearBudget hη q hq₂ J)
            (show 0 ≤ C₁*C₂ by positivity)) (show 0 ≤ volume.real F from ENNReal.toReal_nonneg) |>.trans_eq (by ring))
          (mul_le_mul_of_nonneg_left (hVArea J) hB)
  have hηa : η^(α/2) ≤ η^c := Real.rpow_le_rpow_of_exponent_ge hη hη₁ (min_le_left _ _)
  have hηc : η ≤ η^c := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hη hη₁ (min_le_right (α/2) 1)
  have hA : C₁*C₂*C₃*η^(α/2)+B ≤ (C₁*C₂*C₃+C₄)*(η^c+(Real.sqrt L)⁻¹) := by
    have h₁ := mul_le_mul_of_nonneg_left hηa (show 0 ≤ C₁*C₂*C₃ by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hηc hC₄.le
    have h₃ : 0 ≤ C₁*C₂*C₃*(Real.sqrt L)⁻¹ := by positivity
    dsimp [B]
    nlinarith
  rw [hSum]
  refine (norm_sum_sq_le_triangular_pairing I v).trans ?_
  calc
    _ ≤ 2*((C₁*C₂*C₃*η^(α/2)+B)*volume.real F) :=
      mul_le_mul_of_nonneg_left hTriangle (by norm_num)
    _ ≤ _ := by
      unfold C
      simp only [mul_assoc]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (show 0 ≤ volume.real F from ENNReal.toReal_nonneg)) (show (0:ℝ) ≤ 2 by norm_num)

private noncomputable def annulusMagnitude (k : ℝ → ℂ) (r : ℝ) (V : Set Plane)
    (a b : Plane → ℝ) (f : Plane → ℂ) (z : Plane) : ℝ≥0∞ :=
  open Classical in
  if Integrable (fun t => selectedAnnulusWeight k r V a b z t * f (z-annulusDisplacement r t))
  then ‖selectedAnnulus k r V a b f z‖ₑ else ⊤

private noncomputable def widthMagnitude (k : ℝ → ℂ) (I : Finset ℤ) (E : Set Plane)
    (w : Plane → ℤ) (a b : Plane → ℝ) (f : Plane → ℂ) (z : Plane) : ℝ≥0∞ :=
  ∑ i ∈ I, annulusMagnitude k ((2:ℝ)^i) (chosenWidthMask E w i) a b f z

private theorem annulusMagnitude_measurable {k : ℝ → ℂ} (hk : Measurable k) (r : ℝ)
    {V : Set Plane} (hV : MeasurableSet V) {a b : Plane → ℝ} (ha : Measurable a)
    (hb : Measurable b) {f : Plane → ℂ} (hf : Measurable f) :
    Measurable (annulusMagnitude k r V a b f) := by
  have hϕ := (continuous_annulusDisplacement r).measurable
  have hW := measurable_selectedAnnulusWeight hk r hV ha hb
  have hG : Measurable (fun p : Plane × ℝ =>
      selectedAnnulusWeight k r V a b p.1 p.2 * f (p.1-annulusDisplacement r p.2)) :=
    hW.mul (hf.comp (measurable_fst.sub (hϕ.comp measurable_snd)))
  have hI (z : Plane) : Integrable
      (fun t => selectedAnnulusWeight k r V a b z t * f (z-annulusDisplacement r t)) ↔
      (∫⁻ t, ‖selectedAnnulusWeight k r V a b z t * f (z-annulusDisplacement r t)‖ₑ) < ⊤ :=
    ⟨Integrable.hasFiniteIntegral,fun h => ⟨(hG.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,h⟩⟩
  unfold annulusMagnitude
  simp_rw [hI]
  exact (selectedAnnulus_measurable hk r hV ha hb hf).enorm.ite
    (measurableSet_lt hG.enorm.lintegral_prod_right measurable_const) measurable_const

private theorem widthMagnitude_measurable {k : ℝ → ℂ} (hk : Measurable k) (I : Finset ℤ)
    {E : Set Plane} (hE : MeasurableSet E) {w : Plane → ℤ} (hw : Measurable w)
    {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b) {f : Plane → ℂ}
    (hf : Measurable f) : Measurable (widthMagnitude k I E w a b f) :=
  Finset.measurable_sum _ fun i _ =>
    annulusMagnitude_measurable hk _ (chosenWidthMask_measurable hE hw i) ha hb hf

private theorem widthMagnitude_add_le (k : ℝ → ℂ) (I : Finset ℤ) (E : Set Plane)
    (w : Plane → ℤ) (a b : Plane → ℝ) (f g : Plane → ℂ) (z : Plane) :
    widthMagnitude k I E w a b (f+g) z ≤
      widthMagnitude k I E w a b f z+widthMagnitude k I E w a b g z := by
  classical
  unfold widthMagnitude
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  let v := selectedAnnulusWeight k ((2:ℝ)^i) (chosenWidthMask E w i) a b z
  let u := fun t => z-annulusDisplacement ((2:ℝ)^i) t
  let F (h : Plane → ℂ) : ℝ → ℂ := fun t => v t*h (u t)
  change (if Integrable (F (f+g)) then ‖∫ t, F (f+g) t‖ₑ else ⊤) ≤
    (if Integrable (F f) then ‖∫ t, F f t‖ₑ else ⊤) +
    (if Integrable (F g) then ‖∫ t, F g t‖ₑ else ⊤)
  by_cases hf : Integrable (F f)
  · by_cases hg : Integrable (F g)
    · have he : F (f+g) = F f+F g := by
        funext t
        simp only [F, Pi.add_apply, mul_add]
      rw [he, ite_eq_left (hf.add hg), ite_eq_left hf, ite_eq_left hg]
      change ‖∫ t, F f t + F g t‖ₑ ≤ _
      rw [integral_add hf hg]
      exact enorm_add_le _ _
    · simp only [ite_eq_right hg, add_top, le_top]
  · simp only [ite_eq_right hf, top_add, le_top]

private theorem widthMagnitude_ae_eq {k : ℝ → ℂ} (hk : Measurable k) (hki : Integrable k)
    (I : Finset ℤ) (E : Set Plane) (w : Plane → ℤ) {a b : Plane → ℝ}
    {f : Plane → ℂ} (hf : Measurable f) {p : ℝ} (hp : 1 < p)
    (hfp : MemLp f (ENNReal.ofReal p) volume) :
    widthMagnitude k I E w a b f =ᵐ[volume] fun z => ‖selectedWidthAnnulus k I E w a b f z‖ₑ := by
  classical
  have hInt (i : ℤ) := (weightedTranslate_Lp hk hki
    (continuous_annulusDisplacement ((2:ℝ)^i)).measurable hf hp hfp).1
  have hAll : ∀ᵐ z : Plane ∂volume, ∀ i ∈ I,
    Integrable (fun t => k t*f (z-annulusDisplacement ((2:ℝ)^i) t)) := by
    exact eventually_countable_forall.mpr fun i => (hInt i).mono fun _ h _ => h
  filter_upwards [hAll] with z hz
  have hrow (i : ℤ) (hi : i ∈ I) :
      annulusMagnitude k ((2:ℝ)^i) (chosenWidthMask E w i) a b f z =
        ‖selectedAnnulus k ((2:ℝ)^i) (chosenWidthMask E w i) a b f z‖ₑ := by
    apply ite_eq_left
    have h := hz i hi
    refine ⟨?_,lt_of_le_of_lt (lintegral_mono fun t => ?_) h.hasFiniteIntegral⟩
    · have hϕ := (continuous_annulusDisplacement ((2:ℝ)^i)).measurable
      have hχ : Continuous quadraticCharacter := by unfold quadraticCharacter; fun_prop
      unfold selectedAnnulusWeight
      exact ((hk.mul (measurable_const : Measurable (fun _ : ℝ => (chosenWidthMask E w i).indicator
        (fun _ => (1:ℂ)) z))).mul (hχ.measurable.comp (by fun_prop)) |>.mul
        (hf.comp (measurable_const.sub hϕ))).aestronglyMeasurable
    · simp only [← ofReal_norm, norm_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (norm_selectedAnnulusWeight_le k _ _ a b z t) (norm_nonneg _))
  unfold widthMagnitude selectedWidthAnnulus
  rw [Finset.sum_congr rfl hrow]
  by_cases h : w z ∈ I
  · rw [Finset.sum_eq_single_of_mem (w z) h,Finset.sum_eq_single_of_mem (w z) h]
    all_goals
      intro i hi hne
      have he := selectedAnnulus_zero_of_notMem k ((2:ℝ)^i) a b f
        (show z ∉ chosenWidthMask E w i from fun hz => hne hz.2.symm)
      simp [he]
  · have he (i : ℤ) (hi : i ∈ I) :=
      selectedAnnulus_zero_of_notMem k ((2:ℝ)^i) a b f
        (show z ∉ chosenWidthMask E w i from fun hz => h (hz.2.symm ▸ hi))
    rw [Finset.sum_eq_zero he,Finset.sum_eq_zero (fun i hi => by rw [he i hi,enorm_zero]),enorm_zero]

theorem weakLpBound_of_eLpNorm {T : (Plane → ℂ) → Plane → ℝ≥0∞}
    (hTm : ∀ f, Measurable f → Measurable (T f)) {p A : ℝ} (hp : 0 < p) (hA : 0 < A)
    (hT : ∀ f, Measurable f → MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (T f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal A*eLpNorm f (ENNReal.ofReal p) volume) :
    WeakLpBound volume volume T p A := by
  intro f hf t ht
  have hp₀ := ENNReal.ofReal_ne_zero_iff.mpr hp
  have ht₀ := ENNReal.ofReal_ne_zero_iff.mpr ht
  by_cases hfp : MemLp f (ENNReal.ofReal p) volume
  · have hsub : {z | ENNReal.ofReal t < T f z} ⊆ {z | (ENNReal.ofReal t)^p ≤ (T f z)^p} :=
      fun z hz => ENNReal.rpow_le_rpow (show ENNReal.ofReal t ≤ T f z from le_of_lt hz) hp.le
    refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div
      ((hTm f hf).pow_const p).aemeasurable (ENNReal.rpow_pos (pos_iff_ne_zero.mpr ht₀) ENNReal.ofReal_ne_top).ne'
      (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top).ne).trans ?_)
    have hpow {ε : Type} [TopologicalSpace ε] [ContinuousENorm ε] (u : Plane → ε) (hu : AEStronglyMeasurable u volume) :
        (∫⁻ z, ‖u z‖ₑ^p) = eLpNorm u (ENNReal.ofReal p) volume ^ p := by
      rw [eLpNorm_eq_eLpNorm' hp₀ ENNReal.ofReal_ne_top hu, ENNReal.toReal_ofReal hp.le,
        lintegral_rpow_enorm_eq_rpow_eLpNorm' hp]
    have hout : (∫⁻ z, (T f z)^p) = eLpNorm (T f) (ENNReal.ofReal p) volume ^ p := by
      simpa only [enorm_eq_self] using hpow (T f) (hTm f hf).aestronglyMeasurable
    rw [hout,hpow f hf.aestronglyMeasurable]
    have hl := mul_le_mul_left (ENNReal.rpow_le_rpow (hT f hf hfp) hp.le) ((ENNReal.ofReal t ^ p)⁻¹)
    refine hl.trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,← ENNReal.ofReal_rpow_of_nonneg (div_nonneg hA.le ht.le) hp.le,
      ENNReal.ofReal_div_of_pos ht,ENNReal.div_rpow_of_nonneg _ _ hp.le]
    change (ENNReal.ofReal A ^ p * eLpNorm f (ENNReal.ofReal p) volume ^ p) *
      (ENNReal.ofReal t ^ p)⁻¹ = (ENNReal.ofReal A ^ p * (ENNReal.ofReal t ^ p)⁻¹) *
        eLpNorm f (ENNReal.ofReal p) volume ^ p
    exact mul_right_comm _ _ _
  · have htop : (∫⁻ z, ‖f z‖ₑ^p) = ⊤ := by
      by_contra h
      apply hfp
      exact
        (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp₀ ENNReal.ofReal_ne_top hf.aestronglyMeasurable).2
          (by rwa [ENNReal.toReal_ofReal hp.le,lt_top_iff_ne_top])
    rw [htop,ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos (div_pos hA ht) _))]
    exact le_top

private theorem selectedWidthAnnulus_eq_on_subset (k : ℝ → ℂ) (I : Finset ℤ)
    {E F : Set Plane} (hF : F ⊆ E) (w : Plane → ℤ)
    (a b : Plane → ℝ) (f : Plane → ℂ) {z : Plane} (hz : z ∈ F) :
    selectedWidthAnnulus k I F w a b f z = selectedWidthAnnulus k I E w a b f z := by
  rw [selectedWidthAnnulus_apply,selectedWidthAnnulus_apply]
  simp [hz,hF hz]

private theorem mul_star_div_norm (z : ℂ) :
    z * star (z/(‖z‖:ℂ)) = (‖z‖:ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  have hn : (‖z‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [star_div₀,Complex.star_def,Complex.conj_ofReal,← mul_div_assoc,mul_comm z,
    ← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,Complex.ofReal_pow,pow_two,
    mul_div_cancel_right₀ _ hn]

private theorem selectedWidthAnnulus_level_measure_real_le {k : ℝ → ℂ}
    (hkm : Measurable k) (hki : Integrable k) (I : Finset ℤ) {E F : Set Plane}
    (hF : MeasurableSet F) (hFE : F ⊆ E) (hFfin : volume F ≠ ⊤)
    {w : Plane → ℤ} (hw : Measurable w) {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b)
    {f : Plane → ℂ} (hf : MemLp f 2 volume) {t D : ℝ} (ht : 0 < t) (hD : 0 ≤ D)
    (hlev : ∀ z ∈ F, t < ‖selectedWidthAnnulus k I E w a b f z‖)
    (hAdj : ∀ (g : PlaneL2) {g₀ : Plane → ℂ}, Measurable g₀ → ⇑g =ᵐ[volume] g₀ →
        (∀ z, ‖g₀ z‖ₑ ≤ 1) →
        ‖(selectedWidthAnnulusL2 hkm hki I hF hw ha hb).adjoint g‖^2 ≤ D*volume.real F) :
    volume.real F ≤ (D/t^2)*‖hf.toLp f‖^2 := by
  let f₂ : PlaneL2 := hf.toLp f
  let T := selectedWidthAnnulusL2 hkm hki I hF hw ha hb
  let A := T f₂
  let g₀ : Plane → ℂ := F.indicator (fun z => A z/(‖A z‖:ℂ))
  have hAm : Measurable (⇑A) := (Lp.stronglyMeasurable A).measurable
  have hg₀ : Measurable g₀ := (hAm.div (Complex.continuous_ofReal.measurable.comp hAm.norm)).indicator hF
  have hgn (z : Plane) : ‖g₀ z‖ ≤ 1 := by
    by_cases hz : z ∈ F
    · rw [show g₀ z = A z/(‖A z‖:ℂ) from indicator_of_mem hz _,norm_div,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      exact div_self_le_one (‖A z‖)
    · simp [g₀,hz]
  have hg₂ : MemLp g₀ 2 volume := by
    exact (eLpNorm_two_le_of_indicator_bound hg₀ hF zero_le_one hgn
      (fun z hz => indicator_of_notMem hz _)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hFfin))
  let g : PlaneL2 := hg₂.toLp g₀
  have hgg : ⇑g =ᵐ[volume] g₀ := MemLp.coeFn_toLp hg₂
  have hbound : ‖T.adjoint g‖^2 ≤ D*volume.real F :=
    hAdj g hg₀ hgg (fun z => by rw [← ofReal_norm,← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hgn z))
  have hA : ⇑A =ᵐ[volume] selectedWidthAnnulus k I F w a b f :=
    (coeFn_selectedWidthAnnulusL2 hkm hki I hF hw ha hb f₂).trans
      (selectedWidthAnnulus_congr_ae (MemLp.coeFn_toLp hf) k I F w a b)
  let M := volume.real F
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hprod : Integrable (fun z : Plane => A z*star (g z)) :=
    (Lp.memLp A).integrable_mul ((Lp.memLp g).star)
  have hprodEq : (fun z : Plane => A z*star (g z)) =ᵐ[volume]
      fun z => ((F.indicator (fun y => ‖A y‖) z : ℝ) : ℂ) := by
    filter_upwards [hgg] with z hz
    rw [hz]
    by_cases hzF : z ∈ F
    · simpa only [g₀,indicator_of_mem hzF] using mul_star_div_norm (A z)
    · simp [g₀,hzF]
  have hMag : Integrable (F.indicator (fun z => ‖A z‖)) :=
    (hprod.congr hprodEq).re
  have hConst : Integrable (F.indicator (fun _ : Plane => t)) :=
    (integrableOn_const hFfin).integrable_indicator hF
  have hL : t*M ≤ ‖inner ℂ g A‖ := by
    have h := integral_mono_ae hConst hMag (by
      filter_upwards [hA] with z hz
      by_cases hzF : z ∈ F
      · simp only [indicator_of_mem hzF,hz,selectedWidthAnnulus_eq_on_subset k I hFE w a b f hzF]
        exact (hlev z hzF).le
      · simp [hzF])
    rw [integral_indicator hF,setIntegral_const,smul_eq_mul,mul_comm] at h
    rw [planeL2_inner_eq,integral_congr_ae hprodEq,integral_complex_ofReal,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (by
        intro z
        by_cases hzF : z ∈ F <;> simp [hzF]))]
    exact h
  rw [show A = T f₂ from rfl, ← ContinuousLinearMap.adjoint_inner_left] at hL
  have hUp := hL.trans (norm_inner_le_norm (𝕜 := ℂ) (T.adjoint g) f₂)
  by_cases hzero : M = 0
  · simpa only [show volume.real F = M from rfl,hzero] using
      mul_nonneg (div_nonneg hD (sq_nonneg t)) (sq_nonneg ‖f₂‖)
  have hp := pow_le_pow_left₀ (show 0 ≤ t*M by positivity) hUp 2
  rw [mul_pow,mul_pow] at hp
  have hq := hp.trans (mul_le_mul_of_nonneg_right hbound (sq_nonneg ‖f₂‖))
  have hc : t^2*M ≤ D*‖f₂‖^2 := by
    apply le_of_mul_le_mul_right ?_ (lt_of_le_of_ne hM (Ne.symm hzero))
    convert hq using 1 <;> ring
  change M ≤ (D/t^2)*‖f₂‖^2
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (sq_pos_of_pos ht)).2 (by rwa [mul_comm M])

private theorem widthMagnitude_weak_two {k : ℝ → ℂ}
    (hkm : Measurable k) (hki : Integrable k) (I : Finset ℤ) {E : Set Plane}
    (hE : MeasurableSet E) {w : Plane → ℤ} (hw : Measurable w) {a b : Plane → ℝ}
    (ha : Measurable a) (hb : Measurable b) {D : ℝ} (hD : 0 < D)
    (hAdj : ∀ {F : Set Plane} (hF : MeasurableSet F), F ⊆ E → volume F ≠ ⊤ →
      ∀ (g : PlaneL2) {g₀ : Plane → ℂ}, Measurable g₀ → ⇑g =ᵐ[volume] g₀ →
        (∀ z, ‖g₀ z‖ₑ ≤ 1) →
        ‖(selectedWidthAnnulusL2 hkm hki I hF hw ha hb).adjoint g‖^2 ≤ D*volume.real F) :
    WeakLpBound volume volume (widthMagnitude k I E w a b) 2 (Real.sqrt D) := by
  intro f hf t ht
  have ht₂ : 0 < (Real.sqrt D/t)^(2:ℝ) := Real.rpow_pos_of_pos (div_pos (Real.sqrt_pos_of_pos hD) ht) _
  by_cases hfp : MemLp f 2 volume
  · let A := selectedWidthAnnulus k I E w a b f
    let G := {z : Plane | t < ‖A z‖}
    have hG : MeasurableSet G :=
      measurableSet_lt measurable_const (selectedWidthAnnulus_measurable hkm I hE hw ha hb hf).norm
    have hGE : G ⊆ E := by
      intro z hz
      by_contra h
      change t < ‖A z‖ at hz
      rw [show A z = 0 by simp [A,selectedWidthAnnulus_apply,h],norm_zero] at hz
      exact ht.not_gt hz
    have he := widthMagnitude_ae_eq hkm hki I E w (a := a) (b := b) hf
      (show (1:ℝ) < 2 by norm_num) (show MemLp f (ENNReal.ofReal 2) volume by simpa using hfp)
    have hcongr : volume {z : Plane | ENNReal.ofReal t < widthMagnitude k I E w a b f z} =
        volume G := by
      apply measure_congr
      filter_upwards [he] with z hz
      simp only [mem_ofPred_eq,hz,G,A,← ofReal_norm]
      apply propext
      exact ⟨fun h => lt_of_not_ge (fun h' => h.not_ge (ENNReal.ofReal_le_ofReal h')),
        fun h => ENNReal.ofReal_lt_ofReal_iff (ht.trans h) |>.2 h⟩
    rw [hcongr]
    let μ : Measure Plane := volume
    let F (n : ℕ) := G ∩ spanningSets μ n
    have hFm (n : ℕ) : MeasurableSet (F n) := hG.inter (measurableSet_spanningSets μ n)
    have hFf (n : ℕ) : volume (F n) ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)).ne
    have hFsub (n : ℕ) : F n ⊆ E := inter_subset_left.trans hGE
    have hu : (⋃ n, F n) = G := by
      simp only [F,← inter_iUnion,iUnion_spanningSets,inter_univ]
    have hmono : Monotone F := fun i j hij => inter_subset_inter_right _ (monotone_spanningSets μ hij)
    have hpow : (∫⁻ z, ‖f z‖ₑ^(2:ℝ)) = (ENNReal.ofReal ‖hfp.toLp f‖)^2 := by
      rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num : (0:ℝ)<2),
        Lp.norm_toLp,ENNReal.ofReal_toReal hfp.eLpNorm_lt_top.ne,
        eLpNorm_eq_eLpNorm' (by norm_num : (2:ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hfp.aestronglyMeasurable,
        ENNReal.toReal_ofNat,ENNReal.rpow_two]
    change volume G ≤ ENNReal.ofReal ((Real.sqrt D/t)^(2:ℝ)) * ∫⁻ z, ‖f z‖ₑ^(2:ℝ)
    rw [← hu,hmono.measure_iUnion,hpow]
    apply iSup_le
    intro n
    have hh := selectedWidthAnnulus_level_measure_real_le hkm hki I (hFm n) (hFsub n)
      (hFf n) hw ha hb hfp ht hD.le (fun z hz => hz.1) (hAdj (hFm n) (hFsub n) (hFf n))
    have hdiv : (Real.sqrt D/t)^(2:ℝ) = D/t^2 := by rw [Real.rpow_two,div_pow,Real.sq_sqrt hD.le]
    rw [hdiv,← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_toReal (hFf n)]
    exact ENNReal.ofReal_le_ofReal hh
  · have htop : (∫⁻ z, ‖f z‖ₑ^(2:ℝ)) = ⊤ := by
      by_contra h
      apply hfp
      exact
        (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num : (2:ℝ≥0∞) ≠ 0)
          ENNReal.ofNat_ne_top hf.aestronglyMeasurable).2 (by simpa using lt_top_iff_ne_top.mpr h)
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr ht₂)]
    exact le_top

private theorem weakInterpolationConstant_pos {p₀ p p₁ : ℝ}
    (hp : 0 < p) (h₀ : p₀ < p) (h₁ : p < p₁) :
    0 < weakInterpolationConstant p₀ p p₁ := by
  unfold weakInterpolationConstant
  exact Real.rpow_pos_of_pos
    (mul_pos hp (add_pos (div_pos (by positivity) (sub_pos.mpr h₀))
      (div_pos (by positivity) (sub_pos.mpr h₁)))) _

private theorem adaptiveAnnulus_interpolation {T : (Plane → ℂ) → Plane → ℝ≥0∞}
    (hTm : ∀ f, Measurable f → Measurable (T f))
    (hTa : ∀ f g, Measurable f → Measurable g → ∀ z, T (f+g) z ≤ T f z+T g z)
    {A₀ A₁ : ℝ} (hA₀ : 0 < A₀) (hA₁ : 0 < A₁)
    (hW₀ : WeakLpBound volume volume T (3/2) A₀)
    (hW₁ : WeakLpBound volume volume T 3 A₁) :
    let K₀ := weakInterpolationConstant (3/2) (12/7) 2 * A₀^(1/2:ℝ)
    let K₁ := weakInterpolationConstant 2 (12/5) 3 * A₁^(1/2:ℝ)
    let K := weakInterpolationConstant (12/7) 2 (12/5)
    ∀ {B : ℝ}, 0 < B → WeakLpBound volume volume T 2 B →
      ∀ {f : Plane → ℂ}, Measurable f →
        eLpNorm (T f) 2 volume ≤
          ENNReal.ofReal ((K*(K₀^(1/2:ℝ)*K₁^(1/2:ℝ)))*B^(1/2:ℝ))*eLpNorm f 2 volume := by
  intro K₀ K₁ K
  have hK₀ : 0 < K₀ := mul_pos (weakInterpolationConstant_pos (by norm_num) (by norm_num) (by norm_num))
    (Real.rpow_pos_of_pos hA₀ _)
  have hK₁ : 0 < K₁ := mul_pos (weakInterpolationConstant_pos (by norm_num) (by norm_num) (by norm_num))
    (Real.rpow_pos_of_pos hA₁ _)
  have hK : 0 < K := weakInterpolationConstant_pos (by norm_num) (by norm_num) (by norm_num)
  intro B hB hW f hf
  let b := B^(1/2:ℝ)
  have hb : 0 < b := Real.rpow_pos_of_pos hB _
  have hWlow : WeakLpBound volume volume T (12/7) (K₀*b) := by
    apply weakLpBound_of_eLpNorm hTm (by norm_num) (by positivity)
    intro u hu _
    have h := weakInterpolationConstants volume volume T hTm hTa
      (p₀ := 3/2) (p := 12/7) (p₁ := 2) (θ := 1/2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hA₀ hB hW₀ hW hu
    rw [show (1:ℝ)-1/2=1/2 by norm_num] at h
    simpa only [K₀,b,mul_assoc] using h
  have hWhigh : WeakLpBound volume volume T (12/5) (K₁*b) := by
    apply weakLpBound_of_eLpNorm hTm (by norm_num) (by positivity)
    intro u hu _
    have h := weakInterpolationConstants volume volume T hTm hTa
      (p₀ := 2) (p := 12/5) (p₁ := 3) (θ := 1/2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hB hA₁ hW hW₁ hu
    rw [show (1:ℝ)-1/2=1/2 by norm_num] at h
    simpa only [K₁,b,mul_assoc,mul_comm,mul_left_comm] using h
  have h := weakInterpolationConstants volume volume T hTm hTa
    (p₀ := 12/7) (p := 2) (p₁ := 12/5) (θ := 1/2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (show 0 < K₀*b by positivity) (show 0 < K₁*b by positivity)
    hWlow hWhigh hf
  have he : (K₀*b)^(1-(1/2:ℝ))*(K₁*b)^(1/2:ℝ) = (K₀^(1/2:ℝ)*K₁^(1/2:ℝ))*b := by
    rw [show (1:ℝ)-1/2=1/2 by norm_num,Real.mul_rpow hK₀.le hb.le,Real.mul_rpow hK₁.le hb.le]
    calc
      _ = (K₀^(1/2:ℝ)*K₁^(1/2:ℝ))*(b^(1/2:ℝ)*b^(1/2:ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hb,show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one]
  rw [he] at h
  simpa [K,b,mul_assoc] using h

private theorem adaptiveAnnulus_power_bound {D c η L : ℝ}
    (hD : 0 < D) (_hc : 0 < c) (hη : 0 < η) (hη₁ : η ≤ 1) (hL : 1 ≤ L) :
    (Real.sqrt (D*(η^c+(Real.sqrt L)⁻¹)))^(1/2:ℝ) ≤
      (D*2)^(1/4:ℝ)*(η^(min (c/4) (1/8)) + L^(-min (c/4) (1/8))) := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity),show (1/2:ℝ)*(1/2)=1/4 by norm_num,
    Real.sqrt_eq_rpow,← Real.rpow_neg hL₀.le]
  let X := η^c
  let Y := L^(-(1/2:ℝ))
  have hX : 0 < X := Real.rpow_pos_of_pos hη _
  have hY : 0 < Y := Real.rpow_pos_of_pos hL₀ _
  change (D*(X+Y))^(1/4:ℝ) ≤ _
  have he : D*(X+Y) ≤ (D*2)*max X Y := by
    have hh := add_le_add (le_max_left X Y) (le_max_right X Y)
    exact mul_le_mul_of_nonneg_left (show X+Y ≤ 2*max X Y by linarith) hD.le |>.trans_eq (by ring)
  refine (Real.rpow_le_rpow (by positivity) he (by norm_num)).trans ?_
  rw [Real.mul_rpow (by positivity) (hX.le.trans (le_max_left _ _))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hA : X^(1/4:ℝ) ≤ η^(min (c/4) (1/8)) := by
    dsimp [X]
    rw [← Real.rpow_mul hη.le,show c*(1/4:ℝ)=c/4 by ring]
    exact Real.rpow_le_rpow_of_exponent_ge hη hη₁ (min_le_left _ _)
  have hB : Y^(1/4:ℝ) ≤ L^(-min (c/4) (1/8)) := by
    dsimp [Y]
    rw [← Real.rpow_mul hL₀.le,show -(1/2:ℝ)*(1/4) = -(1/8) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_right _ _))
  rcases le_total X Y with h | h
  · rw [max_eq_right h]
    exact hB.trans (le_add_of_nonneg_left (by positivity))
  · rw [max_eq_left h]
    exact hA.trans (le_add_of_nonneg_right (by positivity))

/-- One freely chosen width with a uniform count of matching finer outputs
(bp:an:adaptive). -/
theorem adaptiveAnnulus (k : ℝ → ℂ) (hk : ContDiff ℝ (⊤ : ℕ∞) k)
    (hkc : HasCompactSupport k) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (lo hi : ℤ) {E : Set Plane}, MeasurableSet E →
      ∀ {w : Plane → ℤ}, Measurable w → ∀ {a b : Plane → ℝ}, Measurable a → Measurable b →
      ∀ {η L : ℝ}, 0 < η → η ≤ 1 → C₀ ≤ L → chosenWidthDensity (Finset.Icc lo hi) E w a b L η →
      ∀ {f : Plane → ℂ}, Measurable f → MemLp f 2 volume →
        eLpNorm (selectedWidthAnnulus k (Finset.Icc lo hi) E w a b f) 2 volume ≤
          ENNReal.ofReal (C*(η^c+L^(-c)))*eLpNorm f 2 volume := by
  let hkm := hk.continuous.measurable
  let hki : Integrable k := hk.continuous.integrable_of_hasCompactSupport hkc
  obtain ⟨D,d,hD,hd,hAdj⟩ := adaptiveAnnulus_restricted_adjoint k hk hkc hC₀
  obtain ⟨A₀,hA₀,hLow⟩ := selectedWidthAnnulus_eLpNorm_le k hk.continuous hkc (p := 3/2) (by norm_num)
  obtain ⟨A₁,hA₁,hHigh⟩ := selectedWidthAnnulus_eLpNorm_le k hk.continuous hkc (p := 3) (by norm_num)
  let K₀ := weakInterpolationConstant (3/2) (12/7) 2 * A₀^(1/2:ℝ)
  let K₁ := weakInterpolationConstant 2 (12/5) 3 * A₁^(1/2:ℝ)
  let K := weakInterpolationConstant (12/7) 2 (12/5) * (K₀^(1/2:ℝ)*K₁^(1/2:ℝ))
  have hK₀ : 0 < K₀ := mul_pos (weakInterpolationConstant_pos (by norm_num) (by norm_num) (by norm_num))
    (Real.rpow_pos_of_pos hA₀ _)
  have hK₁ : 0 < K₁ := mul_pos (weakInterpolationConstant_pos (by norm_num) (by norm_num) (by norm_num))
    (Real.rpow_pos_of_pos hA₁ _)
  have hK : 0 < K := mul_pos (weakInterpolationConstant_pos (by norm_num) (by norm_num) (by norm_num)) (by positivity)
  refine ⟨K*(D*2)^(1/4:ℝ),min (d/4) (1/8),by positivity,lt_min (by positivity) (by norm_num),?_⟩
  intro lo hi E hE w hw a b ha hb η L hη hη₁ hLC hDen f hf hfp
  let I := Finset.Icc lo hi
  let T := widthMagnitude k I E w a b
  have hTm (u : Plane → ℂ) (hu : Measurable u) : Measurable (T u) :=
    widthMagnitude_measurable hkm I hE hw ha hb hu
  have hEqual {p : ℝ} (hp : 1 < p) {u : Plane → ℂ} (hu : Measurable u)
      (hup : MemLp u (ENNReal.ofReal p) volume) :
      eLpNorm (T u) (ENNReal.ofReal p) volume =
        eLpNorm (selectedWidthAnnulus k I E w a b u) (ENNReal.ofReal p) volume := by
    rw [eLpNorm_congr_ae (widthMagnitude_ae_eq hkm hki I E w hu hp hup)]
    exact eLpNorm_enorm _ (selectedWidthAnnulus_measurable hkm I hE hw ha hb hu).aestronglyMeasurable
  have hW₀ := weakLpBound_of_eLpNorm hTm (p := 3/2) (by norm_num) hA₀ (fun u hu hup =>
    (hEqual (by norm_num) hu hup).trans_le (hLow I hE hw ha hb hu hup))
  have hW₁ := weakLpBound_of_eLpNorm hTm (p := 3) (by norm_num) hA₁ (fun u hu hup =>
    (hEqual (by norm_num) hu hup).trans_le (hHigh I hE hw ha hb hu hup))
  let D' := D*(η^d+(Real.sqrt L)⁻¹)
  have hD' : 0 < D' := mul_pos hD (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hη _)
    (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  have hW := widthMagnitude_weak_two hkm hki I hE hw ha hb hD'
    (hAdj lo hi hw ha hb hη hη₁ hLC hDen)
  have h := adaptiveAnnulus_interpolation (T := T) hTm
    (fun u v _ _ z => widthMagnitude_add_le k I E w a b u v z) hA₀ hA₁ hW₀ hW₁
    (B := Real.sqrt D') (Real.sqrt_pos_of_pos hD') hW (f := f) hf
  have hEq₂ : eLpNorm (T f) 2 volume = eLpNorm (selectedWidthAnnulus k I E w a b f) 2 volume := by
    simpa using hEqual (show (1:ℝ)<2 by norm_num) hf (by simpa using hfp)
  rw [← hEq₂]
  refine h.trans ?_
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  change K*(Real.sqrt D')^(1/2:ℝ) ≤ _
  conv_rhs => rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (adaptiveAnnulus_power_bound hD hd hη hη₁ (hC₀.trans hLC)) hK.le

end Auto
