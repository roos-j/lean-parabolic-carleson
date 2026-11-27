/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Fourier.LpSpace

/-!
# Weighted line transforms in the plane

Pairing identities, transverse majorants, and quantitative extraction of a
slope for line kernels with a common bounded support. The estimates in this
module use measurable kernels and do not involve the annulus phase.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace Auto

local notation "Plane" => ℝ × ℝ

/-- The change from line coordinates `(u,c)` to input coordinates `(u,w)`
at a fixed slope (blueprint bp:ann:chart). -/
private noncomputable def lineCoordinateEquiv (s : ℝ) : Plane ≃ᵐ Plane where
  toFun z := (z.1, z.2 + s * z.1)
  invFun z := (z.1, z.2 - s * z.1)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  measurable_toFun := by
    change Measurable (fun z : Plane => (z.1, z.2 + s * z.1))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : Plane => (z.1, z.2 - s * z.1))
    fun_prop

private theorem measurePreserving_lineCoordinateEquiv (s : ℝ) :
    MeasurePreserving (lineCoordinateEquiv s) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id volume).skew_product
    (g := fun u c : ℝ => c + s * u) (by fun_prop)
    (Filter.Eventually.of_forall fun u => (measurePreserving_add_right volume (s * u)).map_eq)

/-- The line-coordinate pullback is independent of planar representatives
for almost every line and integration parameter (bp:ann:chart). -/
theorem lineInput_congr_ae {f g : Plane → ℂ} (h : f =ᵐ[volume] g) (s : ℝ) :
    ∀ᵐ c : ℝ ∂volume, ∀ᵐ u : ℝ ∂volume, f (u, c + s * u) = g (u, c + s * u) := by
  have hs := (measurePreserving_lineCoordinateEquiv s).quasiMeasurePreserving.ae h
  rw [Measure.volume_eq_prod] at hs
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hs)

/-- The change of variables in the row pairing at a fixed slope
(blueprint bp:ann:chart). -/
theorem integral_line_coordinates (s : ℝ) (F : Plane → ℂ) :
    (∫ z : Plane, F (z.1, z.2 + s * z.1)) = ∫ z : Plane, F z :=
  (measurePreserving_lineCoordinateEquiv s).integral_comp' F

/-- The line transform's adjoint pairing, given integrability of the joint
pairing after the row change of coordinates (blueprint bp:ann:chart). -/
theorem lineTransform_adjoint_pairing (K : ℝ → ℝ → ℝ → ℂ)
    (f : Plane → ℂ) (g : Plane → ℂ)
    (h : Integrable (fun p : ℝ × Plane => f p.2 *
      (K p.1 (p.2.2 - p.1 * p.2.1) p.2.1 *
        star (g (p.1, p.2.2 - p.1 * p.2.1)))) volume) :
    (∫ s : ℝ, ∫ c : ℝ, ∫ u : ℝ, f (u, c + s * u) * (K s c u * star (g (s, c)))) =
      ∫ z : Plane, f z * (∫ s : ℝ, K s (z.2 - s * z.1) z.1 *
        star (g (s, z.2 - s * z.1))) := by
  let F (s : ℝ) (z : Plane) :=
    f z * (K s (z.2 - s * z.1) z.1 * star (g (s, z.2 - s * z.1)))
  rw [Measure.volume_eq_prod] at h
  calc
    _ = ∫ s : ℝ, ∫ z : Plane, F s z := by
      apply integral_congr_ae
      filter_upwards [h.prod_right_ae] with s hs
      have hp := (measurePreserving_lineCoordinateEquiv s).integrable_comp_of_integrable hs
      rw [Measure.volume_eq_prod] at hp
      have heq (u c : ℝ) :
          F s (lineCoordinateEquiv s (u, c)) =
            f (u, c + s * u) * (K s c u * star (g (s, c))) := by
        change f (u, c + s * u) *
          (K s (c + s * u - s * u) u * star (g (s, c + s * u - s * u))) = _
        rw [add_sub_cancel_right]
      simp_rw [← heq]
      calc
        _ = ∫ z : Plane, (F s ∘ lineCoordinateEquiv s) z ∂volume.prod volume :=
          (integral_prod_symm _ hp).symm
        _ = ∫ z : Plane, F s z := by
          rw [← Measure.volume_eq_prod]
          exact (measurePreserving_lineCoordinateEquiv s).integral_comp' (F s)
    _ = ∫ z : Plane, ∫ s : ℝ, F s z := by
      rw [← integral_prod _ h, integral_prod_symm _ h]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [F, integral_const_mul]

/-- Bounded measurable tests give an integrable joint row pairing for a
bounded kernel supported in a box of line coordinates (blueprint bp:ann:chart). -/
theorem integrable_lineTransform_pairing {B Mf Mg Mk : ℝ}
    {K : ℝ → ℝ → ℝ → ℂ} {f g : Plane → ℂ}
    (hK : Measurable (fun p : ℝ × Plane => K p.1 p.2.1 p.2.2))
    (hf : Measurable f) (hg : Measurable g)
    (hfB : ∀ z, ‖f z‖ ≤ Mf) (hgB : ∀ z, ‖g z‖ ≤ Mg)
    (hKB : ∀ s c u, ‖K s c u‖ ≤ Mk)
    (hKs : ∀ s c u, K s c u ≠ 0 → |s| ≤ B ∧ |c| ≤ B ∧ |u| ≤ B) :
    Integrable (fun p : ℝ × Plane => f p.2 *
      (K p.1 (p.2.2 - p.1 * p.2.1) p.2.1 *
        star (g (p.1, p.2.2 - p.1 * p.2.1)))) volume := by
  let J (p : ℝ × Plane) := f p.2 *
    (K p.1 (p.2.2 - p.1 * p.2.1) p.2.1 * star (g (p.1, p.2.2 - p.1 * p.2.1)))
  let S := Icc (-B) B ×ˢ (Icc (-B) B ×ˢ Icc (-(B + B ^ 2)) (B + B ^ 2))
  have hSc : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hJ : Measurable J := by
    unfold J
    have hK' := hK.comp (show Measurable
      (fun p : ℝ × Plane => (p.1, (p.2.2 - p.1 * p.2.1, p.2.1))) by fun_prop)
    exact (hf.comp measurable_snd).mul (hK'.mul (by fun_prop))
  have hJs (p : ℝ × Plane) (hp : p ∉ S) : J p = 0 := by
    by_contra hne
    have hkn : K p.1 (p.2.2 - p.1 * p.2.1) p.2.1 ≠ 0 := by
      intro hk
      apply hne
      simp [J, hk]
    obtain ⟨hs, hc, hu⟩ := hKs _ _ _ hkn
    have hB : 0 ≤ B := (abs_nonneg _).trans hs
    have hw : |p.2.2| ≤ B + B ^ 2 := by
      rw [show p.2.2 = (p.2.2 - p.1 * p.2.1) + p.1 * p.2.1 by ring]
      refine (abs_add_le ..).trans (add_le_add hc ?_)
      rw [abs_mul, sq]
      exact mul_le_mul hs hu (abs_nonneg _) hB
    exact hp ⟨abs_le.mp hs, abs_le.mp hu, abs_le.mp hw⟩
  have hi : IntegrableOn J S volume := by
    apply IntegrableOn.of_bound hSc.measure_lt_top hJ.aestronglyMeasurable (Mf * (Mk * Mg))
    apply Filter.Eventually.of_forall
    intro p
    unfold J
    simp only [norm_mul, norm_star]
    exact mul_le_mul (hfB _)
      (mul_le_mul (hKB _ _ _) (hgB _) (norm_nonneg _) ((norm_nonneg _).trans (hKB 0 0 0)))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans (hfB 0))
  change Integrable J volume
  have hind : S.indicator J = J := by
    funext p
    by_cases hp : p ∈ S
    · exact indicator_of_mem hp _
    · rw [indicator_of_notMem hp, hJs p hp]
  rw [← hind]
  exact (integrable_indicator_iff hSc.measurableSet).2 hi

/-- The positive kernel after the affine change in the integration
parameter, with the slope diagonal assigned value zero (bp:ann:chart). -/
noncomputable def transverseMajorant (B : ℝ) (z : Plane) : ℝ :=
  if |z.2| ≤ B * |z.1| then |z.1|⁻¹ else 0

private theorem measurable_transverseMajorant (B : ℝ) : Measurable (transverseMajorant B) := by
  unfold transverseMajorant
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const

/-- The strip kernel is controlled by inverse distance in the product norm
(blueprint bp:ann:chart). -/
theorem transverseMajorant_le_inv_norm {B : ℝ} (hB : 1 ≤ B) (z : Plane) :
    transverseMajorant B z ≤ B * ‖z‖⁻¹ := by
  have hB' : 0 ≤ B := by linarith
  unfold transverseMajorant
  split_ifs with hz
  · by_cases hx : z.1 = 0
    · simp [hx, mul_nonneg hB' (inv_nonneg.mpr (norm_nonneg _))]
    · have hpos : 0 < |z.1| := abs_pos.mpr hx
      have hn : 0 < ‖z‖ := norm_pos_iff.mpr (fun h => hx (congrArg Prod.fst h))
      have hbound : ‖z‖ ≤ B * |z.1| := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_le (le_mul_of_one_le_left hpos.le hB) hz
      rw [← div_eq_mul_inv, ← one_div]
      exact (div_le_div_iff₀ hpos hn).2 (by rwa [one_mul])
  · exact mul_nonneg hB' (inv_nonneg.mpr (norm_nonneg _))

/-- The affine substitution from the row parameter to the transverse
coordinate contributes the inverse slope difference (blueprint bp:ann:chart). -/
theorem transverseMajorant_change_parameter {B s c : ℝ} (hs : s ≠ 0)
    {F : ℝ → ℝ} {M : ℝ} (hM : ∀ u, F u ≤ M)
    (hF : ∀ u, B < |u| → F u = 0) (v : ℝ) :
    (|s|⁻¹ * F ((v - c) / s)) ≤ M * transverseMajorant B (s, v - c) := by
  unfold transverseMajorant
  dsimp only
  split_ifs with hv
  · rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM _) (inv_nonneg.mpr (abs_nonneg _))
  · have hgt : B < |(v - c) / s| := by
      rw [abs_div, lt_div_iff₀ (abs_pos.mpr hs)]
      exact lt_of_not_ge hv
    rw [hF _ hgt, mul_zero, mul_zero]

/-- The transverse parameter change of variables, including its absolute
Jacobian (blueprint bp:ann:chart). -/
theorem integral_transverse_change_parameter {s c : ℝ} (hs : s ≠ 0) (F : ℝ → ℂ) :
    (∫ u : ℝ, F u) = |s|⁻¹ • ∫ v : ℝ, F ((v - c) / s) := by
  let G (v : ℝ) := F ((v - c) / s)
  have heq : (fun u : ℝ => G (c + s * u)) = F := by
    funext u
    dsimp [G]
    congr 1
    field_simp
    ring
  calc
    _ = ∫ u : ℝ, G (c + s * u) := by rw [heq]
    _ = |s|⁻¹ • ∫ v : ℝ, G (c + v) := by
      rw [Measure.integral_comp_mul_left (fun v => G (c + v)), abs_inv]
    _ = _ := by rw [integral_add_left_eq_self]

/-- The bounded strip majorant has integrable power (3/2)
(blueprint bp:ann:chart). -/
theorem integrable_transverseMajorant_rpow {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    IntegrableOn (fun z : Plane => transverseMajorant B z ^ (3 / 2 : ℝ))
      (Icc (-D) D ×ˢ (univ : Set ℝ)) volume := by
  let w (x : ℝ) := B * |x|
  let f (z : Plane) : ℝ :=
    if |z.2| ≤ w z.1 then |z.1| ^ (-3 / 2 : ℝ) else 0
  have hf_eq : (fun z : Plane => transverseMajorant B z ^ (3 / 2 : ℝ)) = f := by
    funext z
    unfold f transverseMajorant w
    split_ifs
    · rw [Real.inv_rpow (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _)]
      congr 1
      ring
    · simp
  rw [hf_eq, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ]
  have hf : Measurable f := by
    exact Measurable.ite (measurableSet_le (by fun_prop) (by unfold w; fun_prop))
      (by fun_prop) measurable_const
  apply (integrable_prod_iff hf.aestronglyMeasurable).2
  have hslice (x : ℝ) :
      (fun y => f (x, y)) = (Icc (-(w x)) (w x)).indicator (fun _ => |x| ^ (-3 / 2 : ℝ)) := by
    funext y
    simp only [f, indicator, mem_Icc, abs_le]
  constructor
  · exact Filter.Eventually.of_forall (fun x => by
      rw [hslice]
      exact (integrable_indicator_iff measurableSet_Icc).2
        (integrableOn_const (hs := measure_Icc_lt_top.ne)))
  · have hint (x : ℝ) : (∫ y : ℝ, ‖f (x, y)‖) = (2 * B) * |x| ^ (-1 / 2 : ℝ) := by
      have hnon (y : ℝ) : 0 ≤ f (x, y) := by unfold f; split_ifs <;> positivity
      have hw : 0 ≤ w x := mul_nonneg hB (abs_nonneg _)
      simp_rw [Real.norm_of_nonneg (hnon _)]
      rw [hslice, integral_indicator measurableSet_Icc, setIntegral_const,
        measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      simp only [smul_eq_mul]
      by_cases hx : x = 0
      · simp [hx, w]
      · have hp : 0 < |x| := abs_pos.mpr hx
        rw [show w x - -w x = (2 * B) * |x| by unfold w; ring, mul_assoc,
          show |x| * |x| ^ (-3 / 2 : ℝ) = |x| ^ ((1 : ℝ) + -3 / 2) by
            rw [Real.rpow_add hp, Real.rpow_one]]
        norm_num
    simp_rw [hint]
    have hpos : IntervalIntegrable (fun x : ℝ => |x| ^ (-1 / 2 : ℝ)) volume 0 D := by
      apply (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < (-1 / 2 : ℝ))
        (a := 0) (b := D)).congr
      intro x hx
      rw [uIoc_of_le hD] at hx
      dsimp only
      rw [abs_of_nonneg hx.1.le]
    have hneg : IntervalIntegrable (fun x : ℝ => |x| ^ (-1 / 2 : ℝ)) volume (-D) 0 := by
      simpa using ((IntervalIntegrable.iff_comp_neg (a := 0) (b := D)).mp hpos).symm
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp
      (hneg.trans hpos)).const_mul _

private theorem lintegral_triple_holder {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f g h : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    (∫⁻ x, f x * g x * h x ∂μ) ≤
      (∫⁻ x, f x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) *
      (∫⁻ x, g x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) *
      (∫⁻ x, h x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) := by
  have hp : Real.HolderConjugate (3 / 2 : ℝ) 3 :=
    Real.holderConjugate_iff.mpr (by norm_num)
  have hq : Real.HolderConjugate (2 : ℝ) 2 :=
    Real.holderConjugate_iff.mpr (by norm_num)
  have h₁ := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp
    (hf.mul hg).aemeasurable hh.aemeasurable
  have h₂ : (∫⁻ x, (f x * g x) ^ (3 / 2 : ℝ) ∂μ) ≤
      (∫⁻ x, f x ^ (3 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
      (∫⁻ x, g x ^ (3 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    have heq (u : ℝ≥0∞) : (u ^ (3 / 2 : ℝ)) ^ (2 : ℝ) = u ^ (3 : ℝ) := by
      rw [← ENNReal.rpow_mul]
      norm_num
    simpa only [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 2),
      heq] using ENNReal.lintegral_mul_le_Lp_mul_Lq μ hq
        (f := fun x => f x ^ (3 / 2 : ℝ)) (g := fun x => g x ^ (3 / 2 : ℝ))
        (by fun_prop) (by fun_prop)
  refine h₁.trans ?_
  have h₃ := ENNReal.rpow_le_rpow h₂ (by norm_num : (0 : ℝ) ≤ 1 / (3 / 2))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / (3 / 2)),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h₃
  norm_num at h₃ ⊢
  exact mul_le_mul_left h₃ _

/-- The trilinear form of Young's inequality on the plane at exponent
(3/2), used for the positive (SS^*) kernel (blueprint bp:ann:chart). -/
theorem lintegral_plane_young {f g k : Plane → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hk : Measurable k) :
    (∫⁻ z : Plane × Plane, f z.1 * g z.2 * k (z.1 - z.2)) ≤
      (∫⁻ x, f x ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) *
      (∫⁻ x, g x ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) *
      (∫⁻ x, k x ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
  rw [Measure.volume_eq_prod]
  let p (z : Plane × Plane) := (f z.1 * g z.2) ^ (1 / 2 : ℝ)
  let q (z : Plane × Plane) := (g z.2 * k (z.1 - z.2)) ^ (1 / 2 : ℝ)
  let r (z : Plane × Plane) := (f z.1 * k (z.1 - z.2)) ^ (1 / 2 : ℝ)
  let F := ∫⁻ x, f x ^ (3 / 2 : ℝ)
  let G := ∫⁻ x, g x ^ (3 / 2 : ℝ)
  let K := ∫⁻ x, k x ^ (3 / 2 : ℝ)
  have hs (u v w : ℝ≥0∞) :
      (u * v) ^ (1 / 2 : ℝ) * (v * w) ^ (1 / 2 : ℝ) * (u * w) ^ (1 / 2 : ℝ) =
        u * v * w := by
    simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hp (x : ℝ≥0∞) : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    calc
      _ = (u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ)) *
          (v ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ)) *
          (w ^ (1 / 2 : ℝ) * w ^ (1 / 2 : ℝ)) := by ac_rfl
      _ = _ := by rw [hp, hp, hp]
  have hp : (∫⁻ z : Plane × Plane, p z ^ (3 : ℝ) ∂volume.prod volume) = F * G := by
    simp only [p, ← ENNReal.rpow_mul]
    rw [show (1 / 2 : ℝ) * 3 = 3 / 2 by norm_num]
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact lintegral_prod_mul (f := fun x => f x ^ (3 / 2 : ℝ))
      (g := fun x => g x ^ (3 / 2 : ℝ)) (by fun_prop) (by fun_prop)
  have hq : (∫⁻ z : Plane × Plane, q z ^ (3 : ℝ) ∂volume.prod volume) = G * K := by
    simp only [q, ← ENNReal.rpow_mul]
    rw [show (1 / 2 : ℝ) * 3 = 3 / 2 by norm_num]
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    rw [MeasureTheory.lintegral_prod_symm _ (by fun_prop)]
    calc
      _ = ∫⁻ y : Plane, g y ^ (3 / 2 : ℝ) * K := by
        apply lintegral_congr
        intro y
        change (∫⁻ x : Plane, g y ^ (3 / 2 : ℝ) * k (x - y) ^ (3 / 2 : ℝ)) = _
        rw [lintegral_const_mul _ (show Measurable (fun x : Plane => k (x - y) ^
          (3 / 2 : ℝ)) by fun_prop)]
        congr 1
        exact lintegral_sub_right_eq_self (fun x => k x ^ (3 / 2 : ℝ)) y
      _ = _ := lintegral_mul_const _ (by fun_prop)
  have hr : (∫⁻ z : Plane × Plane, r z ^ (3 : ℝ) ∂volume.prod volume) = F * K := by
    simp only [r, ← ENNReal.rpow_mul]
    rw [show (1 / 2 : ℝ) * 3 = 3 / 2 by norm_num]
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    rw [MeasureTheory.lintegral_prod _ (by fun_prop)]
    calc
      _ = ∫⁻ x : Plane, f x ^ (3 / 2 : ℝ) * K := by
        apply lintegral_congr
        intro x
        change (∫⁻ y : Plane, f x ^ (3 / 2 : ℝ) * k (x - y) ^ (3 / 2 : ℝ)) = _
        rw [lintegral_const_mul _ (show Measurable (fun y : Plane => k (x - y) ^
          (3 / 2 : ℝ)) by fun_prop)]
        congr 1
        exact lintegral_sub_left_eq_self (fun x => k x ^ (3 / 2 : ℝ)) x
      _ = _ := lintegral_mul_const _ (by fun_prop)
  have hmain := lintegral_triple_holder (volume.prod volume)
    (f := p) (g := q) (h := r) (by unfold p; fun_prop) (by unfold q; fun_prop)
    (by unfold r; fun_prop)
  simp only [hp, hq, hr] at hmain
  have heq (z : Plane × Plane) : p z * q z * r z = f z.1 * g z.2 * k (z.1 - z.2) :=
    hs _ _ _
  simp_rw [heq] at hmain
  refine hmain.trans_eq ?_
  change (F * G) ^ (1 / 3 : ℝ) * (G * K) ^ (1 / 3 : ℝ) * (F * K) ^ (1 / 3 : ℝ) =
    F ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) * K ^ (2 / 3 : ℝ)
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have hp' (x : ℝ≥0∞) : x ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ) = x ^ (2 / 3 : ℝ) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  rw [← hp' F, ← hp' G, ← hp' K]
  ac_rfl

/-- The bounded-difference version of the positive strip kernel (bp:ann:chart). -/
noncomputable def boundedTransverseMajorant (B D : ℝ) (z : Plane) : ℝ≥0∞ :=
  (Icc (-D) D ×ˢ (univ : Set ℝ)).indicator
    (fun p => ENNReal.ofReal (transverseMajorant B p)) z

theorem measurable_boundedTransverseMajorant (B D : ℝ) :
    Measurable (boundedTransverseMajorant B D) := by
  apply Measurable.indicator _ (measurableSet_Icc.prod MeasurableSet.univ)
  exact (measurable_transverseMajorant B).ennreal_ofReal

/-- The (L^{3/2}) cost of the bounded-difference kernel is finite
(blueprint bp:ann:chart). -/
theorem lintegral_boundedTransverseMajorant_rpow_lt_top {B D : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D) :
    (∫⁻ z, boundedTransverseMajorant B D z ^ (3 / 2 : ℝ)) < ⊤ := by
  have hf := (integrable_transverseMajorant_rpow hB hD).hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm] at hf
  have heq (z : Plane) :
      boundedTransverseMajorant B D z ^ (3 / 2 : ℝ) =
        (Icc (-D) D ×ˢ (univ : Set ℝ)).indicator
          (fun p => ENNReal.ofReal ‖transverseMajorant B p ^ (3 / 2 : ℝ)‖) z := by
    unfold boundedTransverseMajorant
    by_cases hz : z ∈ Icc (-D) D ×ˢ (univ : Set ℝ)
    · simp only [indicator_of_mem hz]
      have hn : 0 ≤ transverseMajorant B z := by unfold transverseMajorant; split_ifs <;> positivity
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hn _),
        ENNReal.ofReal_rpow_of_nonneg hn (by norm_num)]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, ENNReal.zero_rpow_of_pos (by norm_num)]
  simp_rw [heq]
  rw [lintegral_indicator (measurableSet_Icc.prod MeasurableSet.univ)]
  exact hf

/-- The change of variables with its Jacobian, for nonnegative integrals
(blueprint bp:ann:chart). -/
private theorem lintegral_affine_parameter {s c : ℝ} (hs : s ≠ 0)
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ u : ℝ, G (c + s * u)) = ENNReal.ofReal |s|⁻¹ * ∫⁻ v : ℝ, G v := by
  calc
    _ = ∫⁻ v : ℝ, G (c + v) ∂Measure.map (fun u : ℝ => s * u) volume :=
      (lintegral_map (hG.comp (by fun_prop)) (by fun_prop)).symm
    _ = ENNReal.ofReal |s|⁻¹ * ∫⁻ v : ℝ, G (c + v) := by
      rw [Real.map_volume_mul_left hs, lintegral_smul_measure, abs_inv]
      rfl
    _ = _ := by rw [lintegral_add_left_eq_self]

/-- Integration over the row parameter on a bounded interval becomes
integration against the strip kernel (blueprint bp:ann:chart). -/
theorem lintegral_transverseMajorant {B s c : ℝ} (hs : s ≠ 0)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ u in Icc (-B) B, g (c + s * u)) =
      ∫⁻ v : ℝ, ENNReal.ofReal (transverseMajorant B (s, v - c)) * g v := by
  let G : ℝ → ℝ≥0∞ := fun v =>
    if |v - c| ≤ B * |s| then g v else 0
  have hG : Measurable G :=
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const) hg measurable_const
  have heq (u : ℝ) :
      (Icc (-B) B).indicator (fun u => g (c + s * u)) u = G (c + s * u) := by
    unfold G
    rw [show c + s * u - c = s * u by ring, abs_mul, mul_comm |s|]
    simp only [mul_le_mul_iff_left₀ (abs_pos.mpr hs), indicator, abs_le, mem_Icc]
  rw [← lintegral_indicator measurableSet_Icc]
  simp_rw [heq]
  rw [lintegral_affine_parameter hs hG, ← lintegral_const_mul _ hG]
  apply lintegral_congr
  intro v
  simp only [G, transverseMajorant]
  split_ifs <;> simp

/-- Two rows at different slopes give the positive transverse kernel after
the two affine changes of variables (blueprint bp:ann:chart). -/
private theorem lintegral_two_rows {B D s t : ℝ} (hst : s ≠ t)
    (hD : |s - t| ≤ D) {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ u in Icc (-B) B, ∫⁻ w : ℝ, g (s, w - s * u) * g (t, w - t * u)) =
      ∫⁻ c : ℝ, ∫⁻ v : ℝ, g (s, c) * g (t, v) *
        boundedTransverseMajorant B D ((s, c) - (t, v)) := by
  have hchange (u : ℝ) :
      (∫⁻ w : ℝ, g (s, w - s * u) * g (t, w - t * u)) =
        ∫⁻ c : ℝ, g (s, c) * g (t, c + (s - t) * u) := by
    rw [← lintegral_add_left_eq_self (fun w : ℝ =>
      g (s, w - s * u) * g (t, w - t * u)) (s * u)]
    apply lintegral_congr
    intro c
    rw [show s * u + c - s * u = c by ring, show s * u + c - t * u = c + (s - t) * u by ring]
  simp_rw [hchange]
  rw [lintegral_lintegral_swap (by fun_prop)]
  apply lintegral_congr
  intro c
  rw [lintegral_const_mul _ (show Measurable (fun u : ℝ =>
    g (t, c + (s - t) * u)) by fun_prop)]
  rw [lintegral_transverseMajorant (sub_ne_zero.mpr hst) (show Measurable (fun v : ℝ => g (t, v)) by fun_prop)]
  rw [← lintegral_const_mul _ (show Measurable (fun v : ℝ =>
    ENNReal.ofReal (transverseMajorant B (s - t, v - c)) * g (t, v)) by
      exact ((measurable_transverseMajorant B).comp (by fun_prop)).ennreal_ofReal.mul
        (hg.comp (by fun_prop)))]
  apply lintegral_congr
  intro v
  have hm : (s - t, c - v) ∈ Icc (-D) D ×ˢ (univ : Set ℝ) :=
    ⟨abs_le.mp hD, mem_univ _⟩
  change g (s, c) * (ENNReal.ofReal (transverseMajorant B (s - t, v - c)) * g (t, v)) =
    g (s, c) * g (t, v) * boundedTransverseMajorant B D (s - t, c - v)
  rw [boundedTransverseMajorant, indicator_of_mem hm]
  have heq : transverseMajorant B (s - t, v - c) = transverseMajorant B (s - t, c - v) := by
    unfold transverseMajorant
    dsimp only
    rw [abs_sub_comm v c]
  rw [heq]
  ac_rfl

/-- The positive adjoint majorant obeys the (L^{3/2})-to-(L^2)
estimate on a bounded slope range (blueprint bp:ann:chart). -/
theorem lintegral_positive_lineAdjoint_sq {B L : ℝ}
    {g : Plane → ℝ≥0∞} (hg : Measurable g)
    (hgs : ∀ s c : ℝ, L < |s| → g (s, c) = 0) :
    (∫⁻ u in Icc (-B) B, ∫⁻ w : ℝ, (∫⁻ s : ℝ, g (s, w - s * u)) ^ 2) ≤
      (∫⁻ x, g x ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) *
      (∫⁻ x, g x ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) *
      (∫⁻ x, boundedTransverseMajorant B (2 * L) x ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
  let μ : Measure ℝ := volume.restrict (Icc (-B) B)
  let T (u w s t : ℝ) := g (s, w - s * u) * g (t, w - t * u)
  let W (s t c v : ℝ) := g (s, c) * g (t, v) * boundedTransverseMajorant B (2 * L) ((s, c) - (t, v))
  have hW : Measurable (Function.uncurry (fun p q : Plane => W p.1 q.1 p.2 q.2)) := by
    exact ((hg.comp measurable_fst).mul (hg.comp measurable_snd)).mul
      ((measurable_boundedTransverseMajorant B (2 * L)).comp (by fun_prop))
  have hrow (s t : ℝ) (hst : s ≠ t) :
      (∫⁻ u : ℝ, (∫⁻ w : ℝ, T u w s t) ∂μ) = ∫⁻ c : ℝ, ∫⁻ v : ℝ, W s t c v := by
    by_cases hs : L < |s|
    · simp [T, W, hgs _ _ hs]
    by_cases ht : L < |t|
    · simp [T, W, hgs _ _ ht]
    have hd : |s - t| ≤ 2 * L := by
      have hh := (abs_sub s t).trans (add_le_add (le_of_not_gt hs) (le_of_not_gt ht))
      linarith
    exact lintegral_two_rows hst hd hg
  have hsquare (u w : ℝ) :
      (∫⁻ s : ℝ, g (s, w - s * u)) ^ 2 = ∫⁻ s : ℝ, ∫⁻ t : ℝ, T u w s t := by
    rw [sq, lintegral_lintegral_mul (f := fun s : ℝ => g (s, w - s * u))
      (g := fun t : ℝ => g (t, w - t * u)) (by fun_prop) (by fun_prop)]
  have hswap₁ (u : ℝ) :
      (∫⁻ w : ℝ, ∫⁻ s : ℝ, ∫⁻ t : ℝ, T u w s t) =
        ∫⁻ s : ℝ, ∫⁻ t : ℝ, ∫⁻ w : ℝ, T u w s t := by
    rw [lintegral_lintegral_swap (f := fun w s : ℝ => ∫⁻ t : ℝ, T u w s t)
      (by unfold T; fun_prop)]
    apply lintegral_congr
    intro s
    exact lintegral_lintegral_swap (f := fun w t : ℝ => T u w s t) (by unfold T; fun_prop)
  have hswap₂ :
      (∫⁻ u : ℝ, (∫⁻ s : ℝ, ∫⁻ t : ℝ, ∫⁻ w : ℝ, T u w s t) ∂μ) =
        ∫⁻ s : ℝ, ∫⁻ t : ℝ, ∫⁻ u : ℝ, (∫⁻ w : ℝ, T u w s t) ∂μ := by
    rw [lintegral_lintegral_swap (f := fun u s : ℝ => ∫⁻ t : ℝ, ∫⁻ w : ℝ, T u w s t)
      (by unfold T; fun_prop)]
    apply lintegral_congr
    intro s
    exact lintegral_lintegral_swap (f := fun u t : ℝ => ∫⁻ w : ℝ, T u w s t)
      (by unfold T; fun_prop)
  simp_rw [hsquare, hswap₁]
  rw [hswap₂]
  have hreplace :
      (∫⁻ s : ℝ, ∫⁻ t : ℝ, ∫⁻ u : ℝ, (∫⁻ w : ℝ, T u w s t) ∂μ) =
        ∫⁻ s : ℝ, ∫⁻ t : ℝ, ∫⁻ c : ℝ, ∫⁻ v : ℝ, W s t c v := by
    apply lintegral_congr
    intro s
    apply lintegral_congr_ae
    have hae : ∀ᵐ t : ℝ ∂volume, t ≠ s := by
      rw [ae_iff]
      simp
    filter_upwards [hae] with t ht using hrow s t ht.symm
  rw [hreplace]
  have hp :
      (∫⁻ z : Plane × Plane, g z.1 * g z.2 * boundedTransverseMajorant B (2 * L) (z.1 - z.2)) =
        ∫⁻ s : ℝ, ∫⁻ t : ℝ, ∫⁻ c : ℝ, ∫⁻ v : ℝ, W s t c v := by
    have hplane (F : Plane → ℝ≥0∞) (hF : Measurable F) :
        (∫⁻ z : Plane, F z) = ∫⁻ x : ℝ, ∫⁻ y : ℝ, F (x, y) := by
      rw [Measure.volume_eq_prod]
      exact lintegral_prod F hF.aemeasurable
    change (∫⁻ z : Plane × Plane, Function.uncurry (fun p q : Plane => W p.1 q.1 p.2 q.2) z) = _
    rw [Measure.volume_eq_prod, lintegral_prod _ hW.aemeasurable]
    rw [hplane _ hW.lintegral_prod_right']
    apply lintegral_congr
    intro s
    have hi (c : ℝ) :
        (∫⁻ q : Plane, W s q.1 c q.2) = ∫⁻ t : ℝ, ∫⁻ v : ℝ, W s t c v :=
      hplane _ (hW.comp (show Measurable (fun q : Plane => ((s, c), q)) by fun_prop))
    change (∫⁻ c : ℝ, ∫⁻ q : Plane, W s q.1 c q.2) = _
    simp_rw [hi]
    apply lintegral_lintegral_swap
    have hmap : Measurable (fun p : (ℝ × ℝ) × ℝ => ((s, p.1.1), (p.1.2, p.2))) := by fun_prop
    exact (hW.comp hmap).lintegral_prod_right'.aemeasurable
  rw [← hp]
  exact lintegral_plane_young hg hg (measurable_boundedTransverseMajorant B (2 * L))

/-- The complex line adjoint satisfies the squared (L^2) estimate in
terms of the (L^{3/2}) integral of the input (blueprint bp:ann:chart). -/
theorem lintegral_lineAdjoint_sq_le {B L : ℝ} (C : NNReal)
    (K : ℝ → ℝ → ℝ → ℂ) {g : Plane → ℂ} (hg : Measurable g)
    (hK : ∀ s c u, ‖K s c u‖ₑ ≤ C) (hKs : ∀ s c u, B < |u| → K s c u = 0)
    (hgs : ∀ s c : ℝ, L < |s| → g (s, c) = 0) :
    (∫⁻ z : Plane, ‖∫ s : ℝ, star (K s (z.2 - s * z.1) z.1) *
      g (s, z.2 - s * z.1)‖ₑ ^ 2) ≤
      (C : ℝ≥0∞) ^ 2 *
        ((∫⁻ x, ‖g x‖ₑ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) *
        (∫⁻ x, ‖g x‖ₑ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) *
        (∫⁻ x, boundedTransverseMajorant B (2 * L) x ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)) := by
  let U (z : Plane) :=
    ‖∫ s : ℝ, star (K s (z.2 - s * z.1) z.1) * g (s, z.2 - s * z.1)‖ₑ ^ 2
  let V (z : Plane) := (∫⁻ s : ℝ, ‖g (s, z.2 - s * z.1)‖ₑ) ^ 2
  have hV : Measurable V := by unfold V; fun_prop
  have hUV (z : Plane) : U z ≤ (C : ℝ≥0∞) ^ 2 * V z := by
    have hh : ‖∫ s : ℝ, star (K s (z.2 - s * z.1) z.1) * g (s, z.2 - s * z.1)‖ₑ ≤
        (C : ℝ≥0∞) * ∫⁻ s : ℝ, ‖g (s, z.2 - s * z.1)‖ₑ := by
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      rw [← lintegral_const_mul _ (show Measurable (fun s : ℝ => ‖g (s, z.2 - s * z.1)‖ₑ)
        by fun_prop)]
      apply lintegral_mono
      intro s
      dsimp only
      rw [enorm_mul, ← ofReal_norm, norm_star, ofReal_norm]
      exact mul_le_mul_left (hK _ _ _) _
    simpa only [U, V, mul_pow] using pow_le_pow_left' hh 2
  let S : Set Plane := Icc (-B) B ×ˢ univ
  have hS : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hUs : S.indicator U = U := by
    funext z
    by_cases hz : z ∈ S
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz]
      have hb : B < |z.1| := lt_of_not_ge (fun h => hz ⟨abs_le.mp h, mem_univ _⟩)
      simp [U, hKs _ _ _ hb]
  change (∫⁻ z, U z) ≤ _
  rw [← hUs, lintegral_indicator hS]
  refine (lintegral_mono hUV).trans ?_
  rw [lintegral_const_mul _ hV, Measure.volume_eq_prod]
  change (C : ℝ≥0∞) ^ 2 * (∫⁻ z : Plane in Icc (-B) B ×ˢ (univ : Set ℝ),
    V z ∂volume.prod volume) ≤ _
  rw [← Measure.prod_restrict,
    Measure.restrict_univ, lintegral_prod _ hV.aemeasurable]
  exact mul_le_mul_right
    (lintegral_positive_lineAdjoint_sq hg.enorm (fun s c hs => by rw [hgs s c hs, enorm_zero])) _

/-- The adjoint of a row transform in physical input coordinates. -/
noncomputable def lineTransformAdjoint (K : ℝ → ℝ → ℝ → ℂ) (g : Plane → ℂ) (z : Plane) : ℂ :=
  ∫ s : ℝ, star (K s (z.2 - s * z.1) z.1) * g (s, z.2 - s * z.1)

theorem lineTransformAdjoint_stronglyMeasurable
    {K : ℝ → ℝ → ℝ → ℂ} {g : Plane → ℂ}
    (hKm : Measurable (fun p : ℝ × Plane => K p.1 p.2.1 p.2.2))
    (hg : Measurable g) : StronglyMeasurable (lineTransformAdjoint K g) := by
  unfold lineTransformAdjoint
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  have h := hKm.comp (show Measurable (fun p : Plane × ℝ =>
    (p.2, (p.1.2 - p.2 * p.1.1, p.1.1))) by fun_prop)
  exact (continuous_star.measurable.comp h).mul (hg.comp (by fun_prop))

/-- The row adjoint is bounded from (L^{3/2}) to (L^2) for a bounded
kernel, uniformly in the measurable phase selectors (blueprint bp:ann:chart). -/
theorem lineTransformAdjoint_eLpNorm_le {B L : ℝ} (C : NNReal)
    {K : ℝ → ℝ → ℝ → ℂ} {g : Plane → ℂ}
    (hKm : Measurable (fun p : ℝ × Plane => K p.1 p.2.1 p.2.2))
    (hg : Measurable g)
    (hK : ∀ s c u, ‖K s c u‖ₑ ≤ C) (hKs : ∀ s c u, B < |u| → K s c u = 0)
    (hgs : ∀ s c : ℝ, L < |s| → g (s, c) = 0) :
    eLpNorm (lineTransformAdjoint K g) 2 volume ≤
      ((C : ℝ≥0∞) * (∫⁻ x, boundedTransverseMajorant B (2 * L) x ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ)) *
        eLpNorm g (3 / 2) volume := by
  have hA := lineTransformAdjoint_stronglyMeasurable hKm hg
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hA.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num)
      (by rw [div_eq_mul_inv]; exact ENNReal.mul_ne_top (by norm_num) (by simp))
      hg.aestronglyMeasurable]
  norm_num [ENNReal.toReal_div]
  let F := ∫⁻ x, ‖g x‖ₑ ^ (3 / 2 : ℝ)
  let J := ∫⁻ x, boundedTransverseMajorant B (2 * L) x ^ (3 / 2 : ℝ)
  change (∫⁻ z : Plane, ‖lineTransformAdjoint K g z‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) ≤
    ((C : ℝ≥0∞) * J ^ (1 / 3 : ℝ)) * F ^ (2 / 3 : ℝ)
  have h := lintegral_lineAdjoint_sq_le C K hg hK hKs hgs
  have h' := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine (show _ ≤ ((C : ℝ≥0∞) ^ 2 * (F ^ (2 / 3 : ℝ) * F ^ (2 / 3 : ℝ) *
    J ^ (2 / 3 : ℝ))) ^ (1 / 2 : ℝ) by
      exact h').trans_eq ?_
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul]
  have hpow (x : ℝ≥0∞) :
      x ^ (2 / 3 * (1 / 2) : ℝ) * x ^ (2 / 3 * (1 / 2) : ℝ) = x ^ (2 / 3 : ℝ) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    congr 1
    ring
  rw [hpow]
  norm_num
  ac_rfl

/-- For integrable output data, almost every input point has an
absolutely integrable adjoint row (blueprint bp:ann:chart). -/
theorem ae_integrable_lineTransformAdjoint {B : ℝ} {C : ℝ}
    {K : ℝ → ℝ → ℝ → ℂ} {g : Plane → ℂ}
    (hKm : Measurable (fun p : ℝ × Plane => K p.1 p.2.1 p.2.2))
    (hg : Measurable g) (hgi : Integrable g volume)
    (hK : ∀ s c u, ‖K s c u‖ ≤ C) (hKs : ∀ s c u, B < |u| → K s c u = 0) :
    ∀ᵐ z : Plane ∂volume,
      Integrable (fun s : ℝ => star (K s (z.2 - s * z.1) z.1) * g (s, z.2 - s * z.1)) volume := by
  let P (p : ℝ × Plane) : ℝ × Plane := (p.1, (p.2.2 - p.1 * p.2.1, p.2.1))
  have hP : MeasurePreserving P volume volume := by
    rw [Measure.volume_eq_prod]
    apply (MeasurePreserving.id volume).skew_product
      (g := fun (s : ℝ) (z : Plane) => (z.2 - s * z.1, z.1)) (by fun_prop)
    apply Filter.Eventually.of_forall
    intro s
    have hswap : MeasurePreserving (Prod.swap : Plane → Plane) volume volume := by
      rw [Measure.volume_eq_prod]
      exact Measure.measurePreserving_swap
    exact (hswap.comp ((measurePreserving_lineCoordinateEquiv s).symm (lineCoordinateEquiv s))).map_eq
  let E : ℝ → ℝ := (Icc (-B) B).indicator (fun _ => C)
  have hE : Integrable E volume :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hF : Integrable (fun p : Plane × ℝ => ‖g p.1‖ * E p.2) volume := by
    rw [Measure.volume_eq_prod]
    exact hgi.norm.mul_prod hE
  have hassoc : MeasurePreserving (MeasurableEquiv.prodAssoc : (Plane × ℝ) ≃ᵐ ℝ × Plane)
      volume volume := by
    repeat rw [Measure.volume_eq_prod]
    exact measurePreserving_prodAssoc volume volume volume
  have hG := hP.integrable_comp_of_integrable (hassoc.symm _ |>.integrable_comp_of_integrable hF)
  have hJ : Integrable (fun p : ℝ × Plane =>
      star (K p.1 (p.2.2 - p.1 * p.2.1) p.2.1) * g (p.1, p.2.2 - p.1 * p.2.1)) volume := by
    have hJm : Measurable (fun p : ℝ × Plane =>
        star (K p.1 (p.2.2 - p.1 * p.2.1) p.2.1) * g (p.1, p.2.2 - p.1 * p.2.1)) :=
      (continuous_star.measurable.comp (hKm.comp hP.measurable)).mul (hg.comp (by fun_prop))
    refine hG.mono hJm.aestronglyMeasurable ?_
    apply Filter.Eventually.of_forall
    intro p
    change ‖star (K p.1 (p.2.2 - p.1 * p.2.1) p.2.1) * g (p.1, p.2.2 - p.1 * p.2.1)‖ ≤
      ‖‖g (p.1, p.2.2 - p.1 * p.2.1)‖ * E p.2.1‖
    by_cases hp : p.2.1 ∈ Icc (-B) B
    · unfold E
      rw [indicator_of_mem hp, norm_mul, norm_star, Real.norm_of_nonneg
        (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hK 0 0 0)))]
      exact (mul_le_mul_of_nonneg_right (hK _ _ _) (norm_nonneg _)).trans_eq (mul_comm _ _)
    · rw [hKs _ _ _ (lt_of_not_ge (fun ht => hp (abs_le.mp ht))), star_zero, zero_mul, norm_zero]
      exact norm_nonneg _
  rw [Measure.volume_eq_prod] at hJ
  exact hJ.prod_left_ae

/-- A square-integrable test supported on a bounded output box has a
square-integrable row adjoint (blueprint bp:ann:chart). -/
theorem memLp_lineTransformAdjoint {B L W : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (C : NNReal) {K : ℝ → ℝ → ℝ → ℂ} {g : Plane → ℂ}
    (hKm : Measurable (fun p : ℝ × Plane => K p.1 p.2.1 p.2.2))
    (hg : Measurable g) (hg2 : MemLp g 2 volume)
    (hK : ∀ s c u, ‖K s c u‖ₑ ≤ C) (hKs : ∀ s c u, B < |u| → K s c u = 0)
    (hgs : ∀ z ∉ Icc (-L) L ×ˢ Icc (-W) W, g z = 0) :
    MemLp (lineTransformAdjoint K g) 2 volume := by
  have hg' : MemLp g (3 / 2) volume :=
    hg2.mono_exponent_of_measure_support_ne_top hgs
      ((isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)
      ((ENNReal.div_le_iff (by norm_num) (by simp)).2 (by norm_num))
  have hgsl (s c : ℝ) (hs : L < |s|) : g (s, c) = 0 :=
    hgs _ (fun h => (not_le_of_gt hs) (abs_le.mpr h.1))
  refine (lineTransformAdjoint_eLpNorm_le C hKm hg hK hKs hgsl).trans_lt ?_
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_) hg'.eLpNorm_lt_top
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (lintegral_boundedTransverseMajorant_rpow_lt_top hB (by positivity : 0 ≤ 2 * L)).ne

/-- Removing the part of an (L^2) test above height (M) costs at most
(M^{-1/2}) in the (3/2)-power integral per unit squared (L^2) mass
(blueprint bp:ann:chart). -/
theorem lintegral_dualTest_tail {M : ℝ} (hM : 0 < M) (g : Plane → ℂ) :
    (∫⁻ z, ‖({x | M < ‖g x‖} : Set Plane).indicator g z‖ₑ ^ (3 / 2 : ℝ)) ≤
      ENNReal.ofReal (M ^ (-1 / 2 : ℝ)) * ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  dsimp only
  by_cases hz : z ∈ {x | M < ‖g x‖}
  · rw [indicator_of_mem hz, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg
      (norm_nonneg _) (by norm_num), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _)]
    apply ENNReal.ofReal_le_ofReal
    have hgz : 0 < ‖g z‖ := hM.trans hz
    calc
      _ = ‖g z‖ ^ (-1 / 2 : ℝ) * ‖g z‖ ^ (2 : ℝ) := by rw [← Real.rpow_add hgz]; norm_num
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (norm_nonneg _),
          Real.rpow_neg hM.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hM _) (Real.rpow_le_rpow hM.le hz.le (by norm_num))
  · rw [indicator_of_notMem hz, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
    exact zero_le

/-- For a dual test of unit squared (L^2) mass, the discarded tail has
(L^{3/2}) norm at most (M^{-1/3}) (blueprint bp:ann:chart). -/
theorem eLpNorm_dualTest_tail {M : ℝ} (hM : 0 < M) {g : Plane → ℂ} (hg : Measurable g)
    (hunit : (∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ)) = 1) :
    eLpNorm (({x | M < ‖g x‖} : Set Plane).indicator g) (3 / 2) volume ≤
      ENNReal.ofReal (M ^ (-1 / 3 : ℝ)) := by
  have hm : Measurable (({x | M < ‖g x‖} : Set Plane).indicator g) :=
    hg.indicator (measurableSet_lt measurable_const hg.norm)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num)
    (by rw [div_eq_mul_inv]; exact ENNReal.mul_ne_top (by norm_num) (by simp))
    hm.aestronglyMeasurable]
  have h := lintegral_dualTest_tail hM g
  rw [hunit, mul_one] at h
  have h' := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2 / 3)
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hM.le _) (by norm_num),
    ← Real.rpow_mul hM.le] at h'
  norm_num [ENNReal.toReal_div] at h' ⊢
  exact h'

/-- The adjoint of the bounded part of the dual test retains its norm
up to the tail estimate (blueprint bp:ann:chart). -/
theorem lineTransformAdjoint_truncate {B L M : ℝ} (hM : 0 < M)
    (C : NNReal) {K : ℝ → ℝ → ℝ → ℂ} {g : Plane → ℂ}
    (hKm : Measurable (fun p : ℝ × Plane => K p.1 p.2.1 p.2.2))
    (hg : Measurable g) (hgi : Integrable g volume)
    (hK : ∀ s c u, ‖K s c u‖ ≤ C) (hKs : ∀ s c u, B < |u| → K s c u = 0)
    (hgs : ∀ s c : ℝ, L < |s| → g (s, c) = 0)
    (hunit : (∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ)) = 1) :
    let g₀ := ({z | ‖g z‖ ≤ M} : Set Plane).indicator g
    let D := (C : ℝ≥0∞) * (∫⁻ x, boundedTransverseMajorant B (2 * L) x ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ)
    eLpNorm (lineTransformAdjoint K g) 2 volume ≤
      eLpNorm (lineTransformAdjoint K g₀) 2 volume + D * ENNReal.ofReal (M ^ (-1 / 3 : ℝ)) := by
  dsimp only
  let g₀ := ({z | ‖g z‖ ≤ M} : Set Plane).indicator g
  let g₁ := ({z | M < ‖g z‖} : Set Plane).indicator g
  have hm₀ : MeasurableSet {z | ‖g z‖ ≤ M} := measurableSet_le hg.norm measurable_const
  have hm₁ : MeasurableSet {z | M < ‖g z‖} := measurableSet_lt measurable_const hg.norm
  have hgi₀ : Integrable g₀ volume := hgi.indicator hm₀
  have hgi₁ : Integrable g₁ volume := hgi.indicator hm₁
  have hsplit (z : Plane) : g₀ z + g₁ z = g z := by
    by_cases hz : ‖g z‖ ≤ M
    · simp [g₀, g₁, hz, not_lt_of_ge hz]
    · simp [g₀, g₁, hz, lt_of_not_ge hz]
  have hae : lineTransformAdjoint K g =ᵐ[volume]
      lineTransformAdjoint K g₀ + lineTransformAdjoint K g₁ := by
    filter_upwards [ae_integrable_lineTransformAdjoint hKm (hg.indicator hm₀) hgi₀ hK hKs,
      ae_integrable_lineTransformAdjoint hKm (hg.indicator hm₁) hgi₁ hK hKs] with z hz₀ hz₁
    change (∫ s : ℝ, star (K s (z.2 - s * z.1) z.1) * g (s, z.2 - s * z.1)) = _
    simp only [Pi.add_apply, lineTransformAdjoint]
    rw [← integral_add hz₀ hz₁]
    apply integral_congr_ae
    filter_upwards with s
    rw [← mul_add, hsplit]
  have hKe (s c u : ℝ) : ‖K s c u‖ₑ ≤ (C : ℝ≥0∞) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hK _ _ _)
  have htail := lineTransformAdjoint_eLpNorm_le (L := L) C hKm (hg.indicator hm₁) hKe hKs
    (fun s c hs => by simp [Set.indicator_apply, hgs s c hs])
  change eLpNorm (lineTransformAdjoint K g) 2 volume ≤
    eLpNorm (lineTransformAdjoint K g₀) 2 volume + _
  rw [eLpNorm_congr_ae hae]
  refine (eLpNorm_add_le (by norm_num)).trans (add_le_add le_rfl (htail.trans ?_))
  exact mul_le_mul_right (eLpNorm_dualTest_tail hM hg hunit) _

private theorem lineTransformAdjoint_smul (K : ℝ → ℝ → ℝ → ℂ) (r : ℝ) (g : Plane → ℂ) :
    lineTransformAdjoint K (r • g) = r • lineTransformAdjoint K g := by
  funext z
  simp only [lineTransformAdjoint, Pi.smul_apply, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with s
  simp only [Algebra.smul_def]
  ring

/-- A large adjoint value on a unit dual test yields a test bounded by one
with adjoint norm of order `ε ^ 4` (blueprint bp:ann:chart). -/
theorem exists_bounded_lineDualTest {B L W : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (C : NNReal) {K : ℝ → ℝ → ℝ → ℂ}
    (hKm : Measurable (fun p : ℝ × Plane => K p.1 p.2.1 p.2.2))
    (hK : ∀ s c u, ‖K s c u‖ ≤ C) (hKs : ∀ s c u, B < |u| → K s c u = 0) :
    let D := (C : ℝ≥0∞) * (∫⁻ x, boundedTransverseMajorant B (2 * L) x ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ)
    let J := 256 * (max 1 D.toReal) ^ 3
    ∀ (ε : ℝ), 0 < ε → ∀ (E : Set Plane), E ⊆ Icc (-L) L ×ˢ Icc (-W) W →
      ∀ (g : Plane → ℂ), Measurable g → (∀ z ∉ E, g z = 0) →
      (∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ)) = 1 →
      ENNReal.ofReal (ε / 2) ≤ eLpNorm (lineTransformAdjoint K g) 2 volume →
      ∃ h : Plane → ℂ, Measurable h ∧ (∀ z ∉ E, h z = 0) ∧ (∀ z, ‖h z‖ ≤ 1) ∧
        ENNReal.ofReal (ε ^ 4 / J) ≤ eLpNorm (lineTransformAdjoint K h) 2 volume := by
  dsimp only
  let D := (C : ℝ≥0∞) * (∫⁻ x, boundedTransverseMajorant B (2 * L) x ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ)
  have hD : D ≠ ⊤ := (ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (lintegral_boundedTransverseMajorant_rpow_lt_top hB (by positivity : 0 ≤ 2 * L)).ne)).ne
  let d := max 1 D.toReal
  have hd : 0 < d := zero_lt_one.trans_le (le_max_left ..)
  intro ε hε E hE g hg hgs hunit hlarge
  let q := 4 * d / ε
  have hq : 0 < q := by positivity
  let M := q ^ 3
  have hM : 0 < M := by positivity
  let S := Icc (-L) L ×ˢ Icc (-W) W
  have hs : ∀ z ∉ S, g z = 0 := fun z hz => hgs _ (fun h => hz (hE h))
  have hg2 : MemLp g 2 volume := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
      hg.aestronglyMeasurable]
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, hunit]
    simp
  have hgi : Integrable g volume := memLp_one_iff_integrable.mp
    (hg2.mono_exponent_of_measure_support_ne_top hs
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne (by norm_num))
  have hs' (s c : ℝ) (h : L < |s|) : g (s, c) = 0 :=
    hs _ (fun hx => (not_le_of_gt h) (abs_le.mpr hx.1))
  let g₀ := ({z | ‖g z‖ ≤ M} : Set Plane).indicator g
  have hm₀ : MeasurableSet {z | ‖g z‖ ≤ M} := measurableSet_le hg.norm measurable_const
  have hg₀ : Measurable g₀ := hg.indicator hm₀
  have hg₀s (z : Plane) (hz : z ∉ E) : g₀ z = 0 := by simp [g₀, indicator_apply, hgs z hz]
  have hg₀b (z : Plane) : ‖g₀ z‖ ≤ M := by
    by_cases hz : ‖g z‖ ≤ M
    · simp [g₀, hz]
    · simpa [g₀, hz] using hM.le
  have htr := lineTransformAdjoint_truncate hM C hKm hg hgi hK hKs hs' hunit
  change eLpNorm (lineTransformAdjoint K g) 2 volume ≤
    eLpNorm (lineTransformAdjoint K g₀) 2 volume + D * ENNReal.ofReal (M ^ (-1 / 3 : ℝ)) at htr
  have hpow : M ^ (-1 / 3 : ℝ) = ε / (4 * d) := by
    dsimp [M]
    rw [← Real.rpow_natCast q 3, ← Real.rpow_mul hq.le]
    norm_num [q, Real.rpow_neg_one, div_eq_mul_inv, mul_comm]
  have htail : D * ENNReal.ofReal (M ^ (-1 / 3 : ℝ)) ≤ ENNReal.ofReal (ε / 4) := by
    rw [← ENNReal.ofReal_toReal hD, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, hpow]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ d * (ε / (4 * d)) := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
      _ = _ := by field_simp
  have hkeep : ENNReal.ofReal (ε / 4) ≤ eLpNorm (lineTransformAdjoint K g₀) 2 volume := by
    have hh := hlarge.trans (htr.trans (add_le_add le_rfl htail))
    have heq : ENNReal.ofReal (ε / 2) = ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    rw [heq] at hh
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hh
  let h : Plane → ℂ := M⁻¹ • g₀
  refine ⟨h, measurable_const.smul hg₀, ?_, ?_, ?_⟩
  · intro z hz
    simp [h, hg₀s z hz]
  · intro z
    rw [show h z = M⁻¹ • g₀ z from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM)]
    simpa [hM.ne'] using mul_le_mul_of_nonneg_left (hg₀b z) (inv_nonneg.mpr hM.le)
  · rw [show lineTransformAdjoint K h = M⁻¹ • lineTransformAdjoint K g₀ from
      lineTransformAdjoint_smul K _ _, eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hM)]
    refine le_trans ?_ (mul_le_mul_right hkeep _)
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hM.le)]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    change ε ^ 4 / (256 * d ^ 3) = (q ^ 3)⁻¹ * (ε / 4)
    dsimp [q]
    field_simp [hε.ne', hd.ne']
    ring

theorem integrable_of_bounded_on_support {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {S : Set X} (hS : MeasurableSet S) (hSf : μ S < ⊤)
    {f : X → ℂ} (hf : Measurable f) (M : ℝ) (hM : ∀ z, ‖f z‖ ≤ M)
    (hs : ∀ z ∉ S, f z = 0) : Integrable f μ := by
  have hi : IntegrableOn f S μ :=
    IntegrableOn.of_bound hSf hf.aestronglyMeasurable M (Filter.Eventually.of_forall hM)
  have heq : S.indicator f = f := by
    funext z
    by_cases hz : z ∈ S
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz, hs z hz]
  rw [← heq]
  exact (integrable_indicator_iff hS).2 hi

/-- The adjoint integrand, with the output intercept read from the physical point. -/
def lineAdjointIntegrand (K : ℝ → ℝ → ℝ → ℂ) (g : Plane → ℂ)
    (z : Plane) (s : ℝ) : ℂ :=
  star (K s (z.2 - s * z.1) z.1) * g (s, z.2 - s * z.1)

/-- The (SS^*) pairing before the change to transverse coordinates. -/
noncomputable def lineAdjointPairingKernel (K : ℝ → ℝ → ℝ → ℂ) (g : Plane → ℂ)
    (s c u t : ℝ) : ℂ :=
  lineAdjointIntegrand K g (u, c + s * u) s *
    star (lineAdjointIntegrand K g (u, c + s * u) t)

/-- The joint integrand of the adjoint energy is integrable for bounded
tests and a bounded row kernel supported on a box (blueprint bp:ann:chart). -/
private theorem integrable_lineAdjoint_energy {B C M : ℝ}
    {K : ℝ → ℝ → ℝ → ℂ} {g : Plane → ℂ}
    (hKm : Measurable (fun p : ℝ × Plane => K p.1 p.2.1 p.2.2))
    (hg : Measurable g) (hgM : ∀ z, ‖g z‖ ≤ M)
    (hK : ∀ s c u, ‖K s c u‖ ≤ C)
    (hKs : ∀ s c u, K s c u ≠ 0 → |s| ≤ B ∧ |c| ≤ B ∧ |u| ≤ B) :
    Integrable (fun p : Plane × Plane =>
      lineAdjointIntegrand K g p.1 p.2.1 * star (lineAdjointIntegrand K g p.1 p.2.2)) volume := by
  let S := (Icc (-B) B ×ˢ Icc (-(B + B ^ 2)) (B + B ^ 2)) ×ˢ (Icc (-B) B ×ˢ Icc (-B) B)
  have hSc : IsCompact S := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  refine integrable_of_bounded_on_support hSc.measurableSet hSc.measure_lt_top
    ?_ (C * M * (C * M)) ?_ ?_
  · have hF : Measurable (Function.uncurry (lineAdjointIntegrand K g)) := by
      have h := hKm.comp (show Measurable (fun p : Plane × ℝ => (p.2, (p.1.2 - p.2 * p.1.1, p.1.1)))
        by fun_prop)
      exact (continuous_star.measurable.comp h).mul (hg.comp (by fun_prop))
    exact (hF.comp (show Measurable (fun p : Plane × Plane => (p.1, p.2.1)) by fun_prop)).mul
      (continuous_star.measurable.comp
        (hF.comp (show Measurable (fun p : Plane × Plane => (p.1, p.2.2)) by fun_prop)))
  · intro p
    have hF (z : Plane) (s : ℝ) : ‖lineAdjointIntegrand K g z s‖ ≤ C * M := by
      rw [lineAdjointIntegrand, norm_mul, norm_star]
      exact mul_le_mul (hK _ _ _) (hgM _) (norm_nonneg _) ((norm_nonneg _).trans (hK 0 0 0))
    rw [norm_mul, norm_star]
    exact mul_le_mul (hF _ _) (hF _ _) (norm_nonneg _) ((norm_nonneg _).trans (hF 0 0))
  · intro p hp
    by_contra hne
    have hkn (s : ℝ) (hz : lineAdjointIntegrand K g p.1 s ≠ 0) :
        K s (p.1.2 - s * p.1.1) p.1.1 ≠ 0 := by
      intro h
      exact hz (by simp [lineAdjointIntegrand, h])
    have h₁ := hkn p.2.1 (left_ne_zero_of_mul hne)
    have h₂ := hkn p.2.2 (by
      intro h
      exact hne (by rw [h, star_zero, mul_zero]))
    obtain ⟨hs, hc, hu⟩ := hKs _ _ _ h₁
    have hB : 0 ≤ B := (abs_nonneg _).trans hs
    have hw : |p.1.2| ≤ B + B ^ 2 := by
      rw [show p.1.2 = (p.1.2 - p.2.1 * p.1.1) + p.2.1 * p.1.1 by ring]
      refine (abs_add_le ..).trans (add_le_add hc ?_)
      rw [abs_mul, sq]
      exact mul_le_mul hs hu (abs_nonneg _) hB
    exact hp ⟨⟨abs_le.mp hu, abs_le.mp hw⟩, ⟨abs_le.mp hs, abs_le.mp (hKs _ _ _ h₂).1⟩⟩

/-- The squared adjoint energy equals the four-variable row pairing in
the original slope, intercept and row coordinates (blueprint bp:ann:chart). -/
theorem lineTransformAdjoint_energy {B C M : ℝ}
    {K : ℝ → ℝ → ℝ → ℂ} {g : Plane → ℂ}
    (hKm : Measurable (fun p : ℝ × Plane => K p.1 p.2.1 p.2.2))
    (hg : Measurable g) (hgM : ∀ z, ‖g z‖ ≤ M)
    (hK : ∀ s c u, ‖K s c u‖ ≤ C)
    (hKs : ∀ s c u, K s c u ≠ 0 → |s| ≤ B ∧ |c| ≤ B ∧ |u| ≤ B) :
    (∫ z : Plane, lineTransformAdjoint K g z * star (lineTransformAdjoint K g z)) =
      ∫ t : ℝ, ∫ s : ℝ, ∫ c : ℝ, ∫ u : ℝ, lineAdjointPairingKernel K g s c u t := by
  let F := lineAdjointIntegrand K g
  let J (p : Plane × Plane) := F p.1 p.2.1 * star (F p.1 p.2.2)
  have hJ : Integrable J volume := integrable_lineAdjoint_energy hKm hg hgM hK hKs
  have hJ' := hJ
  rw [Measure.volume_eq_prod] at hJ'
  have hJR : ∀ᵐ p : Plane ∂volume, Integrable (fun z : Plane => J (z, p)) volume := hJ'.prod_left_ae
  have hJR' : ∀ᵐ t : ℝ ∂volume, ∀ᵐ s : ℝ ∂volume,
      Integrable (fun z : Plane => J (z, (s, t))) volume := by
    rw [Measure.volume_eq_prod] at hJR
    exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hJR)
  have hOuter : Integrable (fun p : Plane => ∫ z : Plane, J (z, p)) volume :=
    hJ'.swap.integral_prod_left
  calc
    _ = ∫ z : Plane, ∫ p : Plane, J (z, p) := by
      apply integral_congr_ae
      filter_upwards with z
      change (∫ s : ℝ, F z s) * star (∫ s : ℝ, F z s) = _
      rw [Measure.volume_eq_prod]
      change _ = ∫ p : Plane, F z p.1 * star (F z p.2) ∂volume.prod volume
      rw [integral_prod_mul (F z) (fun s => star (F z s))]
      congr 1
      exact integral_conj.symm
    _ = ∫ p : Plane, ∫ z : Plane, J (z, p) := by
      rw [← integral_prod J hJ', integral_prod_symm J hJ']
    _ = ∫ t : ℝ, ∫ s : ℝ, ∫ z : Plane, J (z, (s, t)) := by
      rw [Measure.volume_eq_prod] at hOuter ⊢
      exact integral_prod_symm _ hOuter
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hJR'] with t ht
      apply integral_congr_ae
      filter_upwards [ht] with s hs
      let G (z : Plane) := J (z, (s, t))
      have hp := (measurePreserving_lineCoordinateEquiv s).integrable_comp_of_integrable hs
      rw [Measure.volume_eq_prod] at hp
      calc
        _ = ∫ z : Plane, G (lineCoordinateEquiv s z) :=
          ((measurePreserving_lineCoordinateEquiv s).integral_comp' G).symm
        _ = _ := by
          rw [Measure.volume_eq_prod]
          exact integral_prod_symm _ hp

private theorem norm_integral_le_of_box_support {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {S : Set X} (hS : MeasurableSet S) (hSf : μ S < ⊤)
    {f : X → ℂ} {M : ℝ} (hM : ∀ z ∈ S, ‖f z‖ ≤ M)
    (hs : ∀ z ∉ S, f z = 0) : ‖∫ z, f z ∂μ‖ ≤ M * μ.real S := by
  have : IsFiniteMeasure (μ.restrict S) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  have h' := norm_integral_le_of_norm_le_const (μ := μ.restrict S) (f := f) (C := M)
    ((ae_restrict_mem hS).mono hM)
  simpa only [measureReal_def, Measure.restrict_apply_univ] using h'

/-- Removing a strip of nearby slope pairs loses at most its volume times
the integrand bound, and a large pairing has a transverse slice
(blueprint bp:ann:chart). -/
theorem exists_transverse_slice_of_pairing {B M η E : ℝ} (hB : 0 < B)
    (hη : 0 < η) (hE : 0 < E)
    {F : ℝ → ℝ × Plane → ℂ} (hF : ∀ t, Measurable (F t))
    (hFb : ∀ t p, ‖F t p‖ ≤ M)
    (hFs : ∀ t p, F t p ≠ 0 →
      |t| ≤ B ∧ |p.1| ≤ B ∧ |p.2.1| ≤ B ∧ |p.2.2| ≤ B)
    {θ : ℝ → ℝ} (hθ : Measurable θ) (hθb : ∀ s, θ s ∈ Icc (0 : ℝ) 1)
    (hθo : ∀ s, 2 * η ≤ |s| → θ s = 1)
    (hcut : M * ((4 * η) * ((2 * B) * (2 * B))) ≤ E / (8 * B))
    (hlarge : E ≤ ‖∫ t : ℝ, ∫ p : ℝ × Plane, F t p‖) :
    ∃ t ∈ Icc (-B) B, E / (4 * B) ≤ ‖∫ p : ℝ × Plane, θ (p.1 - t) • F t p‖ := by
  let J (t : ℝ) (p : ℝ × Plane) := θ (p.1 - t) • F t p
  let R (t : ℝ) (p : ℝ × Plane) := (1 - θ (p.1 - t)) • F t p
  let box := Icc (-B) B ×ˢ (Icc (-B) B ×ˢ Icc (-B) B)
  have hbox : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hnorm (t : ℝ) (p : ℝ × Plane) : ‖J t p‖ ≤ M ∧ ‖R t p‖ ≤ M := by
    have ht := hθb (p.1 - t)
    constructor
    · change ‖θ (p.1 - t) • F t p‖ ≤ M
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hFb _ _)
    · change ‖(1 - θ (p.1 - t)) • F t p‖ ≤ M
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])).trans (hFb _ _)
  have hFout (t : ℝ) (p : ℝ × Plane) (hp : p ∉ box) : F t p = 0 := by
    by_contra hn
    obtain ⟨_, hs, hc, hu⟩ := hFs _ _ hn
    exact hp ⟨abs_le.mp hs, abs_le.mp hc, abs_le.mp hu⟩
  have hJ (t : ℝ) : Integrable (J t) volume :=
    integrable_of_bounded_on_support hbox.measurableSet hbox.measure_lt_top
      ((hθ.comp (by fun_prop)).smul (hF t)) M (fun p => (hnorm t p).1)
      (fun p hp => by simp [J, hFout t p hp])
  have hR (t : ℝ) : Integrable (R t) volume :=
    integrable_of_bounded_on_support hbox.measurableSet hbox.measure_lt_top
      ((measurable_const.sub (hθ.comp (by fun_prop))).smul (hF t)) M (fun p => (hnorm t p).2)
      (fun p hp => by simp [R, hFout t p hp])
  have hsplit (t : ℝ) :
      (∫ p : ℝ × Plane, F t p) = (∫ p : ℝ × Plane, J t p) + ∫ p : ℝ × Plane, R t p := by
    rw [← integral_add (hJ t) (hR t)]
    apply integral_congr_ae
    filter_upwards with p
    simp only [J, R, ← add_smul, add_sub_cancel]
    simp
  have hRbound (t : ℝ) : ‖∫ p : ℝ × Plane, R t p‖ ≤ E / (8 * B) := by
    let cut := Icc (t - 2 * η) (t + 2 * η) ×ˢ (Icc (-B) B ×ˢ Icc (-B) B)
    have hc : IsCompact cut := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hcutvol : volume.real cut = (4 * η) * ((2 * B) * (2 * B)) := by
      unfold cut
      rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod,
        Measure.prod_prod]
      simp only [Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ B - -B by linarith),
        ENNReal.toReal_ofReal (show 0 ≤ t + 2 * η - (t - 2 * η) by linarith)]
      ring
    refine (norm_integral_le_of_box_support hc.measurableSet hc.measure_lt_top
      (fun p _ => (hnorm t p).2) ?_).trans ((congrArg (M * ·) hcutvol).le.trans hcut)
    intro p hp
    by_cases h : 2 * η ≤ |p.1 - t|
    · simp [R, hθo _ h]
    by_cases hf : F t p = 0
    · simp [R, hf]
    have hx : p.1 ∈ Icc (t - 2 * η) (t + 2 * η) := by
      have hb := abs_le.mp (le_of_lt (lt_of_not_ge h))
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    obtain ⟨_, _, hc, hu⟩ := hFs _ _ hf
    exact (hp ⟨hx, abs_le.mp hc, abs_le.mp hu⟩).elim
  by_contra hn
  push Not at hn
  have hsmall (t : ℝ) (ht : t ∈ Icc (-B) B) :
      ‖∫ p : ℝ × Plane, F t p‖ ≤ E / (4 * B) + E / (8 * B) := by
    rw [hsplit]
    exact (norm_add_le ..).trans (add_le_add (hn t ht).le (hRbound t))
  have hzero (t : ℝ) (ht : t ∉ Icc (-B) B) : (∫ p : ℝ × Plane, F t p) = 0 := by
    have hz (p : ℝ × Plane) : F t p = 0 := by
      by_contra hf
      exact ht (abs_le.mp (hFs _ _ hf).1)
    simp [hz]
  have hle := norm_integral_le_of_box_support (μ := volume)
    measurableSet_Icc measure_Icc_lt_top hsmall hzero
  rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ B - -B)] at hle
  have hcalc : (E / (4 * B) + E / (8 * B)) * (B - -B) = 3 * E / 4 := by
    field_simp
    ring
  rw [hcalc] at hle
  linarith

theorem lineAdjointPairingKernel_eq (K : ℝ → ℝ → ℝ → ℂ) (g : Plane → ℂ)
    (s c u t : ℝ) :
    lineAdjointPairingKernel K g s c u t =
      (star (K s c u) * g (s, c)) *
        star (star (K t (c + (s - t) * u) u) * g (t, c + (s - t) * u)) := by
  unfold lineAdjointPairingKernel lineAdjointIntegrand
  dsimp only
  rw [add_sub_cancel_right, show c + s * u - t * u = c + (s - t) * u by ring]

/-- The fixed bump from which the transverse slope cutoffs are scaled. -/
def unitSlopeBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

/-- A smooth cutoff for slope differences, scaled from a fixed bump. -/
noncomputable def transverseSlopeCutoff (η : ℝ) (s : ℝ) : ℝ :=
  1 - unitSlopeBump (η⁻¹ * s)

private theorem transverseSlopeCutoff_smooth (η : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (transverseSlopeCutoff η) := by
  unfold transverseSlopeCutoff
  exact contDiff_const.sub (unitSlopeBump.contDiff.comp (contDiff_const.mul contDiff_id))

private theorem transverseSlopeCutoff_mem (η s : ℝ) :
    transverseSlopeCutoff η s ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr unitSlopeBump.le_one, sub_le_self _ unitSlopeBump.nonneg⟩

private theorem transverseSlopeCutoff_zero {η s : ℝ} (hη : 0 < η) (hs : |s| ≤ η) :
    transverseSlopeCutoff η s = 0 := by
  unfold transverseSlopeCutoff
  rw [unitSlopeBump.one_of_mem_closedBall ?_, sub_self]
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hη)]
  change η⁻¹ * |s| ≤ 1
  exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hη.le)).trans_eq (inv_mul_cancel₀ hη.ne')

private theorem transverseSlopeCutoff_one {η s : ℝ} (hη : 0 < η) (hs : 2 * η ≤ |s|) :
    transverseSlopeCutoff η s = 1 := by
  unfold transverseSlopeCutoff
  rw [unitSlopeBump.zero_of_le_dist ?_, sub_zero]
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hη)]
  change 2 ≤ η⁻¹ * |s|
  exact (show 2 = η⁻¹ * (2 * η) by field_simp).le.trans
    (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hη.le))

/-- The derivative of the normalized slope cutoff costs one inverse
power of its width (blueprint bp:ann:chart). -/
theorem transverseSlopeCutoff_deriv_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ η : ℝ, 0 < η → ∀ s : ℝ,
      ‖deriv (transverseSlopeCutoff η) s‖ ≤ D * η⁻¹ := by
  let φ : ℝ → ℝ := unitSlopeBump
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := unitSlopeBump.contDiff
  have hφ' : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hcompact : IsCompact (tsupport φ) := unitSlopeBump.hasCompactSupport
  obtain ⟨D, hD⟩ := (hcompact.bddAbove_image hφ'.norm.continuousOn :
    BddAbove ((fun x => ‖deriv φ x‖) '' tsupport φ))
  refine ⟨max 0 D, le_max_left .., ?_⟩
  intro η hη s
  have hr : HasDerivAt (fun x : ℝ => η⁻¹ * x) η⁻¹ s := by
    simpa using (hasDerivAt_id s).const_mul η⁻¹
  have hd : HasDerivAt (transverseSlopeCutoff η) (-(deriv φ (η⁻¹ * s) * η⁻¹)) s := by
    change HasDerivAt (fun x : ℝ => 1 - φ (η⁻¹ * x)) _ s
    exact (((hφ.differentiable (by simp) (η⁻¹ * s)).hasDerivAt).comp s hr).const_sub 1
  rw [hd.deriv, norm_neg, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hη.le)]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hη.le)
  by_cases hs : η⁻¹ * s ∈ tsupport φ
  · exact (hD ⟨_, hs, rfl⟩).trans (le_max_right ..)
  · rw [← fderiv_apply_one_eq_deriv, fderiv_of_notMem_tsupport ℝ hs,
      zero_apply, norm_zero]
    exact le_max_left ..

/-- A large adjoint energy survives the nearby-slope cutoff and yields one
transverse slice with quantified size (blueprint bp:ann:chart). -/
theorem exists_lineAdjoint_transverse_slice {B C E : ℝ} (hB : 0 < B) (hE : 0 < E)
    {K : ℝ → ℝ → ℝ → ℂ} {g : Plane → ℂ}
    (hKm : Measurable (fun p : ℝ × Plane => K p.1 p.2.1 p.2.2))
    (hg : Measurable g) (hgb : ∀ z, ‖g z‖ ≤ 1)
    (hK : ∀ s c u, ‖K s c u‖ ≤ C)
    (hKs : ∀ s c u, K s c u ≠ 0 → |s| ≤ B ∧ |c| ≤ B ∧ |u| ≤ B)
    (hlarge : E ≤ ‖∫ z : Plane, lineTransformAdjoint K g z * star (lineTransformAdjoint K g z)‖) :
    let η := E / (128 * (1 + C ^ 2) * B ^ 3)
    ∃ (t : ℝ) (θ : ℝ → ℝ), t ∈ Icc (-B) B ∧ ContDiff ℝ (⊤ : ℕ∞) θ ∧
      (∀ s, θ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s, |s| ≤ η → θ s = 0) ∧
      (∀ s, 2 * η ≤ |s| → θ s = 1) ∧
      θ = transverseSlopeCutoff η ∧
      E / (4 * B) ≤ ‖∫ p : ℝ × Plane, θ (p.1 - t) • lineAdjointPairingKernel K g p.1 p.2.1 p.2.2 t‖ := by
  dsimp only
  let η := E / (128 * (1 + C ^ 2) * B ^ 3)
  have hη : 0 < η := by positivity
  let θ := transverseSlopeCutoff η
  have hθ := transverseSlopeCutoff_smooth η
  have hθb := transverseSlopeCutoff_mem η
  have hθin (s : ℝ) (hs : |s| ≤ η) : θ s = 0 := transverseSlopeCutoff_zero hη hs
  have hθout (s : ℝ) (hs : 2 * η ≤ |s|) : θ s = 1 := transverseSlopeCutoff_one hη hs
  let F (t : ℝ) (p : ℝ × Plane) := lineAdjointPairingKernel K g p.1 p.2.1 p.2.2 t
  have hF (t : ℝ) : Measurable (F t) := by
    unfold F
    simp_rw [lineAdjointPairingKernel_eq]
    have h₁ : Measurable (fun p : ℝ × Plane => star (K p.1 p.2.1 p.2.2) * g (p.1, p.2.1)) :=
      (continuous_star.measurable.comp hKm).mul (hg.comp (by fun_prop))
    have h₂ : Measurable (fun p : ℝ × Plane => star (K t (p.2.1 + (p.1 - t) * p.2.2) p.2.2) *
        g (t, p.2.1 + (p.1 - t) * p.2.2)) :=
      (continuous_star.measurable.comp (hKm.comp (show Measurable
        (fun p : ℝ × Plane => (t, (p.2.1 + (p.1 - t) * p.2.2, p.2.2))) by fun_prop))).mul
        (hg.comp (by fun_prop))
    exact h₁.mul (continuous_star.measurable.comp h₂)
  have hC : 0 ≤ C := (norm_nonneg _).trans (hK 0 0 0)
  have hFb (t : ℝ) (p : ℝ × Plane) : ‖F t p‖ ≤ C ^ 2 := by
    unfold F
    simp only [lineAdjointPairingKernel_eq, norm_mul, norm_star, sq]
    have hm (s c u : ℝ) : ‖K s c u‖ * ‖g (s, c)‖ ≤ C :=
      (mul_le_of_le_one_right (norm_nonneg _) (hgb _)).trans (hK _ _ _)
    exact mul_le_mul (hm _ _ _) (hm _ _ _) (by positivity) hC
  have hFs (t : ℝ) (p : ℝ × Plane) (hp : F t p ≠ 0) :
      |t| ≤ B ∧ |p.1| ≤ B ∧ |p.2.1| ≤ B ∧ |p.2.2| ≤ B := by
    have h₁ : K p.1 p.2.1 p.2.2 ≠ 0 := by
      intro hk
      exact hp (by simp [F, lineAdjointPairingKernel_eq, hk])
    have h₂ : K t (p.2.1 + (p.1 - t) * p.2.2) p.2.2 ≠ 0 := by
      intro hk
      exact hp (by simp [F, lineAdjointPairingKernel_eq, hk])
    exact ⟨(hKs _ _ _ h₂).1, hKs _ _ _ h₁⟩
  have hFin (t : ℝ) : Integrable (F t) volume := by
    let S := Icc (-B) B ×ˢ (Icc (-B) B ×ˢ Icc (-B) B)
    have hS : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    refine integrable_of_bounded_on_support hS.measurableSet hS.measure_lt_top (hF t) _ (hFb t) ?_
    intro p hp
    by_contra hf
    obtain ⟨_, hs, hc, hu⟩ := hFs t p hf
    exact hp ⟨abs_le.mp hs, abs_le.mp hc, abs_le.mp hu⟩
  have henergy :
      (∫ z : Plane, lineTransformAdjoint K g z * star (lineTransformAdjoint K g z)) =
        ∫ t : ℝ, ∫ p : ℝ × Plane, F t p := by
    rw [lineTransformAdjoint_energy hKm hg hgb hK hKs]
    apply integral_congr_ae
    filter_upwards with t
    have hi := hFin t
    rw [Measure.volume_eq_prod] at hi ⊢
    rw [integral_prod _ hi]
    apply integral_congr_ae
    filter_upwards [hi.prod_right_ae] with s hs
    rw [Measure.volume_eq_prod] at hs ⊢
    exact (integral_prod _ hs).symm
  have hcut : C ^ 2 * ((4 * η) * ((2 * B) * (2 * B))) ≤ E / (8 * B) := by
    have heq : (1 + C ^ 2) * ((4 * η) * ((2 * B) * (2 * B))) = E / (8 * B) := by
      dsimp [η]
      field_simp
      ring
    rw [← heq]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨t, ht, htlarge⟩ := exists_transverse_slice_of_pairing
    hB hη hE hF hFb hFs hθ.continuous.measurable hθb hθout hcut (henergy ▸ hlarge)
  exact ⟨t, θ, ht, hθ, hθb, hθin, hθout, rfl, htlarge⟩

/-- The complex energy pairing represents the squared real (L^2) norm. -/
theorem norm_integral_mul_conj_eq_eLpNorm_sq {f : Plane → ℂ} (hf : StronglyMeasurable f) :
    ‖∫ z : Plane, f z * star (f z)‖ = (eLpNorm f 2 volume).toReal ^ 2 := by
  have hpoint (z : Plane) : f z * star (f z) = ((‖f z‖ ^ 2 : ℝ) : ℂ) :=
    (Complex.mul_conj _).trans (congrArg Complex.ofReal (Complex.sq_norm _).symm)
  simp_rw [hpoint]
  rw [integral_complex_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg (fun z => sq_nonneg ‖f z‖))]
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (fun z => sq_nonneg ‖f z‖)) (hf.norm.pow 2).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf.aestronglyMeasurable]
  have heq (z : Plane) : ENNReal.ofReal (‖f z‖ ^ 2) = ‖f z‖ₑ ^ (2 : ℝ) := by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.rpow_natCast, Nat.cast_ofNat]
  simp_rw [heq]
  norm_num only [ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num

/-- A bounded test with a lower bound on its adjoint norm provides the
energy hypothesis for transverse slope selection (blueprint bp:ann:chart). -/
theorem lineTransformAdjoint_energy_lower {B L W C₀ : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (h₀ : 0 ≤ C₀) (C : NNReal) {K : ℝ → ℝ → ℝ → ℂ} {g : Plane → ℂ}
    (hKm : Measurable (fun p : ℝ × Plane => K p.1 p.2.1 p.2.2))
    (hg : Measurable g) (hgb : ∀ z, ‖g z‖ ≤ 1)
    (hK : ∀ s c u, ‖K s c u‖ₑ ≤ C) (hKs : ∀ s c u, B < |u| → K s c u = 0)
    (hgs : ∀ z ∉ Icc (-L) L ×ˢ Icc (-W) W, g z = 0)
    (hlarge : ENNReal.ofReal C₀ ≤ eLpNorm (lineTransformAdjoint K g) 2 volume) :
    C₀ ^ 2 ≤ ‖∫ z : Plane, lineTransformAdjoint K g z * star (lineTransformAdjoint K g z)‖ := by
  let S := Icc (-L) L ×ˢ Icc (-W) W
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hgi : MemLp g 2 volume := by
    have hg' : MemLp g 2 (volume.restrict S) := by
      have : IsFiniteMeasure (volume.restrict S) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact hSc.measure_lt_top⟩
      exact MemLp.of_bound hg.aestronglyMeasurable 1 (Filter.Eventually.of_forall hgb)
    rw [memLp_iff, ← eLpNorm_restrict_eq_of_support_subset (s := S) hg.aestronglyMeasurable
      (Function.support_subset_iff'.2 hgs)]
    exact hg'.eLpNorm_lt_top
  have ha := memLp_lineTransformAdjoint hB hL C hKm hg hgi hK hKs hgs
  rw [norm_integral_mul_conj_eq_eLpNorm_sq (lineTransformAdjoint_stronglyMeasurable hKm hg)]
  have hh := ENNReal.toReal_mono ha.eLpNorm_lt_top.ne hlarge
  rw [ENNReal.toReal_ofReal h₀] at hh
  exact pow_le_pow_left₀ h₀ hh 2

/-- Reciprocal slope coordinates contribute the absolute Jacobian
`|μ|⁻²` (blueprint bp:ann:chart). -/
theorem integral_reciprocal_slope {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (t : ℝ) (G : ℝ → F) :
    (∫ s : ℝ, G s) = ∫ μ : ℝ, |μ|⁻¹ ^ 2 • G (t + μ⁻¹) := by
  let s : Set ℝ := {0}ᶜ
  let f (μ : ℝ) := t + μ⁻¹
  have him : f '' s = {t}ᶜ := by
    ext x
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      have hμ' : μ ≠ 0 := hμ
      simp [f, hμ']
    · intro hx
      have hx' : x ≠ t := hx
      refine ⟨(x - t)⁻¹, ?_, ?_⟩
      · exact inv_ne_zero (sub_ne_zero.mpr hx')
      · simp [f]
  have hd (μ : ℝ) (hμ : μ ∈ s) :
      HasDerivWithinAt f (-(μ ^ 2)⁻¹) s μ :=
    ((hasDerivAt_inv hμ).const_add t).hasDerivWithinAt
  have hi : InjOn f s := by
    intro μ hμ ν hν h
    exact inv_injective (add_left_cancel h)
  have h := integral_image_eq_integral_abs_deriv_smul (measurableSet_singleton (0 : ℝ)).compl hd hi G
  rw [him, restrict_compl_singleton] at h
  change _ = ∫ μ : ℝ in ({0} : Set ℝ)ᶜ, |-(μ ^ 2)⁻¹| • G (t + μ⁻¹) at h
  rw [restrict_compl_singleton] at h
  simpa only [abs_neg, abs_inv, abs_pow, inv_pow] using h

/-- Changing from `(s,c,u)` to `(μ,ν,v)` gives the combined absolute
Jacobian `|μ|⁻²` (blueprint bp:ann:chart). -/
theorem integral_transverse_coordinates (t : ℝ) (F : ℝ → ℝ → ℝ → ℂ) :
    (∫ s : ℝ, ∫ c : ℝ, ∫ u : ℝ, F s c u) =
      ∫ μ : ℝ, ∫ ν : ℝ, ∫ v : ℝ, |μ|⁻¹ ^ 2 • F (t + μ⁻¹) (-ν / μ) (μ * v + ν) := by
  let G (s : ℝ) := ∫ ν : ℝ, ∫ v : ℝ, F s (-(s - t) * ν) ((s - t)⁻¹ * v + ν)
  have hinner (s : ℝ) (hs : s ≠ t) :
      (∫ c : ℝ, ∫ u : ℝ, F s c u) = G s := by
    let r := s - t
    have hr : r ≠ 0 := sub_ne_zero.mpr hs
    let J (c : ℝ) := ∫ v : ℝ, F s c ((v - c) / r)
    have hsub (c : ℝ) : (∫ u : ℝ, F s c u) = |r|⁻¹ • J c :=
      integral_transverse_change_parameter hr (F s c)
    simp_rw [hsub]
    rw [integral_smul]
    change |r|⁻¹ • (∫ c : ℝ, J c) = G s
    have hG : G s = ∫ ν : ℝ, J (-r * ν) := by
      apply integral_congr_ae
      filter_upwards with ν
      apply integral_congr_ae
      filter_upwards with v
      change F s (-r * ν) (r⁻¹ * v + ν) = F s (-r * ν) ((v - -r * ν) / r)
      congr 1
      field_simp
      ring
    rw [hG, Measure.integral_comp_mul_left J, abs_inv, abs_neg]
  have hae : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
    rw [ae_iff]
    simp
  rw [integral_congr_ae (hae.mono fun s hs => hinner s hs), integral_reciprocal_slope t G]
  apply integral_congr_ae
  filter_upwards with μ
  simp only [G, add_sub_cancel_left, inv_inv]
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with ν
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with v
  rw [show -(μ⁻¹) * ν = -ν / μ by rw [div_eq_mul_inv]; ring]

/-- The line transform with row kernel `K` in line coordinates. -/
noncomputable def lineTransform (K : ℝ → ℝ → ℝ → ℂ) (f : Plane → ℂ) (z : Plane) : ℂ :=
  ∫ u : ℝ, K z.1 z.2 u * f (u, z.2 + z.1 * u)

/-- The normalized bounded-test pairing values, with zero adjoined. -/
def lineTransformTestValues (E : Set Plane) (K : ℝ → ℝ → ℝ → ℂ) : Set ℝ :=
  {r | r = 0 ∨ ∃ f g : Plane → ℂ, Measurable f ∧ Measurable g ∧
    (∃ M : ℝ, ∀ z, ‖f z‖ ≤ M) ∧ (∃ M : ℝ, ∀ z, ‖g z‖ ≤ M) ∧
    (∀ z ∉ E, g z = 0) ∧ eLpNorm f 2 volume ≤ 1 ∧
    (∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ)) = 1 ∧
    r = ‖∫ s : ℝ, ∫ c : ℝ, lineTransform K f (s, c) * star (g (s, c))‖}

/-- The (L^2) norm of the line transform in dual pairing form on bounded
measurable tests. This uses the dense bounded tests of bp:ann:chart. -/
noncomputable def lineTransformDualNorm (E : Set Plane) (K : ℝ → ℝ → ℝ → ℂ) : ℝ :=
  sSup (lineTransformTestValues E K)

private theorem enorm_integral_mul_conj_le {f g : Plane → ℂ} (hf : Measurable f) (hg : Measurable g) :
    ‖∫ z : Plane, f z * star (g z)‖ₑ ≤ eLpNorm f 2 volume * eLpNorm g 2 volume := by
  calc
    _ ≤ ∫⁻ z : Plane, ‖f z * star (g z)‖ₑ := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ z : Plane, ‖f z‖ₑ * ‖g z‖ₑ := by
      apply lintegral_congr
      intro z
      rw [enorm_mul, ← ofReal_norm (star (g z)), norm_star, ofReal_norm]
    _ ≤ (∫⁻ z : Plane, ‖f z‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (∫⁻ z : Plane, ‖g z‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq _ (Real.holderConjugate_iff.mpr (by norm_num))
        hf.enorm.aemeasurable hg.enorm.aemeasurable
    _ = _ := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hg.aestronglyMeasurable]
      simp

/-- The adjoint pairing agrees with the physical row transform for bounded
measurable tests (blueprint bp:ann:chart). -/
theorem lineTransform_pairing_eq_adjoint {B Mk Mf Mg : ℝ}
    {K : ℝ → ℝ → ℝ → ℂ} {f g : Plane → ℂ}
    (hKm : Measurable (fun p : ℝ × Plane => K p.1 p.2.1 p.2.2))
    (hf : Measurable f) (hg : Measurable g)
    (hfB : ∀ z, ‖f z‖ ≤ Mf) (hgB : ∀ z, ‖g z‖ ≤ Mg)
    (hKB : ∀ s c u, ‖K s c u‖ ≤ Mk)
    (hKs : ∀ s c u, K s c u ≠ 0 → |s| ≤ B ∧ |c| ≤ B ∧ |u| ≤ B) :
    (∫ s : ℝ, ∫ c : ℝ, lineTransform K f (s, c) * star (g (s, c))) =
      ∫ z : Plane, f z * star (lineTransformAdjoint K g z) := by
  have h := lineTransform_adjoint_pairing K f g
    (integrable_lineTransform_pairing hKm hf hg hfB hgB hKB hKs)
  convert h using 1
  · apply integral_congr_ae
    filter_upwards with s
    apply integral_congr_ae
    filter_upwards with c
    simp only [lineTransform]
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with u
    ring
  · apply integral_congr_ae
    filter_upwards with z
    change f z * starRingEnd ℂ (∫ s : ℝ, star (K s (z.2 - s * z.1) z.1) * g (s, z.2 - s * z.1)) = _
    rw [← integral_conj]
    congr 1
    apply integral_congr_ae
    filter_upwards with s
    simp [mul_comm]

/-- A lower bound for the dual pairing norm produces a near-maximizing
unit output test (blueprint bp:ann:chart). -/
theorem exists_lineDualTest_of_le_dualNorm {B Mk ε : ℝ} (hε : 0 < ε)
    {E : Set Plane} {K : ℝ → ℝ → ℝ → ℂ}
    (hKm : Measurable (fun p : ℝ × Plane => K p.1 p.2.1 p.2.2))
    (hKB : ∀ s c u, ‖K s c u‖ ≤ Mk)
    (hKs : ∀ s c u, K s c u ≠ 0 → |s| ≤ B ∧ |c| ≤ B ∧ |u| ≤ B)
    (hNorm : ε ≤ lineTransformDualNorm E K) :
    ∃ g : Plane → ℂ, Measurable g ∧ (∀ z ∉ E, g z = 0) ∧
      (∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ)) = 1 ∧
      ENNReal.ofReal (ε / 2) ≤ eLpNorm (lineTransformAdjoint K g) 2 volume := by
  by_contra hnone
  have hup : lineTransformDualNorm E K ≤ ε / 2 := by
    unfold lineTransformDualNorm
    refine csSup_le ?_ ?_
    · exact ⟨0, Or.inl rfl⟩
    intro r hr
    rcases hr with hr | ⟨f, g, hf, hg, ⟨Mf, hfB⟩, ⟨Mg, hgB⟩, hgs, hfunit, hgunit, rfl⟩
    · rw [hr]
      linarith
    · rw [lineTransform_pairing_eq_adjoint hKm hf hg hfB hgB hKB hKs]
      by_contra hbad
      apply hnone
      refine ⟨g, hg, hgs, hgunit, ?_⟩
      have hbound := enorm_integral_mul_conj_le hf (lineTransformAdjoint_stronglyMeasurable hKm hg).measurable
      rw [← ofReal_norm] at hbound
      exact (ENNReal.ofReal_le_ofReal (le_of_not_ge hbad)).trans
        (hbound.trans ((mul_le_mul_left hfunit _).trans_eq (one_mul _)))
  linarith

private theorem lineTransformTestValues_le {B : ℝ} (hB : 0 ≤ B) (C : NNReal)
    {E : Set Plane} {K : ℝ → ℝ → ℝ → ℂ}
    (hE : E ⊆ Icc (-B) B ×ˢ Icc (-B) B)
    (hKm : Measurable (fun p : ℝ × Plane => K p.1 p.2.1 p.2.2))
    (hKB : ∀ s c u, ‖K s c u‖ ≤ C)
    (hKs : ∀ s c u, K s c u ≠ 0 → |s| ≤ B ∧ |c| ≤ B ∧ |u| ≤ B) :
    ((C : ℝ≥0∞) * (∫⁻ x, boundedTransverseMajorant B (2 * B) x ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) *
      (volume (Icc (-B) B ×ˢ Icc (-B) B)) ^ (1 / 6 : ℝ)).toReal ∈
      upperBounds (lineTransformTestValues E K) := by
  let S := Icc (-B) B ×ˢ Icc (-B) B
  let D := (C : ℝ≥0∞) * (∫⁻ x, boundedTransverseMajorant B (2 * B) x ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ)
  have hSf : volume S < ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hD : D < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (lintegral_boundedTransverseMajorant_rpow_lt_top hB (by positivity : 0 ≤ 2 * B)).ne)
  have hfin : D * (volume S) ^ (1 / 6 : ℝ) < ⊤ :=
    ENNReal.mul_lt_top hD (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hSf.ne)
  intro r hr
  rcases hr with hr | ⟨f, g, hf, hg, ⟨Mf, hfB⟩, ⟨Mg, hgB⟩, hgs, hfunit, hgunit, rfl⟩
  · rw [hr]
    exact ENNReal.toReal_nonneg
  · rw [lineTransform_pairing_eq_adjoint hKm hf hg hfB hgB hKB hKs]
    have hgs' : Function.support g ⊆ S := Function.support_subset_iff'.2
      (fun z hz => hgs z (fun he => hz (hE he)))
    have hpq : (3 / 2 : ℝ≥0∞) ≤ 2 :=
      (ENNReal.div_le_iff (by norm_num) (by simp)).2 (by norm_num)
    have htest : eLpNorm g 2 volume = 1 := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hg.aestronglyMeasurable]
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, hgunit, ENNReal.one_rpow]
    have htest' : eLpNorm g (3 / 2) volume ≤ (volume S) ^ (1 / 6 : ℝ) := by
      have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict S)
        hpq hg.aestronglyMeasurable
      rw [Measure.restrict_apply_univ, eLpNorm_restrict_eq_of_support_subset hg.aestronglyMeasurable hgs',
        eLpNorm_restrict_eq_of_support_subset hg.aestronglyMeasurable hgs', htest, one_mul] at h
      norm_num [ENNReal.toReal_div] at h
      exact h
    have hKe (s c u : ℝ) : ‖K s c u‖ₑ ≤ (C : ℝ≥0∞) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hKB _ _ _)
    have hKs' (s c u : ℝ) (hu : B < |u|) : K s c u = 0 := by
      by_contra hn
      exact (not_le_of_gt hu) (hKs _ _ _ hn).2.2
    have hgsL (s c : ℝ) (hs : B < |s|) : g (s, c) = 0 :=
      Function.support_subset_iff'.1 hgs' _ (fun h => (not_le_of_gt hs) (abs_le.mpr h.1))
    have hbound := enorm_integral_mul_conj_le hf (lineTransformAdjoint_stronglyMeasurable hKm hg).measurable
    have hAdj := lineTransformAdjoint_eLpNorm_le C hKm hg hKe hKs' hgsL
    have h' := hbound.trans ((mul_le_mul_left hfunit _).trans_eq (one_mul _))
    have h'' := h'.trans (hAdj.trans (mul_le_mul_right htest' D))
    have hreal := ENNReal.toReal_mono hfin.ne h''
    rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hreal

/-- The bounded-test dual norm is finite, with the bound from the
(L^{3/2})-to-(L^2) adjoint estimate on the output box (bp:ann:chart). -/
theorem lineTransformDualNorm_le {B : ℝ} (hB : 0 ≤ B) (C : NNReal)
    {E : Set Plane} {K : ℝ → ℝ → ℝ → ℂ}
    (hE : E ⊆ Icc (-B) B ×ˢ Icc (-B) B)
    (hKm : Measurable (fun p : ℝ × Plane => K p.1 p.2.1 p.2.2))
    (hKB : ∀ s c u, ‖K s c u‖ ≤ C)
    (hKs : ∀ s c u, K s c u ≠ 0 → |s| ≤ B ∧ |c| ≤ B ∧ |u| ≤ B) :
    lineTransformDualNorm E K ≤
      ((C : ℝ≥0∞) * (∫⁻ x, boundedTransverseMajorant B (2 * B) x ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) *
        (volume (Icc (-B) B ×ˢ Icc (-B) B)) ^ (1 / 6 : ℝ)).toReal :=
  csSup_le ⟨0, Or.inl rfl⟩ (lineTransformTestValues_le hB C hE hKm hKB hKs)

theorem lineTransform_measurable {K : ℝ → ℝ → ℝ → ℂ} {f : Plane → ℂ}
    (hKm : Measurable (fun p : ℝ × Plane => K p.1 p.2.1 p.2.2))
    (hf : Measurable f) : Measurable (lineTransform K f) := by
  unfold lineTransform
  apply StronglyMeasurable.measurable
  have hm : Measurable (fun p : Plane × ℝ =>
      K p.1.1 p.1.2 p.2 * f (p.2, p.1.2 + p.1.1 * p.2)) :=
    (hKm.comp (show Measurable (fun p : Plane × ℝ => (p.1.1, (p.1.2, p.2))) by
      fun_prop)).mul (hf.comp (show Measurable (fun p : Plane × ℝ =>
      (p.2, p.1.2 + p.1.1 * p.2)) by fun_prop))
  exact hm.stronglyMeasurable.integral_prod_right'

theorem lineTransform_norm_le {B : ℝ} {C : NNReal} {M : ℝ}
    {K : ℝ → ℝ → ℝ → ℂ} {f : Plane → ℂ}
    (hfB : ∀ z, ‖f z‖ ≤ M)
    (hKB : ∀ s c u, ‖K s c u‖ ≤ C)
    (hKs : ∀ s c u, K s c u ≠ 0 → |u| ≤ B) (z : Plane) :
    ‖lineTransform K f z‖ ≤ (C * M) * volume.real (Icc (-B) B) := by
  apply norm_integral_le_of_box_support measurableSet_Icc measure_Icc_lt_top
  · intro u _
    rw [norm_mul]
    exact mul_le_mul (hKB _ _ _) (hfB _) (norm_nonneg _) C.coe_nonneg
  · intro u hu
    have hz : K z.1 z.2 u = 0 := by
      by_contra hne
      exact hu (abs_le.mp (hKs _ _ _ hne))
    simp [hz]

private theorem lineTransform_smul (K : ℝ → ℝ → ℝ → ℂ) (a : ℝ) (f : Plane → ℂ) :
    lineTransform K (a • f) = a • lineTransform K f := by
  ext z : 1
  simp only [lineTransform, Pi.smul_apply, mul_smul_comm, integral_smul]

private theorem integrable_lineTransform_integrand {B : ℝ} {C : NNReal}
    {K : ℝ → ℝ → ℝ → ℂ} {f : Plane → ℂ}
    (hKm : Measurable (fun p : ℝ × Plane => K p.1 p.2.1 p.2.2))
    (hf : Measurable f) (hfi : Integrable f volume)
    (hKB : ∀ s c u, ‖K s c u‖ ≤ C)
    (hKs : ∀ s c u, K s c u ≠ 0 → |s| ≤ B) :
    Integrable (fun p : Plane × ℝ => K p.1.1 p.1.2 p.2 *
      f (p.2, p.1.2 + p.1.1 * p.2)) (volume.prod volume) := by
  let I := Icc (-B) B
  let F (p : ℝ × Plane) := K p.1 p.2.1 p.2.2 * f (p.2.2, p.2.1 + p.1 * p.2.2)
  have hI : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hM : MeasurePreserving (fun p : ℝ × Plane => (p.1, (p.2.2, p.2.1 + p.1 * p.2.2)))
      ((volume.restrict I).prod volume) ((volume.restrict I).prod volume) := by
    refine (MeasurePreserving.id (volume.restrict I)).skew_product (g := fun s (z : Plane) =>
      (z.2, z.1 + s * z.2)) (by fun_prop) ?_
    refine Filter.Eventually.of_forall fun s => ?_
    have hswap : MeasurePreserving (Prod.swap : Plane → Plane) volume volume := by
      rw [Measure.volume_eq_prod]
      exact Measure.measurePreserving_swap
    exact ((measurePreserving_lineCoordinateEquiv s).comp hswap).map_eq
  have hG := hM.integrable_comp_of_integrable
    ((integrable_const (C : ℝ) (μ := volume.restrict I)).mul_prod hfi.norm)
  have hFr : Integrable F ((volume.restrict I).prod volume) := by
    refine hG.mono' (hKm.mul (hf.comp (by fun_prop))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    exact (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (hKB _ _ _) (norm_nonneg _))
  have hF : Integrable F volume := by
    rw [← Measure.restrict_univ (μ := (volume : Measure Plane)), Measure.prod_restrict,
      ← Measure.volume_eq_prod] at hFr
    refine ((integrable_indicator_iff (measurableSet_Icc.prod MeasurableSet.univ)).2 hFr).congr
      (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ I ×ˢ (univ : Set Plane)
    · exact indicator_of_mem hp _
    · have hk : K p.1 p.2.1 p.2.2 = 0 := by
        by_contra hn
        exact hp ⟨abs_le.mp (hKs _ _ _ hn), mem_univ _⟩
      rw [indicator_of_notMem hp]
      simp [F, hk]
  have ha : MeasurePreserving (MeasurableEquiv.prodAssoc : (Plane × ℝ) ≃ᵐ ℝ × Plane)
      (volume.prod volume) volume := by
    repeat rw [Measure.volume_eq_prod]
    exact measurePreserving_prodAssoc _ _ _
  exact ha.integrable_comp_of_integrable hF

private theorem lineTransform_eLpNorm_le_of_bounded {B M : ℝ} (hB : 0 ≤ B) (C : NNReal)
    {E : Set Plane} {K : ℝ → ℝ → ℝ → ℂ} {f : Plane → ℂ}
    (hE : E ⊆ Icc (-B) B ×ˢ Icc (-B) B)
    (hKm : Measurable (fun p : ℝ × Plane => K p.1 p.2.1 p.2.2))
    (hKB : ∀ s c u, ‖K s c u‖ ≤ C)
    (hKs : ∀ s c u, K s c u ≠ 0 → |s| ≤ B ∧ |c| ≤ B ∧ |u| ≤ B)
    (hKE : ∀ s c u, (s,c) ∉ E → K s c u = 0)
    (hf : Measurable f) (hfB : ∀ z, ‖f z‖ ≤ M) (hf2 : MemLp f 2 volume) :
    eLpNorm (lineTransform K f) 2 volume ≤
      ENNReal.ofReal (lineTransformDualNorm E K) * eLpNorm f 2 volume := by
  let S := Icc (-B) B ×ˢ Icc (-B) B
  let T := lineTransform K f
  let N := lineTransformDualNorm E K
  have hbd : BddAbove (lineTransformTestValues E K) :=
    ⟨_, lineTransformTestValues_le hB C hE hKm hKB hKs⟩
  have hN : 0 ≤ N := le_csSup hbd (Or.inl rfl)
  have hTm : Measurable T := lineTransform_measurable hKm hf
  have hTb := lineTransform_norm_le hfB hKB (fun s c u h => (hKs s c u h).2.2)
  have hTs (z : Plane) (hz : z ∉ E) : T z = 0 := by
    simp [T, lineTransform, hKE z.1 z.2 _ hz]
  have hTs' : Function.support T ⊆ S := Function.support_subset_iff'.2
    (fun z hz => hTs z (fun he => hz (hE he)))
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have : IsFiniteMeasure ((volume : Measure Plane).restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hSc.measure_lt_top⟩
  have hTf : eLpNorm T 2 volume < ⊤ := by
    rw [← eLpNorm_restrict_eq_of_support_subset hTm.aestronglyMeasurable hTs']
    have ht : MemLp T 2 (volume.restrict S) :=
      (memLp_const ((C * M : ℝ) * volume.real (Icc (-B) B))).mono'
        hTm.aestronglyMeasurable (Filter.Eventually.of_forall hTb)
    exact ht.eLpNorm_lt_top
  let a := (eLpNorm f 2 volume).toReal
  let b := (eLpNorm T 2 volume).toReal
  have ha : ENNReal.ofReal a = eLpNorm f 2 volume := ENNReal.ofReal_toReal hf2.eLpNorm_ne_top
  have hb' : ENNReal.ofReal b = eLpNorm T 2 volume := ENNReal.ofReal_toReal hTf.ne
  rw [← hb', ← ha, ← ENNReal.ofReal_mul hN]
  change ENNReal.ofReal b ≤ ENNReal.ofReal (N * a)
  apply ENNReal.ofReal_le_ofReal
  by_cases hb : b = 0
  · exact hb.le.trans (mul_nonneg hN ENNReal.toReal_nonneg)
  have hbpos : 0 < b := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hb)
  apply le_of_forall_pos_le_add
  intro η hη
  let A := a + η / (N + 1)
  have hA : 0 < A := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg
    (div_pos hη (by linarith))
  let f' : Plane → ℂ := A⁻¹ • f
  let g' : Plane → ℂ := b⁻¹ • T
  have hf'm : Measurable f' := hf.const_smul _
  have hg'm : Measurable g' := hTm.const_smul _
  have hf'B (z : Plane) : ‖f' z‖ ≤ A⁻¹ * M := by
    dsimp only [f']
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA.le)]
    gcongr
    exact hfB z
  have hg'B (z : Plane) : ‖g' z‖ ≤ b⁻¹ * ((C * M) * volume.real (Icc (-B) B)) := by
    dsimp only [g']
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbpos.le)]
    gcongr
    exact hTb z
  have hf'u : eLpNorm f' 2 volume ≤ 1 := by
    dsimp only [f']
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr hA.le),
      ← ha, ← ENNReal.ofReal_mul (inv_nonneg.mpr hA.le),
      ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [← div_eq_inv_mul, div_le_one hA]
    exact le_add_of_nonneg_right (div_nonneg hη.le (by linarith))
  have hg'u : eLpNorm g' 2 volume = 1 := by
    dsimp only [g']
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr hbpos.le),
      ← hb', ← ENNReal.ofReal_mul (inv_nonneg.mpr hbpos.le)]
    change ENNReal.ofReal (b⁻¹ * b) = 1
    rw [inv_mul_cancel₀ hb, ENNReal.ofReal_one]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
    hg'm.aestronglyMeasurable, show (2 : ℝ≥0∞).toReal = 2 by norm_num] at hg'u
  have hg'u' := congrArg (fun x : ℝ≥0∞ => x ^ (2 : ℝ)) hg'u
  rw [← ENNReal.rpow_mul, show 1 / (2 : ℝ) * 2 = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.one_rpow] at hg'u'
  have hTest := le_csSup hbd (show ‖∫ s : ℝ, ∫ c : ℝ,
      lineTransform K f' (s,c) * star (g' (s,c))‖ ∈ lineTransformTestValues E K from
    Or.inr ⟨f', g', hf'm, hg'm, ⟨_, hf'B⟩, ⟨_, hg'B⟩,
      fun z hz => by simp [g', hTs z hz], hf'u, hg'u', rfl⟩)
  have hTi : Integrable (fun z : Plane => T z * star (T z)) volume := by
    refine integrable_of_bounded_on_support hSc.measurableSet hSc.measure_lt_top
      (hTm.mul (Complex.continuous_conj.measurable.comp hTm))
      (((C * M : ℝ) * volume.real (Icc (-B) B)) ^ 2) ?_ ?_
    · intro z
      rw [norm_mul, norm_star, pow_two]
      exact mul_le_mul (hTb z) (hTb z) (norm_nonneg _) ((norm_nonneg _).trans (hTb z))
    · intro z hz
      simp [hTs z (fun he => hz (hE he))]
  have hpair : (∫ s : ℝ, ∫ c : ℝ, lineTransform K f' (s,c) * star (g' (s,c))) =
      (A⁻¹ * b⁻¹) • (∫ z : Plane, T z * star (T z)) := by
    have hp : ∀ z : Plane, lineTransform K f' z * star (g' z) =
        (A⁻¹ * b⁻¹) • (T z * star (T z)) := by
      intro z
      simp only [f', g', lineTransform_smul, Pi.smul_apply, T, Complex.real_smul,
        star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    simp_rw [hp, integral_smul]
    congr 1
    rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
    rw [Measure.volume_eq_prod] at hTi
    exact (integral_prod _ hTi).symm
  rw [hpair, norm_smul, Real.norm_of_nonneg (by positivity),
    norm_integral_mul_conj_eq_eLpNorm_sq hTm.stronglyMeasurable] at hTest
  change A⁻¹ * b⁻¹ * b ^ 2 ≤ N at hTest
  have hba : b / A ≤ N := by
    convert hTest using 1
    field_simp
  calc
    b ≤ N * A := (div_le_iff₀ hA).mp hba
    _ ≤ N * a + η := by
      dsimp [A]
      rw [mul_add, ← mul_div_assoc]
      apply add_le_add_right
      apply (div_le_iff₀ (by linarith : 0 < N + 1)).2
      nlinarith

/-- The bounded-test norm controls the actual line transform on integrable
square-integrable inputs. Integrability is available after localizing the
physical input to the annulus rectangle. -/
theorem lineTransform_eLpNorm_le {B : ℝ} (hB : 0 ≤ B) (C : NNReal)
    {E : Set Plane} {K : ℝ → ℝ → ℝ → ℂ} {f : Plane → ℂ}
    (hE : E ⊆ Icc (-B) B ×ˢ Icc (-B) B)
    (hKm : Measurable (fun p : ℝ × Plane => K p.1 p.2.1 p.2.2))
    (hKB : ∀ s c u, ‖K s c u‖ ≤ C)
    (hKs : ∀ s c u, K s c u ≠ 0 → |s| ≤ B ∧ |c| ≤ B ∧ |u| ≤ B)
    (hKE : ∀ s c u, (s,c) ∉ E → K s c u = 0)
    (hf : Measurable f) (hfi : Integrable f volume) (hf2 : MemLp f 2 volume) :
    eLpNorm (lineTransform K f) 2 volume ≤
      ENNReal.ofReal (lineTransformDualNorm E K) * eLpNorm f 2 volume := by
  let U (n : ℕ) := {z : Plane | ‖f z‖ ≤ (n : ℝ)}
  let F (n : ℕ) := (U n).indicator f
  have hFm (n : ℕ) : Measurable (F n) :=
    hf.indicator (measurableSet_le hf.norm measurable_const)
  have hFn (n : ℕ) (z : Plane) : ‖F n z‖ ≤ ‖f z‖ := by
    by_cases hz : z ∈ U n
    · simp [F, indicator_of_mem hz]
    · simp [F, indicator_of_notMem hz]
  have hFb (n : ℕ) (z : Plane) : ‖F n z‖ ≤ (n : ℝ) := by
    by_cases hz : z ∈ U n
    · simpa [F, indicator_of_mem hz] using (show ‖f z‖ ≤ (n : ℝ) from hz)
    · simp [F, indicator_of_notMem hz]
  have hFlim (z : Plane) : Filter.Tendsto (fun n => F n z) Filter.atTop (𝓝 (f z)) := by
    obtain ⟨n, hn⟩ := exists_nat_ge ‖f z‖
    have he : (fun _ : ℕ => f z) =ᶠ[Filter.atTop] (fun n => F n z) := by
      filter_upwards [Filter.eventually_ge_atTop n] with m hm
      have hz : z ∈ U m := hn.trans (Nat.cast_le.mpr hm)
      exact (indicator_of_mem hz f).symm
    exact tendsto_const_nhds.congr' he
  have hbod := integrable_lineTransform_integrand hKm hf hfi hKB
    (fun s c u hn => (hKs s c u hn).1)
  apply Lp.eLpNorm_le_of_ae_tendsto (u := Filter.atTop)
    (f := fun n => lineTransform K (F n))
  · exact Filter.Eventually.of_forall fun n =>
      (lineTransform_eLpNorm_le_of_bounded hB C hE hKm hKB hKs hKE
        (hFm n) (hFb n) (hf2.of_le (hFm n).aestronglyMeasurable
          (Filter.Eventually.of_forall (hFn n)))).trans
        (mul_le_mul_right (eLpNorm_mono (hFm n).aestronglyMeasurable (hFn n)) _)
  · exact fun n => (lineTransform_measurable hKm (hFm n)).aestronglyMeasurable
  · exact (lineTransform_measurable hKm hf).aestronglyMeasurable
  · filter_upwards [hbod.prod_right_ae] with z hz
    unfold lineTransform
    apply tendsto_integral_of_dominated_convergence (fun u =>
      ‖K z.1 z.2 u * f (u, z.2 + z.1 * u)‖)
    · intro n
      have hKz : Measurable (fun u : ℝ => K z.1 z.2 u) :=
        hKm.comp (show Measurable (fun u : ℝ => (z.1, (z.2, u))) by fun_prop)
      have hFz : Measurable (fun u : ℝ => F n (u, z.2 + z.1 * u)) :=
        (hFm n).comp (show Measurable (fun u : ℝ => (u, z.2 + z.1 * u)) by fun_prop)
      exact (hKz.mul hFz).aestronglyMeasurable
    · exact hz.norm
    · intro n
      exact Filter.Eventually.of_forall fun u => by
        simp only [norm_mul]
        exact mul_le_mul_of_nonneg_left (hFn n _) (norm_nonneg _)
    · exact Filter.Eventually.of_forall fun u => tendsto_const_nhds.mul (hFlim _)

/-- Multiply a smooth line amplitude by a fixed cutoff on the line-coordinate box. -/
theorem exists_smoothLineAmplitude (R : ℝ) (hR : 1 ≤ R) {A : ℝ × Plane → ℂ}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) :
    ∃ (W : ℝ × Plane → ℂ) (T : NNReal) (U : ℝ), ContDiff ℝ (⊤ : ℕ∞) W ∧
      (∀ z, ‖W z‖ ≤ T) ∧ (∀ z, ‖fderiv ℝ W z‖ ≤ U) ∧
      (∀ z, W z ≠ 0 → |z.1| ≤ R + 1 ∧ |z.2.1| ≤ R + 1 ∧ |z.2.2| ≤ R + 1) ∧
      (∀ z, |z.1| ≤ R → |z.2.1| ≤ R → |z.2.2| ≤ R → W z = A z) ∧
      (∀ z, A z = 0 → W z = 0) := by
  let χ : ContDiffBump (0 : ℝ × Plane) := ⟨R, R+1, by linarith, by linarith⟩
  let W (z : ℝ × Plane) := χ z • A z
  have hW : ContDiff ℝ (⊤ : ℕ∞) W := χ.contDiff.smul hA
  have hWc : HasCompactSupport W := by
    apply HasCompactSupport.of_support_subset_isCompact χ.hasCompactSupport
    intro z hz
    apply subset_tsupport _ _
    by_contra h
    exact hz (show W z = 0 by simp [W, Function.notMem_support.mp h])
  have bound {V : Type} [NormedAddCommGroup V] {F : ℝ × Plane → V}
      (hF : Continuous F) (hFc : HasCompactSupport F) : ∃ L : NNReal, ∀ z, ‖F z‖ ≤ L := by
    obtain ⟨L, hL⟩ := hFc.bddAbove_image hF.norm.continuousOn
    refine ⟨⟨max L 0, le_max_right _ _⟩, fun z => ?_⟩
    by_cases hz : z ∈ tsupport F
    · exact (hL ⟨z, hz, rfl⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
      exact le_max_right _ _
  obtain ⟨T,hTb⟩ := bound hW.continuous hWc
  obtain ⟨U,hUb⟩ := bound (hW.continuous_fderiv (by simp)) (hWc.fderiv ℝ)
  refine ⟨W,T,U,hW,hTb,hUb,?_,?_,fun z hz => by simp [W, hz]⟩
  · intro z hz
    have hc : χ z ≠ 0 := fun h => hz (by simp [W, h])
    have hm : z ∈ Metric.ball 0 χ.rOut := χ.support_eq ▸ hc
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff, max_lt_iff] at hm
    exact ⟨hm.1.le, hm.2.1.le, hm.2.2.le⟩
  · intro z hs hc hu
    have hz : z ∈ Metric.closedBall 0 χ.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff, max_le_iff]
      exact ⟨hs,hc,hu⟩
    simp [W, χ.one_of_mem_closedBall hz]

end Auto
