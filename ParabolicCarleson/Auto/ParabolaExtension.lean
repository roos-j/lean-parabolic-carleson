/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import ParabolicCarleson.Auto.FourierIntegralPlancherel
public import ParabolicCarleson.Auto.QuadraticOscillation
public import ParabolicCarleson.Auto.WeightedPlaneLineTransform

/-!
# Parabola extension and its sixth moment

The two moments and the rotated parameter triples give the sixth-moment
identity. A Schwartz reproducing kernel yields the corresponding uniform
bound on the extension. See bp:ann:six in the local blueprint.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace Auto

local notation "Plane" => ℝ × ℝ

/-- The Euclidean space of triples of parabola parameters. -/
abbrev ParabolaTriple := EuclideanSpace ℝ (Fin 3)

/-- An explicit orthogonal frame whose first vector is the diagonal axis
of the collision rotations (blueprint bp:ann:six). -/
noncomputable def parabolaCollisionFrame : Fin 3 → ParabolaTriple :=
  ![WithLp.toLp 2 ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3],
    WithLp.toLp 2 ![1 / Real.sqrt 2, -1 / Real.sqrt 2, 0],
    WithLp.toLp 2 ![1 / Real.sqrt 6, 1 / Real.sqrt 6, -2 / Real.sqrt 6]]

theorem orthonormal_parabolaCollisionFrame : Orthonormal ℝ parabolaCollisionFrame := by
  rw [orthonormal_iff_ite]
  intro i j
  have h₂ : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h₃ : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h₆ : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h₂' : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have h₃' : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have h₆' : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  fin_cases i <;> fin_cases j <;>
    rw [EuclideanSpace.inner_eq_star_dotProduct] <;>
    simp [parabolaCollisionFrame, dotProduct, Fin.sum_univ_three] <;>
    field_simp [h₂', h₃', h₆'] <;> nlinarith

/-- Orthonormal coordinates adapted to the two collision invariants. -/
noncomputable def parabolaCollisionBasis : OrthonormalBasis (Fin 3) ℝ ParabolaTriple := by
  let b := basisOfLinearIndependentOfCardEqFinrank
    orthonormal_parabolaCollisionFrame.linearIndependent (finrank_euclideanSpace (𝕜 := ℝ)).symm
  exact b.toOrthonormalBasis (by
    simpa [b, coe_basisOfLinearIndependentOfCardEqFinrank] using orthonormal_parabolaCollisionFrame)

theorem parabolaCollisionBasis_eq_frame (i : Fin 3) :
    parabolaCollisionBasis i = parabolaCollisionFrame i := by
  simp [parabolaCollisionBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Cartesian coordinates in the collision frame. -/
noncomputable def parabolaCollisionCartesian (s x y : ℝ) : ParabolaTriple :=
  parabolaCollisionBasis.repr.symm (WithLp.toLp 2 ![s, x, y])

/-- The two moments in the collision frame are the axial coordinate and
the Euclidean norm squared (blueprint bp:ann:six). -/
theorem parabolaCollisionCartesian_moments (s x y : ℝ) :
    (∑ i, (parabolaCollisionCartesian s x y).ofLp i) = Real.sqrt 3 * s ∧
      (∑ i, (parabolaCollisionCartesian s x y).ofLp i ^ 2) = s ^ 2 + x ^ 2 + y ^ 2 := by
  let V := parabolaCollisionCartesian s x y
  have hrepr : parabolaCollisionBasis.repr V = WithLp.toLp 2 ![s, x, y] :=
    parabolaCollisionBasis.repr.apply_symm_apply _
  have h₀ := congrArg (fun v : ParabolaTriple => v.ofLp 0) hrepr
  rw [parabolaCollisionBasis.repr_apply_apply, parabolaCollisionBasis_eq_frame,
    EuclideanSpace.inner_eq_star_dotProduct] at h₀
  have h₃ : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  constructor
  · simp [dotProduct, parabolaCollisionFrame, Fin.sum_univ_three] at h₀ ⊢
    field_simp [h₃] at h₀
    linarith
  · have hv := EuclideanSpace.norm_sq_eq V
    have hn : ‖V‖ = ‖WithLp.toLp 2 ![s, x, y]‖ := by
      rw [← hrepr, LinearIsometryEquiv.norm_map]
    rw [hn, EuclideanSpace.norm_sq_eq] at hv
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hv.symm

/-- Polar coordinates in the plane perpendicular to the diagonal axis. -/
noncomputable def parabolaCollisionPolar (s ρ τ : ℝ) : ParabolaTriple :=
  parabolaCollisionCartesian s (ρ * Real.cos τ) (ρ * Real.sin τ)

/-- In polar coordinates, the quadratic moment is (s^2+ho^2). -/
theorem parabolaCollisionPolar_moments (s ρ τ : ℝ) :
    (∑ i, (parabolaCollisionPolar s ρ τ).ofLp i) = Real.sqrt 3 * s ∧
      (∑ i, (parabolaCollisionPolar s ρ τ).ofLp i ^ 2) = s ^ 2 + ρ ^ 2 := by
  obtain ⟨h₁, h₂⟩ := parabolaCollisionCartesian_moments s (ρ * Real.cos τ) (ρ * Real.sin τ)
  refine ⟨h₁, h₂.trans ?_⟩
  calc
    _ = s ^ 2 + ρ ^ 2 * (Real.cos τ ^ 2 + Real.sin τ ^ 2) := by ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- The Cartesian collision coordinates preserve Lebesgue volume. -/
noncomputable def parabolaCollisionCartesianEquiv : (ℝ × Plane) ≃ᵐ ParabolaTriple :=
  ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow.symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.trans
      ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).trans parabolaCollisionBasis.measurableEquiv.symm))

theorem measurePreserving_parabolaCollisionCartesianEquiv :
    MeasurePreserving parabolaCollisionCartesianEquiv volume volume := by
  have h₂ := (volume_preserving_finTwoArrow ℝ).symm (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ Plane)
  have h₃ := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
  have hprod : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ Plane).symm)
      volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod h₂
  exact (parabolaCollisionBasis.measurePreserving_measurableEquiv.symm _).comp
    ((PiLp.volume_preserving_toLp (Fin 3)).comp (h₃.comp hprod))

theorem parabolaCollisionCartesianEquiv_apply (s x y : ℝ) :
    parabolaCollisionCartesianEquiv (s, (x, y)) = parabolaCollisionCartesian s x y := by
  change parabolaCollisionBasis.repr.symm (WithLp.toLp 2
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
      (s, (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ Plane).symm (x, y)))) =
    parabolaCollisionBasis.repr.symm (WithLp.toLp 2 ![s, x, y])
  apply congrArg parabolaCollisionBasis.repr.symm
  apply congrArg (WithLp.toLp 2)
  funext i
  fin_cases i <;> rfl

/-- The quadratic radial substitution on a plane perpendicular to the
axis (blueprint bp:ann:six). -/
private theorem integral_parabolaCollision_radius (s : ℝ) (G : ℝ → ℂ) :
    (∫ ρ : ℝ in Ioi 0, ρ • G (s ^ 2 + ρ ^ 2)) =
      (1 / 2 : ℝ) • ∫ T : ℝ in Ioi (s ^ 2), G T := by
  let f (ρ : ℝ) := s ^ 2 + ρ ^ 2
  have him : f '' Ioi (0 : ℝ) = Ioi (s ^ 2) := by
    ext T
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      exact lt_add_of_pos_right _ (sq_pos_of_pos hρ)
    · intro hT
      refine ⟨Real.sqrt (T - s ^ 2), Real.sqrt_pos.mpr (sub_pos.mpr hT), ?_⟩
      unfold f
      rw [Real.sq_sqrt (sub_nonneg.mpr hT.le)]
      ring
  have hd (ρ : ℝ) (_ : ρ ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt f (2 * ρ) (Ioi 0) ρ := by
    simpa [f] using (((hasDerivAt_id ρ).pow 2).const_add (s ^ 2)).hasDerivWithinAt
  have hi : InjOn f (Ioi (0 : ℝ)) := by
    intro x hx y hy h
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    change s ^ 2 + x ^ 2 = s ^ 2 + y ^ 2 at h
    nlinarith [sq_nonneg (x - y)]
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi G
  rw [him] at h
  rw [h, ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro ρ hρ
  dsimp only
  rw [smul_smul, abs_of_nonneg (mul_nonneg (by norm_num) (le_of_lt hρ))]
  congr 1
  ring

private theorem norm_parabolaCollisionPolar_sq (s ρ τ : ℝ) :
    ‖parabolaCollisionPolar s ρ τ‖ ^ 2 = s ^ 2 + ρ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [Real.norm_eq_abs, sq_abs] using (parabolaCollisionPolar_moments s ρ τ).2

/-- The volume formula in the collision variables `(S,T,τ)`.
The angle is taken on the polar chart of Mathlib, `(-π,π)`
(blueprint bp:ann:six). -/
theorem integral_parabolaCollision_moments {F : ParabolaTriple → ℂ} (hF : Measurable F)
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (hFb : ∀ V, ‖F V‖ ≤ M)
    (hFs : ∀ V, B < ‖V‖ → F V = 0) :
    (∫ V : ParabolaTriple, F V) =
      (1 / (2 * Real.sqrt 3) : ℝ) •
        ∫ S : ℝ, ∫ T in Ioi ((S / Real.sqrt 3) ^ 2),
          ∫ τ in Ioo (-Real.pi) Real.pi,
            F (parabolaCollisionPolar (S / Real.sqrt 3)
              (Real.sqrt (T - (S / Real.sqrt 3) ^ 2)) τ) := by
  let E := parabolaCollisionCartesianEquiv
  have hint : Integrable F volume := by
    have hK : IsCompact (Metric.closedBall (0 : ParabolaTriple) B) := isCompact_closedBall _ _
    apply integrable_of_bounded_on_support hK.measurableSet hK.measure_lt_top hF M hFb
    intro V hV
    apply hFs
    simpa [Metric.mem_closedBall, dist_zero_right] using hV
  have hcomp := measurePreserving_parabolaCollisionCartesianEquiv.integrable_comp_of_integrable hint
  have h₀ :
      (∫ V : ParabolaTriple, F V) = ∫ s : ℝ, ∫ z : Plane, F (parabolaCollisionCartesian s z.1 z.2) := by
    rw [← measurePreserving_parabolaCollisionCartesianEquiv.integral_comp' F]
    rw [Measure.volume_eq_prod] at hcomp ⊢
    change (∫ z : ℝ × Plane, (F ∘ parabolaCollisionCartesianEquiv) z ∂volume.prod volume) = _
    rw [integral_prod _ hcomp]
    apply integral_congr_ae
    filter_upwards with s
    apply integral_congr_ae
    filter_upwards with z
    exact congrArg F (parabolaCollisionCartesianEquiv_apply s z.1 z.2)
  rw [h₀]
  let G (s : ℝ) (T : ℝ) := ∫ τ in Ioo (-Real.pi) Real.pi,
    F (parabolaCollisionPolar s (Real.sqrt (T - s ^ 2)) τ)
  have hinner (s : ℝ) :
      (∫ z : Plane, F (parabolaCollisionCartesian s z.1 z.2)) =
        (1 / 2 : ℝ) • ∫ T in Ioi (s ^ 2), G s T := by
    let f (z : Plane) := F (parabolaCollisionCartesian s z.1 z.2)
    let J (p : Plane) := p.1 • F (parabolaCollisionPolar s p.1 p.2)
    have hJm : Measurable J := by
      apply measurable_fst.smul
      apply hF.comp
      have h := E.measurable.comp (show Measurable (fun p : Plane =>
        (s, (p.1 * Real.cos p.2, p.1 * Real.sin p.2))) by fun_prop)
      change Measurable (fun p : Plane => parabolaCollisionCartesianEquiv
        (s, (p.1 * Real.cos p.2, p.1 * Real.sin p.2))) at h
      simpa only [parabolaCollisionCartesianEquiv_apply, parabolaCollisionPolar] using h
    let U := Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
    let S := Icc (-B) B ×ˢ Icc (-Real.pi) Real.pi
    have hU : MeasurableSet U := measurableSet_Ioi.prod measurableSet_Ioo
    have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
    have hJi : IntegrableOn J U volume := by
      apply (integrable_indicator_iff hU).1
      refine integrable_of_bounded_on_support hS.measurableSet hS.measure_lt_top
        (hJm.indicator hU) (B * M) ?_ ?_
      · intro p
        by_cases hp : p ∈ U
        · rw [indicator_of_mem hp]
          by_cases hρ : B < p.1
          · have hn : B < ‖parabolaCollisionPolar s p.1 p.2‖ := by
              have hsq := norm_parabolaCollisionPolar_sq s p.1 p.2
              by_contra h
              have hh := pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt h) 2
              nlinarith [sq_nonneg s]
            simp [J, hFs _ hn, mul_nonneg hB hM]
          · unfold J
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp.1]
            exact mul_le_mul (le_of_not_gt hρ) (hFb _) (norm_nonneg _) hB
        · rw [indicator_of_notMem hp, norm_zero]
          positivity
      · intro p hp
        by_cases hpu : p ∈ U
        · rw [indicator_of_mem hpu]
          have hρ : B < p.1 := by
            by_contra h
            exact hp ⟨⟨(neg_nonpos.mpr hB).trans (le_of_lt hpu.1), le_of_not_gt h⟩,
              ⟨hpu.2.1.le, hpu.2.2.le⟩⟩
          have hn : B < ‖parabolaCollisionPolar s p.1 p.2‖ := by
            have hsq := norm_parabolaCollisionPolar_sq s p.1 p.2
            by_contra h
            have hh := pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt h) 2
            nlinarith [sq_nonneg s]
          simp [J, hFs _ hn]
        · exact indicator_of_notMem hpu _
    have hpolar : (∫ z : Plane, f z) = ∫ p in U, J p :=
      (integral_comp_polarCoord_symm f).symm
    change (∫ z : Plane, f z) = _
    rw [hpolar]
    rw [Measure.volume_eq_prod] at hJi ⊢
    rw [setIntegral_prod J hJi]
    simp_rw [J, integral_smul]
    rw [← integral_parabolaCollision_radius s (G s)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro ρ hρ
    dsimp only [G]
    rw [add_sub_cancel_left, Real.sqrt_sq hρ.le]
  simp_rw [hinner, integral_smul]
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hscale := Measure.integral_comp_inv_mul_left (fun s => ∫ T in Ioi (s ^ 2), G s T) (Real.sqrt 3)
  rw [abs_of_pos hsqrt] at hscale
  have h := congrArg (fun x : ℂ => (Real.sqrt 3)⁻¹ • x) hscale
  rw [smul_smul, inv_mul_cancel₀ hsqrt.ne', one_smul] at h
  rw [← h, smul_smul]
  rw [show (1 / 2 : ℝ) * (Real.sqrt 3)⁻¹ = 1 / (2 * Real.sqrt 3) by field_simp]
  simp only [G, div_eq_mul_inv, mul_comm]

/-- The two moments preserved by a parabola collision. -/
def parabolaCollisionMoments (V : ParabolaTriple) : Plane :=
  (∑ i, V.ofLp i, ∑ i, V.ofLp i ^ 2)

/-- The density of the pushforward of an integrand by the two moments. -/
noncomputable def parabolaMomentDensity (F : ParabolaTriple → ℂ) (z : Plane) : ℂ :=
  if (z.1 / Real.sqrt 3) ^ 2 < z.2 then
    (1 / (2 * Real.sqrt 3) : ℝ) • ∫ τ in Ioo (-Real.pi) Real.pi,
      F (parabolaCollisionPolar (z.1 / Real.sqrt 3)
        (Real.sqrt (z.2 - (z.1 / Real.sqrt 3) ^ 2)) τ)
  else 0

private theorem parabolaCollisionPolar_measurable :
    Measurable (fun z : ℝ × Plane => parabolaCollisionPolar z.1 z.2.1 z.2.2) := by
  have hm := parabolaCollisionCartesianEquiv.measurable.comp (show Measurable
    (fun z : ℝ × Plane => (z.1, (z.2.1 * Real.cos z.2.2, z.2.1 * Real.sin z.2.2))) by fun_prop)
  change Measurable (fun z : ℝ × Plane => parabolaCollisionCartesianEquiv
    (z.1, (z.2.1 * Real.cos z.2.2, z.2.1 * Real.sin z.2.2))) at hm
  simpa only [parabolaCollisionCartesianEquiv_apply, parabolaCollisionPolar] using hm

theorem measurable_parabolaMomentDensity {F : ParabolaTriple → ℂ} (hF : Measurable F) :
    Measurable (parabolaMomentDensity F) := by
  unfold parabolaMomentDensity
  refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_snd) ?_ measurable_const
  let P (p : Plane × ℝ) := (p.1.1 / Real.sqrt 3,
    (Real.sqrt (p.1.2 - (p.1.1 / Real.sqrt 3) ^ 2), p.2))
  have hP : Measurable P := by unfold P; fun_prop
  have hm := hF.comp (parabolaCollisionPolar_measurable.comp hP)
  have h : StronglyMeasurable (fun z : Plane => ∫ τ in Ioo (-Real.pi) Real.pi,
      F (parabolaCollisionPolar (z.1 / Real.sqrt 3)
        (Real.sqrt (z.2 - (z.1 / Real.sqrt 3) ^ 2)) τ)) :=
    hm.stronglyMeasurable.integral_prod_right'
  exact (measurable_const (a := (1 / (2 * Real.sqrt 3) : ℝ))).smul h.measurable

theorem norm_parabolaMomentDensity_le {F : ParabolaTriple → ℂ} {M : ℝ}
    (hM : ∀ V, ‖F V‖ ≤ M) (z : Plane) :
    ‖parabolaMomentDensity F z‖ ≤ (1 / (2 * Real.sqrt 3)) * (M * (2 * Real.pi)) := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  unfold parabolaMomentDensity
  split_ifs
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := norm_integral_le_of_norm_le_const
      (μ := volume.restrict (Ioo (-Real.pi) Real.pi))
      (f := fun τ => F (parabolaCollisionPolar (z.1 / Real.sqrt 3)
        (Real.sqrt (z.2 - (z.1 / Real.sqrt 3) ^ 2)) τ))
      (C := M) (Filter.Eventually.of_forall fun _ => hM _)
    rwa [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), show Real.pi - -Real.pi = 2 * Real.pi by ring] at h
  · rw [norm_zero]
    positivity

theorem parabolaMomentDensity_support {F : ParabolaTriple → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ V, B < ‖V‖ → F V = 0) (z : Plane) (hz : parabolaMomentDensity F z ≠ 0) :
    |z.1| ≤ Real.sqrt 3 * B ∧ 0 ≤ z.2 ∧ z.2 ≤ B ^ 2 := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hdom : (z.1 / Real.sqrt 3) ^ 2 < z.2 := by
    by_contra h
    exact hz (by simp [parabolaMomentDensity, h])
  have hpos : 0 ≤ z.2 := (sq_nonneg _).trans hdom.le
  have hb : z.2 ≤ B ^ 2 := by
    by_contra hh
    have hzero (τ : ℝ) : F (parabolaCollisionPolar (z.1 / Real.sqrt 3)
        (Real.sqrt (z.2 - (z.1 / Real.sqrt 3) ^ 2)) τ) = 0 := by
      apply hF
      have hsq := norm_parabolaCollisionPolar_sq (z.1 / Real.sqrt 3)
        (Real.sqrt (z.2 - (z.1 / Real.sqrt 3) ^ 2)) τ
      rw [Real.sq_sqrt (sub_nonneg.mpr hdom.le), add_sub_cancel] at hsq
      by_contra hn
      exact hh (hsq ▸ pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt hn) 2)
    exact hz (by simp [parabolaMomentDensity, hdom, hzero])
  refine ⟨?_, hpos, hb⟩
  have hb' : |z.1 / Real.sqrt 3| ≤ B := by
    have hh := (abs_nonneg (z.1 / Real.sqrt 3))
    have heq : |z.1 / Real.sqrt 3| ^ 2 = (z.1 / Real.sqrt 3) ^ 2 := sq_abs _
    nlinarith [hdom.le.trans hb]
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs] at hb'
  simpa [mul_comm] using hb'

private theorem parabolaCollisionMoments_measurable : Measurable parabolaCollisionMoments := by
  have h : ∀ i : Fin 3, Measurable (fun V : ParabolaTriple => V.ofLp i) := fun i =>
    (measurable_pi_apply i).comp (PiLp.volume_preserving_ofLp (Fin 3)).measurable
  unfold parabolaCollisionMoments
  fun_prop

/-- The pushforward density formula tested against any bounded measurable
function of the two moments (blueprint bp:ann:six). -/
theorem integral_parabolaMomentDensity_mul {F : ParabolaTriple → ℂ} (hF : Measurable F)
    {B M N : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hFb : ∀ V, ‖F V‖ ≤ M) (hFs : ∀ V, B < ‖V‖ → F V = 0)
    {G : Plane → ℂ} (hG : Measurable G) (hGb : ∀ z, ‖G z‖ ≤ N) :
    (∫ V : ParabolaTriple, F V * G (parabolaCollisionMoments V)) =
      ∫ z : Plane, parabolaMomentDensity F z * G z := by
  have hc : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hb (V : ParabolaTriple) : ‖F V * G (parabolaCollisionMoments V)‖ ≤ M * N := by
    rw [norm_mul]
    exact mul_le_mul (hFb V) (hGb _) (norm_nonneg _) hM
  have hzero (V : ParabolaTriple) (hv : B < ‖V‖) : F V * G (parabolaCollisionMoments V) = 0 := by
    rw [hFs V hv, zero_mul]
  have hm : Measurable (fun V : ParabolaTriple => F V * G (parabolaCollisionMoments V)) :=
    hF.mul (hG.comp parabolaCollisionMoments_measurable)
  rw [integral_parabolaCollision_moments hm hB (mul_nonneg hM hN) hb hzero]
  have hd : Integrable (fun z => parabolaMomentDensity F z * G z) volume := by
    let S := Icc (-(Real.sqrt 3 * B)) (Real.sqrt 3 * B) ×ˢ Icc 0 (B ^ 2)
    have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
    let C := (1 / (2 * Real.sqrt 3)) * (M * (2 * Real.pi))
    refine integrable_of_bounded_on_support hS.measurableSet hS.measure_lt_top
      ((measurable_parabolaMomentDensity hF).mul hG) (C * N) ?_ ?_
    · intro z
      rw [norm_mul]
      exact mul_le_mul (norm_parabolaMomentDensity_le hFb z) (hGb _) (norm_nonneg _) (by positivity)
    · intro z hz
      have hz' : parabolaMomentDensity F z = 0 := by
        by_contra hh
        obtain ⟨hx, hy, hy'⟩ := parabolaMomentDensity_support hB hFs z hh
        exact hz ⟨abs_le.mp hx, hy, hy'⟩
      rw [hz', zero_mul]
  rw [Measure.volume_eq_prod] at hd ⊢
  rw [integral_prod _ hd, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with S
  have heq : (fun T : ℝ => parabolaMomentDensity F (S, T) * G (S, T)) =
      (Ioi ((S / Real.sqrt 3) ^ 2)).indicator (fun T : ℝ =>
        (1 / (2 * Real.sqrt 3) : ℝ) •
          ((∫ τ in Ioo (-Real.pi) Real.pi,
            F (parabolaCollisionPolar (S / Real.sqrt 3)
              (Real.sqrt (T - (S / Real.sqrt 3) ^ 2)) τ)) * G (S, T))) := by
    funext T
    unfold parabolaMomentDensity
    by_cases hT : (S / Real.sqrt 3) ^ 2 < T
    · simp only [ite_eq_left hT, indicator_of_mem (show T ∈ Ioi _ from hT), smul_mul_assoc]
    · simp only [ite_eq_right hT, zero_mul, indicator_of_notMem (show T ∉ Ioi _ from hT)]
  rw [heq, integral_indicator measurableSet_Ioi, integral_smul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro T hT
  dsimp only
  rw [← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro τ _
  dsimp only
  obtain ⟨h₁, h₂⟩ := parabolaCollisionPolar_moments (S / Real.sqrt 3)
    (Real.sqrt (T - (S / Real.sqrt 3) ^ 2)) τ
  have heq' : parabolaCollisionMoments (parabolaCollisionPolar (S / Real.sqrt 3)
      (Real.sqrt (T - (S / Real.sqrt 3) ^ 2)) τ) = (S, T) := by
    unfold parabolaCollisionMoments
    rw [h₁, h₂, Real.sq_sqrt (sub_nonneg.mpr (le_of_lt hT)), add_sub_cancel]
    congr 1
    field_simp
  rw [heq']

/-- The extension operator on the parabola with the blueprint character. -/
noncomputable def parabolaExtension (F : ℝ → ℂ) (z : Plane) : ℂ :=
  ∫ v : ℝ, F v * quadraticCharacter (z.1 * v + z.2 * v ^ 2)

/-- The product of the three input functions in the collision formula. -/
def parabolaTripleProduct (F : ℝ → ℂ) (V : ParabolaTriple) : ℂ :=
  ∏ i : Fin 3, F (V.ofLp i)

private theorem measurable_parabolaTripleProduct {F : ℝ → ℂ} (hF : Measurable F) :
    Measurable (parabolaTripleProduct F) := by
  unfold parabolaTripleProduct
  apply Finset.measurable_prod
  intro i _
  exact hF.comp ((measurable_pi_apply i).comp (PiLp.volume_preserving_ofLp (Fin 3)).measurable)

private theorem norm_parabolaTripleProduct_le {F : ℝ → ℂ} {M : ℝ}
    (hM : ∀ v, ‖F v‖ ≤ M) (V : ParabolaTriple) : ‖parabolaTripleProduct F V‖ ≤ M ^ 3 := by
  rw [parabolaTripleProduct, norm_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hM (V.ofLp i))).trans_eq (by simp)

theorem parabolaTripleProduct_support {F : ℝ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ v, B < |v| → F v = 0) (V : ParabolaTriple) (hV : 3 * B < ‖V‖) :
    parabolaTripleProduct F V = 0 := by
  by_contra hn
  have hi (i : Fin 3) : |V.ofLp i| ≤ B := by
    by_contra hb
    exact hn (Finset.prod_eq_zero (Finset.mem_univ i) (hF _ (lt_of_not_ge hb)))
  have hsq : ‖V‖ ^ 2 ≤ 3 * B ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3)))
      (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hi i) 2)
    simpa only [Real.norm_eq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat] using h
  nlinarith [norm_nonneg V]

theorem prod_quadraticCharacter_eq_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ) :
    (∏ i ∈ s, quadraticCharacter (p i)) = quadraticCharacter (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quadraticCharacter]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, quadraticCharacter_add]

/-- The cube of the parabola extension is the inverse Fourier integral
of the moment density (blueprint bp:ann:six). -/
theorem parabolaExtension_cube_eq_density {F : ℝ → ℂ} (hF : Measurable F)
    {B M : ℝ} (hB : 0 ≤ B) (hM : ∀ v, ‖F v‖ ≤ M)
    (hFs : ∀ v, B < |v| → F v = 0) (z : Plane) :
    parabolaExtension F z ^ 3 =
      ∫ ξ : Plane, quadraticCharacter (ξ.1 * z.1 + ξ.2 * z.2) *
        parabolaMomentDensity (parabolaTripleProduct F) ξ := by
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let f (v : ℝ) := F v * quadraticCharacter (z.1 * v + z.2 * v ^ 2)
  let G (ξ : Plane) := quadraticCharacter (ξ.1 * z.1 + ξ.2 * z.2)
  have hG : Measurable G := by unfold G quadraticCharacter; fun_prop
  have hGb (ξ : Plane) : ‖G ξ‖ ≤ 1 := (norm_quadraticCharacter _).le
  have hprod :
      (∫ V : ParabolaTriple, ∏ i : Fin 3, f (V.ofLp i)) = (∫ v : ℝ, f v) ^ 3 := by
    rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp'
      (f := MeasurableEquiv.toLp 2 (Fin 3 → ℝ))]
    change (∫ V : Fin 3 → ℝ, ∏ i : Fin 3, f (V i)) = _
    rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin 3 => f)]
    simp
  change (∫ v : ℝ, f v) ^ 3 = ∫ ξ : Plane, G ξ * parabolaMomentDensity (parabolaTripleProduct F) ξ
  rw [← hprod]
  have heq (V : ParabolaTriple) :
      (∏ i : Fin 3, f (V.ofLp i)) = parabolaTripleProduct F V * G (parabolaCollisionMoments V) := by
    unfold f G parabolaTripleProduct parabolaCollisionMoments
    rw [Finset.prod_mul_distrib, prod_quadraticCharacter_eq_sum]
    congr 2
    simp only [Finset.sum_add_distrib, Finset.sum_mul, mul_comm z.1, mul_comm z.2]
  simp_rw [heq, integral_parabolaMomentDensity_mul (measurable_parabolaTripleProduct hF)
    (show 0 ≤ 3 * B by positivity) (pow_nonneg hM₀ _) (by norm_num : 0 ≤ (1 : ℝ))
    (norm_parabolaTripleProduct_le hM) (parabolaTripleProduct_support hB hFs) hG hGb]
  simp only [mul_comm]

open scoped FourierTransform SchwartzMap TemperedDistribution RealInnerProductSpace

/-- The Euclidean frequency plane for the Fourier transform. -/
abbrev ParabolaFrequency := EuclideanSpace ℝ (Fin 2)

/-- Coordinate identification of the Euclidean frequency space with the
physical frequency plane. -/
noncomputable def parabolaFrequencyEquiv : ParabolaFrequency ≃ᵐ Plane :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

theorem measurePreserving_parabolaFrequencyEquiv :
    MeasurePreserving parabolaFrequencyEquiv volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private theorem parabolaFrequencyEquiv_inner (x y : ParabolaFrequency) :
    inner ℝ x y = (parabolaFrequencyEquiv x).1 * (parabolaFrequencyEquiv y).1 +
      (parabolaFrequencyEquiv x).2 * (parabolaFrequencyEquiv y).2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [parabolaFrequencyEquiv, dotProduct, Fin.sum_univ_two, mul_comm]

private theorem parabolaMomentDensity_integrable_memLp {F : ParabolaTriple → ℂ}
    {B M : ℝ} (hB : 0 ≤ B) (hF : Measurable F) (hFb : ∀ V, ‖F V‖ ≤ M)
    (hFs : ∀ V, B < ‖V‖ → F V = 0) :
    Integrable (parabolaMomentDensity F) volume ∧ MemLp (parabolaMomentDensity F) 2 volume := by
  let S := Icc (-(Real.sqrt 3 * B)) (Real.sqrt 3 * B) ×ˢ Icc 0 (B ^ 2)
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hm := measurable_parabolaMomentDensity hF
  have hs : ∀ z ∉ S, parabolaMomentDensity F z = 0 := by
    intro z hz
    by_contra hn
    obtain ⟨hx, hy, hy'⟩ := parabolaMomentDensity_support hB hFs z hn
    exact hz ⟨abs_le.mp hx, hy, hy'⟩
  refine ⟨integrable_of_bounded_on_support hSc.measurableSet hSc.measure_lt_top hm _
    (norm_parabolaMomentDensity_le hFb) hs, ?_⟩
  rw [memLp_iff, ← eLpNorm_restrict_eq_of_support_subset (s := S) hm.aestronglyMeasurable
    (Function.support_subset_iff'.2 hs)]
  have : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hSc.measure_lt_top⟩
  exact (MemLp.of_bound hm.aestronglyMeasurable _
    (Filter.Eventually.of_forall (norm_parabolaMomentDensity_le hFb))).eLpNorm_lt_top

private theorem parabolaExtension_measurable {F : ℝ → ℂ} (hF : Measurable F) :
    Measurable (parabolaExtension F) := by
  have hchar : Continuous quadraticCharacter := by unfold quadraticCharacter; fun_prop
  have hm : Measurable (fun p : Plane × ℝ => F p.2 *
      quadraticCharacter (p.1.1 * p.2 + p.1.2 * p.2 ^ 2)) := by fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- The sixth-power integral equals the squared (L^2) norm of the
pushforward density (blueprint bp:ann:six). -/
theorem parabolaExtension_sixth_eq_density {F : ℝ → ℂ} (hF : Measurable F)
    {B M : ℝ} (hB : 0 ≤ B) (hM : ∀ v, ‖F v‖ ≤ M)
    (hFs : ∀ v, B < |v| → F v = 0) :
    MemLp (parabolaExtension F) 6 volume ∧
    (∫ z : Plane, ‖parabolaExtension F z‖ ^ 6) =
      ∫ ξ : Plane, ‖parabolaMomentDensity (parabolaTripleProduct F) ξ‖ ^ 2 := by
  let E := parabolaFrequencyEquiv
  let A := parabolaMomentDensity (parabolaTripleProduct F)
  let a := A ∘ E
  let EF := parabolaExtension F
  have hvol := measurePreserving_parabolaFrequencyEquiv
  have hA := parabolaMomentDensity_integrable_memLp (show 0 ≤ 3 * B by positivity)
    (measurable_parabolaTripleProduct hF) (norm_parabolaTripleProduct_le hM)
    (parabolaTripleProduct_support hB hFs)
  have ha := hvol.integrable_comp_of_integrable hA.1
  have ha₂ := hA.2.comp_measurePreserving hvol
  have hfour (w : ParabolaFrequency) : EF (E w) ^ 3 = 𝓕⁻ a w := by
    rw [Real.fourierInv_eq']
    have h := parabolaExtension_cube_eq_density hF hB hM hFs (E w)
    change EF (E w) ^ 3 = ∫ ξ : Plane, quadraticCharacter (ξ.1 * (E w).1 + ξ.2 * (E w).2) * A ξ at h
    rw [h, ← hvol.integral_comp']
    apply integral_congr_ae
    filter_upwards with ξ
    rw [parabolaFrequencyEquiv_inner, smul_eq_mul]
    rfl
  have hcube : MemLp (fun z => EF z ^ 3) 2 volume := by
    have hE' : MeasurePreserving E volume volume := hvol
    have hinv : MeasurePreserving E.symm volume volume := hE'.symm E
    have hie : MemLp (𝓕⁻ a) 2 volume :=
      (Lp.memLp (𝓕⁻ (ha₂.toLp a) : Lp ℂ 2 volume)).ae_eq (ae_fourierInv_eq_Lp ha ha₂).symm
    have hcomp := hie.comp_measurePreserving hinv
    convert hcomp using 1
    funext z
    change EF z ^ 3 = 𝓕⁻ a (E.symm z)
    rw [← hfour, E.apply_symm_apply]
  constructor
  · have hef : AEStronglyMeasurable EF volume := (parabolaExtension_measurable hF).aestronglyMeasurable
    have hcube_meas : AEStronglyMeasurable (fun z => EF z ^ 3) volume := hef.pow 3
    have hfin := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := 2)
      (by norm_num) (by simp) hcube_meas).1 hcube.eLpNorm_lt_top
    apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := 6) (by norm_num) (by simp) hef).2
    norm_num at hfin ⊢
    simpa only [enorm_pow, ← pow_mul] using hfin
  · have h₁ : (∫ z : Plane, ‖EF z‖ ^ 6) = ∫ w : ParabolaFrequency, ‖𝓕⁻ a w‖ ^ 2 := by
      rw [← hvol.integral_comp' (fun z : Plane => ‖EF z‖ ^ 6)]
      apply integral_congr_ae
      filter_upwards with w
      rw [← hfour, norm_pow, ← pow_mul]
    rw [h₁, integral_sq_norm_fourierInv ha ha₂]
    exact hvol.integral_comp' (fun z : Plane => ‖A z‖ ^ 2)

/-- Rotation of a triple by `θ` around the diagonal axis, in the
orthonormal collision frame (blueprint bp:ann:six). -/
noncomputable def parabolaCollisionRotation (θ : ℝ) (V : ParabolaTriple) : ParabolaTriple :=
  let z := (parabolaCollisionBasis.repr V).ofLp
  parabolaCollisionCartesian (z 0) (Real.cos θ * z 1 - Real.sin θ * z 2)
    (Real.sin θ * z 1 + Real.cos θ * z 2)

theorem parabolaCollisionRotation_polar (θ s ρ τ : ℝ) :
    parabolaCollisionRotation θ (parabolaCollisionPolar s ρ τ) =
      parabolaCollisionPolar s ρ (τ + θ) := by
  unfold parabolaCollisionRotation parabolaCollisionPolar
  have hrepr : parabolaCollisionBasis.repr (parabolaCollisionCartesian s (ρ * Real.cos τ) (ρ * Real.sin τ)) =
      WithLp.toLp 2 ![s, ρ * Real.cos τ, ρ * Real.sin τ] :=
    parabolaCollisionBasis.repr.apply_symm_apply _
  rw [hrepr]
  change parabolaCollisionCartesian s
    (Real.cos θ * (ρ * Real.cos τ) - Real.sin θ * (ρ * Real.sin τ))
    (Real.sin θ * (ρ * Real.cos τ) + Real.cos θ * (ρ * Real.sin τ)) = _
  rw [Real.cos_add, Real.sin_add]
  congr 1 <;> ring

theorem measurable_parabolaCollisionRotation :
    Measurable (fun p : ℝ × ParabolaTriple => parabolaCollisionRotation p.1 p.2) := by
  have hc (i : Fin 3) : Measurable (fun p : ℝ × ParabolaTriple =>
      (parabolaCollisionBasis.repr p.2).ofLp i) :=
    (measurable_pi_apply i).comp ((PiLp.volume_preserving_ofLp (Fin 3)).measurable.comp
      (parabolaCollisionBasis.repr.continuous.measurable.comp measurable_snd))
  let P (p : ℝ × ParabolaTriple) : ℝ × Plane :=
    ((parabolaCollisionBasis.repr p.2).ofLp 0,
      (Real.cos p.1 * (parabolaCollisionBasis.repr p.2).ofLp 1 -
        Real.sin p.1 * (parabolaCollisionBasis.repr p.2).ofLp 2,
        Real.sin p.1 * (parabolaCollisionBasis.repr p.2).ofLp 1 +
        Real.cos p.1 * (parabolaCollisionBasis.repr p.2).ofLp 2))
  have hP : Measurable P := by unfold P; fun_prop
  have h := parabolaCollisionCartesianEquiv.measurable.comp hP
  change Measurable (fun p => parabolaCollisionCartesianEquiv (P p)) at h
  simpa only [P, parabolaCollisionCartesianEquiv_apply, parabolaCollisionRotation] using h

/-- Full-turn angular average is independent of the starting angle. -/
private theorem integral_parabolaCollisionRotation_polar (F : ParabolaTriple → ℂ) (s ρ τ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), F (parabolaCollisionRotation θ (parabolaCollisionPolar s ρ τ))) =
      ∫ x in Ioo (-Real.pi) Real.pi, F (parabolaCollisionPolar s ρ x) := by
  let H (x : ℝ) := F (parabolaCollisionPolar s ρ x)
  have hper : Function.Periodic H (2 * Real.pi) := by
    intro x
    simp [H, parabolaCollisionPolar, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have heq (θ : ℝ) :
      F (parabolaCollisionRotation θ (parabolaCollisionPolar s ρ τ)) = H (τ + θ) :=
    congrArg F (parabolaCollisionRotation_polar θ s ρ τ)
  simp_rw [heq]
  rw [intervalIntegral.integral_comp_add_left, add_zero,
    hper.intervalIntegral_add_eq τ (-Real.pi)]
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]

/-- Expanding the squared density gives the rotational collision
integral (blueprint bp:ann:six). -/
theorem integral_parabolaMomentDensity_energy {F : ParabolaTriple → ℂ}
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (hF : Measurable F)
    (hFb : ∀ V, ‖F V‖ ≤ M) (hFs : ∀ V, B < ‖V‖ → F V = 0) :
    ((∫ z : Plane, ‖parabolaMomentDensity F z‖ ^ 2 : ℝ) : ℂ) =
      (1 / (2 * Real.sqrt 3) : ℝ) •
        ∫ V : ParabolaTriple, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          F V * star (F (parabolaCollisionRotation θ V)) := by
  let c : ℝ := 1 / (2 * Real.sqrt 3)
  let A := parabolaMomentDensity F
  let H (V : ParabolaTriple) := ∫ θ in (0 : ℝ)..(2 * Real.pi), F (parabolaCollisionRotation θ V)
  let L (V : ParabolaTriple) := F V * star (A (parabolaCollisionMoments V))
  let R (V : ParabolaTriple) := c • (F V * star (H V))
  have hc : 0 ≤ c := by unfold c; positivity
  have hφ : 0 ≤ 2 * Real.pi := by positivity
  have hAm := measurable_parabolaMomentDensity hF
  have hHm : Measurable H := by
    have hm := hF.comp (measurable_parabolaCollisionRotation.comp
      (measurable_swap : Measurable (Prod.swap : ParabolaTriple × ℝ → ℝ × ParabolaTriple)))
    have hi := hm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))
    simp only [H, intervalIntegral.integral_of_le hφ]
    exact hi.measurable
  have hHb (V : ParabolaTriple) : ‖H V‖ ≤ M * (2 * Real.pi) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
      (f := fun θ => F (parabolaCollisionRotation θ V)) (C := M) (fun θ _ => hFb _)
    simpa only [sub_zero, abs_of_nonneg hφ] using h
  have hLm : Measurable L :=
    hF.mul (continuous_star.measurable.comp (hAm.comp parabolaCollisionMoments_measurable))
  have hRm : Measurable R :=
    (measurable_const (a := c)).smul (hF.mul (continuous_star.measurable.comp hHm))
  have hLb (V : ParabolaTriple) : ‖L V‖ ≤ M * (c * (M * (2 * Real.pi))) := by
    unfold L
    rw [norm_mul, norm_star]
    exact mul_le_mul (hFb _) (norm_parabolaMomentDensity_le hFb _) (norm_nonneg _) hM
  have hRb (V : ParabolaTriple) : ‖R V‖ ≤ c * (M * (M * (2 * Real.pi))) := by
    unfold R
    rw [norm_smul, Real.norm_of_nonneg hc, norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hFb _) (hHb _) (norm_nonneg _) hM) hc
  have hLs (V : ParabolaTriple) (hV : B < ‖V‖) : L V = 0 := by simp [L, hFs V hV]
  have hRs (V : ParabolaTriple) (hV : B < ‖V‖) : R V = 0 := by simp [R, hFs V hV]
  have hLR : (∫ V : ParabolaTriple, L V) = ∫ V : ParabolaTriple, R V := by
    rw [integral_parabolaCollision_moments hLm hB (by positivity) hLb hLs,
      integral_parabolaCollision_moments hRm hB (by positivity) hRb hRs]
    congr 1
    apply integral_congr_ae
    filter_upwards with S
    apply setIntegral_congr_fun measurableSet_Ioi
    intro T hT
    dsimp only
    apply setIntegral_congr_fun measurableSet_Ioo
    intro τ _
    dsimp only
    let s := S / Real.sqrt 3
    let ρ := Real.sqrt (T - s ^ 2)
    let V := parabolaCollisionPolar s ρ τ
    have hh : s ^ 2 < T := hT
    have hV : parabolaCollisionMoments V = (S, T) := by
      unfold parabolaCollisionMoments V
      obtain ⟨h₁, h₂⟩ := parabolaCollisionPolar_moments s ρ τ
      rw [h₁, h₂, show ρ ^ 2 = T - s ^ 2 from Real.sq_sqrt (sub_nonneg.mpr hh.le), add_sub_cancel]
      congr 1
      dsimp [s]
      field_simp
    have hA : A (parabolaCollisionMoments V) = c • H V := by
      rw [hV]
      unfold A parabolaMomentDensity
      rw [ite_eq_left hh]
      exact congrArg (c • ·) (integral_parabolaCollisionRotation_polar F s ρ τ).symm
    change L V = R V
    simp only [L, R, hA, star_smul, star_trivial, mul_smul_comm]
  have hAb (z : Plane) : ‖star (A z)‖ ≤ c * (M * (2 * Real.pi)) := by
    rw [norm_star]
    exact norm_parabolaMomentDensity_le hFb z
  have hD :
      (∫ z : Plane, A z * star (A z)) = ∫ V : ParabolaTriple, L V :=
    (integral_parabolaMomentDensity_mul hF hB hM
      (N := c * (M * (2 * Real.pi))) (by positivity) hFb hFs
      (continuous_star.measurable.comp hAm) hAb).symm
  have hn (z : Plane) : ((‖A z‖ ^ 2 : ℝ) : ℂ) = A z * star (A z) := by
    rw [Complex.sq_norm]
    exact (Complex.mul_conj _).symm
  change ((∫ z : Plane, ‖A z‖ ^ 2 : ℝ) : ℂ) = _
  rw [← integral_complex_ofReal]
  simp_rw [hn]
  rw [hD, hLR]
  unfold R
  rw [integral_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards with V
  unfold H
  change F V * starRingEnd ℂ (∫ θ in (0 : ℝ)..(2 * Real.pi),
    F (parabolaCollisionRotation θ V)) = _
  rw [← intervalIntegral.intervalIntegral_conj, intervalIntegral.integral_const_mul]
  rfl

/-- The exact sixth-moment collision identity for the parabola
(blueprint bp:ann:six). -/
theorem parabolaSixthMoment {F : ℝ → ℂ} (hF : Measurable F)
    {B M : ℝ} (hB : 0 ≤ B) (hM : ∀ v, ‖F v‖ ≤ M) (hFs : ∀ v, B < |v| → F v = 0) :
    MemLp (parabolaExtension F) 6 volume ∧
    ((∫ z : Plane, ‖parabolaExtension F z‖ ^ 6 : ℝ) : ℂ) =
      (1 / (2 * Real.sqrt 3) : ℝ) •
        ∫ V : ParabolaTriple, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∏ i : Fin 3, F (V.ofLp i) * star (F ((parabolaCollisionRotation θ V).ofLp i)) := by
  obtain ⟨hf, h₁⟩ := parabolaExtension_sixth_eq_density hF hB hM hFs
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨hf, ?_⟩
  rw [h₁, integral_parabolaMomentDensity_energy (show 0 ≤ 3 * B by positivity)
    (pow_nonneg hM₀ _) (measurable_parabolaTripleProduct hF)
    (norm_parabolaTripleProduct_le hM) (parabolaTripleProduct_support hB hFs)]
  congr 1
  apply integral_congr_ae
  filter_upwards with V
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only [parabolaTripleProduct]
  rw [Finset.prod_mul_distrib]
  congr 1
  exact map_prod (starRingEnd ℂ) _ _

/-- The parabola in the Euclidean frequency coordinates. -/
noncomputable def parabolaFrequencyCurve (t : ℝ) : ParabolaFrequency :=
  WithLp.toLp 2 ![t, t ^ 2]

private theorem exists_parabolaSchwartzReproducer (B : ℝ) :
    ∃ ψ : 𝓢(ParabolaFrequency, ℂ),
      ∀ t : ℝ, |t| ≤ B → 𝓕 (ψ : ParabolaFrequency → ℂ) (parabolaFrequencyCurve t) = 1 := by
  let R : ℝ := 1 + B ^ 2 + B ^ 4
  let χ₀ : ContDiffBump (0 : ParabolaFrequency) := ⟨R, R + 1, by unfold R; positivity, by linarith⟩
  let χ₁ (x : ParabolaFrequency) := (χ₀ x : ℂ)
  have hχd : ContDiff ℝ (⊤ : ℕ∞) χ₁ := Complex.ofRealCLM.contDiff.comp χ₀.contDiff
  have hχc : HasCompactSupport χ₁ := by
    have h : Function.support χ₁ = Function.support (χ₀ : ParabolaFrequency → ℝ) := by
      ext x
      simp [χ₁, Function.mem_support]
    simpa only [HasCompactSupport, tsupport, h] using χ₀.hasCompactSupport
  let χ := hχc.toSchwartzMap hχd
  refine ⟨𝓕⁻ χ, ?_⟩
  intro t ht
  rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  change (χ₀ (parabolaFrequencyCurve t) : ℂ) = 1
  have hn : ‖parabolaFrequencyCurve t‖ ≤ R := by
    have hsq : ‖parabolaFrequencyCurve t‖ ^ 2 = |t| ^ 2 + |t| ^ 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖t‖ ^ 2 + ‖t ^ 2‖ ^ 2 = _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, ← pow_mul]
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) ht 2
    have h₄ := pow_le_pow_left₀ (abs_nonneg _) ht 4
    unfold R
    nlinarith [sq_nonneg (‖parabolaFrequencyCurve t‖ - 1)]
  have h := χ₀.one_of_mem_closedBall
    (show parabolaFrequencyCurve t ∈ Metric.closedBall 0 χ₀.rIn by
      rwa [Metric.mem_closedBall, dist_zero_right])
  rw [h]
  norm_num

private theorem integral_parabolaExtension_reproduce {F : ℝ → ℂ} (hf : Measurable F)
    (hFi : Integrable F) {B : ℝ} (hFs : ∀ v, B < |v| → F v = 0)
    (ψ : 𝓢(ParabolaFrequency, ℂ))
    (hψ : ∀ v, |v| ≤ B → 𝓕 (ψ : ParabolaFrequency → ℂ) (parabolaFrequencyCurve v) = 1)
    (z : ParabolaFrequency) :
    (∫ w : ParabolaFrequency, ψ w * parabolaExtension F (parabolaFrequencyEquiv (z - w))) =
      parabolaExtension F (parabolaFrequencyEquiv z) := by
  let c := parabolaFrequencyCurve
  let J (w : ParabolaFrequency) (v : ℝ) := ψ w *
    (F v * quadraticCharacter (inner ℝ (c v) (z - w)))
  have hJ : Integrable (Function.uncurry J) ((volume : Measure ParabolaFrequency).prod volume) := by
    have hψi : Integrable (ψ : ParabolaFrequency → ℂ) volume := ψ.integrable
    have hb := hψi.norm.mul_prod hFi.norm
    refine hb.mono ?_ ?_
    · have hm : Measurable (Function.uncurry J) := by
        have hc : Continuous c := by
          unfold c parabolaFrequencyCurve
          fun_prop
        have hchar : Continuous quadraticCharacter := by unfold quadraticCharacter; fun_prop
        have hψm := ψ.continuous.measurable
        change Measurable (fun p : ParabolaFrequency × ℝ => ψ p.1 *
          (F p.2 * quadraticCharacter (inner ℝ (c p.2) (z - p.1))))
        fun_prop
      exact hm.aestronglyMeasurable
    · filter_upwards with p
      change ‖ψ p.1 * (F p.2 * quadraticCharacter (inner ℝ (c p.2) (z - p.1)))‖ ≤ _
      simp [norm_mul, norm_quadraticCharacter]
  have hphase (w : ParabolaFrequency) (v : ℝ) :
      (parabolaFrequencyEquiv w).1 * v + (parabolaFrequencyEquiv w).2 * v ^ 2 =
        inner ℝ (c v) w := by
    rw [parabolaFrequencyEquiv_inner]
    have hc : parabolaFrequencyEquiv (c v) = (v, v ^ 2) := rfl
    rw [hc]
    ring
  have hfour (v : ℝ) :
      (∫ w : ParabolaFrequency, ψ w * quadraticCharacter (-(inner ℝ (c v) w))) =
        𝓕 (ψ : ParabolaFrequency → ℂ) (c v) := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with w
    rw [real_inner_comm (c v) w]
    unfold quadraticCharacter
    simp only [smul_eq_mul]
    rw [show 2 * Real.pi * -(inner ℝ (c v) w) = -2 * Real.pi * inner ℝ (c v) w by ring]
    exact mul_comm _ _
  calc
    _ = ∫ w : ParabolaFrequency, ∫ v : ℝ, J w v := by
      apply integral_congr_ae
      filter_upwards with w
      unfold parabolaExtension
      simp_rw [hphase]
      rw [← integral_const_mul]
    _ = ∫ v : ℝ, ∫ w : ParabolaFrequency, J w v := integral_integral_swap hJ
    _ = ∫ v : ℝ, F v * quadraticCharacter (inner ℝ (c v) z) *
        𝓕 (ψ : ParabolaFrequency → ℂ) (c v) := by
      apply integral_congr_ae
      filter_upwards with v
      rw [← hfour, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with w
      unfold J
      rw [inner_sub_right, sub_eq_add_neg, quadraticCharacter_add]
      ring
    _ = _ := by
      unfold parabolaExtension
      apply integral_congr_ae
      filter_upwards with v
      rw [hphase]
      by_cases hv : |v| ≤ B
      · rw [hψ v hv, mul_one]
      · rw [hFs v (lt_of_not_ge hv), zero_mul, zero_mul]

/-- A fixed Schwartz cutoff reproduces the parabola extension and yields
the (L^infty) bound by its (L^6) norm (blueprint bp:ann:six). -/
theorem parabolaExtension_sup_le_sixth (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℝ → ℂ) (M : ℝ), Measurable F →
      (∀ v, ‖F v‖ ≤ M) → (∀ v, B < |v| → F v = 0) →
      ∀ z : Plane, ‖parabolaExtension F z‖ ≤ C * (eLpNorm (parabolaExtension F) 6 volume).toReal := by
  obtain ⟨ψ, hψ⟩ := exists_parabolaSchwartzReproducer B
  let q := ENNReal.ofReal (6 / 5 : ℝ)
  have hψq := ψ.memLp q (volume : Measure ParabolaFrequency)
  let C := max 1 (eLpNorm (ψ : ParabolaFrequency → ℂ) q volume).toReal
  refine ⟨C, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro F M hF hFM hFs z
  let E := parabolaFrequencyEquiv
  let f := parabolaExtension F
  let a := f ∘ E
  let x := E.symm z
  have hfm := parabolaExtension_measurable hF
  have hFi : Integrable F := by
    refine integrable_of_bounded_on_support (S := Icc (-B) B) measurableSet_Icc measure_Icc_lt_top hF M hFM ?_
    intro v hv
    exact hFs _ (lt_of_not_ge (fun h => hv (abs_le.mp h)))
  have hvol := measurePreserving_parabolaFrequencyEquiv
  have hf6 := (parabolaExtension_sixth_eq_density hF hB hFM hFs).1
  have ha6 := hf6.comp_measurePreserving hvol
  have hnorm : eLpNorm a 6 volume = eLpNorm f 6 volume :=
    eLpNorm_comp_measurePreserving hfm.aestronglyMeasurable hvol
  have hrep := integral_parabolaExtension_reproduce hF hFi hFs ψ hψ x
  change (∫ w : ParabolaFrequency, ψ w * a (x - w)) = a x at hrep
  have he : a x = f z := congrArg f (E.apply_symm_apply z)
  have hholder : Real.HolderConjugate (6 / 5 : ℝ) 6 := Real.holderConjugate_iff.mpr (by norm_num)
  have hψm := ψ.continuous.measurable
  have ham : Measurable a := hfm.comp E.measurable
  have hg : Measurable (fun w : ParabolaFrequency => a (x - w)) := ham.comp (by fun_prop)
  have hbound : ‖a x‖ₑ ≤ eLpNorm (ψ : ParabolaFrequency → ℂ) q volume * eLpNorm a 6 volume := by
    rw [← hrep]
    calc
      _ ≤ ∫⁻ w : ParabolaFrequency, ‖ψ w * a (x - w)‖ₑ := enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ w : ParabolaFrequency, ‖ψ w‖ₑ * ‖a (x - w)‖ₑ := by simp only [enorm_mul]
      _ ≤ (∫⁻ w : ParabolaFrequency, ‖ψ w‖ₑ ^ (6 / 5 : ℝ)) ^ (1 / (6 / 5) : ℝ) *
          (∫⁻ w : ParabolaFrequency, ‖a (x - w)‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq _ hholder hψm.enorm.aemeasurable hg.enorm.aemeasurable
      _ = _ := by
        rw [lintegral_sub_left_eq_self (fun w => ‖a w‖ₑ ^ (6 : ℝ)) x]
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [q]) (by simp [q]) hψm.aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) ham.aestronglyMeasurable]
        norm_num [q]
  have hfin : eLpNorm (ψ : ParabolaFrequency → ℂ) q volume * eLpNorm a 6 volume < ⊤ :=
    ENNReal.mul_lt_top hψq.eLpNorm_lt_top ha6.eLpNorm_lt_top
  have hr := ENNReal.toReal_mono hfin.ne hbound
  rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul, he, hnorm] at hr
  exact hr.trans (mul_le_mul_of_nonneg_right (le_max_right ..) ENNReal.toReal_nonneg)

private theorem measurable_parabolaExtension_family {F : Plane → ℝ → ℂ}
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : Plane × Plane => parabolaExtension (F p.1) p.2) := by
  have hchar : Continuous quadraticCharacter := by unfold quadraticCharacter; fun_prop
  have h : Measurable (fun p : (Plane × Plane) × ℝ =>
      F p.1.1 p.2 * quadraticCharacter (p.1.2.1 * p.2 + p.1.2.2 * p.2 ^ 2)) :=
    (hF.comp (show Measurable (fun p : (Plane × Plane) × ℝ => (p.1.1, p.2)) by fun_prop)).mul
      (hchar.measurable.comp (by fun_prop))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- Bounding each sampled frequency by the sixth moment, then applying
Hölder on the set of output parameters (blueprint bp:ann:five). -/
theorem norm_sampledParabolaExtension_integral_le (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Set Plane), MeasurableSet S →
      ∀ (F : Plane → ℝ → ℂ), Measurable (Function.uncurry F) →
      ∀ (M : ℝ), (∀ z v, ‖F z v‖ ≤ M) → (∀ z v, B < |v| → F z v = 0) →
      ∀ (g : Plane → ℂ), (∀ z, ‖g z‖ ≤ 1) → (∀ z ∉ S, g z = 0) →
      ∀ a : Plane → Plane,
      ‖∫ z : Plane, g z * parabolaExtension (F z) (a z)‖ₑ ≤
        ENNReal.ofReal C *
          (∫⁻ z : Plane, ∫⁻ w : Plane, ‖parabolaExtension (F z) w‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) *
          (volume S) ^ (5 / 6 : ℝ) := by
  obtain ⟨C, hC, hsup⟩ := parabolaExtension_sup_le_sixth B hB
  refine ⟨C, hC, ?_⟩
  intro S hS F hF M hM hFs g hg hgs a
  let U (z : Plane) := ∫⁻ w : Plane, ‖parabolaExtension (F z) w‖ₑ ^ (6 : ℝ)
  have hU : Measurable U :=
    ((measurable_parabolaExtension_family hF).enorm.pow_const (6 : ℝ)).lintegral_prod_right'
  have hFz (z : Plane) : Measurable (F z) :=
    hF.comp (show Measurable (fun v : ℝ => (z, v)) by fun_prop)
  have hpoint (z : Plane) :
      ‖g z * parabolaExtension (F z) (a z)‖ₑ ≤ ENNReal.ofReal C * U z ^ (1 / 6 : ℝ) := by
    have hL := (parabolaSixthMoment (hFz z) hB (hM z) (hFs z)).1
    have h := hsup _ M (hFz z) (hM z) (hFs z) (a z)
    have hg' : ‖g z * parabolaExtension (F z) (a z)‖ ≤ ‖parabolaExtension (F z) (a z)‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hg z)
    have h' := ENNReal.ofReal_le_ofReal (hg'.trans h)
    rw [ofReal_norm, ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal hL.eLpNorm_lt_top.ne,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 6) (by norm_num) (by simp)
        (parabolaExtension_measurable (hFz z)).aestronglyMeasurable] at h'
    norm_num at h'
    simpa only [enorm_mul, U, ← ENNReal.rpow_natCast, Nat.cast_ofNat] using h'
  let J (z : Plane) := g z * parabolaExtension (F z) (a z)
  have hJ : S.indicator (fun z => ‖J z‖ₑ) = fun z => ‖J z‖ₑ := by
    funext z
    by_cases hz : z ∈ S
    · exact indicator_of_mem hz _
    · simp [indicator_of_notMem hz, J, hgs z hz]
  have hhold : Real.HolderConjugate (6 : ℝ) (6 / 5 : ℝ) :=
    Real.holderConjugate_iff.mpr (by norm_num)
  have hholder :
      (∫⁻ z in S, U z ^ (1 / 6 : ℝ)) ≤
        (∫⁻ z in S, U z) ^ (1 / 6 : ℝ) * (volume S) ^ (5 / 6 : ℝ) := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) hhold
      (f := fun z => U z ^ (1 / 6 : ℝ)) (g := fun _ => 1)
      (hU.pow_const _).aemeasurable measurable_const.aemeasurable
    have hpow (u : ℝ≥0∞) : (u ^ (1 / 6 : ℝ)) ^ (6 : ℝ) = u := by
      rw [← ENNReal.rpow_mul]
      norm_num
    simpa only [Pi.mul_apply, mul_one, hpow, ENNReal.one_rpow, lintegral_const,
      Measure.restrict_apply_univ, smul_eq_mul, one_mul, show (1 / (6 / 5) : ℝ) = 5 / 6 by norm_num] using h
  calc
    ‖∫ z : Plane, J z‖ₑ ≤ ∫⁻ z : Plane, ‖J z‖ₑ := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ z in S, ‖J z‖ₑ := by rw [← lintegral_indicator hS, hJ]
    _ ≤ ∫⁻ z in S, ENNReal.ofReal C * U z ^ (1 / 6 : ℝ) := lintegral_mono hpoint
    _ = ENNReal.ofReal C * ∫⁻ z in S, U z ^ (1 / 6 : ℝ) := lintegral_const_mul _ (hU.pow_const _)
    _ ≤ ENNReal.ofReal C * (∫⁻ z in S, U z) ^ (1 / 6 : ℝ) * (volume S) ^ (5 / 6 : ℝ) := by
      rw [mul_assoc]
      exact mul_le_mul_right hholder _
    _ ≤ _ := by
      exact mul_le_mul_left (mul_le_mul_right
        (ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self le_rfl) (by norm_num)) _) _

/-- A large sampled pairing forces a large integrated sixth moment
(blueprint bp:ann:five). -/
theorem sampledParabolaExtension_sixth_lower (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Set Plane), MeasurableSet S →
      ∀ (F : Plane → ℝ → ℂ), Measurable (Function.uncurry F) →
      ∀ (M : ℝ), (∀ z v, ‖F z v‖ ≤ M) → (∀ z v, B < |v| → F z v = 0) →
      ∀ (g : Plane → ℂ), (∀ z, ‖g z‖ ≤ 1) → (∀ z ∉ S, g z = 0) →
      ∀ (a : Plane → Plane) (δ : ℝ),
      δ ≤ ‖∫ z : Plane, g z * parabolaExtension (F z) (a z)‖ →
      ENNReal.ofReal δ ^ 6 ≤ ENNReal.ofReal C ^ 6 * (volume S) ^ 5 *
        ∫⁻ z : Plane, ∫⁻ w : Plane, ‖parabolaExtension (F z) w‖ₑ ^ (6 : ℝ) := by
  obtain ⟨C, hC, h⟩ := norm_sampledParabolaExtension_integral_le B hB
  refine ⟨C, hC, ?_⟩
  intro S hS F hF M hM hFs g hg hgs a δ hδ
  have hδ' := ENNReal.ofReal_le_ofReal hδ
  rw [ofReal_norm] at hδ'
  have h' := pow_le_pow_left' (hδ'.trans (h S hS F hF M hM hFs g hg hgs a)) 6
  have hpow (u : ℝ≥0∞) (p : ℝ) : (u ^ p) ^ 6 = u ^ (p * 6) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simp only [mul_pow, hpow] at h'
  norm_num at h'
  simpa only [show (6 : ℝ) = (6 : ℕ) by norm_num, ENNReal.rpow_natCast,
    mul_assoc, mul_left_comm, mul_comm] using h'

set_option maxHeartbeats 650000 in
/-- The integrated sixth moment can be written with the output integral
inside the collision integral (blueprint bp:ann:five). -/
theorem integral_parabolaExtension_family_sixth {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    {S : Set Plane} (hS : IsCompact S) {F : Plane → ℝ → ℂ}
    (hF : Measurable (Function.uncurry F)) (hFb : ∀ z v, ‖F z v‖ ≤ M)
    (hFs : ∀ z v, B < |v| → F z v = 0) (hFz : ∀ z ∉ S, ∀ v, F z v = 0) :
    Integrable (fun z : Plane => ∫ w : Plane, ‖parabolaExtension (F z) w‖ ^ 6) volume ∧
    ((∫ z : Plane, ∫ w : Plane, ‖parabolaExtension (F z) w‖ ^ 6 : ℝ) : ℂ) =
      (1 / (2 * Real.sqrt 3) : ℝ) •
        ∫ V : ParabolaTriple, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z : Plane,
          ∏ i : Fin 3, F z (V.ofLp i) * star (F z ((parabolaCollisionRotation θ V).ofLp i)) := by
  let I := Ioc (0 : ℝ) (2 * Real.pi)
  let ν : Measure ℝ := volume.restrict I
  let μ : Measure ParabolaTriple := volume
  let J (p : Plane × (ParabolaTriple × ℝ)) : ℂ :=
    ∏ i : Fin 3, F p.1 (p.2.1.ofLp i) * star (F p.1 ((parabolaCollisionRotation p.2.2 p.2.1).ofLp i))
  have hJm : Measurable J := by
    have hc (i : Fin 3) : Measurable (fun V : ParabolaTriple => V.ofLp i) :=
      (measurable_pi_apply i).comp (PiLp.volume_preserving_ofLp (Fin 3)).measurable
    have hrmap : Measurable (fun p : Plane × (ParabolaTriple × ℝ) => (p.2.2, p.2.1)) :=
      (measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)
    have hr := measurable_parabolaCollisionRotation.comp hrmap
    change Measurable (fun p : Plane × (ParabolaTriple × ℝ) =>
      parabolaCollisionRotation p.2.2 p.2.1) at hr
    unfold J
    apply Finset.measurable_prod
    intro i _
    have h₁ : Measurable (fun p : Plane × (ParabolaTriple × ℝ) => F p.1 (p.2.1.ofLp i)) :=
      hF.comp (measurable_fst.prodMk ((hc i).comp (measurable_fst.comp measurable_snd)))
    have h₂ : Measurable (fun p : Plane × (ParabolaTriple × ℝ) =>
        F p.1 ((parabolaCollisionRotation p.2.2 p.2.1).ofLp i)) :=
      hF.comp (measurable_fst.prodMk ((hc i).comp hr))
    exact h₁.mul (continuous_star.measurable.comp h₂)
  let T := Metric.closedBall (0 : ParabolaTriple) (3 * B)
  have hT : IsCompact T := isCompact_closedBall _ _
  let U := S ×ˢ (T ×ˢ (univ : Set ℝ))
  have hUm : MeasurableSet U := hS.measurableSet.prod (hT.measurableSet.prod MeasurableSet.univ)
  have hUf : (volume.prod (μ.prod ν)) U < ⊤ := by
    unfold U
    rw [Measure.prod_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top hS.measure_lt_top
      (ENNReal.mul_lt_top hT.measure_lt_top (by
        unfold ν
        rw [Measure.restrict_apply_univ]
        exact measure_Ioc_lt_top))
  have hJ : Integrable J (volume.prod (μ.prod ν)) := by
    refine integrable_of_bounded_on_support hUm hUf hJm ((M * M) ^ 3) ?_ ?_
    · intro p
      unfold J
      rw [norm_prod]
      calc
        _ ≤ ∏ _i : Fin 3, M * M := by
          apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          intro i _
          rw [norm_mul, norm_star]
          exact mul_le_mul (hFb _ _) (hFb _ _) (norm_nonneg _) hM
        _ = _ := by simp
    · intro p hp
      have hz : parabolaTripleProduct (F p.1) p.2.1 = 0 := by
        by_cases h : p.1 ∈ S
        · apply parabolaTripleProduct_support hB (hFs p.1)
          exact lt_of_not_ge (fun hh => hp ⟨h, by simpa [T, Metric.mem_closedBall, dist_zero_right] using hh,
            mem_univ _⟩)
        · unfold parabolaTripleProduct
          exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) (hFz _ h _)
      simp only [J, Finset.prod_mul_distrib]
      change parabolaTripleProduct (F p.1) p.2.1 * _ = _
      rw [hz, zero_mul]
  let A (z : Plane) : ℝ := ∫ w : Plane, ‖parabolaExtension (F z) w‖ ^ 6
  let c := (1 / (2 * Real.sqrt 3) : ℝ)
  have hφ : 0 ≤ 2 * Real.pi := by positivity
  have hrow (z : Plane) : (A z : ℂ) =
      c • ∫ V : ParabolaTriple, ∫ θ : ℝ, J (z, (V, θ)) ∂ν := by
    have hm : Measurable (F z) := hF.comp (show Measurable (fun v : ℝ => (z, v)) by fun_prop)
    simpa only [A, c, ν, I, J, intervalIntegral.integral_of_le hφ] using
      (parabolaSixthMoment hm hB (hFb z) (hFs z)).2
  have hae : (fun z : Plane => (A z : ℂ)) =ᵐ[volume]
      (fun z : Plane => c • ∫ v : ParabolaTriple × ℝ, J (z, v) ∂μ.prod ν) := by
    filter_upwards [hJ.prod_right_ae] with z hz
    rw [hrow, integral_prod _ hz]
  have hAi : Integrable (fun z : Plane => (A z : ℂ)) volume := by
    have h := hJ.integral_prod_left
    exact (Integrable.smul c h).congr hae.symm
  constructor
  · have h := Complex.reCLM.integrable_comp hAi
    simpa [Function.comp_def] using h
  · change ((∫ z : Plane, A z : ℝ) : ℂ) = _
    rw [← integral_complex_ofReal, integral_congr_ae hae, integral_smul]
    congr 1
    rw [← integral_prod J hJ, integral_prod_symm J hJ]
    exact (integral_prod _ hJ.integral_prod_right).trans
      (by simp only [I, ν, μ, intervalIntegral.integral_of_le hφ, J])

end Auto
