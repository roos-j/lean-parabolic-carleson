/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import LeanSpherical.Auto.Spherical.SurfaceMeasureDecay

/-!
# Quadratic oscillatory integral estimates

Uniform primitive and weighted estimates for quadratic phases on the line,
with a planar estimate by affine slicing. See bp:ann:osc in the local blueprint.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Auto

local notation "Plane" => ℝ × ℝ

/-- The small-derivative region of a quadratic is an interval of length
`2 * η / |d|`, where `d` is its constant second derivative
(blueprint bp:ann:osc). -/
theorem volume_quadratic_small_derivative (a d η : ℝ) (hd : d ≠ 0) :
    volume {x : ℝ | |a + d * x| ≤ η} = ENNReal.ofReal (2 * η / |d|) := by
  let c := -a / d
  let r := η / |d|
  have haff (x : ℝ) : a + d * x = d * (x - c) := by
    dsimp [c]
    field_simp
    ring
  have heq : {x : ℝ | |a + d * x| ≤ η} = Icc (c - r) (c + r) := by
    ext x
    rw [mem_ofPred_eq, haff, abs_mul, mul_comm, ← le_div_iff₀ (abs_pos.mpr hd), abs_le]
    change -r ≤ x - c ∧ x - c ≤ r ↔ c - r ≤ x ∧ x ≤ c + r
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [heq, Real.volume_Icc]
  congr 1
  dsimp [r]
  ring

/-- Uniform primitive bound on the positive half-line for a pure quadratic
phase, using the quadratic tail estimate from lean-spherical (bp:ann:osc). -/
theorem norm_pure_quadratic_integral_nonneg {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 < c) :
    ‖∫ t in a..b, Complex.exp (((c * t ^ 2 : ℝ) : ℂ) * Complex.I)‖ ≤
      2 * (Real.sqrt c)⁻¹ := by
  let r := (Real.sqrt c)⁻¹
  have hsqrt : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hr : 0 < r := inv_pos.mpr hsqrt
  have hscale : (c * r)⁻¹ = r := by
    dsimp [r]
    apply inv_injective
    simp only [inv_inv]
    exact (mul_inv_eq_iff_eq_mul₀ hsqrt.ne').2 (by nlinarith [Real.sq_sqrt hc.le])
  let F (t : ℝ) := Complex.exp (((c * t ^ 2 : ℝ) : ℂ) * Complex.I)
  have hcont : Continuous F := by unfold F; fun_prop
  have htrivial {x y : ℝ} (h : x ≤ y) : ‖∫ t in x..y, F t‖ ≤ y - x := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y)
      (f := F) (C := 1) fun t _ => (Complex.norm_exp_ofReal_mul_I (c * t ^ 2)).le
    simpa only [one_mul, abs_of_nonneg (sub_nonneg.mpr ‹x ≤ y›)] using h
  change ‖∫ t in a..b, F t‖ ≤ 2 * r
  by_cases h₁ : r ≤ a
  · calc
      _ ≤ (c * a)⁻¹ := Spherical.SurfaceMeasureDecay.quadratic_phase_tail_norm_le_inv
        (hr.trans_le h₁) hab hc
      _ ≤ (c * r)⁻¹ := inv_anti₀ (mul_pos hc hr) (mul_le_mul_of_nonneg_left h₁ hc.le)
      _ ≤ _ := by rw [hscale]; linarith
  · by_cases h₂ : b ≤ r
    · exact (htrivial hab).trans (by linarith)
    · have htail : ‖∫ t in r..b, F t‖ ≤ r := by
        exact (Spherical.SurfaceMeasureDecay.quadratic_phase_tail_norm_le_inv
          hr (le_of_not_ge h₂) hc).trans_eq hscale
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable a r) (hcont.intervalIntegrable r b)]
      exact (norm_add_le ..).trans (by linarith [htrivial (le_of_not_ge h₁)])

/-- The pure quadratic phase with positive coefficient has a uniformly
bounded primitive on every bounded interval (blueprint bp:ann:osc). -/
theorem norm_pure_quadratic_integral {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c) :
    ‖∫ t in a..b, Complex.exp (((c * t ^ 2 : ℝ) : ℂ) * Complex.I)‖ ≤
      4 * (Real.sqrt c)⁻¹ := by
  let F (t : ℝ) := Complex.exp (((c * t ^ 2 : ℝ) : ℂ) * Complex.I)
  have hcont : Continuous F := by unfold F; fun_prop
  have hr : 0 ≤ (Real.sqrt c)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hneg {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 0) :
      ‖∫ t in x..y, F t‖ ≤ 2 * (Real.sqrt c)⁻¹ := by
    have hchange : (∫ t in x..y, F t) = ∫ t in -y..-x, F t := by
      rw [← intervalIntegral.integral_comp_neg]
      apply intervalIntegral.integral_congr
      intro t _
      simp [F]
    rw [hchange]
    exact norm_pure_quadratic_integral_nonneg (neg_nonneg.mpr hy) (neg_le_neg hxy) hc
  change ‖∫ t in a..b, F t‖ ≤ _
  by_cases ha : 0 ≤ a
  · exact (norm_pure_quadratic_integral_nonneg ha hab hc).trans (by linarith)
  by_cases hb : b ≤ 0
  · exact (hneg hab hb).trans (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable a 0) (hcont.intervalIntegrable 0 b)]
  exact (norm_add_le ..).trans
    (by linarith [hneg (le_of_not_ge ha) le_rfl,
      norm_pure_quadratic_integral_nonneg le_rfl (le_of_not_ge hb) hc])

/-- Completing the square removes the linear term from the constant-amplitude
bound on a quadratic with positive leading coefficient (blueprint bp:ann:osc). -/
theorem norm_quadratic_integral_of_pos {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c) (l : ℝ) :
    ‖∫ t in a..b, Complex.exp ((((c * t ^ 2 + l * t) : ℝ) : ℂ) * Complex.I)‖ ≤
      4 * (Real.sqrt c)⁻¹ := by
  let d := l / (2 * c)
  let K := Complex.exp (((-(c * d ^ 2) : ℝ) : ℂ) * Complex.I)
  let F (t : ℝ) := Complex.exp (((c * t ^ 2 : ℝ) : ℂ) * Complex.I)
  have hd : 2 * c * d = l := by dsimp [d]; field_simp
  have hphase (t : ℝ) : c * t ^ 2 + l * t = -(c * d ^ 2) + c * (t + d) ^ 2 := by
    linear_combination -t * hd
  have heq : (∫ t in a..b, Complex.exp ((((c * t ^ 2 + l * t) : ℝ) : ℂ) * Complex.I)) =
      ∫ t in a..b, K * F (t + d) := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [hphase, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right,
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_pure_quadratic_integral (show a + d ≤ b + d by linarith) hc

/-- The constant-amplitude bound for either sign of the nonzero leading
coefficient, using conjugation for the negative sign (blueprint bp:ann:osc). -/
theorem norm_quadratic_integral {a b c : ℝ} (hab : a ≤ b) (hc : c ≠ 0) (l : ℝ) :
    ‖∫ t in a..b, Complex.exp ((((c * t ^ 2 + l * t) : ℝ) : ℂ) * Complex.I)‖ ≤
      4 * (Real.sqrt |c|)⁻¹ := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have heq :
        (∫ t in a..b, Complex.exp ((((c * t ^ 2 + l * t) : ℝ) : ℂ) * Complex.I)) =
          starRingEnd ℂ
            (∫ t in a..b, Complex.exp ((((-c * t ^ 2 + -l * t) : ℝ) : ℂ) * Complex.I)) := by
      rw [← intervalIntegral.intervalIntegral_conj]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1
      push_cast
      ring
    rw [heq, RCLike.norm_conj, abs_of_neg hneg]
    exact norm_quadratic_integral_of_pos hab (neg_pos.mpr hneg) (-l)
  · rw [abs_of_pos hpos]
    exact norm_quadratic_integral_of_pos hab hpos l

/-- A uniform bound on primitives yields an integral bound for a differentiable
amplitude by integration by parts (blueprint bp:ann:osc). -/
private theorem norm_weighted_integral_le_of_primitive {a b K M N : ℝ}
    (hab : a ≤ b) {F A A' : ℝ → ℂ}
    (hF : Continuous F) (hA : ∀ t, HasDerivAt A (A' t) t) (hA' : Continuous A')
    (hprim : ∀ t ∈ Icc a b, ‖∫ x in a..t, F x‖ ≤ K)
    (hM : ‖A b‖ ≤ M) (hN : ∀ t ∈ Icc a b, ‖A' t‖ ≤ N) :
    ‖∫ t in a..b, A t * F t‖ ≤ K * (M + (b - a) * N) := by
  let V (t : ℝ) := ∫ x in a..t, F x
  have hV (t : ℝ) : HasDerivAt V (F t) t :=
    intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
      hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ => hA t) (fun t _ => hV t)
    (hA'.intervalIntegrable a b) (hF.intervalIntegrable a b)
  have hzero : V a = 0 := intervalIntegral.integral_same
  rw [hparts, hzero, mul_zero, sub_zero]
  have hi : ‖∫ t in a..b, A' t * V t‖ ≤ (N * K) * (b - a) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le hab] at ht
    have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
    rw [norm_mul]
    exact mul_le_mul (hN t ht') (hprim t ht') (norm_nonneg _) ((norm_nonneg _).trans (hN t ht'))
  calc
    _ ≤ ‖A b * V b‖ + ‖∫ t in a..b, A' t * V t‖ := norm_sub_le ..
    _ ≤ M * K + (N * K) * (b - a) := by
      rw [norm_mul]
      exact add_le_add
        (mul_le_mul hM (hprim b ⟨hab, le_rfl⟩) (norm_nonneg _) ((norm_nonneg _).trans hM)) hi
    _ = _ := by ring

/-- Weighted quadratic oscillation on an interval, with decay in the nonzero
quadratic coefficient and explicit amplitude bounds (blueprint bp:ann:osc). -/
theorem norm_weighted_quadratic_integral {a b c l M N : ℝ}
    (hab : a ≤ b) (hc : c ≠ 0) {A A' : ℝ → ℂ}
    (hA : ∀ t, HasDerivAt A (A' t) t) (hA' : Continuous A')
    (hM : ‖A b‖ ≤ M) (hN : ∀ t ∈ Icc a b, ‖A' t‖ ≤ N) :
    ‖∫ t in a..b, A t * Complex.exp ((((c * t ^ 2 + l * t) : ℝ) : ℂ) * Complex.I)‖ ≤
      (4 * (Real.sqrt |c|)⁻¹) * (M + (b - a) * N) := by
  apply norm_weighted_integral_le_of_primitive hab (by fun_prop) hA hA' _ hM hN
  intro t ht
  exact norm_quadratic_integral ht.1 hc l

/-- On intervals where the phase derivative is bounded away from zero, the
quadratic primitive is controlled by the reciprocal derivative and its variation
(blueprint bp:ann:osc). -/
theorem norm_quadratic_integral_of_deriv_lower_bound {a b c l D : ℝ}
    (hab : a ≤ b) (hD : 0 < D)
    (hlower : ∀ t ∈ Icc a b, D ≤ |2 * c * t + l|) :
    ‖∫ t in a..b, Complex.exp ((((c * t ^ 2 + l * t) : ℝ) : ℂ) * Complex.I)‖ ≤
      2 * D⁻¹ + (2 * |c| / D ^ 2) * (b - a) := by
  let P (t : ℝ) : ℂ := (c * t ^ 2 + l * t : ℝ) * Complex.I
  let Q (t : ℝ) : ℂ := (2 * c * t + l : ℝ) * Complex.I
  let F (t : ℝ) := Complex.exp (P t)
  let J (t : ℝ) := (Q t)⁻¹
  let J' (t : ℝ) := -((2 * c : ℝ) : ℂ) * Complex.I / (Q t) ^ 2
  have hP (t : ℝ) : HasDerivAt P (Q t) t := by
    have h := (((hasDerivAt_id t).pow 2).const_mul c).add ((hasDerivAt_id t).const_mul l)
    convert h.ofReal_comp.mul_const Complex.I using 1
    all_goals simp only [P, Q, id_eq, Pi.add_apply, Pi.pow_apply] <;> push_cast <;> ring
  have hQ (t : ℝ) : HasDerivAt Q (((2 * c : ℝ) : ℂ) * Complex.I) t := by
    simpa [Q] using (((hasDerivAt_id t).const_mul (2 * c)).add_const l).ofReal_comp.mul_const Complex.I
  have hF : Continuous F := by unfold F P; fun_prop
  have hFd (t : ℝ) : HasDerivAt F (F t * Q t) t := (hP t).cexp
  have hQnorm (t : ℝ) : ‖Q t‖ = |2 * c * t + l| := by
    simp only [Q, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hQne {t : ℝ} (ht : t ∈ Icc a b) : Q t ≠ 0 :=
    norm_pos_iff.mp (by rw [hQnorm]; exact hD.trans_le (hlower t ht))
  have hJd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt J (J' t) t := by
    convert (hQ t).inv (hQne ht) using 1
    simp [J', div_eq_mul_inv, mul_assoc, mul_comm]
  have hJ' : ContinuousOn J' (Icc a b) := by
    apply continuousOn_const.div (by unfold Q; fun_prop)
    intro t ht
    exact pow_ne_zero 2 (hQne ht)
  have hbound : ∀ t ∈ Icc a b, ‖J' t * F t‖ ≤ 2 * |c| / D ^ 2 := by
    intro t ht
    have hFn : ‖F t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, hFn, mul_one]
    have hnum : ‖((2 * c : ℝ) : ℂ)‖ = 2 * |c| := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
    simp only [J', norm_div, norm_mul, norm_neg, Complex.norm_I, mul_one, norm_pow, hQnorm, hnum]
    gcongr
    exact hlower t ht
  have hJn (t : ℝ) (ht : t ∈ Icc a b) : ‖J t * F t‖ ≤ D⁻¹ := by
    rw [norm_mul, show ‖F t‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one]
    exact (norm_inv (Q t)).trans_le (inv_anti₀ hD (by rw [hQnorm]; exact hlower t ht))
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht => hJd t (by rwa [uIcc_of_le hab] at ht)) (fun t _ => hFd t)
    (hJ'.intervalIntegrable_of_Icc hab)
    ((hF.mul (by unfold Q; fun_prop)).intervalIntegrable a b)
  have heq : (∫ t in a..b, J t * (F t * Q t)) = ∫ t in a..b, F t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    calc
      _ = (Q t)⁻¹ * Q t * F t := by unfold J; ring
      _ = F t := by rw [inv_mul_cancel₀ (hQne ht), one_mul]
  rw [heq] at hparts
  change ‖∫ t in a..b, F t‖ ≤ _
  rw [hparts]
  have hi : ‖∫ t in a..b, J' t * F t‖ ≤ (2 * |c| / D ^ 2) * (b - a) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le hab] at ht
    exact hbound t ⟨ht.1.le, ht.2⟩
  calc
    _ ≤ ‖J b * F b‖ + ‖J a * F a‖ + ‖∫ t in a..b, J' t * F t‖ :=
      (norm_sub_le ..).trans (add_le_add (norm_sub_le ..) le_rfl)
    _ ≤ _ := by linarith [hJn a ⟨le_rfl, hab⟩, hJn b ⟨hab, le_rfl⟩]

private theorem norm_quadratic_integral_le_decay {a b c l B : ℝ}
    (hab : a ≤ b) (ha : -B ≤ a) (hb : b ≤ B) (hB : 1 ≤ B) :
    ‖∫ t in a..b, Complex.exp ((((c * t ^ 2 + l * t) : ℝ) : ℂ) * Complex.I)‖ ≤
      (16 * (1 + B)) / Real.sqrt (1 + max |c| |l|) := by
  let H := max |c| |l|
  let F (t : ℝ) := Complex.exp ((((c * t ^ 2 + l * t) : ℝ) : ℂ) * Complex.I)
  have hcH : |c| ≤ H := le_max_left ..
  have hlH : |l| ≤ H := le_max_right ..
  have hH : 0 ≤ H := (abs_nonneg c).trans hcH
  have hB' : 0 < B := by linarith
  have hS : 0 < Real.sqrt (1 + H) := Real.sqrt_pos.2 (by linarith)
  change ‖∫ t in a..b, F t‖ ≤ 16 * (1 + B) / Real.sqrt (1 + H)
  by_cases hsmall : H ≤ 1
  · have htrivial : ‖∫ t in a..b, F t‖ ≤ b - a := by
      simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using
        (intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (a := a) (b := b)
          (C := 1) fun t _ => (Complex.norm_exp_ofReal_mul_I (c * t ^ 2 + l * t)).le)
    have hs : Real.sqrt (1 + H) ≤ 2 := by
      have := Real.sq_sqrt (show 0 ≤ 1 + H by linarith)
      nlinarith
    refine htrivial.trans ((le_div_iff₀ hS).2 ?_)
    calc
      _ ≤ (b - a) * 2 := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hab)
      _ ≤ _ := by linarith
  have hlarge : 1 < H := lt_of_not_ge hsmall
  have hc' : |c| ≤ 4 * B * |c| := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show 1 ≤ 4 * B by linarith) (abs_nonneg c)
  by_cases hquad : |l| ≤ 4 * B * |c|
  · have hdom : H ≤ 4 * B * |c| := max_le hc' hquad
    have hc : c ≠ 0 := by
      intro hc
      simp [hc] at hdom
      linarith
    have hsc : 0 < Real.sqrt |c| := Real.sqrt_pos.2 (abs_pos.mpr hc)
    have hs : Real.sqrt (1 + H) ≤ (4 * (1 + B)) * Real.sqrt |c| := by
      rw [← Real.sqrt_sq (show 0 ≤ (4 * (1 + B)) * Real.sqrt |c| by positivity)]
      apply Real.sqrt_le_sqrt
      rw [mul_pow, Real.sq_sqrt (abs_nonneg c)]
      have hk : 8 * B ≤ (4 * (1 + B)) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right hk (abs_nonneg c)
      linarith
    refine (norm_quadratic_integral hab hc l).trans ?_
    rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ hsc hS).2
    calc
      _ ≤ 4 * ((4 * (1 + B)) * Real.sqrt |c|) :=
        mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = _ := by ring
  · have hlt : 4 * B * |c| < |l| := lt_of_not_ge hquad
    have hHl : H = |l| := max_eq_right (hc'.trans hlt.le)
    have hder : ∀ t ∈ Icc a b, H / 2 ≤ |2 * c * t + l| := by
      intro t ht
      have htB : |t| ≤ B := abs_le.mpr ⟨ha.trans ht.1, ht.2.trans hb⟩
      have hx : |2 * c * t| ≤ 2 * B * |c| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        calc
          _ ≤ (2 * |c|) * B := mul_le_mul_of_nonneg_left htB (by positivity)
          _ = _ := by ring
      have hy := abs_add_le (2 * c * t + l) (-(2 * c * t))
      rw [show 2 * c * t + l + -(2 * c * t) = l by ring, abs_neg] at hy
      linarith
    have hD : 0 < H / 2 := by linarith
    have hvar : (2 * |c| / (H / 2) ^ 2) * (b - a) ≤ 4 / H := by
      rw [div_mul_eq_mul_div]
      apply (div_le_div_iff₀ (sq_pos_of_pos hD) (by linarith : 0 < H)).2
      have hlen : 2 * |c| * (b - a) ≤ H := by
        calc
          _ ≤ 2 * |c| * (2 * B) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 4 * B * |c| := by ring
          _ ≤ H := hHl ▸ hlt.le
      calc
        _ ≤ H * H := mul_le_mul_of_nonneg_right hlen hH
        _ = _ := by ring
    have hs : Real.sqrt (1 + H) ≤ 2 * H := by
      have := Real.sq_sqrt (show 0 ≤ 1 + H by linarith)
      nlinarith [mul_nonneg (show 0 ≤ H - 1 by linarith) hH]
    calc
      _ ≤ 2 * (H / 2)⁻¹ + (2 * |c| / (H / 2) ^ 2) * (b - a) :=
        norm_quadratic_integral_of_deriv_lower_bound hab hD hder
      _ ≤ 8 / H := by
        have heq : 2 * (H / 2)⁻¹ = 4 / H := by field_simp; ring
        rw [heq]
        exact (add_le_add le_rfl hvar).trans_eq (by ring)
      _ ≤ _ := by
        apply (div_le_div_iff₀ (by linarith : 0 < H) hS).2
        calc
          _ ≤ 8 * (2 * H) := mul_le_mul_of_nonneg_left hs (by norm_num)
          _ ≤ _ := by nlinarith [mul_nonneg hB'.le hH]

/-- One-dimensional coefficient decay for a weighted quadratic on any
subinterval of the support box (blueprint bp:ann:osc). -/
theorem norm_weighted_quadratic_integral_le_decay {a b c l B M N : ℝ}
    (hab : a ≤ b) (ha : -B ≤ a) (hb : b ≤ B) (hB : 1 ≤ B) {A A' : ℝ → ℂ}
    (hA : ∀ t, HasDerivAt A (A' t) t) (hA' : Continuous A')
    (hM : ‖A b‖ ≤ M) (hN : ∀ t ∈ Icc a b, ‖A' t‖ ≤ N) :
    ‖∫ t in a..b, A t * Complex.exp ((((c * t ^ 2 + l * t) : ℝ) : ℂ) * Complex.I)‖ ≤
      (16 * (1 + B) / Real.sqrt (1 + max |c| |l|)) * (M + (b - a) * N) := by
  apply norm_weighted_integral_le_of_primitive hab (by fun_prop) hA hA' _ hM hN
  intro t ht
  exact norm_quadratic_integral_le_decay ht.1 ha (ht.2.trans hb) hB

/-- Fubini converts a uniform interval bound into a bound on the integral
over a box (blueprint bp:ann:osc). -/
private theorem norm_integral_box_le_of_slices {B K : ℝ} (hB : 0 ≤ B)
    {F : Plane → ℂ} (hF : Continuous F)
    (h : ∀ x ∈ Icc (-B) B, ‖∫ y in -B..B, F (x, y)‖ ≤ K) :
    ‖∫ z in Icc (-B) B ×ˢ Icc (-B) B, F z‖ ≤ K * (2 * B) := by
  have hle : -B ≤ B := by linarith
  have hprod : IntegrableOn F (Icc (-B) B ×ˢ Icc (-B) B) volume :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod] at hprod ⊢
  rw [setIntegral_prod F hprod]
  have h' := norm_integral_le_of_norm_le_const
    (μ := volume.restrict (Icc (-B) B)) (f := fun x => ∫ y in Icc (-B) B, F (x, y))
    (C := K) (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
      exact h x hx)
  rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hle)] at h'
  simpa only [two_mul, sub_neg_eq_add] using h'

/-- Uniform decay of the quadratic coefficients on parallel slices yields
decay over the box (blueprint bp:ann:osc). -/
theorem norm_integral_box_quadratic_slices {B H M N c : ℝ} (hB : 1 ≤ B) (hH : 0 ≤ H)
    {l k : ℝ → ℝ} (hl : Continuous l) (hk : Continuous k)
    {A Ay : Plane → ℂ} (hA : Continuous A) (hAy : Continuous Ay)
    (hder : ∀ x y, HasDerivAt (fun t => A (x, t)) (Ay (x, y)) y)
    (hdom : ∀ x ∈ Icc (-B) B, H ≤ max |c| |l x|)
    (hM : ∀ z ∈ Icc (-B) B ×ˢ Icc (-B) B, ‖A z‖ ≤ M)
    (hN : ∀ z ∈ Icc (-B) B ×ˢ Icc (-B) B, ‖Ay z‖ ≤ N) :
    ‖∫ z in Icc (-B) B ×ˢ Icc (-B) B,
      A z * Complex.exp ((((c * z.2 ^ 2 + l z.1 * z.2 + k z.1) : ℝ) : ℂ) * Complex.I)‖ ≤
      (16 * (1 + B) / Real.sqrt (1 + H)) * (M + (B - -B) * N) * (2 * B) := by
  have hB' : 0 ≤ B := by linarith
  have hle : -B ≤ B := by linarith
  apply norm_integral_box_le_of_slices hB' (by fun_prop)
  intro x hx
  have heq : (∫ y in -B..B,
      A (x, y) * Complex.exp ((((c * y ^ 2 + l x * y + k x) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((k x : ℝ) : ℂ) * Complex.I) *
        ∫ y in -B..B, A (x, y) * Complex.exp ((((c * y ^ 2 + l x * y) : ℝ) : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  rw [heq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (norm_weighted_quadratic_integral_le_decay hle le_rfl le_rfl hB
    (hder x) (hAy.comp (continuous_const.prodMk continuous_id))
    (hM _ ⟨hx, hle, le_rfl⟩) (fun y hy => hN _ ⟨hx, hy⟩)).trans ?_
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM (x, B) ⟨hx, hle, le_rfl⟩)
  have hn : 0 ≤ N := (norm_nonneg _).trans (hN (x, B) ⟨hx, hle, le_rfl⟩)
  gcongr
  exact hdom x hx

/-- One of the two coordinate directions or the diagonal has a quadratic
coefficient or slice linear coefficient of the required size (bp:ann:osc). -/
private theorem quadratic_slice_direction (B a b c d e : ℝ) (hB : 1 ≤ B) :
    let H := max (max (max |a| |b|) |c|) (max |d| |e|)
    let K := H / (16 * B)
    (∀ x ∈ Icc (-B) B, K ≤ max |a| |b * x + d|) ∨
    (∀ x ∈ Icc (-B) B, K ≤ max |c| |b * x + e|) ∨ K ≤ |a + b + c| := by
  dsimp only
  let H := max (max (max |a| |b|) |c|) (max |d| |e|)
  let K := H / (16 * B)
  have hB' : 0 < B := by linarith
  have hH : 0 ≤ H := (abs_nonneg d).trans ((le_max_left ..).trans (le_max_right ..))
  have hK : 0 ≤ K := by positivity
  have hHK : 16 * B * K = H := by dsimp [K]; field_simp
  have hHK' : 16 * K ≤ H := by
    calc
      _ ≤ (16 * B) * K := mul_le_mul_of_nonneg_right (by linarith) hK
      _ = _ := hHK
  change (∀ x ∈ Icc (-B) B, K ≤ max |a| |b * x + d|) ∨
    (∀ x ∈ Icc (-B) B, K ≤ max |c| |b * x + e|) ∨ K ≤ |a + b + c|
  by_cases ha : K ≤ |a|
  · exact Or.inl fun _ _ => ha.trans (le_max_left ..)
  by_cases hc : K ≤ |c|
  · exact Or.inr (Or.inl fun _ _ => hc.trans (le_max_left ..))
  by_cases hsum : K ≤ |a + b + c|
  · exact Or.inr (Or.inr hsum)
  have hb : |b| < 3 * K := by
    have h := abs_sub (a + b + c) (a + c)
    rw [show a + b + c - (a + c) = b by ring] at h
    linarith [abs_add_le a c, lt_of_not_ge ha, lt_of_not_ge hc, lt_of_not_ge hsum]
  have hQ : max (max |a| |b|) |c| < H := by
    have hk : K < H := by
      have : 0 < K := (abs_nonneg _).trans_lt (lt_of_not_ge ha)
      linarith
    exact max_lt (max_lt ((lt_of_not_ge ha).trans hk) (hb.trans_le (by linarith)))
      ((lt_of_not_ge hc).trans hk)
  have hlin : H = max |d| |e| := by
    change max (max (max |a| |b|) |c|) (max |d| |e|) = _
    rcases le_total (max (max |a| |b|) |c|) (max |d| |e|) with h | h
    · exact max_eq_right h
    · exact (hQ.ne (max_eq_left h).symm).elim
  have hcontrol (f x : ℝ) (hf : |f| = H) (hx : x ∈ Icc (-B) B) :
      K ≤ |b * x + f| := by
    have hx' : |x| ≤ B := abs_le.mpr hx
    have hbx : |b * x| ≤ 3 * B * K := by
      rw [abs_mul]
      calc
        _ ≤ (3 * K) * B := mul_le_mul hb.le hx' (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have htri := abs_add_le (b * x + f) (-(b * x))
    rw [show b * x + f + -(b * x) = f by ring, abs_neg, hf] at htri
    have hmul : 3 * B * K ≤ H / 4 := by linarith [show 16 * (B * K) = H by linarith]
    linarith
  rcases le_total |d| |e| with h | h
  · exact Or.inr (Or.inl fun x hx =>
      (hcontrol e x ((max_eq_right h).symm.trans hlin.symm) hx).trans (le_max_right ..))
  · exact Or.inl fun x hx =>
      (hcontrol d x ((max_eq_left h).symm.trans hlin.symm) hx).trans (le_max_right ..)

/-- Two-dimensional coefficient decay for a C¹ amplitude supported
on a box and a real quadratic phase (blueprint bp:ann:osc). -/
theorem norm_integral_quadratic_plane {B M N : ℝ} (hB : 1 ≤ B)
    (a b c d e : ℝ) {A : Plane → ℂ} (hA : ContDiff ℝ 1 A)
    (hzero : ∀ z ∉ Icc (-B) B ×ˢ Icc (-B) B, A z = 0)
    (hM : ∀ z, ‖A z‖ ≤ M) (hN : ∀ z, ‖fderiv ℝ A z‖ ≤ N) :
    let H := max (max (max |a| |b|) |c|) (max |d| |e|)
    ‖∫ z : Plane,
      A z * Complex.exp ((((a * z.1 ^ 2 + b * z.1 * z.2 + c * z.2 ^ 2 +
        d * z.1 + e * z.2) : ℝ) : ℂ) * Complex.I)‖ ≤
      (16 * (1 + 2 * B) * (32 * B) / Real.sqrt (1 + H)) * (M + (4 * B) * N) * (4 * B) := by
  dsimp only
  let H := max (max (max |a| |b|) |c|) (max |d| |e|)
  let R := 2 * B
  let K := H / (16 * R)
  let P (z : Plane) := a * z.1 ^ 2 + b * z.1 * z.2 + c * z.2 ^ 2 + d * z.1 + e * z.2
  let F (z : Plane) := A z * Complex.exp ((P z : ℂ) * Complex.I)
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hB' : 0 < B := by linarith
  have hH : 0 ≤ H := (abs_nonneg d).trans ((le_max_left ..).trans (le_max_right ..))
  have hK : 0 ≤ K := by positivity
  have hHK : 32 * B * K = H := by dsimp [K, R]; field_simp; ring
  have hFder : ∀ z, HasFDerivAt A (fderiv ℝ A z) z := fun z =>
    (hA.differentiable (by norm_num) z).hasFDerivAt
  have hFcont : Continuous (fderiv ℝ A) := hA.continuous_fderiv (by norm_num)
  have hconst (V : Plane) (hV : ‖V‖ ≤ 1) (T : Plane ≃ᵐ Plane)
      (hT : MeasurePreserving T volume volume) (hTc : Continuous T)
      (hTd : ∀ x y, HasDerivAt (fun t => T (x, t)) V y)
      (hTs : ∀ z, T z ∈ Icc (-B) B ×ˢ Icc (-B) B →
        z ∈ Icc (-R) R ×ˢ Icc (-R) R)
      (q : ℝ) {l k : ℝ → ℝ} (hl : Continuous l) (hk : Continuous k)
      (hphase : ∀ z, P (T z) = q * z.2 ^ 2 + l z.1 * z.2 + k z.1)
      (hdom : ∀ x ∈ Icc (-R) R, K ≤ max |q| |l x|) :
      ‖∫ z : Plane, F z‖ ≤
        (16 * (1 + R) / Real.sqrt (1 + K)) * (M + (R - -R) * N) * (2 * R) := by
    rw [← hT.integral_comp' F]
    change ‖∫ z : Plane, (F ∘ T) z‖ ≤ _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-R) R ×ˢ Icc (-R) R)
      (μ := volume) (f := F ∘ T) (by
        intro z hz
        dsimp [F]
        rw [hzero _ (fun h => hz (hTs _ h)), zero_mul])]
    simp only [Function.comp_apply, F, hphase]
    apply norm_integral_box_quadratic_slices hR hK hl hk (hA.continuous.comp hTc)
      (Ay := fun z => fderiv ℝ A (T z) V)
    · exact (hFcont.comp hTc).clm_apply continuous_const
    · intro x y
      exact (hFder (T (x, y))).comp_hasDerivAt y (hTd x y)
    · exact hdom
    · exact fun z _ => hM (T z)
    · intro z _
      exact ((fderiv ℝ A (T z)).le_opNorm V).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hV).trans (hN _))
  have hbox {x : ℝ} (hx : x ∈ Icc (-B) B) : x ∈ Icc (-R) R :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hdirs := quadratic_slice_direction R a b c d e hR
  change
    (∀ x ∈ Icc (-R) R, K ≤ max |a| |b * x + d|) ∨
    (∀ x ∈ Icc (-R) R, K ≤ max |c| |b * x + e|) ∨ K ≤ |a + b + c| at hdirs
  have hbound : ‖∫ z : Plane, F z‖ ≤
      (16 * (1 + R) / Real.sqrt (1 + K)) * (M + (R - -R) * N) * (2 * R) := by
    rcases hdirs with hx | hy | hdiag
    · let T : Plane ≃ᵐ Plane := MeasurableEquiv.prodComm
      have hT : MeasurePreserving T volume volume := by
        rw [Measure.volume_eq_prod]
        exact MeasureTheory.Measure.measurePreserving_swap
      exact hconst (1, 0) (by norm_num [Prod.norm_def]) T hT continuous_swap
        (fun x y => (hasDerivAt_id y).prodMk (hasDerivAt_const y x))
        (fun z hz => ⟨hbox hz.2, hbox hz.1⟩) a
        (l := fun x => b * x + d) (k := fun x => c * x ^ 2 + e * x)
        (by fun_prop) (by fun_prop) (fun z => by change P (z.2, z.1) = _; unfold P; dsimp; ring) hx
    · let T : Plane ≃ᵐ Plane := MeasurableEquiv.refl Plane
      exact hconst (0, 1) (by norm_num [Prod.norm_def]) T (MeasurePreserving.id _) continuous_id
        (fun x y => (hasDerivAt_const y x).prodMk (hasDerivAt_id y))
        (fun z hz => ⟨hbox hz.1, hbox hz.2⟩) c
        (l := fun x => b * x + e) (k := fun x => a * x ^ 2 + d * x)
        (by fun_prop) (by fun_prop) (fun z => by change P z = _; unfold P; ring) hy
    · let T : Plane ≃ᵐ Plane :=
        { toFun := fun z => (z.1 + z.2, z.2)
          invFun := fun z => (z.1 - z.2, z.2)
          left_inv := fun z => by ext <;> simp
          right_inv := fun z => by ext <;> simp
          measurable_toFun := by
            change Measurable (fun z : Plane => (z.1 + z.2, z.2))
            fun_prop
          measurable_invFun := by
            change Measurable (fun z : Plane => (z.1 - z.2, z.2))
            fun_prop }
      have hT : MeasurePreserving T volume volume := by
        rw [Measure.volume_eq_prod]
        exact measurePreserving_add_prod volume volume
      have hTc : Continuous T := by change Continuous (fun z : Plane => (z.1 + z.2, z.2)); fun_prop
      refine hconst (1, 1) (by norm_num [Prod.norm_def]) T hT hTc ?_ ?_ (a + b + c)
        (l := fun x => (2 * a + b) * x + d + e) (k := fun x => a * x ^ 2 + d * x)
        (by fun_prop) (by fun_prop) ?_ ?_
      · intro x y
        exact ((hasDerivAt_id y).const_add x).prodMk (hasDerivAt_id y)
      · intro z hz
        refine ⟨⟨?_, ?_⟩, hbox hz.2⟩
        · have h₁ : -B ≤ z.1 + z.2 := hz.1.1
          have h₂ : z.2 ≤ B := hz.2.2
          dsimp [R]
          linarith
        · have h₁ : z.1 + z.2 ≤ B := hz.1.2
          have h₂ : -B ≤ z.2 := hz.2.1
          dsimp [R]
          linarith
      · intro z
        change P (z.1 + z.2, z.2) = _
        unfold P
        dsimp
        ring
      · exact fun _ _ => hdiag.trans (le_max_left ..)
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hn : 0 ≤ N := (norm_nonneg _).trans (hN 0)
  have hsH : 0 < Real.sqrt (1 + H) := Real.sqrt_pos.2 (by linarith)
  have hsK : 0 < Real.sqrt (1 + K) := Real.sqrt_pos.2 (by linarith)
  have hs : Real.sqrt (1 + H) ≤ (32 * B) * Real.sqrt (1 + K) := by
    rw [← Real.sqrt_sq (show 0 ≤ (32 * B) * Real.sqrt (1 + K) by positivity)]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 + K)]
    have h₁ : 1 ≤ 32 * B := by linarith
    have h₂ : 1 + H ≤ (32 * B) * (1 + K) := by linarith
    refine h₂.trans ?_
    calc
      _ ≤ (32 * B) * ((32 * B) * (1 + K)) :=
        le_mul_of_one_le_left (show 0 ≤ (32 * B) * (1 + K) by positivity) h₁
      _ = _ := by ring
  change ‖∫ z : Plane, F z‖ ≤ _
  refine hbound.trans ?_
  rw [show R - -R = 4 * B by dsimp [R]; ring, show 2 * R = 4 * B by dsimp [R]; ring]
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ 4 * B by positivity)
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ M + 4 * B * N by positivity)
  apply (div_le_div_iff₀ hsK hsH).2
  calc
    _ ≤ (16 * (1 + R)) * ((32 * B) * Real.sqrt (1 + K)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by dsimp [R]; ring

/-- The blueprint frequency convention on a real phase. -/
noncomputable def quadraticCharacter (p : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * p : ℝ) : ℂ) * Complex.I)

theorem quadraticCharacter_add (p q : ℝ) :
    quadraticCharacter (p + q) = quadraticCharacter p * quadraticCharacter q := by
  rw [quadraticCharacter, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

theorem norm_quadraticCharacter (p : ℝ) : ‖quadraticCharacter p‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The one-dimensional estimate in the blueprint normalization, including
restriction to any subinterval of the support box (bp:ann:osc). -/
theorem quadraticCompactOscillation_interval {a b B M N : ℝ}
    (hab : a ≤ b) (ha : -B ≤ a) (hb : b ≤ B) (hB : 1 ≤ B)
    (c l k : ℝ) {A : ℝ → ℂ} (hA : ContDiff ℝ 1 A)
    (hM : ∀ t ∈ Icc a b, ‖A t‖ ≤ M)
    (hN : ∀ t ∈ Icc a b, ‖deriv A t‖ ≤ N) :
    ‖∫ t in a..b, A t * quadraticCharacter (c * t ^ 2 + l * t + k)‖ ≤
      (16 * (1 + B) / Real.sqrt (1 + max |c| |l|)) * (M + (b - a) * N) := by
  let s := 2 * Real.pi
  have hs : 1 ≤ s := by dsimp [s]; linarith [Real.pi_gt_three]
  have hs' : 0 < s := by linarith
  have heq : (∫ t in a..b, A t * quadraticCharacter (c * t ^ 2 + l * t + k)) =
      quadraticCharacter k * ∫ t in a..b,
        A t * Complex.exp (((((s * c) * t ^ 2 + (s * l) * t) : ℝ) : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [quadraticCharacter_add, show (s * c) * t ^ 2 + (s * l) * t =
      s * (c * t ^ 2 + l * t) by ring]
    change A t * (quadraticCharacter (c * t ^ 2 + l * t) * quadraticCharacter k) =
      quadraticCharacter k * (A t * quadraticCharacter (c * t ^ 2 + l * t))
    ring
  rw [heq, norm_mul, norm_quadraticCharacter, one_mul]
  refine (norm_weighted_quadratic_integral_le_decay hab ha hb hB
    (fun t => (hA.differentiable (by norm_num) t).hasDerivAt)
    (hA.continuous_deriv (by norm_num)) (hM _ ⟨hab, le_rfl⟩) hN).trans ?_
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM b ⟨hab, le_rfl⟩)
  have hn : 0 ≤ N := (norm_nonneg _).trans (hN b ⟨hab, le_rfl⟩)
  have hdom : max |c| |l| ≤ max |s * c| |s * l| := by
    simp only [abs_mul, abs_of_pos hs', ← mul_max_of_nonneg _ _ hs'.le]
    exact le_mul_of_one_le_left ((abs_nonneg _).trans (le_max_left ..)) hs
  gcongr

/-- The one-dimensional compact-amplitude estimate on the whole real line
(bp:ann:osc). -/
theorem quadraticCompactOscillation_line {B M N : ℝ} (hB : 1 ≤ B)
    (c l k : ℝ) {A : ℝ → ℂ} (hA : ContDiff ℝ 1 A)
    (hzero : ∀ t ∉ Icc (-B) B, A t = 0)
    (hM : ∀ t ∈ Icc (-B) B, ‖A t‖ ≤ M)
    (hN : ∀ t ∈ Icc (-B) B, ‖deriv A t‖ ≤ N) :
    ‖∫ t : ℝ, A t * quadraticCharacter (c * t ^ 2 + l * t + k)‖ ≤
      (16 * (1 + B) / Real.sqrt (1 + max |c| |l|)) * (M + (2 * B) * N) := by
  have hle : -B ≤ B := by linarith
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-B) B)
    (μ := volume) (f := fun t => A t * quadraticCharacter (c * t ^ 2 + l * t + k))
    (fun t ht => by rw [hzero t ht, zero_mul])]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  simpa only [sub_neg_eq_add, two_mul] using
    quadraticCompactOscillation_interval hle le_rfl le_rfl hB c l k hA hM hN

/-- The two-dimensional compact-amplitude estimate in the blueprint
frequency convention (bp:ann:osc). -/
theorem quadraticCompactOscillation_plane {B M N : ℝ} (hB : 1 ≤ B)
    (a b c d e k : ℝ) {A : Plane → ℂ} (hA : ContDiff ℝ 1 A)
    (hzero : ∀ z ∉ Icc (-B) B ×ˢ Icc (-B) B, A z = 0)
    (hM : ∀ z, ‖A z‖ ≤ M) (hN : ∀ z, ‖fderiv ℝ A z‖ ≤ N) :
    let H := max (max (max |a| |b|) |c|) (max |d| |e|)
    ‖∫ z : Plane,
      A z * quadraticCharacter (a * z.1 ^ 2 + b * z.1 * z.2 + c * z.2 ^ 2 +
        d * z.1 + e * z.2 + k)‖ ≤
      (16 * (1 + 2 * B) * (32 * B) / Real.sqrt (1 + H)) * (M + (4 * B) * N) * (4 * B) := by
  dsimp only
  let s := 2 * Real.pi
  have hs : 1 ≤ s := by dsimp [s]; linarith [Real.pi_gt_three]
  have hs' : 0 < s := by linarith
  let P (z : Plane) := a * z.1 ^ 2 + b * z.1 * z.2 + c * z.2 ^ 2 + d * z.1 + e * z.2
  let Q (z : Plane) := (s * a) * z.1 ^ 2 + (s * b) * z.1 * z.2 + (s * c) * z.2 ^ 2 +
    (s * d) * z.1 + (s * e) * z.2
  change ‖∫ z : Plane, A z * quadraticCharacter (P z + k)‖ ≤ _
  have heq : (∫ z : Plane, A z * quadraticCharacter (P z + k)) =
      quadraticCharacter k * ∫ z : Plane, A z * Complex.exp ((Q z : ℂ) * Complex.I) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [quadraticCharacter_add, show Q z = s * P z by unfold Q P; ring]
    change A z * (quadraticCharacter (P z) * quadraticCharacter k) =
      quadraticCharacter k * (A z * quadraticCharacter (P z))
    ring
  rw [heq, norm_mul, norm_quadraticCharacter, one_mul]
  refine (norm_integral_quadratic_plane hB (s * a) (s * b) (s * c) (s * d) (s * e)
    hA hzero hM hN).trans ?_
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hn : 0 ≤ N := (norm_nonneg _).trans (hN 0)
  have hdom : max (max (max |a| |b|) |c|) (max |d| |e|) ≤
      max (max (max |s * a| |s * b|) |s * c|) (max |s * d| |s * e|) := by
    simp only [abs_mul, abs_of_pos hs', ← mul_max_of_nonneg _ _ hs'.le]
    exact le_mul_of_one_le_left ((abs_nonneg _).trans ((le_max_left ..).trans (le_max_right ..))) hs
  gcongr

/-- The real phase character is globally Lipschitz. -/
theorem norm_quadraticCharacter_sub_le (x y : ℝ) :
    ‖quadraticCharacter x - quadraticCharacter y‖ ≤ (2 * Real.pi) * |x - y| := by
  let c : ℂ := (2 * Real.pi : ℝ) * Complex.I
  have hc (t : ℝ) : HasDerivAt quadraticCharacter (quadraticCharacter t * c) t := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c).cexp
    have he : quadraticCharacter = fun z : ℝ => Complex.exp (c * (z : ℂ)) := by
      funext z
      unfold quadraticCharacter c
      push_cast
      congr 1
      ring
    rw [he]
    simpa [c] using h
  have hnorm (t : ℝ) : ‖deriv quadraticCharacter t‖ = 2 * Real.pi := by
    rw [(hc t).deriv, norm_mul, norm_quadraticCharacter, one_mul]
    unfold c
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (by positivity)
  simpa only [Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_deriv_le
      (s := (univ : Set ℝ)) (fun t _ => (hc t).differentiableAt)
      (fun t _ => (hnorm t).le) convex_univ (mem_univ y) (mem_univ x))


end Auto
