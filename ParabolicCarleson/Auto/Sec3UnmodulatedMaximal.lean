/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Data.Int.LeastGreatest
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval
public import ParabolicCarleson.Auto.Sec1PhaseSpace
public import ParabolicCarleson.Auto.QuadraticOscillation
public import ParabolicCarleson.Auto.FourierIntegralPlancherel

/-!
# Unmodulated maximal estimates on the parabola

Parabolic box averages, relative bands, signed annular sums, and the
unmodulated parabola maximal estimates in Section 3 of the blueprint.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators SchwartzMap FourierTransform RealInnerProductSpace

namespace Auto

/-- The open parabolic box of horizontal radius `r`. -/
def parabolicBox (x : Plane) (r : ℝ) : Set Plane :=
  Ioo (x.1 - r) (x.1 + r) ×ˢ Ioo (x.2 - r ^ 2) (x.2 + r ^ 2)

theorem isOpen_parabolicBox (x : Plane) (r : ℝ) : IsOpen (parabolicBox x r) :=
  isOpen_Ioo.prod isOpen_Ioo

theorem mem_parabolicBox_iff {x z : Plane} {r : ℝ} :
    z ∈ parabolicBox x r ↔ |z.1 - x.1| < r ∧ |z.2 - x.2| < r ^ 2 := by
  unfold parabolicBox
  simp only [mem_prod, mem_Ioo, abs_lt]
  constructor <;> rintro ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ <;> exact
    ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem volume_parabolicBox (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume (parabolicBox x r) = ENNReal.ofReal (4 * r ^ 3) := by
  rw [parabolicBox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    show x.1 + r - (x.1 - r) = 2 * r by ring,
    show x.2 + r ^ 2 - (x.2 - r ^ 2) = 2 * r ^ 2 by ring,
    ← ENNReal.ofReal_mul (by positivity), show 2 * r * (2 * r ^ 2) = 4 * r ^ 3 by ring]

private theorem parabolicBox_subset_five_of_inter {x y : Plane} {r s : ℝ}
    (hr : 0 < r) (_hs : 0 < s) (hrs : r ≤ 2 * s)
    (h : (parabolicBox x r ∩ parabolicBox y s).Nonempty) :
    parabolicBox x r ⊆ parabolicBox y (5 * s) := by
  obtain ⟨w, hwr, hws⟩ := h
  intro z hz
  rw [mem_parabolicBox_iff] at hwr hws hz ⊢
  have h₁ := (abs_sub_le z.1 w.1 y.1).trans (add_le_add_left (abs_sub_le z.1 x.1 w.1) _)
  have h₂ := (abs_sub_le z.2 w.2 y.2).trans (add_le_add_left (abs_sub_le z.2 x.2 w.2) _)
  rw [abs_sub_comm x.1 w.1] at h₁
  rw [abs_sub_comm x.2 w.2] at h₂
  constructor
  · linarith [hwr.1, hws.1, hz.1]
  · have hsq : r ^ 2 ≤ (2 * s) ^ 2 := by gcongr
    nlinarith [hwr.2, hws.2, hz.2, sq_nonneg s]

/-- The nonnegative average on a parabolic box. -/
noncomputable def parabolicBoxAverage (f : Plane → ℝ≥0∞) (x : Plane) (r : ℝ) : ℝ≥0∞ :=
  (∫⁻ z in parabolicBox x r, f z) / volume (parabolicBox x r)

/-- The uncentered parabolic maximal function (bp:base:box-max). -/
noncomputable def parabolicBoxMaximal (f : Plane → ℝ≥0∞) (z : Plane) : ℝ≥0∞ :=
  ⨆ i : {i : Plane × ℝ // 0 < i.2 ∧ z ∈ parabolicBox i.1 i.2}, parabolicBoxAverage f i.1.1 i.1.2

private theorem parabolicBoxMaximal_superlevel (f : Plane → ℝ≥0∞) (threshold : ℝ≥0∞) :
    {z | threshold < parabolicBoxMaximal f z} =
      ⋃ i ∈ {i : Plane × ℝ | 0 < i.2 ∧ threshold < parabolicBoxAverage f i.1 i.2}, parabolicBox i.1 i.2 := by
  ext z
  simp only [Set.mem_ofPred_eq, parabolicBoxMaximal, lt_iSup_iff, mem_iUnion]
  constructor
  · rintro ⟨⟨i,hi,hz⟩,ha⟩
    exact ⟨i,⟨hi,ha⟩,hz⟩
  · rintro ⟨i,⟨hi,ha⟩,hz⟩
    exact ⟨⟨i,hi,hz⟩,ha⟩

theorem measurable_parabolicBoxMaximal (f : Plane → ℝ≥0∞) : Measurable (parabolicBoxMaximal f) := by
  apply measurable_of_Ioi
  intro threshold
  change MeasurableSet {z | threshold < parabolicBoxMaximal f z}
  rw [parabolicBoxMaximal_superlevel]
  have hopen : IsOpen (⋃ i ∈ {i : Plane × ℝ | 0 < i.2 ∧ threshold <
      parabolicBoxAverage f i.1 i.2}, parabolicBox i.1 i.2) := by
    apply isOpen_iUnion
    intro i
    apply isOpen_iUnion
    intro _
    exact isOpen_parabolicBox i.1 i.2
  exact hopen.measurableSet

/-- Weak type `(1,1)` for the uncentered parabolic boxes (bp:base:box-max). -/
theorem volume_parabolicBoxMaximal_gt_le (f : Plane → ℝ≥0∞) {threshold : ℝ}
    (hthreshold : 0 < threshold) :
    volume {z | ENNReal.ofReal threshold < parabolicBoxMaximal f z} ≤
      125 * ((∫⁻ z, f z) / ENNReal.ofReal threshold) := by
  classical
  let m := ∫⁻ z, f z
  let l := ENNReal.ofReal threshold
  have hl₀ : l ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hthreshold
  have hlf : l ≠ ⊤ := ENNReal.ofReal_ne_top
  change _ ≤ 125 * (m / l)
  by_cases hmf : m = ⊤
  · rw [hmf, ENNReal.top_div_of_ne_top hlf, ENNReal.mul_top (by norm_num : (125 : ℝ≥0∞) ≠ 0)]
    exact le_top
  let G := {i : Plane × ℝ | 0 < i.2 ∧ l < parabolicBoxAverage f i.1 i.2}
  let B (i : Plane × ℝ) := parabolicBox i.1 i.2
  let D (i : Plane × ℝ) := parabolicBox i.1 (5 * i.2)
  have hG (i : Plane × ℝ) (hi : i ∈ G) : volume (B i) * l ≤ ∫⁻ z in B i, f z := by
    have hb₀ : volume (B i) ≠ 0 := by
      rw [show B i = parabolicBox i.1 i.2 from rfl, volume_parabolicBox i.1 hi.1.le]
      exact ENNReal.ofReal_ne_zero_iff.mpr (by have := hi.1; positivity)
    have hbf : volume (B i) ≠ ⊤ := by
      rw [show B i = parabolicBox i.1 i.2 from rfl, volume_parabolicBox i.1 hi.1.le]
      exact ENNReal.ofReal_ne_top
    rw [mul_comm]
    exact ((ENNReal.lt_div_iff_mul_lt (Or.inl hb₀) (Or.inl hbf)).mp hi.2).le
  let R := max 1 (m / l).toReal
  have hR (i : Plane × ℝ) (hi : i ∈ G) : i.2 ≤ R := by
    by_cases h : i.2 ≤ 1
    · exact h.trans (le_max_left _ _)
    have hf : m / l ≠ ⊤ := (ENNReal.div_lt_top hmf hl₀).ne
    have hv : volume (B i) ≤ m / l :=
      (ENNReal.le_div_iff_mul_le (Or.inl hl₀) (Or.inl hlf)).2
        ((hG i hi).trans (lintegral_mono' Measure.restrict_le_self le_rfl))
    have hv' := ENNReal.toReal_mono hf hv
    rw [show B i = parabolicBox i.1 i.2 from rfl, volume_parabolicBox i.1 hi.1.le,
      ENNReal.toReal_ofReal (by have := hi.1; positivity)] at hv'
    have hpow : i.2 ≤ 4 * i.2 ^ 3 := by
      have h₁ : 1 ≤ i.2 := (lt_of_not_ge h).le
      nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sq_nonneg i.2),
        mul_nonneg (sub_nonneg.mpr h₁) hi.1.le]
    exact hpow.trans (hv'.trans (le_max_right _ _))
  have hne (i : Plane × ℝ) (hi : i ∈ G) : (B i).Nonempty :=
    ⟨i.1, mem_parabolicBox_iff.mpr (by simpa using And.intro hi.1 (pow_pos hi.1 2))⟩
  obtain ⟨U,hUG,hUd,hUc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement B G Prod.snd
    2 (by norm_num) (fun i hi => hi.1.le) R hR hne
  have hUct := hUd.countable_of_isOpen (fun i _ => isOpen_parabolicBox i.1 i.2)
    (fun i hi => hne i (hUG hi))
  have hcover : (⋃ i ∈ G, B i) ⊆ ⋃ i ∈ U, D i := by
    intro z hz
    obtain ⟨i,hzi⟩ := mem_iUnion.1 hz
    obtain ⟨hi,hzi⟩ := mem_iUnion.1 hzi
    obtain ⟨j,hj,hij,hr⟩ := hUc i hi
    exact mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨hj,
      parabolicBox_subset_five_of_inter hi.1 (hUG hj).1 hr hij hzi⟩⟩
  have hvol (i : U) : volume (D i) = 125 * volume (B i) := by
    have hi := (hUG i.2).1
    unfold D B
    rw [volume_parabolicBox _ (by positivity), volume_parabolicBox _ hi.le,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [parabolicBoxMaximal_superlevel]
  change volume (⋃ i ∈ G, B i) ≤ _
  refine (measure_mono hcover).trans ((measure_biUnion_le volume hUct D).trans ?_)
  simp_rw [hvol, ENNReal.tsum_mul_left]
  apply mul_le_mul_right
  apply (ENNReal.le_div_iff_mul_le (Or.inl hl₀) (Or.inl hlf)).2
  rw [← ENNReal.tsum_mul_right]
  refine (ENNReal.tsum_le_tsum fun i : U => hG i (hUG i.2)).trans ?_
  rw [← lintegral_biUnion hUct (fun i _ => (isOpen_parabolicBox i.1 i.2).measurableSet) hUd]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

private theorem parabolicBoxMaximal_superlevel_truncate {f : Plane → ℝ≥0∞} (hf : Measurable f)
    {t : ℝ} (ht : 0 < t) :
    volume {z | ENNReal.ofReal t < parabolicBoxMaximal f z} ≤
      125 * ((∫⁻ z in {z | ENNReal.ofReal (t/2) < f z}, f z) / ENNReal.ofReal (t/2)) := by
  let l := ENNReal.ofReal (t/2)
  let S := {z | l < f z}
  let g := S.indicator f
  let h := Sᶜ.indicator f
  have hS : MeasurableSet S := measurableSet_lt measurable_const hf
  have he : g + h = f := by
    funext z
    by_cases hz : z ∈ S <;> simp [g,h,hz]
  have hsub : {z | ENNReal.ofReal t < parabolicBoxMaximal f z} ⊆
      {z | l < parabolicBoxMaximal g z} := by
    intro z hz
    change ENNReal.ofReal t < parabolicBoxMaximal f z at hz
    change l < parabolicBoxMaximal g z
    unfold parabolicBoxMaximal at hz ⊢
    obtain ⟨⟨i,hi,hzi⟩,havg⟩ := lt_iSup_iff.mp hz
    refine lt_iSup_iff.mpr ⟨⟨i,hi,hzi⟩,?_⟩
    let B := parabolicBox i.1 i.2
    have hv₀ : volume B ≠ 0 := by
      unfold B
      rw [volume_parabolicBox _ hi.le]
      exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    have hvf : volume B ≠ ⊤ := by
      unfold B
      rw [volume_parabolicBox _ hi.le]
      exact ENNReal.ofReal_ne_top
    change ENNReal.ofReal t < (∫⁻ x in B, f x) / volume B at havg
    change l < (∫⁻ x in B, g x) / volume B
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hv₀) (Or.inl hvf)] at havg ⊢
    have hh : (∫⁻ x in B, h x) ≤ l * volume B := by
      refine (lintegral_mono (g := fun _ => l) fun x => ?_).trans_eq ?_
      · by_cases hx : x ∈ S
        · simp [h,hx]
        · rw [show h x = f x from indicator_of_mem (show x ∈ Sᶜ from hx) _]
          exact le_of_not_gt hx
      · rw [lintegral_const, Measure.restrict_apply_univ]
    have ht' : ENNReal.ofReal t = l + l := by
      unfold l
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ t/2) (by positivity : 0 ≤ t/2)]
      congr 1
      ring
    by_contra! hn
    rw [← he] at havg
    simp only [Pi.add_apply] at havg
    have hg : Measurable g := hf.indicator hS
    rw [lintegral_add_left hg, ht', add_mul] at havg
    exact havg.not_ge (add_le_add hn hh)
  rw [← lintegral_indicator hS]
  exact (measure_mono hsub).trans (volume_parabolicBoxMaximal_gt_le g (by positivity))

private theorem lintegral_ofReal_rpow_Ioo {p R : ℝ} (hp : 0 < p) (hR : 0 ≤ R) :
    (∫⁻ t in Ioo 0 R, ENNReal.ofReal (t ^ (p-1))) = ENNReal.ofReal (R ^ p / p) := by
  have hi : IntervalIntegrable (fun x : ℝ => x ^ (p-1)) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR |>.mp hi),
    ← intervalIntegral.integral_of_le hR, integral_rpow (Or.inl (by linarith : -1 < p-1)),
    sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact Real.rpow_nonneg ht.1.le _

private theorem rpow_eq_lintegral_superlevel (a : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    a ^ p = ∫⁻ t in Ioi (0 : ℝ), if ENNReal.ofReal t < a then ENNReal.ofReal (p * t ^ (p-1)) else 0 := by
  let G (t : ℝ) := ENNReal.ofReal (p * t ^ (p-1))
  have hg (R : ℝ) (hR : 0 ≤ R) : (∫⁻ t in Ioo 0 R, G t) = ENNReal.ofReal (R ^ p) := by
    simp_rw [G, ENNReal.ofReal_mul hp.le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_ofReal_rpow_Ioo hp hR,
      ← ENNReal.ofReal_mul hp.le]
    congr 1
    field_simp
  by_cases hf : a = ⊤
  · rw [hf, ENNReal.top_rpow_of_pos hp]
    simp only [ENNReal.ofReal_lt_top, ite_true]
    have hsup : (⨆ n : ℕ, ((n : ℝ≥0∞) ^ p)) = ⊤ := by
      by_contra hne
      let c := ⨆ n : ℕ, ((n : ℝ≥0∞) ^ p)
      have hpow : (⨆ n : ℕ, (n : ℝ≥0∞)) ≤ c ^ p⁻¹ := by
        apply iSup_le
        intro n
        apply (ENNReal.rpow_le_rpow_iff hp).1
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
        exact le_iSup (fun n : ℕ => (n : ℝ≥0∞) ^ p) n
      rw [ENNReal.iSup_natCast] at hpow
      exact (not_le_of_gt (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hp.le) hne)) hpow
    apply le_antisymm _ le_top
    rw [← hsup]
    apply iSup_le
    intro n
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, ← hg]
    · exact lintegral_mono_set (fun _ ht => ht.1)
    · positivity
  · let R := a.toReal
    have he : (fun t : ℝ => if ENNReal.ofReal t < a then G t else 0) =ᵐ[volume.restrict (Ioi 0)]
        (Iio R).indicator G := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hh : ENNReal.ofReal t < a ↔ t ∈ Iio R := by
        rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal ht.le]
        rfl
      by_cases h : t ∈ Iio R <;> simp [h, hh]
    rw [lintegral_congr_ae he, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      show Iio R ∩ Ioi 0 = Ioo 0 R from Iio_inter_Ioi, hg R ENNReal.toReal_nonneg]
    change a ^ p = ENNReal.ofReal (a.toReal ^ p)
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le, ENNReal.ofReal_toReal hf]

private theorem lintegral_rpow_distribution {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {f : X → ℝ≥0∞} (hf : Measurable f)
    {p : ℝ} (hp : 0 < p) :
    (∫⁻ z, f z ^ p ∂μ) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p-1)) * μ {z | ENNReal.ofReal t < f z} := by
  let H (z : X) (t : ℝ) := if ENNReal.ofReal t < f z then ENNReal.ofReal (p*t^(p-1)) else 0
  have hH : Measurable (Function.uncurry H) := by
    apply Measurable.ite
    · exact measurableSet_lt (measurable_snd.ennreal_ofReal) (hf.comp measurable_fst)
    · fun_prop
    · exact measurable_const
  simp_rw [rpow_eq_lintegral_superlevel _ hp]
  rw [lintegral_lintegral_swap (f := H) hH.aemeasurable]
  apply lintegral_congr
  intro t
  have he : (fun z => H z t) = {z | ENNReal.ofReal t < f z}.indicator
      (fun _ => ENNReal.ofReal (p*t^(p-1))) := by
    funext z
    by_cases hz : ENNReal.ofReal t < f z <;> simp [H, hz]
  rw [he, lintegral_indicator (measurableSet_lt measurable_const hf), lintegral_const,
    Measure.restrict_apply_univ]

/-- Strong type for the uncentered parabolic box maximal operator
(bp:base:box-max). The inequality is in the (p)-th powers of the norms. -/
theorem parabolicBoxMaximal_strong {f : Plane → ℝ≥0∞} (hf : Measurable f)
    {p : ℝ} (hp : 1 < p) :
    (∫⁻ z, parabolicBoxMaximal f z ^ p) ≤
      ENNReal.ofReal (250*p * (2^(p-1) / (p-1))) * ∫⁻ z, f z ^ p := by
  let w (t : ℝ) := ENNReal.ofReal (t^(p-2))
  let c := ENNReal.ofReal (250*p)
  let d := ENNReal.ofReal (2^(p-1) / (p-1))
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let S (t : ℝ) := {z | ENNReal.ofReal (t / 2) < f z}
  let J (t : ℝ) (z : Plane) := if z ∈ S t then w t * f z else 0
  have hw : Measurable w := by unfold w; fun_prop
  have hJ : Measurable (Function.uncurry J) := by
    apply Measurable.ite
    · refine measurableSet_lt ?_ (hf.comp measurable_snd)
      exact (measurable_fst.div_const (2 : ℝ)).ennreal_ofReal
    · exact (hw.comp measurable_fst).mul (hf.comp measurable_snd)
    · exact measurable_const
  rw [lintegral_rpow_distribution (measurable_parabolicBoxMaximal f) (by linarith : 0 < p)]
  have h₁ : (∫⁻ t, ENNReal.ofReal (p * t ^ (p-1)) *
      volume {z | ENNReal.ofReal t < parabolicBoxMaximal f z} ∂ν) ≤
        ∫⁻ t, c * (∫⁻ z : Plane, J t z) ∂ν := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have hS : MeasurableSet (S t) := measurableSet_lt measurable_const hf
    have he : (fun z => J t z) = (S t).indicator (fun z => w t * f z) := by
      funext z
      by_cases hz : z ∈ S t <;> simp [J,hz]
    have hi : (∫⁻ z, J t z) = w t * ∫⁻ z in S t, f z := by
      rw [he, lintegral_indicator hS, lintegral_const_mul _ hf]
    rw [hi]
    refine (mul_le_mul_right (parabolicBoxMaximal_superlevel_truncate hf ht) _).trans_eq ?_
    let m := ∫⁻ z in S t, f z
    change ENNReal.ofReal (p*t^(p-1)) * (125 * (m / ENNReal.ofReal (t/2))) =
        c * (w t * m)
    have ht' : 0 < t := ht
    have ha : (ENNReal.ofReal (p*t^(p-1)) / ENNReal.ofReal (t/2)) * 125 = c * w t := by
      rw [← ENNReal.ofReal_div_of_pos (by positivity : 0 < t/2),
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
      unfold c w
      rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 250 * p)]
      congr 1
      rw [show p - 2 = p - 1 - 1 by ring, Real.rpow_sub ht' (p - 1) 1, Real.rpow_one]
      generalize t ^ (p-1) = q
      field_simp
      ring
    calc
      _ = ((ENNReal.ofReal (p*t^(p-1)) / ENNReal.ofReal (t/2)) * 125) * m := by
        simp only [ENNReal.div_eq_inv_mul]
        ac_rfl
      _ = _ := by rw [ha, mul_assoc]
  have h₂ (z : Plane) : (∫⁻ t, J t z ∂ν) ≤ d * f z ^ p := by
    by_cases htop : f z = ⊤
    · have hd : d ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr
        (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (sub_pos.mpr hp))
      rw [htop, ENNReal.top_rpow_of_pos (show 0 < p by linarith), ENNReal.mul_top hd]
      exact le_top
    let R := 2 * (f z).toReal
    have hR : 0 ≤ R := by unfold R; positivity
    have he : (fun t => J t z) =ᵐ[ν] (Iio R).indicator (fun t => w t * f z) := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      have hcond : z ∈ S t ↔ t ∈ Iio R := by
        change ENNReal.ofReal (t/2) < f z ↔ t < 2 * (f z).toReal
        rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top htop,
          ENNReal.toReal_ofReal (by positivity)]
        constructor <;> intro h <;> linarith
      by_cases h : t ∈ Iio R <;> simp [J,h,hcond]
    rw [lintegral_congr_ae he, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      show Iio R ∩ Ioi 0 = Ioo 0 R from Iio_inter_Ioi, lintegral_mul_const _ hw]
    have hwint : (∫⁻ t in Ioo (0 : ℝ) R, w t) = ENNReal.ofReal (R^(p-1)/(p-1)) := by
      unfold w
      rw [show p-2=p-1-1 by ring]
      exact lintegral_ofReal_rpow_Ioo (p := p-1) (by linarith) hR
    rw [hwint]
    have heq : ENNReal.ofReal (R^(p-1)/(p-1)) = d * (f z)^(p-1) := by
      unfold d R
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ENNReal.toReal_nonneg,
        mul_div_right_comm, ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith), ENNReal.ofReal_toReal htop]
    have hprod : f z ^ (p - 1) * f z = f z ^ p := by
      have h := ENNReal.rpow_add_of_nonneg (x := f z) (p - 1) 1 (by linarith) (by norm_num)
      simpa [show p-1+1=p by ring] using h.symm
    rw [heq, mul_assoc, hprod]
  apply h₁.trans
  rw [lintegral_const_mul' c _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap (f := J) hJ.aemeasurable]
  refine (mul_le_mul_right (lintegral_mono h₂) _).trans_eq ?_
  rw [lintegral_const_mul' d _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- Parabolic dilation as an ordinary real-linear map. -/
def parabolicDilation (s : ℝ) : Plane →L[ℝ] Plane :=
  (s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (s ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] theorem parabolicDilation_apply (s : ℝ) (z : Plane) :
    parabolicDilation s z = (s * z.1, s ^ 2 * z.2) := rfl

private theorem parabolicBox_average_le_maximal (f : Plane → ℝ≥0∞)
    {x z : Plane} {r : ℝ} (hr : 0 < r) (hz : z ∈ parabolicBox x r) :
    (∫⁻ y in parabolicBox x r, f y) ≤ volume (parabolicBox x r) * parabolicBoxMaximal f z := by
  have he : parabolicBoxAverage f x r ≤ parabolicBoxMaximal f z :=
    le_iSup (fun i : {i : Plane × ℝ // 0 < i.2 ∧ z ∈ parabolicBox i.1 i.2} =>
      parabolicBoxAverage f i.1.1 i.1.2) ⟨(x,r),hr,hz⟩
  have hv₀ : volume (parabolicBox x r) ≠ 0 := by
    rw [volume_parabolicBox x hr.le]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hvf : volume (parabolicBox x r) ≠ ⊤ := by rw [volume_parabolicBox x hr.le]; exact ENNReal.ofReal_ne_top
  exact (ENNReal.div_le_iff hv₀ hvf).mp he |>.trans_eq (mul_comm ..)

private theorem parabolicBox_subset_add_of_center {x z : Plane} {r u : ℝ}
    (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hx : |x.1 - z.1| ≤ r) (hy : |x.2 - z.2| ≤ r ^ 2) :
    parabolicBox x u ⊆ parabolicBox z (r + u) := by
  intro y hy'
  rw [mem_parabolicBox_iff] at hy' ⊢
  constructor
  · linarith [(abs_sub_le y.1 x.1 z.1), hy'.1]
  · nlinarith [(abs_sub_le y.2 x.2 z.2), hy'.2, mul_nonneg hr hu]

private theorem norm_parabolicDilation_sub_ge_of_notMem {s u : ℝ} (hs : 0 < s) (hu : 1 ≤ u)
    {x y : Plane} (hy : y ∉ parabolicBox x (u * s)) :
    u ≤ ‖parabolicDilation s⁻¹ (x - y)‖ := by
  rw [mem_parabolicBox_iff, not_and_or] at hy
  simp only [parabolicDilation_apply, Prod.fst_sub, Prod.snd_sub, Prod.norm_def, Real.norm_eq_abs]
  have hs₂ := pow_pos hs 2
  rcases hy with h | h
  · apply le_max_of_le_left
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs), abs_sub_comm x.1 y.1, ← div_eq_inv_mul]
    exact (le_div_iff₀ hs).2 (le_of_not_gt h)
  · apply le_max_of_le_right
    rw [abs_mul, abs_of_nonneg (sq_nonneg s⁻¹), abs_sub_comm x.2 y.2, inv_pow, ← div_eq_inv_mul]
    apply (le_div_iff₀ hs₂).2
    rw [mul_pow] at h
    have h'u : u ≤ u ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (zero_le_one.trans hu)]
    exact (mul_le_mul_of_nonneg_right h'u hs₂.le).trans (le_of_not_gt h)

private theorem exists_mem_dyadicParabolicBox {s : ℝ} (hs : 0 < s) (x y : Plane) :
    ∃ n : ℕ, y ∈ parabolicBox x ((2 : ℝ)^n * s) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt
    (max (|y.1-x.1|/s) (max 1 (|y.2-x.2|/(s^2)))) (by norm_num : 1 < (2 : ℝ))
  have h₁ : |y.1-x.1|/s < (2 : ℝ)^n := (le_max_left ..).trans_lt hn
  have h₂ : |y.2-x.2|/(s^2) < (2 : ℝ)^n := ((le_max_right 1 _).trans (le_max_right ..)).trans_lt hn
  have h₃ : (2 : ℝ)^n ≤ ((2 : ℝ)^n)^2 := by
    have h := one_le_pow₀ (by norm_num : 1 ≤ (2 : ℝ)) (n := n)
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (zero_le_one.trans h)]
  refine ⟨n, mem_parabolicBox_iff.mpr ⟨(div_lt_iff₀ hs).mp h₁, ?_⟩⟩
  rw [mul_pow]
  exact (div_lt_iff₀ (pow_pos hs 2)).mp (h₂.trans_le h₃)

/-- An absolute convolution bound for kernels with fourth-order decay in the
normalized Euclidean coordinates (bp:base:box-max). -/
theorem parabolicSchwartz_majorant {G : Plane → ℝ} {A s r : ℝ}
    (hA : 0 ≤ A) (hG : ∀ z, G z ≤ A) (hG₄ : ∀ z, ‖z‖^4 * G z ≤ A)
    (hs : 0 < s) (hr : s ≤ r) {x z : Plane}
    (hx : |x.1 - z.1| ≤ r) (hy : |x.2 - z.2| ≤ r^2)
    {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, ENNReal.ofReal (G (parabolicDilation s⁻¹ (x-y))) * f y) ≤
      ENNReal.ofReal (1024*A*r^3) * parabolicBoxMaximal f z := by
  classical
  let B (n : ℕ) := parabolicBox x ((2 : ℝ)^n * s)
  let R (n : ℕ) := r + (2 : ℝ)^n * s
  let W (n : ℕ) := ENNReal.ofReal (16*A*(1/16 : ℝ)^n)
  let F (n : ℕ) := (B n).indicator (fun y => W n * f y)
  let M := parabolicBoxMaximal f z
  have hF (n : ℕ) : Measurable (F n) :=
    (measurable_const.mul hf).indicator (isOpen_parabolicBox _ _).measurableSet
  have hdom (y : Plane) : ENNReal.ofReal (G (parabolicDilation s⁻¹ (x-y))) * f y ≤
      ∑' n, F n y := by
    let u := parabolicDilation s⁻¹ (x-y)
    let hm : ∃ n, y ∈ B n := exists_mem_dyadicParabolicBox hs x y
    have hn : y ∈ B (Nat.find hm) := Nat.find_spec hm
    apply (le_trans ?_ (ENNReal.le_tsum (Nat.find hm)))
    rw [show F (Nat.find hm) y = W (Nat.find hm) * f y from indicator_of_mem hn _]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    change G u ≤ 16*A*(1/16 : ℝ)^(Nat.find hm)
    cases hget : Nat.find hm with
    | zero =>
      rw [pow_zero, mul_one]
      exact (hG u).trans (by linarith)
    | succ k =>
      have hprevious : y ∉ B k := Nat.find_min hm (by rw [hget]; exact Nat.lt_succ_self _)
      have hsize : (2 : ℝ)^k ≤ ‖u‖ := norm_parabolicDilation_sub_ge_of_notMem hs
        (one_le_pow₀ (by norm_num)) hprevious
      have hpow : ((2 : ℝ)^k) ^ 4 ≤ ‖u‖ ^ 4 := by
        have h' : 0 ≤ (2 : ℝ)^k := by positivity
        exact pow_le_pow_left₀ h' hsize 4
      by_cases hgu : G u ≤ 0
      · exact hgu.trans (by positivity)
      have hbound : G u ≤ A / (((2 : ℝ)^k)^4) :=
        (le_div_iff₀ (by positivity)).2
          ((mul_le_mul_of_nonneg_left hpow (le_of_not_ge hgu)).trans_eq
            (mul_comm (G u) (‖u‖^4)) |>.trans (hG₄ u))
      refine hbound.trans_eq ?_
      rw [← pow_mul, Nat.mul_comm k 4, pow_mul, show (2 : ℝ)^4 = 16 by norm_num,
        pow_succ, div_eq_mul_inv, ← inv_pow]
      ring
  have hbound (n : ℕ) : (∫⁻ y, F n y) ≤ ENNReal.ofReal (512*A*r^3*(1/2 : ℝ)^n) * M := by
    have hR : 0 < R n := by unfold R; positivity [hs.trans_le hr]
    have hB : B n ⊆ parabolicBox z (R n) :=
      parabolicBox_subset_add_of_center (hs.trans_le hr).le (by positivity) hx hy
    have hRn : R n ≤ 2 * (2 : ℝ)^n * r := by
      have htwo : 1 ≤ (2 : ℝ)^n := one_le_pow₀ (by norm_num)
      dsimp [R]
      nlinarith [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (2 : ℝ)^n),
        mul_le_mul_of_nonneg_right htwo (hs.trans_le hr).le]
    have hvol : volume (parabolicBox z (R n)) ≤ ENNReal.ofReal (32 * (8 : ℝ)^n * r^3) := by
      rw [volume_parabolicBox _ hR.le]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ 4 * (2 * (2 : ℝ)^n * r)^3 := by gcongr
        _ = _ := by
          rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm n 3, pow_mul, show (2 : ℝ)^3 = 8 by norm_num]
          ring
    have hcenter : z ∈ parabolicBox z (R n) := mem_parabolicBox_iff.mpr
      (by simpa using And.intro hR (pow_pos hR 2))
    unfold F
    rw [lintegral_indicator (isOpen_parabolicBox _ _).measurableSet, lintegral_const_mul _ hf]
    calc
      _ ≤ W n * (∫⁻ y in parabolicBox z (R n), f y) :=
        mul_le_mul_right (lintegral_mono_set hB) _
      _ ≤ W n * (volume (parabolicBox z (R n)) * M) :=
        mul_le_mul_right (parabolicBox_average_le_maximal f hR hcenter) _
      _ ≤ W n * (ENNReal.ofReal (32 * (8 : ℝ)^n * r^3) * M) :=
        mul_le_mul_right (mul_le_mul_left hvol M) _
      _ = _ := by
        rw [← mul_assoc]
        unfold W
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 2
        calc
          _ = 512*A*r^3*((1/16 : ℝ)^n * (8 : ℝ)^n) := by ring
          _ = _ := by rw [← mul_pow]; norm_num
  calc
    _ ≤ ∫⁻ y, ∑' n, F n y := lintegral_mono hdom
    _ = ∑' n, ∫⁻ y, F n y := lintegral_tsum (fun n => (hF n).aemeasurable)
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (512*A*r^3*(1/2 : ℝ)^n) * M := ENNReal.tsum_le_tsum hbound
    _ = _ := by
      have hr₀ := (hs.trans_le hr).le
      simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 512*A*r^3),
        ENNReal.ofReal_pow (by norm_num : 0 ≤ (1/2 : ℝ))]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
        show ENNReal.ofReal (1/2 : ℝ) = 2⁻¹ by
          rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_one,
            ENNReal.ofReal_ofNat, one_div],
        ENNReal.tsum_geometric_two,
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring

/-- The Schwartz kernel at spatial resolution `s`. -/
noncomputable def parabolicScaledKernel (ψ : 𝓢(Plane, ℂ)) (s : ℝ) : Plane → ℂ :=
  s⁻¹ ^ 3 • (ψ ∘ parabolicDilation s⁻¹)

/-- A mixed partial derivative, evaluated on horizontal and vertical
coordinate unit vectors. -/
noncomputable def parabolicPartial (a b : ℕ) (F : Plane → ℂ) (z : Plane) : ℂ :=
  iteratedFDeriv ℝ (a+b) F z (fun i => if i.1 < a then (1,0) else (0,1))

private theorem norm_parabolicPartial_scaledKernel_le (ψ : 𝓢(Plane, ℂ)) (a b : ℕ)
    {s : ℝ} (hs : 0 < s) (z : Plane) :
    ‖parabolicPartial a b (parabolicScaledKernel ψ s) z‖ ≤
      (s^(3+a+2*b))⁻¹ * ‖iteratedFDeriv ℝ (a+b) ψ (parabolicDilation s⁻¹ z)‖ := by
  let D := parabolicDilation s⁻¹
  let v (i : Fin (a+b)) : Plane := if i.1 < a then (1,0) else (0,1)
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (ψ ∘ D) := (ψ.smooth _).comp D.contDiff
  have hcast (i : Fin a) : ‖D (v (Fin.castAdd b i))‖ = s⁻¹ := by
    simp [D,v,Prod.norm_def,Real.norm_eq_abs, hs.le]
  have hnat (i : Fin b) : ‖D (v (Fin.natAdd a i))‖ = (s⁻¹)^2 := by
    simp [D,v,Prod.norm_def,Real.norm_eq_abs, sq_nonneg s]
  have hprod : ∏ i, ‖D (v i)‖ = s⁻¹ ^ a * ((s⁻¹)^2)^b := by
    rw [Fin.prod_univ_add]
    simp_rw [hcast, hnat, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change ‖iteratedFDeriv ℝ (a+b) (s⁻¹ ^ 3 • (ψ ∘ D)) z v‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hsm.contDiffAt.of_le (by simp)),
    D.iteratedFDeriv_comp_right (ψ.smooth (⊤ : ℕ∞)) z (by simp)]
  simp only [smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hs.le) _)]
  refine (mul_le_mul_of_nonneg_left
    ((iteratedFDeriv ℝ (a+b) ψ (D z)).le_opNorm (fun i => D (v i))) (by positivity)).trans_eq ?_
  rw [hprod, ← pow_mul, ← pow_add]
  calc
    _ = (s⁻¹ ^ 3 * s⁻¹^(a+2*b)) * ‖iteratedFDeriv ℝ (a+b) ψ (D z)‖ := by ring
    _ = _ := by rw [← pow_add, inv_pow, show 3+(a+2*b)=3+a+2*b by omega]

/-- Convolution with the mixed derivative of a scaled Schwartz kernel. -/
noncomputable def parabolicSchwartzConvolution (a b : ℕ) (ψ : 𝓢(Plane, ℂ))
    (s : ℝ) (f : Plane → ℂ) (x : Plane) : ℂ :=
  ∫ y : Plane, parabolicPartial a b (parabolicScaledKernel ψ s) (x-y) * f y

/-- Uniform convolution estimate with arbitrary comparison point in the
same parabolic rectangle (bp:base:box-max). -/
theorem parabolicSchwartzConvolution_le (ψ : 𝓢(Plane, ℂ)) (a b : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {s r : ℝ}, 0 < s → s ≤ r → ∀ {x z : Plane},
      |x.1-z.1| ≤ r → |x.2-z.2| ≤ r^2 → ∀ {f : Plane → ℂ}, Measurable f →
      ‖parabolicSchwartzConvolution a b ψ s f x‖ₑ ≤
        ENNReal.ofReal (C * (s^(a+2*b))⁻¹ * (r/s)^3) * parabolicBoxMaximal (fun y => ‖f y‖ₑ) z := by
  let A := max 1 (max (SchwartzMap.seminorm ℝ 0 (a+b) ψ) (SchwartzMap.seminorm ℝ 4 (a+b) ψ))
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨1024*A, by positivity, ?_⟩
  intro s r hs hr x z hx hy f hf
  let G (u : Plane) := ‖iteratedFDeriv ℝ (a+b) ψ u‖
  let c := ENNReal.ofReal ((s^(3+a+2*b))⁻¹)
  let f₀ (y : Plane) := ‖f y‖ₑ
  have hG (u : Plane) : G u ≤ A :=
    (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ ψ (a+b) u).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hG₄ (u : Plane) : ‖u‖^4 * G u ≤ A :=
    (SchwartzMap.le_seminorm ℝ 4 (a+b) ψ u).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hf₀ : Measurable f₀ := hf.enorm
  calc
    _ ≤ ∫⁻ y, ‖parabolicPartial a b (parabolicScaledKernel ψ s) (x-y) * f y‖ₑ :=
      enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ y, c * (ENNReal.ofReal (G (parabolicDilation s⁻¹ (x-y))) * f₀ y) := by
      apply lintegral_mono
      intro y
      change ‖parabolicPartial a b (parabolicScaledKernel ψ s) (x-y) * f y‖ₑ ≤
        c * (ENNReal.ofReal (G (parabolicDilation s⁻¹ (x-y))) * f₀ y)
      rw [← ofReal_norm, norm_mul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
      rw [show ENNReal.ofReal ‖f y‖ = f₀ y from ofReal_norm (f y)]
      rw [← mul_assoc]
      apply mul_le_mul_left
      unfold c
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (norm_parabolicPartial_scaledKernel_le ψ a b hs _)
    _ = c * ∫⁻ y, ENNReal.ofReal (G (parabolicDilation s⁻¹ (x-y))) * f₀ y :=
      lintegral_const_mul' c _ ENNReal.ofReal_ne_top
    _ ≤ c * (ENNReal.ofReal (1024*A*r^3) * parabolicBoxMaximal f₀ z) :=
      mul_le_mul_right (parabolicSchwartz_majorant hA.le hG hG₄ hs hr hx hy hf₀) _
    _ = _ := by
      rw [← mul_assoc]
      unfold c
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [show 3+a+2*b = a+2*b+3 by omega, pow_add, mul_inv, div_pow, div_eq_mul_inv]
      ring

theorem parabolicSchwartzConvolution_le_rect (ψ : 𝓢(Plane, ℂ)) (a b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r Λ : ℝ}, 0 < r → 1 ≤ Λ →
      ∀ {h x z : Plane}, x ∈ physicalRectangle h r → z ∈ physicalRectangle h r →
      ∀ {f : Plane → ℂ}, Measurable f →
      ‖parabolicSchwartzConvolution a b ψ (r/Λ) f x‖ₑ ≤
        ENNReal.ofReal (C * ((r/Λ)^(a+2*b))⁻¹ * Λ^3) *
          parabolicBoxMaximal (fun y => ‖f y‖ₑ) z := by
  obtain ⟨C,hC,h⟩ := parabolicSchwartzConvolution_le ψ a b
  refine ⟨C,hC,?_⟩
  intro r Λ hr hΛ c x z hx hz f hf
  have hΛ₀ : 0 < Λ := zero_lt_one.trans_le hΛ
  have hxr : |x.1-z.1| ≤ r := abs_le.mpr
    ⟨by linarith [hx.1.1,hz.1.2], by linarith [hx.1.2,hz.1.1]⟩
  have hzr : |x.2-z.2| ≤ r^2 := abs_le.mpr
    ⟨by linarith [hx.2.1,hz.2.2], by linarith [hx.2.2,hz.2.1]⟩
  have hh := h (div_pos hr hΛ₀) (div_le_self hr.le hΛ) hxr hzr hf
  rwa [div_div_cancel₀ hr.ne'] at hh

theorem parabolicSchwartzConvolution_le_pointwise (ψ : 𝓢(Plane, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : ℝ}, 0 < s → ∀ {f : Plane → ℂ}, Measurable f →
      ∀ x : Plane, ‖∫ y : Plane, parabolicScaledKernel ψ s (x-y) * f y‖ₑ ≤
        ENNReal.ofReal C * parabolicBoxMaximal (fun y => ‖f y‖ₑ) x := by
  obtain ⟨C,hC,h⟩ := parabolicSchwartzConvolution_le ψ 0 0
  refine ⟨C,hC,?_⟩
  intro s hs f hf x
  have h₁ : |x.1-x.1| ≤ s := by simpa using hs.le
  have h₂ : |x.2-x.2| ≤ s^2 := by simpa using sq_nonneg s
  have hh := h hs le_rfl h₁ h₂ hf
  simpa [parabolicSchwartzConvolution, parabolicPartial, iteratedFDeriv_zero_apply, hs.ne'] using hh

private theorem lintegral_cutoff_swap {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {A : Set (ℝ × X)} (hA : MeasurableSet A) {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ t in Ioi (0 : ℝ), w t * (∫⁻ x in Prod.mk t ⁻¹' A, g x ∂μ)) =
      ∫⁻ x, (∫⁻ t in Ioi 0 ∩ ((fun t => (t,x)) ⁻¹' A), w t) * g x ∂μ := by
  let F (t : ℝ) (x : X) := A.indicator (fun u => w u.1 * g u.2) (t,x)
  have hF : Measurable (Function.uncurry F) :=
    ((hw.comp measurable_fst).mul (hg.comp measurable_snd)).indicator hA
  have ht (t : ℝ) : ∫⁻ x, F t x ∂μ = w t * (∫⁻ x in Prod.mk t ⁻¹' A, g x ∂μ) := by
    have hm : MeasurableSet (Prod.mk t ⁻¹' A) := hA.preimage (measurable_const.prodMk measurable_id)
    rw [show (fun x => F t x) = (Prod.mk t ⁻¹' A).indicator (fun x => w t * g x) from rfl,
      lintegral_indicator hm, lintegral_const_mul _ hg]
  simp_rw [← ht]
  rw [lintegral_lintegral_swap (f := F) hF.aemeasurable]
  apply lintegral_congr
  intro x
  have hm : MeasurableSet ((fun t => (t,x)) ⁻¹' A) := hA.preimage
    (measurable_id.prodMk measurable_const)
  rw [show (fun t => F t x) = ((fun t => (t,x)) ⁻¹' A).indicator
      (fun t => w t * g x) from rfl, lintegral_indicator hm, Measure.restrict_restrict hm,
    inter_comm, lintegral_mul_const _ hw]

private theorem scaled_power_product {u s p q : ℝ} (hu : 0 < u) (hs : 0 < s) :
    u ^ q * (u/s) ^ (p-q) = s ^ (q-p) * u ^ p := by
  rw [Real.div_rpow hu.le hs.le, div_eq_mul_inv, ← Real.rpow_neg hs.le,
    ← mul_assoc, ← Real.rpow_add hu, show q+(p-q)=p by ring,
    show -(p-q)=q-p by ring, mul_comm]

private theorem lintegral_tail_power_gt {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SFinite μ] {u : X → ℝ} (hu : Measurable u) (hu₀ : ∀ x, 0 ≤ u x)
    {s p q : ℝ} (hs : 0 < s) (hq : 0 < q) (hqp : q < p) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p-q-1)) *
      (∫⁻ x in {x | s*t < u x}, ENNReal.ofReal (u x ^ q) ∂μ)) =
        ENNReal.ofReal (s ^ (q-p) / (p-q)) * ∫⁻ x, ENNReal.ofReal (u x ^ p) ∂μ := by
  let A : Set (ℝ × X) := {v | s*v.1 < u v.2}
  let w (t : ℝ) := ENNReal.ofReal (t^(p-q-1))
  let g (x : X) := ENNReal.ofReal (u x ^ q)
  have hA : MeasurableSet A := measurableSet_lt (measurable_fst.const_mul _) (hu.comp measurable_snd)
  have hw : Measurable w := by unfold w; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  change (∫⁻ t in Ioi (0 : ℝ), w t * (∫⁻ x in Prod.mk t ⁻¹' A, g x ∂μ)) = _
  rw [lintegral_cutoff_swap μ hA hw hg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  have he : Ioi (0 : ℝ) ∩ ((fun t => (t,x)) ⁻¹' A) = Ioo 0 (u x / s) := by
    ext t
    change (0 < t ∧ s*t < u x) ↔ 0 < t ∧ t < u x / s
    rw [lt_div_iff₀ hs, mul_comm t]
  rw [he, lintegral_ofReal_rpow_Ioo (p := p-q) (sub_pos.mpr hqp) (div_nonneg (hu₀ x) hs.le)]
  unfold g
  rw [← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg (div_nonneg (hu₀ x) hs.le) _) (sub_nonneg.mpr hqp.le)),
    ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hs.le _) (sub_nonneg.mpr hqp.le))]
  congr 1
  rcases (hu₀ x).eq_or_lt with h | h
  · rw [← h, Real.zero_rpow hq.ne', Real.zero_rpow (hq.trans hqp).ne']
    simp
  · rw [div_mul_eq_mul_div, mul_comm ((u x / s) ^ (p-q)) (u x ^ q), scaled_power_product h hs,
      mul_div_right_comm]

private theorem lintegral_tail_power_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SFinite μ] {u : X → ℝ} (hu : Measurable u) (hu₀ : ∀ x, 0 ≤ u x)
    {s p q : ℝ} (hs : 0 < s) (hp : 0 < p) (hpq : p < q) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p-q-1)) *
      (∫⁻ x in {x | u x ≤ s*t}, ENNReal.ofReal (u x ^ q) ∂μ)) =
        ENNReal.ofReal (s ^ (q-p) / (q-p)) * ∫⁻ x, ENNReal.ofReal (u x ^ p) ∂μ := by
  let A : Set (ℝ × X) := {v | u v.2 ≤ s*v.1}
  let w (t : ℝ) := ENNReal.ofReal (t^(p-q-1))
  let g (x : X) := ENNReal.ofReal (u x ^ q)
  have hA : MeasurableSet A := measurableSet_le (hu.comp measurable_snd) (measurable_fst.const_mul _)
  have hw : Measurable w := by unfold w; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  change (∫⁻ t in Ioi (0 : ℝ), w t * (∫⁻ x in Prod.mk t ⁻¹' A, g x ∂μ)) = _
  rw [lintegral_cutoff_swap μ hA hw hg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  rcases (hu₀ x).eq_or_lt with hx | hx
  · simp [g, ← hx, Real.zero_rpow hp.ne', Real.zero_rpow (hp.trans hpq).ne']
  have hcut : 0 < u x / s := div_pos hx hs
  have he : Ioi (0 : ℝ) ∩ ((fun t => (t,x)) ⁻¹' A) = Ici (u x / s) := by
    ext t
    change (0 < t ∧ u x ≤ s*t) ↔ u x / s ≤ t
    rw [div_le_iff₀ hs, mul_comm t]
    exact ⟨And.right,fun ht => ⟨hcut.trans_le ((div_le_iff₀ hs).mpr (by simpa [mul_comm] using ht)),ht⟩⟩
  have hp' : p-q-1 < -1 := by linarith
  have hInt : (∫⁻ t in Ici (u x / s), w t) = ENNReal.ofReal ((u x / s)^(p-q)/(q-p)) := by
    unfold w
    rw [← restrict_Ioi_eq_restrict_Ici, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_rpow_of_lt hp' hcut), integral_Ioi_rpow_of_lt hp' hcut,
      sub_add_cancel]
    · congr 1
      generalize (u x/s)^(p-q) = a
      field_simp [sub_ne_zero.mpr hpq.ne, sub_ne_zero.mpr hpq.ne']
      ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Real.rpow_nonneg (hcut.trans ht).le _
  rw [he, hInt]
  unfold g
  rw [← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hcut.le _) (sub_nonneg.mpr hpq.le)),
    ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hs.le _) (sub_nonneg.mpr hpq.le))]
  congr 1
  rw [div_mul_eq_mul_div, mul_comm ((u x / s) ^ (p-q)) (u x ^ q), scaled_power_product hx hs,
    mul_div_right_comm]

private theorem measurable_lintegral_sections {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {A : Set (ℝ × X)} (hA : MeasurableSet A)
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun t : ℝ => ∫⁻ x in Prod.mk t ⁻¹' A, g x ∂μ) := by
  let G := A.indicator (g ∘ (Prod.snd : ℝ × X → X))
  have hm : Measurable G := (hg.comp measurable_snd).indicator hA
  convert (hm.lintegral_prod_right' (ν := μ)) using 1
  funext t
  have hT : MeasurableSet (Prod.mk t ⁻¹' A) :=
    hA.preimage (measurable_const.prodMk measurable_id)
  rw [← lintegral_indicator hT]
  rfl

/-- A weak-type bound with its operator norm constant before taking the
`p`-th power. The operator records the magnitude of its output. -/
def WeakLpBound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (T : (X → ℂ) → Y → ℝ≥0∞) (p A : ℝ) : Prop :=
  ∀ f : X → ℂ, Measurable f → ∀ t > 0,
    ν {y | ENNReal.ofReal t < T f y} ≤ ENNReal.ofReal ((A/t)^p) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ

private theorem interpolation_layer_weight {A p q t : ℝ} (hA : 0 < A) (hp : 0 < p)
    (ht : 0 < t) :
    ENNReal.ofReal (p * t^(p-1)) * ENNReal.ofReal ((A/(t/2))^q) =
      ENNReal.ofReal (p*(2*A)^q) * ENNReal.ofReal (t^(p-q-1)) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have he : A / (t/2) = (2*A)/t := by ring
  rw [he, Real.div_rpow (by positivity) ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le]
  calc
    _ = p * (2*A)^q * (t^(p-1) * t^(-q)) := by ring
    _ = _ := by rw [← Real.rpow_add ht, show p-1 + -q = p-q-1 by ring]

/-- The two-piece distribution estimate with an arbitrary positive
splitting constant (bp:base:weak-interp). -/
theorem weakInterpolation_split_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (T : (X → ℂ) → Y → ℝ≥0∞)
    (hTm : ∀ f, Measurable f → Measurable (T f))
    {p₀ p p₁ A₀ A₁ s : ℝ} (hp₀ : 0 < p₀) (h₀ : p₀ < p) (h₁ : p < p₁)
    (hTa : ∀ f g, Measurable f → Measurable g → MemLp f (ENNReal.ofReal p₀) μ →
      MemLp g (ENNReal.ofReal p₁) μ → ∀ᵐ y ∂ν, T (f + g) y ≤ T f y + T g y)
    (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (hs : 0 < s)
    (hW₀ : WeakLpBound μ ν T p₀ A₀) (hW₁ : WeakLpBound μ ν T p₁ A₁)
    {f : X → ℂ} (hf : Measurable f) :
    (∫⁻ y, T f y ^ p ∂ν) ≤
      ENNReal.ofReal (p * (2*A₀)^p₀ * (s^(p₀-p)/(p-p₀)) +
        p * (2*A₁)^p₁ * (s^(p₁-p)/(p₁-p))) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  let u (x : X) := ‖f x‖
  have hu : Measurable u := hf.norm
  have hu₀ (x : X) : 0 ≤ u x := norm_nonneg _
  have hp := hp₀.trans h₀
  have hp₁ := hp.trans h₁
  let S (t : ℝ) := {x | s*t < u x}
  let I₀ (t : ℝ) := ∫⁻ x in S t, ENNReal.ofReal (u x ^ p₀) ∂μ
  let I₁ (t : ℝ) := ∫⁻ x in (S t)ᶜ, ENNReal.ofReal (u x ^ p₁) ∂μ
  let c₀ := ENNReal.ofReal (p*(2*A₀)^p₀)
  let c₁ := ENNReal.ofReal (p*(2*A₁)^p₁)
  let w₀ (t : ℝ) := ENNReal.ofReal (t^(p-p₀-1))
  let w₁ (t : ℝ) := ENNReal.ofReal (t^(p-p₁-1))
  let ρ := (volume : Measure ℝ).restrict (Ioi 0)
  have hS (t : ℝ) : MeasurableSet (S t) := measurableSet_lt measurable_const hu
  have hI₀ : Measurable I₀ :=
    measurable_lintegral_sections μ (A := {v : ℝ × X | s*v.1 < u v.2})
      (measurableSet_lt (measurable_fst.const_mul s) (hu.comp measurable_snd))
      (by fun_prop)
  have hW (t : ℝ) (ht : 0 < t) :
      ν {y | ENNReal.ofReal t < T f y} ≤
        ENNReal.ofReal ((A₀/(t/2))^p₀) * I₀ t + ENNReal.ofReal ((A₁/(t/2))^p₁) * I₁ t := by
    let f₀ := (S t).indicator f
    let f₁ := (S t)ᶜ.indicator f
    have hf₀ : Measurable f₀ := hf.indicator (hS t)
    have hf₁ : Measurable f₁ := hf.indicator (hS t).compl
    have hsplit : f₀ + f₁ = f := by
      funext x
      by_cases hx : x ∈ S t <;> simp [f₀,f₁,hx]
    have hcut (B : Set X) (hB : MeasurableSet B) (q : ℝ) (hq : 0 < q) :
        (∫⁻ x, ‖B.indicator f x‖ₑ ^ q ∂μ) =
          ∫⁻ x in B, ENNReal.ofReal (u x ^ q) ∂μ := by
      rw [← lintegral_indicator hB]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ B
      · simp [indicator_of_mem hx, u, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, ofReal_norm]
      · simp [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hq]
    by_cases hI₀t : I₀ t = ⊤
    · rw [hI₀t, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)), top_add]
      exact le_top
    by_cases hI₁t : I₁ t = ⊤
    · rw [hI₁t, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)), add_top]
      exact le_top
    have hmem (q : ℝ) (hq : 0 < q) {u : X → ℂ} (hu : Measurable u)
        (h : (∫⁻ x, ‖u x‖ₑ ^ q ∂μ) ≠ ⊤) : MemLp u (ENNReal.ofReal q) μ := by
      exact (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
        (ENNReal.ofReal_ne_zero_iff.mpr hq) ENNReal.ofReal_ne_top hu.aestronglyMeasurable).2
        (by rwa [ENNReal.toReal_ofReal hq.le, lt_top_iff_ne_top])
    have hmem₀ := hmem p₀ hp₀ hf₀ (by rwa [hcut _ (hS t) p₀ hp₀])
    have hmem₁ := hmem p₁ hp₁ hf₁ (by rwa [hcut _ (hS t).compl p₁ hp₁])
    have hsub : {y | ENNReal.ofReal t < T f y} ≤ᵐ[ν]
      {y | ENNReal.ofReal (t/2) < T f₀ y} ∪ {y | ENNReal.ofReal (t/2) < T f₁ y} := by
      filter_upwards [hTa f₀ f₁ hf₀ hf₁ hmem₀ hmem₁] with y hsum hy
      change ENNReal.ofReal t < T f y at hy
      rw [← hsplit] at hy
      by_contra! hn
      have hn' := not_or.mp (show ¬(_ ∨ _) from hn)
      apply hy.not_ge
      refine hsum.trans ((add_le_add (le_of_not_gt hn'.1) (le_of_not_gt hn'.2)).trans_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ t/2) (by positivity : 0 ≤ t/2)]
      congr 1
      ring
    have hweak₀ := hW₀ f₀ hf₀ (t/2) (by positivity)
    have hweak₁ := hW₁ f₁ hf₁ (t/2) (by positivity)
    rw [hcut _ (hS t) p₀ hp₀] at hweak₀
    rw [hcut _ (hS t).compl p₁ hp₁] at hweak₁
    exact (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (add_le_add hweak₀ hweak₁))
  rw [lintegral_rpow_distribution (hTm f hf) hp]
  have hInt :
      (∫⁻ t, ENNReal.ofReal (p*t^(p-1)) * ν {y | ENNReal.ofReal t < T f y} ∂ρ) ≤
        ∫⁻ t, c₀ * (w₀ t * I₀ t) + c₁ * (w₁ t * I₁ t) ∂ρ := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    refine (mul_le_mul_right (hW t ht) _).trans_eq ?_
    rw [mul_add, ← mul_assoc, ← mul_assoc, interpolation_layer_weight hA₀ hp ht,
      interpolation_layer_weight hA₁ hp ht, mul_assoc, mul_assoc]
  refine hInt.trans_eq ?_
  have hm : Measurable (fun t => c₀ * (w₀ t * I₀ t)) := by unfold w₀; fun_prop
  rw [lintegral_add_left hm, lintegral_const_mul' c₀ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' c₁ _ ENNReal.ofReal_ne_top]
  have hh := lintegral_tail_power_gt μ hu hu₀ hs hp₀ h₀
  have hl := lintegral_tail_power_le μ hu hu₀ hs hp h₁
  have he (t : ℝ) : (S t)ᶜ = {x | u x ≤ s*t} := by ext x; simp [S, not_lt]
  change c₀ * (∫⁻ t, w₀ t * I₀ t ∂ρ) + c₁ * (∫⁻ t, w₁ t * I₁ t ∂ρ) = _
  dsimp only [I₀,I₁,w₀,w₁,ρ]
  simp_rw [he]
  rw [hh,hl, ← mul_assoc, ← mul_assoc, ← add_mul]
  unfold c₀ c₁
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity [sub_pos.mpr h₀]) (by positivity [sub_pos.mpr h₁])]
  congr 1
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_rpow_of_nonneg (hu₀ x) hp.le]
  change ENNReal.ofReal ‖f x‖ ^ p = _
  rw [ofReal_norm]

/-- The strong-type constant supplied by the two-piece layer calculation.
It depends only on the three exponents. -/
noncomputable def weakInterpolationConstant (p₀ p p₁ : ℝ) : ℝ :=
  (p * (2^p₀/(p-p₀) + 2^p₁/(p₁-p))) ^ (1/p)

/-- Weak interpolation with the geometric interpolation of the endpoint
operator constants (bp:base:weak-interp). -/
theorem weakInterpolationConstants_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (T : (X → ℂ) → Y → ℝ≥0∞)
    (hTm : ∀ f, Measurable f → Measurable (T f))
    {p₀ p p₁ θ A₀ A₁ : ℝ} (hp₀ : 1 ≤ p₀) (h₀ : p₀ < p) (h₁ : p < p₁)
    (hTa : ∀ f g, Measurable f → Measurable g → MemLp f (ENNReal.ofReal p₀) μ →
      MemLp g (ENNReal.ofReal p₁) μ → ∀ᵐ y ∂ν, T (f + g) y ≤ T f y + T g y)
    (hθ : 1/p = (1-θ)/p₀ + θ/p₁) (hA₀ : 0 < A₀) (hA₁ : 0 < A₁)
    (hW₀ : WeakLpBound μ ν T p₀ A₀) (hW₁ : WeakLpBound μ ν T p₁ A₁)
    {f : X → ℂ} (hf : Measurable f) :
    eLpNorm (T f) (ENNReal.ofReal p) ν ≤
      ENNReal.ofReal (weakInterpolationConstant p₀ p p₁ * (A₀^(1-θ)*A₁^θ)) *
        eLpNorm f (ENNReal.ofReal p) μ := by
  have hp₀' := zero_lt_one.trans_le hp₀
  have hp := hp₀'.trans h₀
  have hp₁ := hp.trans h₁
  let d := p₁-p₀
  have hd : 0 < d := sub_pos.mpr (h₀.trans h₁)
  let R := A₀^p₀ / A₁^p₁
  let s := R ^ d⁻¹
  let K := A₀^(1-θ) * A₁^θ
  let C := p * (2^p₀/(p-p₀) + 2^p₁/(p₁-p))
  have hC : 0 < C := mul_pos hp (add_pos
    (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (sub_pos.mpr h₀))
    (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (sub_pos.mpr h₁)))
  have hR : 0 < R := by dsimp [R]; positivity
  have hs : 0 < s := Real.rpow_pos_of_pos hR _
  have hK : 0 < K := by dsimp [K]; positivity
  have hcross : p₀*p₁ = (1-θ)*p*p₁ + θ*p*p₀ := by
    field_simp [hp₀'.ne', hp.ne', hp₁.ne'] at hθ
    nlinarith only [hθ]
  have hpow₀ : A₀^p₀ * s^(p₀-p) = K^p := by
    have he₀ : p₀ + p₀ * ((p₀-p)/d) = (1-θ)*p := by
      field_simp [hd.ne']
      dsimp [d]
      nlinarith only [hcross]
    have he₁ : -(p₁ * ((p₀-p)/d)) = θ*p := by
      field_simp [hd.ne']
      dsimp [d]
      nlinarith only [hcross]
    have he : s^(p₀-p) = A₀^(p₀*((p₀-p)/d)) * A₁^(-(p₁*((p₀-p)/d))) := by
      change (R^d⁻¹)^(p₀-p) = _
      rw [← Real.rpow_mul hR.le, inv_mul_eq_div]
      unfold R
      rw [Real.div_rpow (Real.rpow_nonneg hA₀.le _) (Real.rpow_nonneg hA₁.le _),
        ← Real.rpow_mul hA₀.le, ← Real.rpow_mul hA₁.le, div_eq_mul_inv, ← Real.rpow_neg hA₁.le]
    rw [he, ← mul_assoc, ← Real.rpow_add hA₀, he₀, he₁]
    unfold K
    rw [Real.mul_rpow (Real.rpow_nonneg hA₀.le _) (Real.rpow_nonneg hA₁.le _),
      ← Real.rpow_mul hA₀.le, ← Real.rpow_mul hA₁.le]
  have hpow₁ : A₁^p₁ * s^(p₁-p) = K^p := by
    have hsR : s^d = R := by
      change (R^d⁻¹)^d = _
      rw [← Real.rpow_mul hR.le, inv_mul_cancel₀ hd.ne', Real.rpow_one]
    calc
      _ = A₁^p₁ * (s^d * s^(p₀-p)) := by
        rw [← Real.rpow_add hs, show d+(p₀-p)=p₁-p by unfold d; ring]
      _ = _ := by
        rw [hsR, ← mul_assoc, hpow₀.symm]
        unfold R
        rw [mul_comm (A₁^p₁), div_mul_cancel₀ _ (Real.rpow_pos_of_pos hA₁ _).ne']
  have ht := weakInterpolation_split_ae μ ν T hTm hp₀' h₀ h₁ hTa hA₀ hA₁ hs hW₀ hW₁ hf
  have he : p*(2*A₀)^p₀*(s^(p₀-p)/(p-p₀)) + p*(2*A₁)^p₁*(s^(p₁-p)/(p₁-p)) =
      C * K^p := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hA₀.le,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hA₁.le]
    calc
      _ = p * (2^p₀/(p-p₀) * (A₀^p₀*s^(p₀-p)) + 2^p₁/(p₁-p) * (A₁^p₁*s^(p₁-p))) := by ring
      _ = _ := by rw [hpow₀,hpow₁, ← add_mul, ← mul_assoc]
  rw [he] at ht
  have hpne : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hn := ENNReal.rpow_le_rpow ht (one_div_nonneg.mpr hp.le)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpne ENNReal.ofReal_ne_top
    (hTm f hf).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hpne ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  change (∫⁻ y, T f y ^ p ∂ν) ^ (1/p) ≤ _
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hK.le _)) (one_div_nonneg.mpr hp.le),
    Real.mul_rpow hC.le (Real.rpow_nonneg hK.le _), ← Real.rpow_mul hK.le,
    mul_one_div_cancel hp.ne', Real.rpow_one] at hn
  exact hn

theorem weakInterpolation_split {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (T : (X → ℂ) → Y → ℝ≥0∞)
    (hTm : ∀ f, Measurable f → Measurable (T f))
    (hTa : ∀ f g, Measurable f → Measurable g → ∀ y, T (f + g) y ≤ T f y + T g y)
    {p₀ p p₁ A₀ A₁ s : ℝ} (hp₀ : 0 < p₀) (h₀ : p₀ < p) (h₁ : p < p₁)
    (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (hs : 0 < s)
    (hW₀ : WeakLpBound μ ν T p₀ A₀) (hW₁ : WeakLpBound μ ν T p₁ A₁)
    {f : X → ℂ} (hf : Measurable f) :
    (∫⁻ y, T f y ^ p ∂ν) ≤
      ENNReal.ofReal (p * (2*A₀)^p₀ * (s^(p₀-p)/(p-p₀)) +
        p * (2*A₁)^p₁ * (s^(p₁-p)/(p₁-p))) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ :=
  weakInterpolation_split_ae μ ν T hTm hp₀ h₀ h₁ (fun f g hf hg _ _ => Eventually.of_forall (hTa f g hf hg)) hA₀ hA₁ hs hW₀ hW₁ hf

theorem weakInterpolationConstants {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (T : (X → ℂ) → Y → ℝ≥0∞)
    (hTm : ∀ f, Measurable f → Measurable (T f))
    (hTa : ∀ f g, Measurable f → Measurable g → ∀ y, T (f + g) y ≤ T f y + T g y)
    {p₀ p p₁ θ A₀ A₁ : ℝ} (hp₀ : 1 ≤ p₀) (h₀ : p₀ < p) (h₁ : p < p₁)
    (hθ : 1/p = (1-θ)/p₀ + θ/p₁) (hA₀ : 0 < A₀) (hA₁ : 0 < A₁)
    (hW₀ : WeakLpBound μ ν T p₀ A₀) (hW₁ : WeakLpBound μ ν T p₁ A₁)
    {f : X → ℂ} (hf : Measurable f) :
    eLpNorm (T f) (ENNReal.ofReal p) ν ≤
      ENNReal.ofReal (weakInterpolationConstant p₀ p p₁ * (A₀^(1-θ)*A₁^θ)) *
        eLpNorm f (ENNReal.ofReal p) μ :=
  weakInterpolationConstants_ae μ ν T hTm hp₀ h₀ h₁ (fun f g hf hg _ _ => Eventually.of_forall (hTa f g hf hg)) hθ hA₀ hA₁ hW₀ hW₁ hf

/-- The parabolic radius of a displacement in physical or frequency space. -/
noncomputable def parabolicSize (z : Plane) : ℝ := max |z.1| (Real.sqrt |z.2|)

theorem parabolicSize_nonneg (z : Plane) : 0 ≤ parabolicSize z :=
  (abs_nonneg _).trans (le_max_left ..)

theorem parabolicSize_le_iff {z : Plane} {r : ℝ} (hr : 0 ≤ r) :
    parabolicSize z ≤ r ↔ |z.1| ≤ r ∧ |z.2| ≤ r ^ 2 := by
  rw [parabolicSize, max_le_iff, Real.sqrt_le_iff]
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hr,h.2⟩⟩

@[simp] theorem parabolicSize_neg (z : Plane) : parabolicSize (-z) = parabolicSize z := by
  simp [parabolicSize]

theorem parabolicSize_add (x y : Plane) :
    parabolicSize (x+y) ≤ parabolicSize x + parabolicSize y := by
  have hx := parabolicSize_nonneg x
  have hy := parabolicSize_nonneg y
  have hx' := (parabolicSize_le_iff hx).mp (le_refl (parabolicSize x))
  have hy' := (parabolicSize_le_iff hy).mp (le_refl (parabolicSize y))
  apply (parabolicSize_le_iff (add_nonneg hx hy)).mpr
  constructor
  · exact (abs_add_le _ _).trans (add_le_add hx'.1 hy'.1)
  · change |x.2+y.2| ≤ _
    exact (abs_add_le _ _).trans (by nlinarith [hx'.2,hy'.2,mul_nonneg hx hy])

theorem parabolicSize_dilation {s : ℝ} (hs : 0 ≤ s) (z : Plane) :
    parabolicSize (parabolicDilation s z) = s * parabolicSize z := by
  simp only [parabolicDilation_apply, parabolicSize, abs_mul, abs_of_nonneg hs,
    abs_of_nonneg (sq_nonneg s), Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]
  exact (mul_max_of_nonneg _ _ hs).symm

theorem parabolicSize_le_one_add_norm (z : Plane) : parabolicSize z ≤ 1 + ‖z‖ := by
  have h₁ : |z.1| ≤ ‖z‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
  have h₂ : |z.2| ≤ ‖z‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
  apply (parabolicSize_le_iff (by positivity)).2
  exact ⟨by linarith, by nlinarith [norm_nonneg z]⟩

/-- The two mass-cancelling parts of a compactly supported shell measure.
The second amplitude may vanish for odd curve shells. -/
structure AnnulusMeasure where
  curve : 𝓢(ℝ, ℂ)
  spatial : 𝓢(Plane, ℂ)
  radius : ℝ
  one_le_radius : 1 ≤ radius
  curve_zero : ∀ t ∉ Icc (-radius) radius, curve t = 0
  spatial_zero : ∀ z ∉ Icc (-radius) radius ×ˢ Icc (-radius) radius, spatial z = 0
  mass_zero : (∫ t : ℝ, curve t) + (∫ z : Plane, spatial z) = 0

/-- The coordinate dot product for the planar Fourier transform. -/
def planePairing (ξ z : Plane) : ℝ := ξ.1*z.1 + ξ.2*z.2

/-- The Fourier symbol of the mass-cancelling unit shell. -/
noncomputable def annulusMeasureSymbol (μ : AnnulusMeasure) (ξ : Plane) : ℂ :=
  (∫ t : ℝ, μ.curve t * quadraticCharacter (-planePairing ξ (parabola t))) +
    (∫ z : Plane, μ.spatial z * quadraticCharacter (-planePairing ξ z))

private theorem abs_planePairing_le {ξ z : Plane} {B : ℝ}
    (hx : |z.1| ≤ B) (hy : |z.2| ≤ B ^ 2) :
    |planePairing ξ z| ≤ B * parabolicSize ξ + B^2 * parabolicSize ξ ^ 2 := by
  have hw := parabolicSize_nonneg ξ
  obtain ⟨h₁,h₂⟩ := (parabolicSize_le_iff hw).1 (le_refl (parabolicSize ξ))
  unfold planePairing
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add
    (by rw [mul_comm B]; exact mul_le_mul h₁ hx (abs_nonneg _) hw)
    (by rw [mul_comm (B^2)]; exact mul_le_mul h₂ hy (abs_nonneg _) (sq_nonneg _))

private theorem norm_annulusMeasureSymbol_le_low (μ : AnnulusMeasure) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ, ‖annulusMeasureSymbol μ ξ‖ ≤ C * parabolicSize ξ := by
  let B := μ.radius
  let M := (∫ t : ℝ, ‖μ.curve t‖) + (∫ z : Plane, ‖μ.spatial z‖)
  have hM : 0 ≤ M := add_nonneg (integral_nonneg fun _ => norm_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _)
  have hB : 1 ≤ B := μ.one_le_radius
  refine ⟨1 + M * ((2*Real.pi)*(B+B^2) + 1), by positivity [Real.pi_pos], ?_⟩
  intro ξ
  let w := parabolicSize ξ
  have hw : 0 ≤ w := parabolicSize_nonneg ξ
  have hInt {X : Type} [MeasurableSpace X] {ν : Measure X} {f : X → ℂ}
      (hf : Integrable f ν) {g : X → ℝ} (hg : Measurable g) :
      (∫ x, f x * quadraticCharacter (g x) ∂ν) - ∫ x, f x ∂ν =
        ∫ x, f x * (quadraticCharacter (g x) - 1) ∂ν := by
    have hχ : Measurable quadraticCharacter := by unfold quadraticCharacter; fun_prop
    have hprod : Integrable (fun x => f x * quadraticCharacter (g x)) ν := by
      apply hf.norm.mono' (hf.aestronglyMeasurable.mul (hχ.comp hg).aestronglyMeasurable)
      exact Filter.Eventually.of_forall fun x => by simp [norm_quadraticCharacter]
    rw [← integral_sub hprod hf]
    apply integral_congr_ae
    filter_upwards with x
    ring
  by_cases hsmall : w ≤ 1
  · let L := (2*Real.pi) * (B+B^2) * w
    have hphase (z : Plane) (hx : |z.1| ≤ B) (hy : |z.2| ≤ B^2) :
        ‖quadraticCharacter (-planePairing ξ z) - 1‖ ≤ L := by
      have h := norm_quadraticCharacter_sub_le (-planePairing ξ z) 0
      have hzero : quadraticCharacter 0 = 1 := by simp [quadraticCharacter]
      rw [hzero, sub_zero, abs_neg] at h
      change _ ≤ (2*Real.pi)*(B+B^2)*w
      rw [mul_assoc]
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 2*Real.pi))
      have hw₂ : w^2 ≤ w := by nlinarith [mul_nonneg (sub_nonneg.mpr hsmall) hw]
      calc
        |planePairing ξ z| ≤ B*w + B^2*w^2 := abs_planePairing_le hx hy
        _ ≤ B*w + B^2*w := by gcongr
        _ = _ := by ring
    have hcur : ‖∫ t : ℝ, μ.curve t * (quadraticCharacter (-planePairing ξ (parabola t)) - 1)‖ ≤
        L * ∫ t : ℝ, ‖μ.curve t‖ := by
      rw [← integral_const_mul]
      apply norm_integral_le_of_norm_le (μ.curve.integrable.norm.const_mul L)
      filter_upwards with t
      by_cases ht : t ∈ Icc (-B) B
      · have h := abs_le.mpr ht
        rw [norm_mul, mul_comm L]
        exact mul_le_mul_of_nonneg_left (hphase _ h (by
          simp only [parabola, abs_of_nonneg (sq_nonneg t)]
          rw [← sq_abs t]
          gcongr)) (norm_nonneg _)
      · simp [μ.curve_zero t ht]
    have hsp : ‖∫ z : Plane, μ.spatial z * (quadraticCharacter (-planePairing ξ z) - 1)‖ ≤
        L * ∫ z : Plane, ‖μ.spatial z‖ := by
      rw [← integral_const_mul]
      apply norm_integral_le_of_norm_le (μ.spatial.integrable.norm.const_mul L)
      filter_upwards with z
      by_cases hz : z ∈ Icc (-B) B ×ˢ Icc (-B) B
      · rw [norm_mul, mul_comm L]
        exact mul_le_mul_of_nonneg_left (hphase _ (abs_le.mpr hz.1) ((abs_le.mpr hz.2).trans
          (by nlinarith [mul_nonneg (sub_nonneg.mpr hB) (zero_le_one.trans hB)]))) (norm_nonneg _)
      · simp [μ.spatial_zero z hz]
    have he : annulusMeasureSymbol μ ξ =
        (∫ t : ℝ, μ.curve t * (quadraticCharacter (-planePairing ξ (parabola t)) - 1)) +
          (∫ z : Plane, μ.spatial z * (quadraticCharacter (-planePairing ξ z) - 1)) := by
      rw [← hInt (μ.curve.integrable (μ := volume))
          (g := fun t : ℝ => -planePairing ξ (parabola t)) (by unfold planePairing parabola; fun_prop),
        ← hInt (μ.spatial.integrable (μ := volume))
          (g := fun z : Plane => -planePairing ξ z) (by unfold planePairing; fun_prop),
        annulusMeasureSymbol]
      linear_combination μ.mass_zero
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add hcur hsp).trans ?_)
    change L * _ + L * _ ≤ (1 + M*((2*Real.pi)*(B+B^2)+1))*w
    rw [← mul_add]
    change L * M ≤ _
    dsimp [L]
    nlinarith [mul_nonneg hM hw]
  · have htriv : ‖annulusMeasureSymbol μ ξ‖ ≤ M := by
      apply (norm_add_le _ _).trans
      apply add_le_add <;> apply norm_integral_le_of_norm_le
      · exact μ.curve.integrable.norm
      · exact Filter.Eventually.of_forall fun _ => by simp [norm_quadraticCharacter]
      · exact μ.spatial.integrable.norm
      · exact Filter.Eventually.of_forall fun _ => by simp [norm_quadraticCharacter]
    refine htriv.trans ?_
    have hC : M ≤ 1 + M * ((2*Real.pi)*(B+B^2) + 1) := by
      nlinarith [mul_nonneg hM (show 0 ≤ (2*Real.pi)*(B+B^2) by positivity [Real.pi_pos])]
    exact hC.trans (le_mul_of_one_le_right (hM.trans hC) (le_of_not_ge hsmall))

private theorem norm_annulusMeasureSymbol_le_high (μ : AnnulusMeasure) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ, 0 < parabolicSize ξ →
      ‖annulusMeasureSymbol μ ξ‖ ≤ C / Real.sqrt (parabolicSize ξ) := by
  let B := μ.radius
  have hB := μ.one_le_radius
  have hB₀ := zero_le_one.trans hB
  let M₁ := max 1 (SchwartzMap.seminorm ℝ 0 0 μ.curve)
  let N₁ := max 1 (SchwartzMap.seminorm ℝ 0 1 μ.curve)
  let M₂ := max 1 (SchwartzMap.seminorm ℝ 0 0 μ.spatial)
  let N₂ := max 1 (SchwartzMap.seminorm ℝ 0 1 μ.spatial)
  let C₁ := 16*(1+B)*(M₁+(2*B)*N₁)
  let C₂ := 16*(1+2*B)*(32*B)*(M₂+(4*B)*N₂)*(4*B)
  have hM₁ : 0 < M₁ := zero_lt_one.trans_le (le_max_left ..)
  have hN₁ : 0 < N₁ := zero_lt_one.trans_le (le_max_left ..)
  have hM₂ : 0 < M₂ := zero_lt_one.trans_le (le_max_left ..)
  have hN₂ : 0 < N₂ := zero_lt_one.trans_le (le_max_left ..)
  have hC₁ : 0 ≤ C₁ := by unfold C₁; positivity
  have hC₂ : 0 ≤ C₂ := by unfold C₂; positivity
  refine ⟨1+C₁+C₂, by positivity, ?_⟩
  intro ξ hw
  have h₁ : ‖∫ t : ℝ, μ.curve t * quadraticCharacter (-planePairing ξ (parabola t))‖ ≤
      C₁ / Real.sqrt (1+‖ξ‖) := by
    have h := quadraticCompactOscillation_line (M := M₁) (N := N₁) hB (-ξ.2) (-ξ.1) 0 (μ.curve.smooth 1)
      μ.curve_zero
      (fun x _ => (by simpa [iteratedFDeriv_zero_apply] using
        SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ μ.curve 0 x :
        ‖μ.curve x‖ ≤ SchwartzMap.seminorm ℝ 0 0 μ.curve).trans (le_max_right ..))
      (fun x _ => (by simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
        SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ μ.curve 1 x :
        ‖deriv μ.curve x‖ ≤ SchwartzMap.seminorm ℝ 0 1 μ.curve).trans (le_max_right ..))
    have he (t : ℝ) : -planePairing ξ (parabola t) = -ξ.2*t^2 + -ξ.1*t + 0 := by
      unfold planePairing parabola
      ring
    simpa only [← he, abs_neg, max_comm |ξ.2| |ξ.1|, Prod.norm_def, Real.norm_eq_abs,
      C₁, div_mul_eq_mul_div] using h
  have h₂ : ‖∫ z : Plane, μ.spatial z * quadraticCharacter (-planePairing ξ z)‖ ≤
      C₂ / Real.sqrt (1+‖ξ‖) := by
    have h := quadraticCompactOscillation_plane (M := M₂) (N := N₂) hB 0 0 0 (-ξ.1) (-ξ.2) 0
      (μ.spatial.smooth 1) μ.spatial_zero
      (fun z => (by simpa [iteratedFDeriv_zero_apply] using
        SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ μ.spatial 0 z :
        ‖μ.spatial z‖ ≤ SchwartzMap.seminorm ℝ 0 0 μ.spatial).trans (le_max_right ..))
      (fun z => (by simpa [norm_iteratedFDeriv_one] using
        SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ μ.spatial 1 z :
        ‖fderiv ℝ μ.spatial z‖ ≤ SchwartzMap.seminorm ℝ 0 1 μ.spatial).trans (le_max_right ..))
    have he (z : Plane) : -planePairing ξ z = 0*z.1^2 + 0*z.1*z.2 + 0*z.2^2 +
        -ξ.1*z.1 + -ξ.2*z.2 + 0 := by unfold planePairing; ring
    simp_rw [he]
    simpa [abs_neg, Prod.norm_def, Real.norm_eq_abs, C₂, div_mul_eq_mul_div] using h
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← add_div]
  have hs := Real.sqrt_le_sqrt (parabolicSize_le_one_add_norm ξ)
  exact (div_le_div_of_nonneg_left (add_nonneg hC₁ hC₂) (Real.sqrt_pos.2 hw) hs).trans
    (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

/-- Low-frequency cancellation and high-frequency curvature of the shell. -/
theorem annulusMeasureSymbol_decay (μ : AnnulusMeasure) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ, ‖annulusMeasureSymbol μ ξ‖ ≤ C * parabolicSize ξ ∧
      (0 < parabolicSize ξ → ‖annulusMeasureSymbol μ ξ‖ ≤ C / Real.sqrt (parabolicSize ξ)) := by
  obtain ⟨C₀,hC₀,h₀⟩ := norm_annulusMeasureSymbol_le_low μ
  obtain ⟨C₁,hC₁,h₁⟩ := norm_annulusMeasureSymbol_le_high μ
  refine ⟨C₀+C₁,by positivity,fun ξ => ⟨(h₀ ξ).trans ?_,fun h => (h₁ ξ h).trans ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₁.le) (parabolicSize_nonneg _)
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hC₀.le) (Real.sqrt_nonneg _)

/-- The planar Fourier transform in physical Cartesian coordinates. -/
noncomputable def planeFourier (f : Plane → ℂ) (ξ : Plane) : ℂ :=
  ∫ z : Plane, f z * quadraticCharacter (-planePairing ξ z)

/-- Euclidean realization of the Cartesian plane for the Fourier transform. -/
noncomputable def planeWithLpEquiv : WithLp 2 Plane ≃L[ℝ] Plane :=
  WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ

theorem planeFourier_eq_withLp (f : Plane → ℂ) (ξ : Plane) :
    planeFourier f ξ = 𝓕 (f ∘ planeWithLpEquiv) (WithLp.toLp 2 ξ) := by
  rw [Real.fourier_eq']
  have hm : MeasurePreserving (MeasurableEquiv.toLp 2 Plane) volume volume :=
    WithLp.volume_preserving_toLp ℝ ℝ
  rw [← hm.integral_comp' (f := MeasurableEquiv.toLp 2 Plane)]
  apply integral_congr_ae
  filter_upwards with z
  change f z * quadraticCharacter (-planePairing ξ z) =
    Complex.exp ((↑(-2 * Real.pi * inner ℝ (WithLp.toLp 2 z) (WithLp.toLp 2 ξ)) * Complex.I)) • f z
  rw [smul_eq_mul, mul_comm (f z)]
  unfold quadraticCharacter planePairing
  congr 2
  simp only [WithLp.prod_inner_apply, Real.inner_apply]
  push_cast
  ring

/-- The inverse Fourier transform on Cartesian Schwartz functions. -/
noncomputable def planeInverseFourierSchwartz (f : 𝓢(Plane, ℂ)) : 𝓢(Plane, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ planeWithLpEquiv.symm
    (𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ planeWithLpEquiv f))

private theorem planeFourier_inverseSchwartz (f : 𝓢(Plane, ℂ)) (ξ : Plane) :
    planeFourier (planeInverseFourierSchwartz f) ξ = f ξ := by
  rw [planeFourier_eq_withLp]
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ planeWithLpEquiv f
  change 𝓕 (((𝓕⁻ g : 𝓢(WithLp 2 Plane,ℂ)) : WithLp 2 Plane → ℂ) ∘
    planeWithLpEquiv.symm ∘ planeWithLpEquiv) (WithLp.toLp 2 ξ) = _
  simp only [ContinuousLinearEquiv.symm_comp_self, Function.comp_id, ← SchwartzMap.fourier_coe,
    FourierTransform.fourier_fourierInv_eq]
  rfl

noncomputable def cutoffHorizontal : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
noncomputable def cutoffVertical : ContDiffBump (0 : ℝ) := ⟨1,4,by norm_num,by norm_num⟩

/-- Even low-frequency cutoff for the relative frequency bands. -/
noncomputable def parabolicFrequencyCutoff (z : Plane) : ℂ :=
  (cutoffHorizontal z.1 * cutoffVertical z.2 : ℝ)

theorem parabolicFrequencyCutoff_smooth : ContDiff ℝ (⊤ : ℕ∞) parabolicFrequencyCutoff :=
  Complex.ofRealCLM.contDiff.comp ((cutoffHorizontal.contDiff.comp contDiff_fst).mul
    (cutoffVertical.contDiff.comp contDiff_snd))

theorem parabolicFrequencyCutoff_eq_one {z : Plane} (hz : parabolicSize z ≤ 1) :
    parabolicFrequencyCutoff z = 1 := by
  obtain ⟨hx,hy⟩ := (parabolicSize_le_iff zero_le_one).1 hz
  rw [one_pow] at hy
  have h₁ : z.1 ∈ Metric.closedBall 0 cutoffHorizontal.rIn := by
    simpa [Metric.mem_closedBall,Real.norm_eq_abs,cutoffHorizontal] using hx
  have h₂ : z.2 ∈ Metric.closedBall 0 cutoffVertical.rIn := by
    simpa [Metric.mem_closedBall,Real.norm_eq_abs,cutoffVertical] using hy
  simp [parabolicFrequencyCutoff, cutoffHorizontal.one_of_mem_closedBall h₁,
    cutoffVertical.one_of_mem_closedBall h₂]

theorem parabolicFrequencyCutoff_eq_zero {z : Plane} (hz : 2 ≤ parabolicSize z) :
    parabolicFrequencyCutoff z = 0 := by
  by_contra h
  have hh : cutoffHorizontal z.1 ≠ 0 := fun hh => h (by simp [parabolicFrequencyCutoff,hh])
  have hv : cutoffVertical z.2 ≠ 0 := fun hv => h (by simp [parabolicFrequencyCutoff,hv])
  have hx : |z.1| < 2 := by
    have : z.1 ∈ Metric.ball 0 cutoffHorizontal.rOut := cutoffHorizontal.support_eq ▸ hh
    simpa [Metric.mem_ball,Real.norm_eq_abs,cutoffHorizontal] using this
  have hy : |z.2| < 4 := by
    have : z.2 ∈ Metric.ball 0 cutoffVertical.rOut := cutoffVertical.support_eq ▸ hv
    simpa [Metric.mem_ball,Real.norm_eq_abs,cutoffVertical] using this
  exact (not_le_of_gt (max_lt hx ((Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).2 (by norm_num; exact hy)))) hz

theorem parabolicFrequencyCutoff_even (z : Plane) :
    parabolicFrequencyCutoff (-z) = parabolicFrequencyCutoff z := by
  simp [parabolicFrequencyCutoff, cutoffHorizontal.neg, cutoffVertical.neg]

theorem norm_parabolicFrequencyCutoff_le_one (z : Plane) : ‖parabolicFrequencyCutoff z‖ ≤ 1 := by
  have hh : 0 ≤ cutoffHorizontal z.1 := cutoffHorizontal.nonneg
  have hv : 0 ≤ cutoffVertical z.2 := cutoffVertical.nonneg
  rw [parabolicFrequencyCutoff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hh hv)]
  exact (mul_le_mul_of_nonneg_right cutoffHorizontal.le_one hv).trans
    (by simpa using (cutoffVertical.le_one (x := z.2)))

theorem bandCutoff_compact :
    HasCompactSupport (fun z => parabolicFrequencyCutoff z - parabolicFrequencyCutoff (parabolicDilation 2 z)) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-2 : ℝ) 2 ×ˢ Icc (-4 : ℝ) 4))
  intro z hz
  by_contra hz'
  have hp : ¬parabolicSize z ≤ 2 := by
    intro h
    have h' := (parabolicSize_le_iff (by norm_num : (0 : ℝ) ≤ 2)).1 h
    exact hz' ⟨abs_le.mp h'.1,abs_le.mp (by norm_num at h'; exact h'.2)⟩
  have hp' := (le_of_not_ge hp)
  apply hz
  change parabolicFrequencyCutoff z - parabolicFrequencyCutoff (parabolicDilation 2 z) = 0
  rw [parabolicFrequencyCutoff_eq_zero hp', parabolicFrequencyCutoff_eq_zero, sub_zero]
  rw [parabolicSize_dilation (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- The inverse Fourier kernel for the unit relative band. -/
noncomputable def relativeBandBump : 𝓢(Plane, ℂ) :=
  planeInverseFourierSchwartz (bandCutoff_compact.toSchwartzMap
    (parabolicFrequencyCutoff_smooth.sub (parabolicFrequencyCutoff_smooth.comp (parabolicDilation 2).contDiff)))

theorem planeFourier_relativeBandBump (ξ : Plane) :
    planeFourier relativeBandBump ξ =
      parabolicFrequencyCutoff ξ - parabolicFrequencyCutoff (parabolicDilation 2 ξ) :=
  planeFourier_inverseSchwartz _ _

theorem map_volume_parabolicDilation {s : ℝ} (hs : 0 < s) :
    Measure.map (parabolicDilation s) volume =
      ENNReal.ofReal ((s^3)⁻¹) • (volume : Measure Plane) := by
  rw [show (parabolicDilation s : Plane → Plane) = parabolicAffine 0 s by
    funext z; simp [parabolicAffine]]
  exact map_volume_parabolicAffine 0 hs

theorem integral_parabolicDilation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Plane → V} (hF : StronglyMeasurable F) {s : ℝ} (hs : 0 < s) :
    (∫ z : Plane, F (parabolicDilation s z)) = (s^3)⁻¹ • ∫ z : Plane, F z := by
  rw [← integral_map (parabolicDilation s).continuous.measurable.aemeasurable hF.aestronglyMeasurable,
    map_volume_parabolicDilation hs, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

theorem integrable_parabolicScaledKernel (ψ : 𝓢(Plane,ℂ)) {s : ℝ} (hs : 0 < s) :
    Integrable (parabolicScaledKernel ψ s) := by
  apply Integrable.smul
  apply Integrable.comp_measurable _ (parabolicDilation s⁻¹).continuous.measurable
  rw [map_volume_parabolicDilation (inv_pos.mpr hs)]
  exact ψ.integrable.smul_measure ENNReal.ofReal_ne_top

private theorem planePairing_dilation (s : ℝ) (ξ z : Plane) :
    planePairing ξ (parabolicDilation s z) = planePairing (parabolicDilation s ξ) z := by
  simp only [planePairing, parabolicDilation_apply]
  ring

private theorem planePairing_dilation_inv_right {s : ℝ} (hs : 0 < s) (ξ z : Plane) :
    planePairing (parabolicDilation s ξ) (parabolicDilation s⁻¹ z) = planePairing ξ z := by
  simp only [planePairing, parabolicDilation_apply]
  field_simp

theorem planeFourier_scaledKernel (ψ : 𝓢(Plane,ℂ)) {s : ℝ} (hs : 0 < s) (ξ : Plane) :
    planeFourier (parabolicScaledKernel ψ s) ξ = planeFourier ψ (parabolicDilation s ξ) := by
  let F (z : Plane) := ψ z * quadraticCharacter (-planePairing (parabolicDilation s ξ) z)
  have hF : StronglyMeasurable F := by
    apply Measurable.stronglyMeasurable
    unfold F quadraticCharacter planePairing
    have hψ := ψ.continuous.measurable
    fun_prop
  calc
    _ = s⁻¹^3 • (∫ z : Plane, F (parabolicDilation s⁻¹ z)) := by
      rw [planeFourier, ← integral_smul]
      apply integral_congr_ae
      filter_upwards with z
      simp only [parabolicScaledKernel,Pi.smul_apply,Function.comp_apply,F,
        planePairing_dilation_inv_right hs,smul_mul_assoc]
    _ = _ := by
      rw [integral_parabolicDilation hF (inv_pos.mpr hs), smul_smul,
        mul_inv_cancel₀ (pow_ne_zero _ (inv_ne_zero hs.ne')), one_smul]
      rfl

private theorem planeFourier_translate (f : Plane → ℂ) (v ξ : Plane) :
    planeFourier (fun z => f (z-v)) ξ = quadraticCharacter (-planePairing ξ v) * planeFourier f ξ := by
  rw [planeFourier, planeFourier, ← integral_const_mul]
  rw [← (measurePreserving_add_right (volume : Measure Plane) v).integral_comp
    (Homeomorph.addRight v).toMeasurableEquiv.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with z
  simp only [add_sub_cancel_right]
  have he : -planePairing ξ (z+v) = -planePairing ξ z + -planePairing ξ v := by
    unfold planePairing
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  rw [he, quadraticCharacter_add]
  ring

theorem integrable_weightedTranslate_joint {X : Type*} [MeasurableSpace X] {m : Measure X}
    [SFinite m] {g : X → ℂ} (hg : Integrable g m) {ϕ : X → Plane} (hϕ : Measurable ϕ)
    {f : Plane → ℂ} (hf : Integrable f) :
    Integrable (fun p : X × Plane => g p.1 * f (p.2 - ϕ p.1))
      (m.prod (volume : Measure Plane)) := by
  have hpres : MeasurePreserving (fun p : X × Plane => (p.1, p.2-ϕ p.1))
      (m.prod (volume : Measure Plane)) (m.prod (volume : Measure Plane)) :=
    (MeasurePreserving.id m).skew_product (g := fun x z => z-ϕ x) (by
      unfold Function.uncurry; fun_prop)
      (Filter.Eventually.of_forall fun x => by
        simpa [sub_eq_add_neg] using (measurePreserving_add_right (volume : Measure Plane) (-ϕ x)).map_eq)
  exact hpres.integrable_comp_of_integrable (hg.mul_prod hf)

theorem planeFourier_weightedTranslate {X : Type*} [MeasurableSpace X] {m : Measure X}
    [SFinite m] {g : X → ℂ} (hg : Integrable g m) {ϕ : X → Plane} (hϕ : Measurable ϕ)
    {f : Plane → ℂ} (hf : Integrable f) (ξ : Plane) :
    planeFourier (fun z => ∫ x, g x * f (z-ϕ x) ∂m) ξ =
      (∫ x, g x * quadraticCharacter (-planePairing ξ (ϕ x)) ∂m) * planeFourier f ξ := by
  let M (z : Plane) := quadraticCharacter (-planePairing ξ z)
  let F (p : X × Plane) := (g p.1 * f (p.2-ϕ p.1)) * M p.2
  have hM : Measurable M := by unfold M planePairing quadraticCharacter; fun_prop
  have hJ := integrable_weightedTranslate_joint hg hϕ hf
  have hF : Integrable F (m.prod (volume : Measure Plane)) := by
    refine hJ.norm.mono' (hJ.aestronglyMeasurable.mul (hM.comp measurable_snd).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => ?_)
    simp [F,M,norm_quadraticCharacter]
  calc
    _ = ∫ z : Plane, ∫ x, F (x,z) ∂m := by
      unfold planeFourier
      simp only [M,F,integral_mul_const]
    _ = ∫ x, (∫ z : Plane, F (x,z)) ∂m := by
      rw [← integral_prod_symm _ hF, integral_prod _ hF]
    _ = _ := by
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with x
      have hx := planeFourier_translate f (ϕ x) ξ
      unfold planeFourier at hx
      simp only [F,M,mul_assoc,integral_const_mul,hx,planeFourier]

/-- A Schwartz kernel convolved with a parabolically dilated shell measure. -/
noncomputable def smoothedAnnulusKernel (μ : AnnulusMeasure) (ψ : 𝓢(Plane,ℂ))
    (s r : ℝ) (z : Plane) : ℂ :=
  (∫ t : ℝ, μ.curve t * parabolicScaledKernel ψ s (z - parabola (r*t))) +
    (∫ y : Plane, μ.spatial y * parabolicScaledKernel ψ s (z - parabolicDilation r y))

theorem integrable_smoothedAnnulusKernel (μ : AnnulusMeasure) (ψ : 𝓢(Plane,ℂ))
    {s : ℝ} (hs : 0 < s) (r : ℝ) : Integrable (smoothedAnnulusKernel μ ψ s r) := by
  have hϕ : Measurable (fun t : ℝ => parabola (r*t)) := by unfold parabola; fun_prop
  exact (integrable_weightedTranslate_joint μ.curve.integrable hϕ
    (integrable_parabolicScaledKernel ψ hs)).integral_prod_right.add
      (integrable_weightedTranslate_joint μ.spatial.integrable
        (parabolicDilation r).continuous.measurable (integrable_parabolicScaledKernel ψ hs)).integral_prod_right

theorem planeFourier_smoothedAnnulusKernel (μ : AnnulusMeasure) (ψ : 𝓢(Plane,ℂ))
    {s : ℝ} (hs : 0 < s) (r : ℝ) (ξ : Plane) :
    planeFourier (smoothedAnnulusKernel μ ψ s r) ξ =
      planeFourier ψ (parabolicDilation s ξ) * annulusMeasureSymbol μ (parabolicDilation r ξ) := by
  let f := parabolicScaledKernel ψ s
  let ϕ₁ (t : ℝ) := parabola (r*t)
  let ϕ₂ := parabolicDilation r
  have hϕ₁ : Measurable ϕ₁ := by unfold ϕ₁ parabola; fun_prop
  have hϕ₂ : Measurable ϕ₂ := ϕ₂.continuous.measurable
  have hf := integrable_parabolicScaledKernel ψ hs
  let K₁ (z : Plane) := ∫ t : ℝ, μ.curve t * f (z-ϕ₁ t)
  let K₂ (z : Plane) := ∫ y : Plane, μ.spatial y * f (z-ϕ₂ y)
  have hK₁ := (integrable_weightedTranslate_joint (μ.curve.integrable (μ := volume)) hϕ₁ hf).integral_prod_right
  have hK₂ := (integrable_weightedTranslate_joint (μ.spatial.integrable (μ := volume)) hϕ₂ hf).integral_prod_right
  have hM : Measurable (fun z => quadraticCharacter (-planePairing ξ z)) := by
    unfold quadraticCharacter planePairing
    fun_prop
  have hint {K : Plane → ℂ} (hK : Integrable K) :
      Integrable (fun z => K z * quadraticCharacter (-planePairing ξ z)) := by
    refine hK.norm.mono' (hK.aestronglyMeasurable.mul hM.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => ?_)
    simp [norm_quadraticCharacter]
  have hsplit : planeFourier (smoothedAnnulusKernel μ ψ s r) ξ =
      planeFourier K₁ ξ + planeFourier K₂ ξ := by
    unfold planeFourier
    change (∫ z : Plane, (K₁ z + K₂ z) * quadraticCharacter (-planePairing ξ z)) = _
    simp only [add_mul]
    exact integral_add (hint hK₁) (hint hK₂)
  rw [hsplit, show planeFourier K₁ ξ = _ from planeFourier_weightedTranslate
      (μ.curve.integrable (μ := volume)) hϕ₁ hf ξ,
    show planeFourier K₂ ξ = _ from planeFourier_weightedTranslate (μ.spatial.integrable (μ := volume)) hϕ₂ hf ξ,
    show planeFourier f ξ = _ from planeFourier_scaledKernel ψ hs ξ]
  have hphi (t : ℝ) : ϕ₁ t = parabolicDilation r (parabola t) := by
    apply Prod.ext <;> simp [ϕ₁,parabola]; ring
  simp_rw [hphi, ϕ₂, planePairing_dilation, annulusMeasureSymbol, mul_add]
  ring

/-- The convolution kernel at physical width `r` in relative band `j`. -/
noncomputable def relativeBandKernel (μ : AnnulusMeasure) (r : ℝ) (j : ℤ) : Plane → ℂ :=
  smoothedAnnulusKernel μ relativeBandBump (r * (2:ℝ)^(-j)) r

/-- Cancellation on low bands and curvature decay on high bands. -/
noncomputable def relativeBandDecay (j : ℤ) : ℝ :=
  if j ≤ 0 then (2:ℝ)^j else (Real.sqrt ((2:ℝ)^j))⁻¹

private theorem relativeBand_scaledSize {r : ℝ} (hr : 0 < r) (j : ℤ) (ξ : Plane) :
    parabolicSize (parabolicDilation (r * (2:ℝ)^(-j)) ξ) =
      (r * parabolicSize ξ) / ((2:ℝ)^j) := by
  rw [parabolicSize_dilation (by positivity), zpow_neg, div_eq_mul_inv]
  ring

private theorem planeFourier_relativeBandKernel_eq (μ : AnnulusMeasure) {r : ℝ} (hr : 0 < r)
    (j : ℤ) (ξ : Plane) :
    planeFourier (relativeBandKernel μ r j) ξ =
      (parabolicFrequencyCutoff (parabolicDilation (r * (2:ℝ)^(-j)) ξ) -
        parabolicFrequencyCutoff (parabolicDilation 2 (parabolicDilation (r * (2:ℝ)^(-j)) ξ))) *
        annulusMeasureSymbol μ (parabolicDilation r ξ) := by
  rw [relativeBandKernel, planeFourier_smoothedAnnulusKernel μ relativeBandBump (by positivity),
    planeFourier_relativeBandBump]

private theorem relativeBand_scaledSize_bounds {ξ : Plane} {μ : AnnulusMeasure} {r : ℝ}
    (hr : 0 < r) {j : ℤ} (h : planeFourier (relativeBandKernel μ r j) ξ ≠ 0) :
    1/2 ≤ (r * parabolicSize ξ) / ((2:ℝ)^j) ∧
      (r * parabolicSize ξ) / ((2:ℝ)^j) ≤ 2 := by
  let z := parabolicDilation (r * (2:ℝ)^(-j)) ξ
  change 1/2 ≤ (r * parabolicSize ξ) / ((2:ℝ)^j) ∧ _ ≤ 2
  rw [← relativeBand_scaledSize hr j ξ]
  change 1/2 ≤ parabolicSize z ∧ parabolicSize z ≤ 2
  have h' : parabolicFrequencyCutoff z - parabolicFrequencyCutoff (parabolicDilation 2 z) ≠ 0 := by
    intro hz
    apply h
    rw [planeFourier_relativeBandKernel_eq μ hr]
    change (parabolicFrequencyCutoff z - parabolicFrequencyCutoff (parabolicDilation 2 z)) * _ = 0
    rw [hz, zero_mul]
  constructor
  · by_contra! hlow
    apply h'
    rw [parabolicFrequencyCutoff_eq_one (by linarith), parabolicFrequencyCutoff_eq_one, sub_self]
    rw [parabolicSize_dilation (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  · by_contra! hhigh
    apply h'
    rw [parabolicFrequencyCutoff_eq_zero hhigh.le, parabolicFrequencyCutoff_eq_zero, sub_zero]
    rw [parabolicSize_dilation (by norm_num : (0:ℝ) ≤ 2)]
    linarith

/-- Fourier support of a relative-band kernel (bp:base:kernel). -/
theorem relativeBandKernel_fourier_support (μ : AnnulusMeasure) {r : ℝ} (hr : 0 < r) (j : ℤ) :
    tsupport (planeFourier (relativeBandKernel μ r j)) ⊆
      {ξ | (2:ℝ)^(j-1) ≤ r * parabolicSize ξ ∧ r * parabolicSize ξ ≤ (2:ℝ)^(j+1)} := by
  have hw : Continuous parabolicSize := by unfold parabolicSize; fun_prop
  apply closure_minimal ?_ ((isClosed_le continuous_const (hw.const_mul r)).inter
    (isClosed_le (hw.const_mul r) continuous_const))
  intro ξ hξ
  obtain ⟨hl,hu⟩ := relativeBand_scaledSize_bounds hr (Function.mem_support.mp hξ)
  have hj : 0 < (2:ℝ)^j := by positivity
  change (2:ℝ)^(j-1) ≤ r * parabolicSize ξ ∧ r * parabolicSize ξ ≤ (2:ℝ)^(j+1)
  rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one]
  exact ⟨by rw [div_eq_mul_inv, mul_comm, ← one_div]; exact (le_div_iff₀ hj).mp hl,
    by simpa only [mul_comm (2:ℝ) ((2:ℝ)^j)] using (div_le_iff₀ hj).mp hu⟩

/-- Fourier decay, uniform in physical width (bp:base:kernel). -/
theorem relativeBandKernel_fourier_bound (μ : AnnulusMeasure) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 0 < r → ∀ (j : ℤ) (ξ : Plane),
      ‖planeFourier (relativeBandKernel μ r j) ξ‖ ≤ C * relativeBandDecay j := by
  obtain ⟨C,hC,hdecay⟩ := annulusMeasureSymbol_decay μ
  refine ⟨4*C, by positivity, ?_⟩
  intro r hr j ξ
  have hj : 0 < (2:ℝ)^j := by positivity
  by_cases hz : planeFourier (relativeBandKernel μ r j) ξ = 0
  · rw [hz,norm_zero]
    unfold relativeBandDecay
    split <;> positivity
  obtain ⟨hl,hu⟩ := relativeBand_scaledSize_bounds hr hz
  have hlo := (le_div_iff₀ hj).mp hl
  have hhi := (div_le_iff₀ hj).mp hu
  let z := parabolicDilation (r * (2:ℝ)^(-j)) ξ
  have hcut : ‖parabolicFrequencyCutoff z - parabolicFrequencyCutoff (parabolicDilation 2 z)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [norm_parabolicFrequencyCutoff_le_one z,
      norm_parabolicFrequencyCutoff_le_one (parabolicDilation 2 z)])
  rw [planeFourier_relativeBandKernel_eq μ hr, norm_mul]
  refine (mul_le_mul_of_nonneg_right hcut (norm_nonneg _)).trans ?_
  have hw : parabolicSize (parabolicDilation r ξ) = r * parabolicSize ξ := parabolicSize_dilation hr.le ξ
  by_cases hj₀ : j ≤ 0
  · rw [relativeBandDecay, ite_eq_left hj₀]
    have hlow := (hdecay (parabolicDilation r ξ)).1
    rw [hw] at hlow
    calc
      _ ≤ 2 * (C * (r * parabolicSize ξ)) := mul_le_mul_of_nonneg_left hlow (by norm_num)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hhi hC.le]
  · rw [relativeBandDecay, ite_eq_right hj₀]
    have hwpos : 0 < parabolicSize (parabolicDilation r ξ) := by rw [hw]; linarith
    have hhigh := (hdecay (parabolicDilation r ξ)).2 hwpos
    have hsqrt : Real.sqrt ((2:ℝ)^j) ≤ 2 * Real.sqrt (parabolicSize (parabolicDilation r ξ)) := by
      have hh : (2:ℝ)^j ≤ 4 * parabolicSize (parabolicDilation r ξ) := by rw [hw]; linarith
      have hh' := Real.sqrt_le_sqrt hh
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
      rwa [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), h4] at hh'
    refine (mul_le_mul_of_nonneg_left hhigh (by norm_num)).trans ?_
    rw [← mul_div_assoc, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hwpos) (Real.sqrt_pos.mpr hj)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hC.le)]

private theorem lintegral_enorm_schwartz_sub_translate (ψ : 𝓢(Plane, ℂ)) (v : Plane) :
    (∫⁻ z : Plane, ‖ψ (z-v) - ψ z‖ₑ) ≤
      ENNReal.ofReal ‖v‖ * ∫⁻ z : Plane, ENNReal.ofReal ‖fderiv ℝ ψ z‖ := by
  let L (x : Plane) := ENNReal.ofReal ‖fderiv ℝ ψ x‖
  let H (x : Plane) (t : ℝ) := L (x-t • v)
  have hD : Continuous (fderiv ℝ ψ) := (ψ.smooth (⊤ : ℕ∞)).continuous_fderiv (by simp)
  have hL : Measurable L := hD.norm.measurable.ennreal_ofReal
  have hH : Measurable (Function.uncurry H) := hL.comp (show Measurable
    (fun p : Plane × ℝ => p.1 - p.2 • v) by fun_prop)
  have hpoint (x : Plane) : ‖ψ (x-v) - ψ x‖ₑ ≤
      ∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal ‖v‖ * H x t := by
    let F (t : ℝ) := ψ (x-t • v)
    let F' (t : ℝ) := fderiv ℝ ψ (x-t • v) (-v)
    have hF' : Continuous F' := by unfold F'; fun_prop
    have hder (t : ℝ) : HasDerivAt F (F' t) t := by
      have hi : HasDerivAt (fun t : ℝ => x-t•v) (-v) t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_sub x
      exact (((ψ.smooth 1).differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t hi
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
      (hF'.intervalIntegrable (μ := volume) (a := 0) (b := 1))
    rw [intervalIntegral.integral_of_le zero_le_one] at he
    have hends : F 1-F 0 = ψ (x-v)-ψ x := by simp [F]
    rw [hends] at he
    rw [← he]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t => ?_)
    change ‖F' t‖ₑ ≤ ENNReal.ofReal ‖v‖ * H x t
    rw [← ofReal_norm, show H x t = ENNReal.ofReal ‖fderiv ℝ ψ (x-t • v)‖ from rfl,
      ← ENNReal.ofReal_mul (norm_nonneg _), mul_comm ‖v‖]
    exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.le_opNorm _ _ |>.trans_eq
      (by rw [norm_neg]))
  calc
    _ ≤ ∫⁻ x : Plane, ∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal ‖v‖ * H x t := lintegral_mono hpoint
    _ = ENNReal.ofReal ‖v‖ * (∫⁻ x : Plane, ∫⁻ t in Ioc (0:ℝ) 1, H x t) := by
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = _ := by
      rw [lintegral_lintegral_swap (f := H) hH.aemeasurable]
      have ht (t : ℝ) : (∫⁻ x : Plane, H x t) = ∫⁻ x : Plane, L x := by
        unfold H
        simp only [sub_eq_add_neg]
        exact (measurePreserving_add_right (volume : Measure Plane) (-(t•v))).lintegral_comp hL
      simp_rw [ht, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ENNReal.ofReal_one, mul_one]
      rfl

private theorem lintegral_parabolicDilation {F : Plane → ℝ≥0∞}
    (hF : Measurable F) {s : ℝ} (hs : 0 < s) :
    (∫⁻ z : Plane, F (parabolicDilation s z)) =
      ENNReal.ofReal ((s^3)⁻¹) * ∫⁻ z : Plane, F z := by
  rw [← lintegral_map hF (parabolicDilation s).continuous.measurable, map_volume_parabolicDilation hs,
    lintegral_smul_measure]
  rfl

theorem scaled_lintegral_cancel {F : Plane → ℝ≥0∞} (hF : Measurable F)
    {s : ℝ} (hs : 0 < s) :
    (∫⁻ z : Plane, ENNReal.ofReal (s⁻¹^3) * F (parabolicDilation s⁻¹ z)) =
      ∫⁻ z : Plane, F z := by
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_parabolicDilation hF (inv_pos.mpr hs),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀
      (pow_ne_zero _ (inv_ne_zero hs.ne')), ENNReal.ofReal_one, one_mul]

private theorem enorm_parabolicScaledKernel (ψ : 𝓢(Plane,ℂ)) {s : ℝ} (hs : 0 < s) (z : Plane) :
    ‖parabolicScaledKernel ψ s z‖ₑ =
      ENNReal.ofReal (s⁻¹^3) * ‖ψ (parabolicDilation s⁻¹ z)‖ₑ := by
  rw [← ofReal_norm, parabolicScaledKernel, Pi.smul_apply, Function.comp_apply,
    norm_smul, Real.norm_of_nonneg (by positivity), ENNReal.ofReal_mul (by positivity), ofReal_norm]

theorem lintegral_parabolicScaledKernel_enorm (ψ : 𝓢(Plane,ℂ)) {s : ℝ}
    (hs : 0 < s) :
    (∫⁻ z : Plane, ‖parabolicScaledKernel ψ s z‖ₑ) = ∫⁻ z : Plane, ‖ψ z‖ₑ := by
  simp_rw [enorm_parabolicScaledKernel ψ hs]
  exact scaled_lintegral_cancel ψ.continuous.measurable.enorm hs

private theorem lintegral_parabolicScaledKernel_sub_translate (ψ : 𝓢(Plane,ℂ)) {s d : ℝ}
    (hs : 0 < s) (hd : 0 ≤ d) (hds : d ≤ s) {v : Plane} (hv : parabolicSize v ≤ d) :
    (∫⁻ z : Plane, ‖parabolicScaledKernel ψ s (z-v) - parabolicScaledKernel ψ s z‖ₑ) ≤
      ENNReal.ofReal (d/s) * ∫⁻ z : Plane, ENNReal.ofReal ‖fderiv ℝ ψ z‖ := by
  let D := parabolicDilation s⁻¹
  let F (x : Plane) := ‖ψ (x-D v)-ψ x‖ₑ
  have hF : Measurable F :=
    ((ψ.continuous.comp (continuous_id.sub continuous_const)).sub ψ.continuous).measurable.enorm
  have he (z : Plane) : ‖parabolicScaledKernel ψ s (z-v) - parabolicScaledKernel ψ s z‖ₑ =
      ENNReal.ofReal (s⁻¹^3) * F (parabolicDilation s⁻¹ z) := by
    rw [← ofReal_norm]
    simp only [parabolicScaledKernel,Pi.smul_apply,Function.comp_apply,map_sub,← smul_sub, norm_smul,
      Real.norm_of_nonneg (show 0 ≤ s⁻¹^3 by positivity)]
    rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
  have hnorm : ‖D v‖ ≤ d/s := by
    obtain ⟨hx,hy⟩ := (parabolicSize_le_iff hd).mp hv
    change ‖parabolicDilation s⁻¹ v‖ ≤ _
    simp only [parabolicDilation_apply, Prod.norm_def, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hs.le), abs_of_nonneg (sq_nonneg (s⁻¹)), max_le_iff]
    constructor
    · rw [← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right hx hs.le
    · rw [inv_pow, ← div_eq_inv_mul]
      calc
        _ ≤ d^2/s^2 := div_le_div_of_nonneg_right hy (sq_nonneg s)
        _ = (d/s)^2 := (div_pow ..).symm
        _ ≤ d/s := by
          have hl : d/s ≤ 1 := (div_le_one hs).mpr hds
          nlinarith [mul_nonneg (div_nonneg hd hs.le) (sub_nonneg.mpr hl)]
  simp_rw [he]
  rw [scaled_lintegral_cancel hF hs]
  exact (lintegral_enorm_schwartz_sub_translate ψ (D v)).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hnorm) _)

private theorem lintegral_parabolicScaledKernel_tail (ψ : 𝓢(Plane, ℂ)) {s d : ℝ}
    (hs : 0 < s) (hd : 0 < d) :
    (∫⁻ z in {z : Plane | d < parabolicSize z}, ‖parabolicScaledKernel ψ s z‖ₑ) ≤
      ENNReal.ofReal (s/d) * ∫⁻ z : Plane, ENNReal.ofReal ((1+‖z‖) * ‖ψ z‖) := by
  let S : Set Plane := {z | d < parabolicSize z}
  let S' : Set Plane := {z | d/s < parabolicSize z}
  let F : Plane → ℝ≥0∞ := S'.indicator (fun z => ‖ψ z‖ₑ)
  have hsize : Measurable parabolicSize := by unfold parabolicSize; fun_prop
  have hS : MeasurableSet S := measurableSet_lt measurable_const hsize
  have hS' : MeasurableSet S' := measurableSet_lt measurable_const hsize
  have hF : Measurable F := ψ.continuous.measurable.enorm.indicator hS'
  have hpre (z : Plane) : parabolicDilation s⁻¹ z ∈ S' ↔ z ∈ S := by
    change d/s < parabolicSize (parabolicDilation s⁻¹ z) ↔ d < parabolicSize z
    rw [parabolicSize_dilation (inv_nonneg.mpr hs.le), ← div_eq_inv_mul]
    exact div_lt_div_iff_of_pos_right hs
  rw [← lintegral_indicator hS]
  have he (z : Plane) : S.indicator (fun w => ‖parabolicScaledKernel ψ s w‖ₑ) z =
      ENNReal.ofReal (s⁻¹^3) * F (parabolicDilation s⁻¹ z) := by
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz, show F (parabolicDilation s⁻¹ z) = ‖ψ (parabolicDilation s⁻¹ z)‖ₑ
      from indicator_of_mem ((hpre z).2 hz) _, enorm_parabolicScaledKernel ψ hs]
    · simp only [F, indicator_of_notMem hz, indicator_of_notMem (fun hz' => hz ((hpre z).1 hz')), mul_zero]
  simp_rw [he]
  rw [scaled_lintegral_cancel hF hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ S'
  · change d/s < parabolicSize z at hz
    have hh : 1 ≤ (s/d)*(1+‖z‖) := by
      have h := hz.le.trans (parabolicSize_le_one_add_norm z)
      rw [div_le_iff₀ hs] at h
      rw [div_mul_eq_mul_div, le_div_iff₀ hd, one_mul]
      linarith
    change S'.indicator (fun z => ‖ψ z‖ₑ) z ≤
      ENNReal.ofReal (s/d) * ENNReal.ofReal ((1+‖z‖)*‖ψ z‖)
    rw [indicator_of_mem (show z ∈ S' from hz), ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_right hh (norm_nonneg (ψ z))])
  · simp [F, indicator_of_notMem hz]

private theorem continuous_parabolicScaledKernel (ψ : 𝓢(Plane,ℂ)) (s : ℝ) :
    Continuous (parabolicScaledKernel ψ s) :=
  (ψ.continuous.comp (parabolicDilation s⁻¹).continuous).const_smul _

private theorem measurable_weightedTranslate {X : Type*} [MeasurableSpace X] {m : Measure X}
    [SFinite m] {g : X → ℂ} (hg : Measurable g) {ϕ : X → Plane} (hϕ : Measurable ϕ)
    {f : Plane → ℂ} (hf : Measurable f) :
    Measurable (fun z => ∫ x, g x * f (z-ϕ x) ∂m) := by
  have h : Measurable (fun p : Plane × X => g p.2 * f (p.1-ϕ p.2)) :=
    (hg.comp measurable_snd).mul (hf.comp (measurable_fst.sub (hϕ.comp measurable_snd)))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := m)).measurable

private theorem lintegral_weightedTranslate_difference {X : Type*} [MeasurableSpace X]
    {m : Measure X} [SFinite m] {g : X → ℂ} (hg : Integrable g m) (hgm : Measurable g)
    {ϕ : X → Plane} (hϕ : Measurable ϕ) {f : Plane → ℂ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) (h : Plane) (S : Set Plane) (A : ℝ≥0∞)
    (hA : ∀ x, g x ≠ 0 →
      (∫⁻ z in S, ‖f (z-h-ϕ x) - f (z-ϕ x)‖ₑ) ≤ A) :
    (∫⁻ z in S, ‖(∫ x, g x * f (z-h-ϕ x) ∂m) - ∫ x, g x * f (z-ϕ x) ∂m‖ₑ) ≤
      A * ∫⁻ x, ‖g x‖ₑ ∂m := by
  let F (z : Plane) (x : X) := ‖g x‖ₑ * ‖f (z-h-ϕ x) - f (z-ϕ x)‖ₑ
  have hm : Measurable (Function.uncurry F) := by
    unfold Function.uncurry F
    have h₁ : Measurable (fun p : Plane × X => f (p.1-h-ϕ p.2)) :=
      hf.comp ((measurable_fst.sub_const h).sub (hϕ.comp measurable_snd))
    have h₂ : Measurable (fun p : Plane × X => f (p.1-ϕ p.2)) :=
      hf.comp (measurable_fst.sub (hϕ.comp measurable_snd))
    exact (hgm.comp measurable_snd).enorm.mul (h₁.sub h₂).enorm
  have hi (z : Plane) : Integrable (fun x => g x * f (z-ϕ x)) m := by
    apply (hg.norm.mul_const C).mono'
    · exact (hgm.mul (hf.comp (measurable_const.sub hϕ))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => (norm_mul ..).trans_le
        (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
  have hpoint (z : Plane) :
      ‖(∫ x, g x * f (z-h-ϕ x) ∂m) - ∫ x, g x * f (z-ϕ x) ∂m‖ₑ ≤ ∫⁻ x, F z x ∂m := by
    rw [← integral_sub (hi (z-h)) (hi z)]
    refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
    apply lintegral_congr
    intro x
    change ‖g x * f (z-h-ϕ x) - g x * f (z-ϕ x)‖ₑ = _
    rw [← mul_sub, ← ofReal_norm, norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]
    simp only [F,ofReal_norm]
  calc
    _ ≤ ∫⁻ z in S, ∫⁻ x, F z x ∂m := lintegral_mono hpoint
    _ = ∫⁻ x, (∫⁻ z in S, F z x) ∂m := lintegral_lintegral_swap (f := F) hm.aemeasurable
    _ ≤ ∫⁻ x, A * ‖g x‖ₑ ∂m := by
      apply lintegral_mono
      intro x
      by_cases hx : g x = 0
      · simp [F,hx]
      have hm' : Measurable (fun z => ‖f (z-h-ϕ x) - f (z-ϕ x)‖ₑ) :=
        ((hf.comp ((measurable_id.sub_const h).sub_const (ϕ x))).sub
          (hf.comp (measurable_id.sub_const (ϕ x)))).enorm
      change (∫⁻ z in S, ‖g x‖ₑ * ‖f (z-h-ϕ x) - f (z-ϕ x)‖ₑ) ≤ A * ‖g x‖ₑ
      rw [lintegral_const_mul _ hm', mul_comm A]
      exact mul_le_mul_right (hA x hx) _
    _ = _ := lintegral_const_mul _ hgm.enorm

private theorem lintegral_smoothedAnnulusKernel_difference_le (μ : AnnulusMeasure)
    (ψ : 𝓢(Plane,ℂ)) {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (h : Plane) (S : Set Plane) (A : ℝ≥0∞)
    (hA : ∀ v, parabolicSize v ≤ r * μ.radius →
      (∫⁻ z in S, ‖parabolicScaledKernel ψ s (z-h-v) - parabolicScaledKernel ψ s (z-v)‖ₑ) ≤ A) :
    (∫⁻ z in S, ‖smoothedAnnulusKernel μ ψ s r (z-h) - smoothedAnnulusKernel μ ψ s r z‖ₑ) ≤
      A * ((∫⁻ t : ℝ, ‖μ.curve t‖ₑ) + (∫⁻ y : Plane, ‖μ.spatial y‖ₑ)) := by
  let f := parabolicScaledKernel ψ s
  have hf : Measurable f := (continuous_parabolicScaledKernel ψ s).measurable
  let C := (s⁻¹^3) * (SchwartzMap.seminorm ℝ 0 0 ψ)
  have hC (z : Plane) : ‖f z‖ ≤ C := by
    change ‖s⁻¹^3 • ψ (parabolicDilation s⁻¹ z)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ ψ 0 (parabolicDilation s⁻¹ z)
  let ϕ₁ (t : ℝ) := parabola (r*t)
  let ϕ₂ := parabolicDilation r
  have hϕ₁ : Measurable ϕ₁ := by unfold ϕ₁ parabola; fun_prop
  have hϕ₂ : Measurable ϕ₂ := ϕ₂.continuous.measurable
  let K₁ (z : Plane) := ∫ t : ℝ, μ.curve t * f (z-ϕ₁ t)
  let K₂ (z : Plane) := ∫ y : Plane, μ.spatial y * f (z-ϕ₂ y)
  have hK₁ : Measurable K₁ := measurable_weightedTranslate μ.curve.continuous.measurable hϕ₁ hf
  have h₁ (t : ℝ) (ht : μ.curve t ≠ 0) : parabolicSize (ϕ₁ t) ≤ r * μ.radius := by
    have ht' : t ∈ Icc (-μ.radius) μ.radius := by_contra fun h => ht (μ.curve_zero t h)
    unfold ϕ₁ parabola parabolicSize
    simp only [abs_of_nonneg (sq_nonneg (r*t)), Real.sqrt_sq_eq_abs, max_self, abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ht') hr.le
  have h₂ (y : Plane) (hy : μ.spatial y ≠ 0) : parabolicSize (ϕ₂ y) ≤ r * μ.radius := by
    have hy' : y ∈ Icc (-μ.radius) μ.radius ×ˢ Icc (-μ.radius) μ.radius :=
      by_contra fun h => hy (μ.spatial_zero y h)
    change parabolicSize (parabolicDilation r y) ≤ _
    rw [parabolicSize_dilation hr.le]
    apply mul_le_mul_of_nonneg_left _ hr.le
    have hB := μ.one_le_radius
    have hB₀ := zero_le_one.trans hB
    exact (parabolicSize_le_iff hB₀).2 ⟨abs_le.mpr hy'.1, (abs_le.mpr hy'.2).trans
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hB) hB₀])⟩
  calc
    _ ≤ ∫⁻ z in S, ‖K₁ (z-h)-K₁ z‖ₑ + ‖K₂ (z-h)-K₂ z‖ₑ := by
      apply lintegral_mono
      intro z
      change ‖K₁ (z-h)+K₂ (z-h) - (K₁ z+K₂ z)‖ₑ ≤ _
      rw [add_sub_add_comm]
      exact enorm_add_le _ _
    _ = (∫⁻ z in S, ‖K₁ (z-h)-K₁ z‖ₑ) + (∫⁻ z in S, ‖K₂ (z-h)-K₂ z‖ₑ) := by
      have hm : Measurable (fun z => ‖K₁ (z-h)-K₁ z‖ₑ) :=
        ((hK₁.comp (measurable_id.sub_const h)).sub hK₁).enorm
      exact lintegral_add_left hm _
    _ ≤ A * (∫⁻ t : ℝ, ‖μ.curve t‖ₑ) + A * (∫⁻ y : Plane, ‖μ.spatial y‖ₑ) :=
      add_le_add (lintegral_weightedTranslate_difference μ.curve.integrable
        μ.curve.continuous.measurable hϕ₁ hf hC h S A (fun t ht => hA _ (h₁ t ht)))
        (lintegral_weightedTranslate_difference μ.spatial.integrable
          μ.spatial.continuous.measurable hϕ₂ hf hC h S A (fun y hy => hA _ (h₂ y hy)))
    _ = _ := (mul_add ..).symm

private theorem lintegral_sub_const {G : Plane → ℝ≥0∞} (hG : Measurable G) (v : Plane) :
    (∫⁻ z : Plane, G (z-v)) = ∫⁻ z : Plane, G z := by
  simp only [sub_eq_add_neg]
  exact (measurePreserving_add_right (volume : Measure Plane) (-v)).lintegral_comp hG

private theorem setLIntegral_sub_const_le {G : Plane → ℝ≥0∞} (hG : Measurable G) (v : Plane)
    {S W : Set Plane} (hW : MeasurableSet W) (hsub : S ⊆ (fun z => z-v) ⁻¹' W) :
    (∫⁻ z in S, G (z-v)) ≤ ∫⁻ z in W, G z := by
  refine (lintegral_mono_set hsub).trans_eq ?_
  simp only [sub_eq_add_neg]
  exact (measurePreserving_add_right (volume : Measure Plane) (-v)).setLIntegral_comp_preimage hW hG

/-- Three spatial difference bounds for one smoothed shell. These are the
large-scale, small-scale far-field, and unrestricted bounds used in
the dyadic sum (bp:base:kernel). -/
theorem smoothedAnnulusKernel_difference_bounds (μ : AnnulusMeasure) (ψ : 𝓢(Plane,ℂ)) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧
      ∀ {s r d : ℝ}, 0 < s → 0 < r → 0 < d → ∀ {h : Plane}, parabolicSize h ≤ d →
      let S := {z : Plane | (μ.radius+2)*d < parabolicSize z}
      let I := ∫⁻ z in S, ‖smoothedAnnulusKernel μ ψ s r (z-h)-smoothedAnnulusKernel μ ψ s r z‖ₑ
      I ≤ C ∧ (d ≤ s → I ≤ C * ENNReal.ofReal (d/s)) ∧
        (r ≤ d → I ≤ C * ENNReal.ofReal (s/d)) := by
  let M := (∫⁻ t : ℝ, ‖μ.curve t‖ₑ) + (∫⁻ y : Plane, ‖μ.spatial y‖ₑ)
  let L := ∫⁻ z : Plane, ‖ψ z‖ₑ
  let D := ∫⁻ z : Plane, ENNReal.ofReal ‖fderiv ℝ ψ z‖
  let N := ∫⁻ z : Plane, ENNReal.ofReal ((1+‖z‖)*‖ψ z‖)
  let A := 2*L + D + 2*N
  let C := 1 + A*M
  have hM : M < ⊤ := ENNReal.add_lt_top.mpr
    ⟨(μ.curve.integrable (μ := volume)).hasFiniteIntegral,
      (μ.spatial.integrable (μ := volume)).hasFiniteIntegral⟩
  have hL : L < ⊤ := (ψ.integrable (μ := volume)).hasFiniteIntegral
  have hDi : Integrable (fun z : Plane => ‖fderiv ℝ ψ z‖) := by
    simpa [norm_iteratedFDeriv_one] using SchwartzMap.integrable_pow_mul_iteratedFDeriv volume ψ 0 1
  have hD : D < ⊤ := hDi.lintegral_lt_top
  have hNi : Integrable (fun z : Plane => (1+‖z‖)*‖ψ z‖) := by
    have he : (fun z : Plane => (1+‖z‖)*‖ψ z‖) =
        (fun z : Plane => ‖ψ z‖) + (fun z => ‖z‖ * ‖ψ z‖) := by
      funext z
      simp only [Pi.add_apply, add_mul, one_mul]
    rw [he]
    exact (ψ.integrable (μ := volume)).norm.add (by
      simpa only [pow_one] using ψ.integrable_pow_mul volume 1)
  have hN : N < ⊤ := hNi.lintegral_lt_top
  have hA : A < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) hL,hD⟩,
    ENNReal.mul_lt_top (by norm_num) hN⟩
  have hC : 0 < C := zero_lt_one.trans_le (le_self_add : (1:ℝ≥0∞) ≤ 1 + A*M)
  have hCf : C < ⊤ := ENNReal.add_lt_top.mpr ⟨by norm_num,ENNReal.mul_lt_top hA hM⟩
  refine ⟨C,hC,hCf,?_⟩
  intro s r d hs hr hd h hh
  dsimp only
  let S := {z : Plane | (μ.radius+2)*d < parabolicSize z}
  let f := parabolicScaledKernel ψ s
  have hf : Measurable f := (continuous_parabolicScaledKernel ψ s).measurable
  have hmass (v : Plane) : (∫⁻ z : Plane, ‖f (z-v)‖ₑ) = L :=
    (lintegral_sub_const hf.enorm v).trans (lintegral_parabolicScaledKernel_enorm ψ hs)
  have hsum (v : Plane) (U V : ℝ≥0∞)
      (hU : (∫⁻ z in S, ‖f (z-(h+v))‖ₑ) ≤ U)
      (hV : (∫⁻ z in S, ‖f (z-v)‖ₑ) ≤ V) :
      (∫⁻ z in S, ‖f (z-h-v)-f (z-v)‖ₑ) ≤ U+V := by
    have he (z : Plane) : z-h-v = z-(h+v) := by abel
    simp_rw [he]
    have hnorm (z : Plane) : ‖f (z-(h+v))-f (z-v)‖ₑ ≤
        ‖f (z-(h+v))‖ₑ + ‖f (z-v)‖ₑ := enorm_sub_le
    refine (lintegral_mono hnorm).trans ?_
    have hm : Measurable (fun z => ‖f (z-(h+v))‖ₑ) := (hf.comp (measurable_id.sub_const _)).enorm
    rw [lintegral_add_left hm]
    exact add_le_add hU hV
  have htriv (v : Plane) : (∫⁻ z in S, ‖f (z-h-v)-f (z-v)‖ₑ) ≤ 2*L := by
    rw [two_mul]
    exact hsum v L L
      ((lintegral_mono_set (subset_univ S)).trans_eq (by rw [Measure.restrict_univ,hmass]))
      ((lintegral_mono_set (subset_univ S)).trans_eq (by rw [Measure.restrict_univ,hmass]))
  have hlarge (hds : d ≤ s) (v : Plane) :
      (∫⁻ z in S, ‖f (z-h-v)-f (z-v)‖ₑ) ≤ ENNReal.ofReal (d/s)*D := by
    have he (z : Plane) : z-h-v = (z-v)-h := by abel
    simp_rw [he]
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
    have hm : Measurable (fun z => ‖f (z-h)-f z‖ₑ) :=
      ((hf.comp (measurable_id.sub_const h)).sub hf).enorm
    rw [lintegral_sub_const hm v]
    exact lintegral_parabolicScaledKernel_sub_translate ψ hs hd.le hds hh
  have hfar (hrd : r ≤ d) (v : Plane) (hv : parabolicSize v ≤ r*μ.radius) :
      (∫⁻ z in S, ‖f (z-h-v)-f (z-v)‖ₑ) ≤ ENNReal.ofReal (s/d)*(2*N) := by
    have hpart (u : Plane) (hu : parabolicSize u ≤ (μ.radius+1)*d) :
        (∫⁻ z in S, ‖f (z-u)‖ₑ) ≤ ENNReal.ofReal (s/d)*N := by
      have hW : MeasurableSet {z : Plane | d < parabolicSize z} :=
        measurableSet_lt measurable_const (by unfold parabolicSize; fun_prop)
      refine (setLIntegral_sub_const_le hf.enorm u hW ?_).trans
        (lintegral_parabolicScaledKernel_tail ψ hs hd)
      intro z hz
      change (μ.radius+2)*d < parabolicSize z at hz
      change d < parabolicSize (z-u)
      have ht := parabolicSize_add (z-u) u
      rw [sub_add_cancel] at ht
      linarith
    have hR := zero_le_one.trans μ.one_le_radius
    have hrv := hv.trans (mul_le_mul_of_nonneg_right hrd hR)
    have hhv : parabolicSize (h+v) ≤ (μ.radius+1)*d := by
      have hz := (parabolicSize_add h v).trans (add_le_add hh hrv)
      linarith
    rw [two_mul, mul_add]
    exact hsum v _ _ (hpart (h+v) hhv) (hpart v (hrv.trans (by linarith)))
  have hbound {k : ℝ≥0∞} (hk : k ≤ A) : k*M ≤ C := by
    exact (mul_le_mul_left hk _).trans le_add_self
  have h₀ : 2*L ≤ A := le_self_add.trans le_self_add
  have h₁ : D ≤ A := le_add_self.trans le_self_add
  have h₂ : 2*N ≤ A := le_add_self
  refine ⟨(lintegral_smoothedAnnulusKernel_difference_le μ ψ hs hr h S _ (fun v _ => htriv v)).trans
    (hbound h₀), fun hds => ?_, fun hrd => ?_⟩
  · refine (lintegral_smoothedAnnulusKernel_difference_le μ ψ hs hr h S _
      (fun v _ => hlarge hds v)).trans ?_
    calc
      _ = (D*M) * ENNReal.ofReal (d/s) := by
        change ENNReal.ofReal (d/s) * D * M = _
        ac_rfl
      _ ≤ _ := mul_le_mul_left (hbound h₁) _
  · refine (lintegral_smoothedAnnulusKernel_difference_le μ ψ hs hr h S _
      (fun v hv => hfar hrd v hv)).trans ?_
    calc
      _ = ((2*N)*M) * ENNReal.ofReal (s/d) := by
        change ENNReal.ofReal (s/d) * (2*N) * M = _
        ac_rfl
      _ ≤ _ := mul_le_mul_left (hbound h₂) _

/-- A finite signed family of relative-band kernels at dyadic widths. -/
noncomputable def relativeBandSignedKernel (μ : AnnulusMeasure) (j : ℤ)
    (I : Finset ℤ) (ε : ℤ → ℂ) (z : Plane) : ℂ :=
  ∑ i ∈ I, ε i * relativeBandKernel μ ((2:ℝ)^i) j z

private theorem measurable_smoothedAnnulusKernel (μ : AnnulusMeasure) (ψ : 𝓢(Plane,ℂ))
    (s r : ℝ) : Measurable (smoothedAnnulusKernel μ ψ s r) := by
  have hf := (continuous_parabolicScaledKernel ψ s).measurable
  have hϕ : Measurable (fun t : ℝ => parabola (r*t)) := by unfold parabola; fun_prop
  exact (measurable_weightedTranslate (m := volume) μ.curve.continuous.measurable hϕ hf).add
    (measurable_weightedTranslate (m := volume) μ.spatial.continuous.measurable
      (parabolicDilation r).continuous.measurable hf)

theorem relativeBandKernel_measurable (μ : AnnulusMeasure) (r : ℝ) (j : ℤ) :
    Measurable (relativeBandKernel μ r j) := measurable_smoothedAnnulusKernel _ _ _ _

private theorem inv_two_pow_sum_le {X : Type*} (I : Finset X) (f : X → ℕ)
    (hf : Set.InjOn f I) : (∑ i ∈ I, (2:ℝ≥0∞)⁻¹^(f i)) ≤ 2 := by
  classical
  let g (n : ℕ) := (2:ℝ≥0∞)⁻¹^n
  change (∑ i ∈ I, g (f i)) ≤ 2
  rw [← Finset.sum_image (f := g) hf, ← ENNReal.tsum_geometric_two]
  exact ENNReal.sum_le_tsum _

private theorem ofReal_zpow_two_div_eq {i j : ℤ} (h : i ≤ j) :
    ENNReal.ofReal ((2:ℝ)^i / (2:ℝ)^j) = (2:ℝ≥0∞)⁻¹^(j-i).toNat := by
  rw [← zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),
    show i-j = -((j-i).toNat : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow,
    ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2⁻¹),
    ← one_div, ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat, one_div]

private theorem relativeBand_dyadic_sum_bound (μ : AnnulusMeasure) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧ ∀ (j : ℤ) (I : Finset ℤ) {d : ℝ}, 0 < d →
      ∀ {h : Plane}, parabolicSize h ≤ d →
      (∑ i ∈ I, ∫⁻ z in {z : Plane | (μ.radius+2)*d < parabolicSize z},
        ‖relativeBandKernel μ ((2:ℝ)^i) j (z-h) - relativeBandKernel μ ((2:ℝ)^i) j z‖ₑ) ≤
        C*(1+(j.natAbs : ℝ≥0∞)) := by
  obtain ⟨C,hC,hCf,hBounds⟩ := smoothedAnnulusKernel_difference_bounds μ relativeBandBump
  refine ⟨4*C,ENNReal.mul_pos (by norm_num) hC.ne',ENNReal.mul_lt_top (by norm_num) hCf,?_⟩
  intro j I d hd h hh
  obtain ⟨n,hn₁,hn₂⟩ := exists_mem_Ioc_zpow hd (show (1:ℝ) < 2 by norm_num)
  let S := {z : Plane | (μ.radius+2)*d < parabolicSize z}
  let F (i : ℤ) := ∫⁻ z in S, ‖relativeBandKernel μ ((2:ℝ)^i) j (z-h) -
      relativeBandKernel μ ((2:ℝ)^i) j z‖ₑ
  let U := I.filter (fun i => n+1 ≤ i-j)
  let V := I.filter (fun i => i-j ≤ n ∧ i ≤ n)
  let W := I.filter (fun i => i-j ≤ n ∧ n < i)
  let a (i : ℤ) := (2:ℝ≥0∞)⁻¹^(i-j-(n+1)).toNat
  let b (i : ℤ) := (2:ℝ≥0∞)⁻¹^(n-(i-j)).toNat
  have h_i (i : ℤ) :
      F i ≤ C ∧ (d ≤ (2:ℝ)^(i-j) → F i ≤ C*ENNReal.ofReal (d/(2:ℝ)^(i-j))) ∧
        ((2:ℝ)^i ≤ d → F i ≤ C*ENNReal.ofReal ((2:ℝ)^(i-j)/d)) := by
    have he : (2:ℝ)^(i-j) = (2:ℝ)^i * (2:ℝ)^(-j) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    simpa only [F,S,relativeBandKernel,he] using
      hBounds (s := (2:ℝ)^(i-j)) (r := (2:ℝ)^i) (by positivity) (by positivity) hd hh
  have hU (i : ℤ) (hi : i ∈ U) : F i ≤ C*a i := by
    have hi' := (Finset.mem_filter.mp hi).2
    have he : d ≤ (2:ℝ)^(i-j) := hn₂.trans (zpow_le_zpow_right₀ (by norm_num) hi')
    refine ((h_i i).2.1 he).trans (mul_le_mul_right ?_ _)
    dsimp only [a]
    rw [← ofReal_zpow_two_div_eq (show n+1 ≤ i-j from hi')]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hn₂ (by positivity))
  have hV (i : ℤ) (hi : i ∈ V) : F i ≤ C*b i := by
    obtain ⟨hij,hin⟩ := (Finset.mem_filter.mp hi).2
    have he : (2:ℝ)^i ≤ d := (zpow_le_zpow_right₀ (by norm_num) hin).trans hn₁.le
    refine ((h_i i).2.2 he).trans (mul_le_mul_right ?_ _)
    dsimp only [b]
    rw [← ofReal_zpow_two_div_eq (show i-j ≤ n from hij)]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity) (by positivity) hn₁.le)
  have hUsum : (∑ i ∈ U, a i) ≤ 2 := by
    apply inv_two_pow_sum_le
    intro i hi k hk he
    have hi' : n+1 ≤ i-j := (Finset.mem_filter.mp hi).2
    have hk' : n+1 ≤ k-j := (Finset.mem_filter.mp hk).2
    change (i-j-(n+1)).toNat = (k-j-(n+1)).toNat at he
    omega
  have hVsum : (∑ i ∈ V, b i) ≤ 2 := by
    apply inv_two_pow_sum_le
    intro i hi k hk he
    have hi' : i-j ≤ n := (Finset.mem_filter.mp hi).2.1
    have hk' : k-j ≤ n := (Finset.mem_filter.mp hk).2.1
    change (n-(i-j)).toNat = (n-(k-j)).toNat at he
    omega
  have hWcard : W.card ≤ j.natAbs := by
    refine (Finset.card_le_card (show W ⊆ Finset.Ioc n (n+j) from fun i hi => ?_)).trans ?_
    · have hi' := (Finset.mem_filter.mp hi).2
      exact Finset.mem_Ioc.mpr ⟨hi'.2,by omega⟩
    · rw [Int.card_Ioc, add_sub_cancel_left]
      omega
  have hsplit : (∑ i ∈ I, F i) = (∑ i ∈ U, F i) + (∑ i ∈ V, F i) + (∑ i ∈ W, F i) := by
    have hVU : V ∪ W = I.filter (fun i => ¬n+1 ≤ i-j) := by
      ext i
      dsimp [V,W]
      simp only [Finset.mem_union,Finset.mem_filter]
      constructor
      · rintro (⟨hi,hij,_⟩ | ⟨hi,hij,_⟩) <;> exact ⟨hi,by omega⟩
      · rintro ⟨hi,hij⟩
        by_cases hin : i ≤ n
        · exact Or.inl ⟨hi,by omega,hin⟩
        · exact Or.inr ⟨hi,by omega,by omega⟩
    have hdVW : Disjoint V W := Finset.disjoint_left.mpr fun i hv hw =>
      (not_lt_of_ge (Finset.mem_filter.mp hv).2.2) (Finset.mem_filter.mp hw).2.2
    rw [add_assoc, ← Finset.sum_union hdVW, hVU]
    exact (Finset.sum_filter_add_sum_filter_not I (fun i => n+1 ≤ i-j) F).symm
  calc
    _ = (∑ i ∈ U, F i) + (∑ i ∈ V, F i) + (∑ i ∈ W, F i) := hsplit
    _ ≤ (∑ i ∈ U, C*a i) + (∑ i ∈ V, C*b i) + (∑ i ∈ W, C) :=
      add_le_add (add_le_add (Finset.sum_le_sum hU) (Finset.sum_le_sum hV))
        (Finset.sum_le_sum fun i _ => (h_i i).1)
    _ ≤ C*2+C*2+(j.natAbs : ℝ≥0∞)*C := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      exact add_le_add (add_le_add (mul_le_mul_right hUsum _) (mul_le_mul_right hVsum _))
        (mul_le_mul_left (by exact_mod_cast hWcard) _)
    _ ≤ 4*C*(1+(j.natAbs : ℝ≥0∞)) := by
      have he : C*2+C*2+(j.natAbs : ℝ≥0∞)*C = C*(4+(j.natAbs : ℝ≥0∞)) := by
        rw [← mul_add,show (2:ℝ≥0∞)+2=4 by norm_num,mul_comm (j.natAbs : ℝ≥0∞) C,← mul_add]
      rw [he, mul_comm (4:ℝ≥0∞) C, mul_assoc]
      apply mul_le_mul_right
      rw [mul_add, mul_one]
      exact add_le_add_right (le_mul_of_one_le_left' (show (1:ℝ≥0∞) ≤ 4 by norm_num)) _

private theorem relativeBandSignedKernel_difference_le_unreflected (μ : AnnulusMeasure) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧
      ∀ (j : ℤ) (I : Finset ℤ) (ε : ℤ → ℂ), (∀ i ∈ I, ‖ε i‖ ≤ 1) →
        ∀ {d : ℝ}, 0 < d → ∀ {h : Plane}, parabolicSize h ≤ d →
          (∫⁻ z in {z : Plane | (μ.radius+2)*d < parabolicSize z},
            ‖relativeBandSignedKernel μ j I ε (z-h) - relativeBandSignedKernel μ j I ε z‖ₑ) ≤
            C*(1+(j.natAbs : ℝ≥0∞)) := by
  obtain ⟨C,hC,hCf,hsum⟩ := relativeBand_dyadic_sum_bound μ
  refine ⟨C,hC,hCf,?_⟩
  intro j I ε hε d hd h hh
  let S := {z : Plane | (μ.radius+2)*d < parabolicSize z}
  let K (i : ℤ) := relativeBandKernel μ ((2:ℝ)^i) j
  have hm (i : ℤ) : Measurable (fun z => ‖K i (z-h)-K i z‖ₑ) := by
    have hk : Measurable (K i) := relativeBandKernel_measurable μ _ j
    exact ((hk.comp (measurable_id.sub_const h)).sub hk).enorm
  calc
    _ ≤ ∫⁻ z in S, ∑ i ∈ I, ‖K i (z-h)-K i z‖ₑ := by
      apply lintegral_mono
      intro z
      change ‖(∑ i ∈ I, ε i * K i (z-h)) - (∑ i ∈ I, ε i * K i z)‖ₑ ≤ _
      rw [← Finset.sum_sub_distrib]
      refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [← mul_sub, ← ofReal_norm, norm_mul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
      rw [← ofReal_norm (K i (z-h)-K i z)]
      exact mul_le_of_le_one_left zero_le (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr (hε i hi))
    _ = ∑ i ∈ I, ∫⁻ z in S, ‖K i (z-h)-K i z‖ₑ := lintegral_finsetSum _ (fun i _ => hm i)
    _ ≤ _ := hsum j I hd hh

/-- The dyadic signed difference estimate and the reflected estimate
(bp:base:kernel). -/
theorem relativeBandSignedKernel_difference_le (μ : AnnulusMeasure) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧
      ∀ (j : ℤ) (I : Finset ℤ) (ε : ℤ → ℂ), (∀ i ∈ I, ‖ε i‖ ≤ 1) →
        ∀ {d : ℝ}, 0 < d → ∀ {h : Plane}, parabolicSize h ≤ d →
          let K := relativeBandSignedKernel μ j I ε
          let S := {z : Plane | (μ.radius+2)*d < parabolicSize z}
          (∫⁻ z in S, ‖K (z-h)-K z‖ₑ) ≤ C*(1+(j.natAbs : ℝ≥0∞)) ∧
          (∫⁻ z in S, ‖star (K (-(z-h)))-star (K (-z))‖ₑ) ≤ C*(1+(j.natAbs : ℝ≥0∞)) := by
  obtain ⟨C,hC,hCf,hbd⟩ := relativeBandSignedKernel_difference_le_unreflected μ
  refine ⟨C,hC,hCf,?_⟩
  intro j I ε hε d hd h hh
  let K := relativeBandSignedKernel μ j I ε
  let S := {z : Plane | (μ.radius+2)*d < parabolicSize z}
  have hK : Measurable K := by
    unfold K relativeBandSignedKernel
    exact Finset.measurable_sum _ fun i _ => (relativeBandKernel_measurable μ _ j).const_mul _
  have hS : MeasurableSet S := measurableSet_lt measurable_const (by unfold parabolicSize; fun_prop)
  have hF : Measurable (fun z => ‖K (z-(-h))-K z‖ₑ) :=
    ((hK.comp (measurable_id.sub_const (-h))).sub hK).enorm
  refine ⟨hbd j I ε hε hd hh,?_⟩
  have hpre : Neg.neg ⁻¹' S = S := by ext z; simp [S]
  have hpres : MeasurePreserving (Neg.neg : Plane → Plane) (volume : Measure Plane) volume := by
    simpa only [zero_sub] using (volume : Measure Plane).measurePreserving_sub_left (0 : Plane)
  have hneg := hpres.setLIntegral_comp_preimage hS hF
  rw [hpre] at hneg
  change (∫⁻ z in S, ‖star (K (-(z-h)))-star (K (-z))‖ₑ) ≤ _
  have he (z : Plane) : ‖star (K (-(z-h)))-star (K (-z))‖ₑ = ‖K (-z-(-h))-K (-z)‖ₑ := by
    rw [← star_sub, ← ofReal_norm, norm_star, ofReal_norm, neg_sub,
      show h-z = -z-(-h) by abel]
  simp_rw [he]
  rw [hneg]
  exact hbd j I ε hε hd (by simpa using hh)

theorem relativeBandKernel_integrable (μ : AnnulusMeasure) {r : ℝ} (hr : 0 < r) (j : ℤ) :
    Integrable (relativeBandKernel μ r j) :=
  integrable_smoothedAnnulusKernel μ relativeBandBump (by positivity) r

theorem relativeBandSignedKernel_integrable (μ : AnnulusMeasure) (j : ℤ)
    (I : Finset ℤ) (ε : ℤ → ℂ) : Integrable (relativeBandSignedKernel μ j I ε) := by
  apply integrable_finsetSum
  intro i _
  exact (relativeBandKernel_integrable μ (by positivity : 0 < (2:ℝ)^i) j).const_mul _

private theorem relativeBandSignedKernel_fourier_sum (μ : AnnulusMeasure) (j : ℤ)
    (I : Finset ℤ) (ε : ℤ → ℂ) (ξ : Plane) :
    planeFourier (relativeBandSignedKernel μ j I ε) ξ =
      ∑ i ∈ I, ε i * planeFourier (relativeBandKernel μ ((2:ℝ)^i) j) ξ := by
  let χ (z : Plane) := quadraticCharacter (-planePairing ξ z)
  let K (i : ℤ) := relativeBandKernel μ ((2:ℝ)^i) j
  have hχ : Measurable χ := by unfold χ quadraticCharacter planePairing; fun_prop
  have hI (i : ℤ) (hi : i ∈ I) : Integrable (fun z => ε i * (K i z * χ z)) := by
    apply Integrable.const_mul
    have hK : Integrable (K i) := relativeBandKernel_integrable μ (by positivity) j
    refine hK.norm.mono' (hK.aestronglyMeasurable.mul hχ.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => ?_)
    simp [χ,norm_quadraticCharacter]
  change (∫ z : Plane, (∑ i ∈ I, ε i * K i z) * χ z) =
    ∑ i ∈ I, ε i * (∫ z : Plane, K i z * χ z)
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum I hI]
  simp_rw [integral_const_mul]

private theorem relativeBand_nonzero_card_le (μ : AnnulusMeasure) (I : Finset ℤ)
    (j : ℤ) (ξ : Plane) :
    (I.filter (fun i => planeFourier (relativeBandKernel μ ((2:ℝ)^i) j) ξ ≠ 0)).card ≤ 3 := by
  classical
  let J := I.filter (fun i => planeFourier (relativeBandKernel μ ((2:ℝ)^i) j) ξ ≠ 0)
  change J.card ≤ 3
  by_cases hJ : J.Nonempty
  · let n := J.min' hJ
    have hn : n ∈ J := Finset.min'_mem J hJ
    have hs (i : ℤ) (hi : i ∈ J) :
        (2:ℝ)^(j-1) ≤ (2:ℝ)^i * parabolicSize ξ ∧
          (2:ℝ)^i * parabolicSize ξ ≤ (2:ℝ)^(j+1) :=
      relativeBandKernel_fourier_support μ (by positivity) j
        (subset_tsupport _ (Finset.mem_filter.mp hi).2)
    have hpos : 0 < (2:ℝ)^n * parabolicSize ξ := (zpow_pos (by norm_num) _).trans_le (hs n hn).1
    have hω : 0 < parabolicSize ξ := pos_of_mul_pos_right hpos (by positivity)
    have hsub : J ⊆ Finset.Icc n (n+2) := by
      intro i hi
      have hmin : n ≤ i := Finset.min'_le J i hi
      refine Finset.mem_Icc.mpr ⟨hmin,?_⟩
      have he : (2:ℝ)^(i-n) ≤ (2:ℝ)^(2:ℤ) := by
        rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
        calc
          _ = ((2:ℝ)^i * parabolicSize ξ) / ((2:ℝ)^n * parabolicSize ξ) := by
            rw [mul_div_mul_right _ _ hω.ne']
          _ ≤ (2:ℝ)^(j+1) / ((2:ℝ)^n * parabolicSize ξ) :=
            div_le_div_of_nonneg_right (hs i hi).2 hpos.le
          _ ≤ (2:ℝ)^(j+1) / (2:ℝ)^(j-1) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (hs n hn).1
          _ = _ := by rw [← zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), show j+1-(j-1)=2 by omega]
      have hpow := (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp he
      omega
    exact (Finset.card_le_card hsub).trans_eq (by rw [Int.card_Icc]; omega)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hJ]

/-- A finite signed family has at most three overlapping Fourier bands
at each frequency (bp:base:signed). -/
theorem relativeBandSignedKernel_fourier_bound (μ : AnnulusMeasure) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℤ) (I : Finset ℤ) (ε : ℤ → ℂ),
      (∀ i ∈ I, ‖ε i‖ ≤ 1) → ∀ ξ,
        ‖planeFourier (relativeBandSignedKernel μ j I ε) ξ‖ ≤ C * relativeBandDecay j := by
  obtain ⟨C,hC,hB⟩ := relativeBandKernel_fourier_bound μ
  refine ⟨3*C,by positivity,?_⟩
  intro j I ε hε ξ
  classical
  let J := I.filter (fun i => planeFourier (relativeBandKernel μ ((2:ℝ)^i) j) ξ ≠ 0)
  let F (i : ℤ) := planeFourier (relativeBandKernel μ ((2:ℝ)^i) j) ξ
  have hJ : J.card ≤ 3 := relativeBand_nonzero_card_le μ I j ξ
  have hD : 0 ≤ relativeBandDecay j := by unfold relativeBandDecay; split <;> positivity
  rw [relativeBandSignedKernel_fourier_sum μ j I ε ξ]
  change ‖∑ i ∈ I, ε i * F i‖ ≤ _
  have hs : (∑ i ∈ J, ε i * F i) = ∑ i ∈ I, ε i * F i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hji
    have hf : F i = 0 := by
      by_contra hne
      exact hji (Finset.mem_filter.mpr ⟨hi,hne⟩)
    simp [hf]
  rw [← hs]
  calc
    _ ≤ ∑ i ∈ J, ‖ε i * F i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ J, C * relativeBandDecay j := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hε i (Finset.mem_filter.mp hi).1)).trans
        (hB (by positivity) j ξ)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) (mul_nonneg hC.le hD)

theorem planeFourier_continuous {f : Plane → ℂ} (hf : Integrable f) :
    Continuous (planeFourier f) := by
  let g : WithLp 2 Plane → ℂ := f ∘ planeWithLpEquiv
  have hg : Integrable g := (WithLp.volume_preserving_ofLp ℝ ℝ).integrable_comp_of_integrable hf
  have hc : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ : WithLp 2 Plane →L[ℝ] WithLp 2 Plane →L[ℝ] ℝ).continuous₂ hg
  have he : planeFourier f = (𝓕 g) ∘ planeWithLpEquiv.symm := funext (planeFourier_eq_withLp f)
  rw [he]
  exact hc.comp planeWithLpEquiv.symm.continuous

/-- Plancherel for the physical-coordinate Fourier transform. -/
theorem planeFourier_eLpNorm_two {f : Plane → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    eLpNorm (planeFourier f) 2 volume = eLpNorm f 2 volume := by
  let Q := planeWithLpEquiv
  let g : WithLp 2 Plane → ℂ := f ∘ Q
  have hQ : MeasurePreserving Q volume volume := WithLp.volume_preserving_ofLp ℝ ℝ
  have hg := hQ.integrable_comp_of_integrable hf
  have hg₂ := hf₂.comp_measurePreserving hQ
  have he : planeFourier f ∘ Q = 𝓕 g := by
    funext z
    exact planeFourier_eq_withLp f (Q z)
  have hneg : MeasurePreserving (Neg.neg : WithLp 2 Plane → WithLp 2 Plane) volume volume := by
    simpa only [zero_sub] using (volume : Measure (WithLp 2 Plane)).measurePreserving_sub_left 0
  have hcf : AEStronglyMeasurable (𝓕 g) volume := by
    rw [← he]
    exact ((planeFourier_continuous hf).comp Q.continuous).aestronglyMeasurable
  let G : Lp ℂ 2 (volume : Measure (WithLp 2 Plane)) := hg₂.toLp g
  calc
    _ = eLpNorm (𝓕 g) 2 volume := by
      rw [← he, eLpNorm_comp_measurePreserving (planeFourier_continuous hf).aestronglyMeasurable hQ]
    _ = eLpNorm (𝓕⁻ g) 2 volume := by
      have hn : 𝓕⁻ g = (𝓕 g) ∘ Neg.neg := funext (Real.fourierInv_eq_fourier_neg g)
      rw [hn, eLpNorm_comp_measurePreserving hcf hneg]
    _ = ‖(𝓕⁻ G : Lp ℂ 2 (volume : Measure (WithLp 2 Plane)))‖ₑ := by
      rw [eLpNorm_congr_ae (ae_fourierInv_eq_Lp hg hg₂), ← Lp.enorm_def]
    _ = ‖G‖ₑ := by
      have hn : ‖(𝓕⁻ G : Lp ℂ 2 (volume : Measure (WithLp 2 Plane)))‖ = ‖G‖ :=
        (Lp.fourierTransformₗᵢ (WithLp 2 Plane) ℂ).symm.norm_map G
      simpa only [ofReal_norm] using congrArg ENNReal.ofReal hn
    _ = _ := by
      rw [Lp.enorm_def, eLpNorm_congr_ae (hg₂.coeFn_toLp), eLpNorm_comp_measurePreserving
        hf.aestronglyMeasurable hQ]

/-- Convolution in Cartesian coordinates with a kernel depending on the
output minus the input. -/
noncomputable def planeConvolution (K f : Plane → ℂ) (z : Plane) : ℂ :=
  ∫ y : Plane, f y * K (z-y)

theorem planeConvolution_measurable {K f : Plane → ℂ} (hK : Measurable K) (hf : Measurable f) :
    Measurable (planeConvolution K f) :=
  measurable_weightedTranslate (m := volume) hf measurable_id hK

theorem planeConvolution_integrable {K f : Plane → ℂ} (hK : Integrable K) (hf : Integrable f) :
    Integrable (planeConvolution K f) :=
  (integrable_weightedTranslate_joint hf measurable_id hK).integral_prod_right

theorem planeConvolution_fourier {K f : Plane → ℂ} (hK : Integrable K) (hf : Integrable f) (ξ : Plane) :
    planeFourier (planeConvolution K f) ξ = planeFourier f ξ * planeFourier K ξ :=
  planeFourier_weightedTranslate hf measurable_id hK ξ

private theorem norm_planeConvolution_bound {K f : Plane → ℂ} (hf : Integrable f)
    {B : ℝ} (hB : ∀ w, ‖K w‖ ≤ B) (z : Plane) :
    ‖planeConvolution K f z‖ ≤ B * ∫ y : Plane, ‖f y‖ := by
  rw [planeConvolution, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hf.norm.const_mul B)
  filter_upwards with y
  rw [norm_mul, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

private theorem memLp_of_integrable_bounded {f : Plane → ℂ} (hf : Integrable f)
    {B : ℝ} (hB : ∀ z, ‖f z‖ ≤ B) {p : ℝ} (hp : 1 ≤ p) :
    MemLp f (ENNReal.ofReal p) volume := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hB₀ := (norm_nonneg (f 0)).trans (hB 0)
  show eLpNorm f (ENNReal.ofReal p) volume < ⊤
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp₀)
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp₀.le]
  apply ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp₀.le)
  have hle : (∫⁻ z : Plane, ‖f z‖ₑ ^ p) ≤
      (ENNReal.ofReal B)^(p-1) * (∫⁻ z : Plane, ‖f z‖ₑ) := by
    rw [← lintegral_const_mul'' _ hf.aestronglyMeasurable.enorm]
    apply lintegral_mono
    intro z
    have he := ENNReal.rpow_add_of_nonneg (x := ‖f z‖ₑ) (p-1) 1 (sub_nonneg.mpr hp) (by norm_num)
    rw [show p-1+1=p by ring, ENNReal.rpow_one] at he
    change ‖f z‖ₑ ^ p ≤ (ENNReal.ofReal B) ^ (p-1) * ‖f z‖ₑ
    rw [he]
    apply mul_le_mul_left
    apply ENNReal.rpow_le_rpow _ (sub_nonneg.mpr hp)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hB z)
  exact (hle.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hp) ENNReal.ofReal_ne_top)
    hf.hasFiniteIntegral)).ne

private theorem planeConvolution_eLpNorm_two_of_L1 {K f : Plane → ℂ}
    (hK : Integrable K) {B C : ℝ} (hB : ∀ z, ‖K z‖ ≤ B) (hC : 0 ≤ C)
    (hbound : ∀ ξ, ‖planeFourier K ξ‖ ≤ C) (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    eLpNorm (planeConvolution K f) 2 volume ≤ ENNReal.ofReal C * eLpNorm f 2 volume := by
  have hG₁ := planeConvolution_integrable hK hf
  have hG₂ : MemLp (planeConvolution K f) 2 volume := by
    simpa using memLp_of_integrable_bounded hG₁ (norm_planeConvolution_bound hf hB)
      (p := 2) (by norm_num)
  rw [← planeFourier_eLpNorm_two hG₁ hG₂, ← planeFourier_eLpNorm_two hf hf₂]
  refine (eLpNorm_mono (g := C • planeFourier f) (planeFourier_continuous hG₁).aestronglyMeasurable
    (fun ξ => ?_)).trans_eq ?_
  · rw [planeConvolution_fourier hK hf, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC, norm_mul,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hbound ξ) (norm_nonneg _)
  · rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hC]

theorem planeConvolution_slice_integrable_Lp {K f : Plane → ℂ}
    (hKi : Integrable K) {B : ℝ} (hB : ∀ z, ‖K z‖ ≤ B)
    {p q : ℝ} (hpq : p.HolderConjugate q) (hf : MemLp f (ENNReal.ofReal p) volume)
    (z : Plane) : Integrable (fun y => f y * K (z-y)) := by
  have hKq := memLp_of_integrable_bounded hKi hB hpq.symm.lt.le
  have hKz := hKq.comp_measurePreserving ((volume : Measure Plane).measurePreserving_sub_left z)
  have : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
    ENNReal.holderConjugate_iff.mpr hpq.inv_add_inv_ennreal
  exact memLp_one_iff_integrable.mp (hf.mul hKz)

private theorem planeConvolution_eLpNorm_extend {K f : Plane → ℂ} (hKm : Measurable K)
    (hK : Integrable K) {B : ℝ} (hB : ∀ z, ‖K z‖ ≤ B) {p q : ℝ}
    (hpq : p.HolderConjugate q) {C : ℝ≥0∞}
    (h₁ : ∀ {g : Plane → ℂ}, Measurable g → Integrable g → MemLp g (ENNReal.ofReal p) volume →
      eLpNorm (planeConvolution K g) (ENNReal.ofReal p) volume ≤ C * eLpNorm g (ENNReal.ofReal p) volume)
    (hf : Measurable f) (hfLp : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (planeConvolution K f) (ENNReal.ofReal p) volume ≤ C * eLpNorm f (ENNReal.ofReal p) volume := by
  let S (n : ℕ) := Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n
  let F (n : ℕ) := (S n).indicator f
  have hS (n : ℕ) : IsCompact (S n) := isCompact_Icc.prod isCompact_Icc
  have hFm (n : ℕ) : Measurable (F n) := hf.indicator (hS n).measurableSet
  have hFNorm (n : ℕ) (z : Plane) : ‖F n z‖ ≤ ‖f z‖ := by
    by_cases hz : z ∈ S n <;> simp [F,indicator_of_mem,indicator_of_notMem,hz]
  have hFLp (n : ℕ) : MemLp (F n) (ENNReal.ofReal p) volume :=
    hfLp.of_le (hFm n).aestronglyMeasurable (Filter.Eventually.of_forall (hFNorm n))
  have hF₁ (n : ℕ) : Integrable (F n) := by
    have hfin : IsFiniteMeasure ((volume : Measure Plane).restrict (S n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (hS n).measure_lt_top⟩
    exact (integrable_indicator_iff (hS n).measurableSet).2
      ((hfLp.mono_measure Measure.restrict_le_self).integrable
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.lt.le))
  have hI (z : Plane) : Integrable (fun y => f y * K (z-y)) :=
    planeConvolution_slice_integrable_Lp hK hB hpq hfLp z
  apply Lp.eLpNorm_le_of_ae_tendsto (u := Filter.atTop) (f := fun n => planeConvolution K (F n))
  · exact Filter.Eventually.of_forall fun n =>
      (h₁ (hFm n) (hF₁ n) (hFLp n)).trans
        (mul_le_mul_right (eLpNorm_mono (hFm n).aestronglyMeasurable (hFNorm n)) _)
  · exact fun n => (planeConvolution_measurable hKm (hFm n)).aestronglyMeasurable
  · exact (planeConvolution_measurable hKm hf).aestronglyMeasurable
  · filter_upwards with z
    unfold planeConvolution
    apply tendsto_integral_of_dominated_convergence (fun y => ‖f y * K (z-y)‖)
    · intro n
      exact ((hFm n).mul (hKm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    · exact (hI z).norm
    · intro n
      exact Filter.Eventually.of_forall fun y => by
        simp only [norm_mul]
        exact mul_le_mul_of_nonneg_right (hFNorm n y) (norm_nonneg _)
    · filter_upwards with y
      obtain ⟨n,hn⟩ := exists_nat_ge (max |y.1| |y.2|)
      have he : (fun _ : ℕ => f y * K (z-y)) =ᶠ[Filter.atTop] (fun n => F n y * K (z-y)) := by
        filter_upwards [Filter.eventually_ge_atTop n] with m hm
        have hnm := hn.trans (Nat.cast_le.mpr hm)
        have hy : y ∈ S m := ⟨abs_le.mp ((le_max_left ..).trans hnm),abs_le.mp ((le_max_right ..).trans hnm)⟩
        simp only [F,indicator_of_mem hy]
      exact tendsto_const_nhds.congr' he

/-- The (L^2) multiplier bound in physical coordinates. -/
theorem planeConvolution_eLpNorm_two_le {K f : Plane → ℂ} (hKm : Measurable K)
    (hK : Integrable K) {B C : ℝ} (hB : ∀ z, ‖K z‖ ≤ B) (hC : 0 ≤ C)
    (hbound : ∀ ξ, ‖planeFourier K ξ‖ ≤ C) (hf : Measurable f) (hf₂ : MemLp f 2 volume) :
    eLpNorm (planeConvolution K f) 2 volume ≤ ENNReal.ofReal C * eLpNorm f 2 volume := by
  simpa only [ENNReal.ofReal_ofNat] using (planeConvolution_eLpNorm_extend hKm hK hB
    Real.HolderConjugate.two_two (fun _ hgI hg₂ => by
      simpa only [ENNReal.ofReal_ofNat] using planeConvolution_eLpNorm_two_of_L1 hK hB hC hbound hgI
        (by simpa only [ENNReal.ofReal_ofNat] using hg₂)) hf
    (by simpa only [ENNReal.ofReal_ofNat] using hf₂))

theorem relativeBandSignedKernel_measurable (μ : AnnulusMeasure) (j : ℤ)
    (I : Finset ℤ) (ε : ℤ → ℂ) : Measurable (relativeBandSignedKernel μ j I ε) := by
  unfold relativeBandSignedKernel
  exact Finset.measurable_sum _ fun i _ => (relativeBandKernel_measurable μ _ j).const_mul _

private theorem norm_relativeBandKernel_bound (μ : AnnulusMeasure) {r : ℝ} (hr : 0 < r)
    (j : ℤ) : ∃ B : ℝ, ∀ z, ‖relativeBandKernel μ r j z‖ ≤ B := by
  let s := r * (2:ℝ)^(-j)
  let ψ := relativeBandBump
  have hs : 0 < s := by dsimp [s]; positivity
  let C := s⁻¹^3 * SchwartzMap.seminorm ℝ 0 0 ψ
  have hC (z : Plane) : ‖parabolicScaledKernel ψ s z‖ ≤ C := by
    change ‖s⁻¹^3 • ψ (parabolicDilation s⁻¹ z)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ ψ 0 (parabolicDilation s⁻¹ z)
  refine ⟨C * ((∫ t : ℝ, ‖μ.curve t‖) + ∫ y : Plane, ‖μ.spatial y‖),?_⟩
  intro z
  rw [mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (μ.curve.integrable.norm.const_mul C)
    filter_upwards with t
    rw [norm_mul,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (μ.spatial.integrable.norm.const_mul C)
    filter_upwards with y
    rw [norm_mul,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

theorem norm_relativeBandSignedKernel_bound (μ : AnnulusMeasure) (j : ℤ)
    (I : Finset ℤ) (ε : ℤ → ℂ) :
    ∃ B : ℝ, ∀ z, ‖relativeBandSignedKernel μ j I ε z‖ ≤ B := by
  classical
  choose B hB using fun i : ℤ => norm_relativeBandKernel_bound μ (r := (2:ℝ)^i) (by positivity) j
  refine ⟨∑ i ∈ I, ‖ε i‖ * B i,?_⟩
  intro z
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB i z) (norm_nonneg _)

/-- The (L^2) estimate for the finite signed relative-band operator
(bp:base:signed). -/
theorem relativeBandSignedLp_two (μ : AnnulusMeasure) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℤ) (I : Finset ℤ) (ε : ℤ → ℂ),
      (∀ i ∈ I, ‖ε i‖ ≤ 1) → ∀ {f : Plane → ℂ}, Measurable f → MemLp f 2 volume →
      eLpNorm (planeConvolution (relativeBandSignedKernel μ j I ε) f) 2 volume ≤
        ENNReal.ofReal (C * relativeBandDecay j) * eLpNorm f 2 volume := by
  obtain ⟨C,hC,h⟩ := relativeBandSignedKernel_fourier_bound μ
  refine ⟨C,hC,?_⟩
  intro j I ε hε f hf hf₂
  obtain ⟨B,hB⟩ := norm_relativeBandSignedKernel_bound μ j I ε
  have hD : 0 ≤ relativeBandDecay j := by unfold relativeBandDecay; split <;> positivity
  exact planeConvolution_eLpNorm_two_le (relativeBandSignedKernel_measurable μ j I ε)
    (relativeBandSignedKernel_integrable μ j I ε) hB (mul_nonneg hC.le hD)
    (h j I ε hε) hf hf₂

/-- Scale and two grid indices of a parabolic dyadic rectangle. -/
abbrev DyadicBoxIndex := ℤ × ℤ × ℤ

namespace DyadicBoxIndex

def box (q : DyadicBoxIndex) : Set Plane := dyadicRectangle q.1 q.2.1 q.2.2

noncomputable def corner (q : DyadicBoxIndex) : Plane := dyadicCorner q.1 q.2.1 q.2.2

noncomputable def width (q : DyadicBoxIndex) : ℝ := (2:ℝ)^q.1

theorem width_pos (q : DyadicBoxIndex) : 0 < q.width := by unfold width; positivity

theorem measurableSet_box (q : DyadicBoxIndex) : MeasurableSet q.box :=
  measurableSet_Ico.prod measurableSet_Ico

theorem volume_box (q : DyadicBoxIndex) : volume q.box = ENNReal.ofReal (q.width^3) :=
  volume_dyadicRectangle _ _ _

theorem volume_box_ne_zero (q : DyadicBoxIndex) : volume q.box ≠ 0 := by
  rw [volume_box]
  exact ENNReal.ofReal_ne_zero_iff.mpr (pow_pos q.width_pos _)

theorem volume_box_ne_top (q : DyadicBoxIndex) : volume q.box ≠ ⊤ := by
  rw [volume_box]
  exact ENNReal.ofReal_ne_top

theorem corner_mem_box (q : DyadicBoxIndex) : q.corner ∈ q.box := by
  simpa [corner,box,parabolicAffine] using
    (parabolicAffine_mem_dyadicRectangle q.1 q.2.1 q.2.2 (0,0)).mpr
      (by norm_num [unitRectangle])

theorem coordinate_dist_le {q : DyadicBoxIndex} {x z : Plane} (hx : x ∈ q.box) (hz : z ∈ q.box) :
    |x.1-z.1| ≤ q.width ∧ |x.2-z.2| ≤ q.width^2 := by
  have hd {t u r : ℝ} {m : ℤ} (ht : t ∈ gridInterval r m) (hu : u ∈ gridInterval r m) :
      |t-u| ≤ r := by
    obtain ⟨ht₁,ht₂⟩ := ht
    obtain ⟨hu₁,hu₂⟩ := hu
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  exact ⟨hd hx.1 hz.1,hd hx.2 hz.2⟩

theorem subset_centeredBox {q : DyadicBoxIndex} {z : Plane} (hz : z ∈ q.box) :
    q.box ⊆ parabolicBox z (2*q.width) := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := coordinate_dist_le hx hz
  refine mem_parabolicBox_iff.mpr ⟨h₁.trans_lt (by linarith [q.width_pos]), h₂.trans_lt ?_⟩
  nlinarith [pow_pos q.width_pos 2]

theorem exists_parent (q : DyadicBoxIndex) :
    ∃ p : DyadicBoxIndex, p.1 = q.1+1 ∧ q.box ⊆ p.box ∧ volume p.box = 8 * volume q.box := by
  obtain ⟨⟨m,n⟩,hm,_⟩ := dyadicRectangle_partition (q.1+1) q.corner
  let p : DyadicBoxIndex := (q.1+1,m,n)
  have hsub : q.box ⊆ p.box := dyadicRectangle_nested (by dsimp [p]; omega : q.1 ≤ p.1)
    ⟨q.corner,q.corner_mem_box,hm⟩
  refine ⟨p,rfl,hsub,?_⟩
  rw [volume_box, volume_box, show p.width = 2*q.width by
    dsimp [p,width]; rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one,mul_comm],
    mul_pow, show (2:ℝ)^3 = 8 by norm_num, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

end DyadicBoxIndex

private def highDyadicBox (f : Plane → ℝ≥0∞) (l : ℝ≥0∞) (q : DyadicBoxIndex) : Prop :=
  l * volume q.box < ∫⁻ z in q.box, f z

private def maximalDyadicBoxes (f : Plane → ℝ≥0∞) (l : ℝ≥0∞) : Set DyadicBoxIndex :=
  {q | highDyadicBox f l q ∧ ∀ p : DyadicBoxIndex, q.1 < p.1 → q.box ⊆ p.box →
    ¬highDyadicBox f l p}

private theorem maximalDyadicBoxes_disjoint (f : Plane → ℝ≥0∞) (l : ℝ≥0∞) :
    (maximalDyadicBoxes f l).PairwiseDisjoint DyadicBoxIndex.box := by
  intro q hq p hp hqp
  by_contra h
  obtain ⟨z,hz,hz'⟩ := not_disjoint_iff_nonempty_inter.mp h
  rcases lt_trichotomy q.1 p.1 with hlt | heq | hgt
  · exact hq.2 p hlt (dyadicRectangle_nested hlt.le ⟨z,hz,hz'⟩) hp.1
  · apply hqp
    have hz'' : z ∈ dyadicRectangle q.1 p.2.1 p.2.2 := by
      change z ∈ dyadicRectangle p.1 p.2.1 p.2.2 at hz'
      simpa only [heq] using hz'
    obtain ⟨_,_,hu⟩ := dyadicRectangle_partition q.1 z
    exact Prod.ext heq ((hu _ hz).trans (hu _ hz'').symm)
  · exact hp.2 q hgt (dyadicRectangle_nested hgt.le ⟨z,hz',hz⟩) hq.1

private theorem highDyadicBox_covered {f : Plane → ℝ≥0∞} (hf : (∫⁻ z : Plane, f z) ≠ ⊤)
    {l : ℝ} (hl : 0 < l) {q : DyadicBoxIndex} (hq : highDyadicBox f (ENNReal.ofReal l) q) :
    q.box ⊆ ⋃ p ∈ maximalDyadicBoxes f (ENNReal.ofReal l), p.box := by
  intro z hz
  let P (i : ℤ) := ∃ p : DyadicBoxIndex, p.1 = i ∧ z ∈ p.box ∧ highDyadicBox f (ENNReal.ofReal l) p
  have hsmall (p : DyadicBoxIndex) (hp : highDyadicBox f (ENNReal.ofReal l) p) :
      p.width ^ 3 ≤ (∫⁻ z : Plane, f z).toReal / l := by
    have hw : ENNReal.ofReal (l*p.width^3) ≤ ∫⁻ z : Plane, f z := by
      rw [ENNReal.ofReal_mul hl.le, ← DyadicBoxIndex.volume_box]
      exact hp.le.trans (lintegral_mono' Measure.restrict_le_self le_rfl)
    have h := ENNReal.toReal_mono hf hw
    rw [ENNReal.toReal_ofReal (by positivity [p.width_pos])] at h
    exact (le_div_iff₀ hl).mpr (by linarith)
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt ((∫⁻ z : Plane, f z).toReal / l)
    (by norm_num : (1:ℝ) < 2)
  have hP : ∃ N : ℤ, ∀ i, P i → i ≤ N := by
    refine ⟨N,fun i hi => ?_⟩
    obtain ⟨p,hp,_,hg⟩ := hi
    by_contra! hiN
    have hr : (2:ℝ)^N ≤ p.width := by
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)
    have h1 : (1:ℝ) ≤ p.width := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hr
    have h3 : p.width ≤ p.width^3 := by
      have hw₀ := p.width_pos.le
      have h₂ := mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg hw₀ (show 0 ≤ p.width+1 by positivity))
      nlinarith
    exact (not_le_of_gt hN) (hr.trans (h3.trans (hsmall p hg)))
  obtain ⟨i,⟨p,hpi,hpz,hpg⟩,hmax⟩ := Int.exists_greatest_of_bdd hP ⟨q.1,q,rfl,hz,hq⟩
  refine mem_iUnion.2 ⟨p,mem_iUnion.2 ⟨?_,hpz⟩⟩
  refine ⟨hpg, fun p' hlt hin hgood => ?_⟩
  have hcon := hmax p'.1 ⟨p',rfl,hin hpz,hgood⟩
  omega

private theorem maximalDyadicBox_upper {f : Plane → ℝ≥0∞} {l : ℝ≥0∞}
    {q : DyadicBoxIndex} (hq : q ∈ maximalDyadicBoxes f l) :
    (∫⁻ z in q.box, f z) ≤ (8*l)*volume q.box := by
  obtain ⟨p,hp,hsub,hvol⟩ := q.exists_parent
  have h := le_of_not_gt (hq.2 p (by omega) hsub)
  rw [hvol,← mul_assoc,mul_comm l] at h
  exact (lintegral_mono_set hsub).trans h

private theorem exists_small_dyadicBox (z : Plane) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : DyadicBoxIndex, z ∈ q.box ∧ ∀ y ∈ q.box, dist y z < δ := by
  let η := min 1 (δ/2)
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  obtain ⟨i,hi,_⟩ := exists_mem_Ioc_zpow hη (by norm_num : (1:ℝ) < 2)
  obtain ⟨⟨m,n⟩,hz,_⟩ := dyadicRectangle_partition i z
  let q : DyadicBoxIndex := (i,m,n)
  have hq : q.width < η := hi
  refine ⟨q,hz,fun y hy => ?_⟩
  obtain ⟨h₁,h₂⟩ := DyadicBoxIndex.coordinate_dist_le hy hz
  have hwidth : q.width ≤ 1 := hq.le.trans (min_le_left ..)
  have hsq : q.width^2 ≤ q.width := by
    nlinarith [mul_nonneg q.width_pos.le (sub_nonneg.mpr hwidth)]
  rw [dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (max_le h₁ (h₂.trans hsq)).trans_lt
    (hq.trans (lt_of_le_of_lt (min_le_right ..) (by linarith)))

private theorem lintegral_dyadicBox_le_boxMaximal (f : Plane → ℝ≥0∞) {q : DyadicBoxIndex}
    {z : Plane} (hz : z ∈ q.box) :
    (∫⁻ y in q.box, f y) ≤ 32*volume q.box*parabolicBoxMaximal f z := by
  let R := 2*q.width
  have hR : 0 < R := mul_pos (by norm_num) q.width_pos
  have hvol : volume (parabolicBox z R) = 32*volume q.box := by
    rw [volume_parabolicBox z hR.le, q.volume_box, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    unfold R
    ring
  have hz' : z ∈ parabolicBox z R := q.subset_centeredBox hz hz
  rw [← hvol]
  exact (lintegral_mono_set (q.subset_centeredBox hz)).trans (parabolicBox_average_le_maximal f hR hz')

private theorem norm_ae_le_off_maximalDyadicBoxes {f : Plane → ℂ}
    (hf : Measurable f) (hfi : Integrable f) {l : ℝ} (hl : 0 < l) :
    ∀ᵐ z : Plane ∂volume, z ∉ ⋃ q ∈ maximalDyadicBoxes (fun y => ‖f y‖ₑ) (ENNReal.ofReal l), q.box →
      ‖f z‖ ≤ 2*l := by
  let F (z : Plane) := ‖f z‖
  let M := maximalDyadicBoxes (fun y => ‖f y‖ₑ) (ENNReal.ofReal l)
  let U := ⋃ q ∈ M, q.box
  let E := {z | z ∉ U ∧ 2*l < F z}
  have hE : volume E = 0 := by
    apply le_antisymm _ zero_le
    apply le_of_forall_gt_imp_ge_of_dense
    intro ε hε
    let T := ENNReal.ofReal (l/128)
    have hT : T ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    have hTf : T ≠ ⊤ := ENNReal.ofReal_ne_top
    let δ := ε*T/126
    have hδ : δ ≠ 0 := ne_of_gt (ENNReal.div_pos (ENNReal.mul_pos hε.ne' hT).ne' (by norm_num))
    obtain ⟨g,_,hgδ,hgc,_⟩ := hfi.norm.exists_hasCompactSupport_lintegral_sub_le hδ
    let e (z : Plane) := ‖F z - g z‖ₑ
    have hem : Measurable e := (hf.norm.sub hgc.measurable).enorm
    have hcover : E ⊆ {z | T < e z} ∪ {z | T < parabolicBoxMaximal e z} := by
      intro z hz
      by_contra hno
      have hno' := not_or.mp (show ¬(_ ∨ _) from hno)
      have hEz : e z ≤ T := le_of_not_gt hno'.1
      have hMz : parabolicBoxMaximal e z ≤ T := le_of_not_gt hno'.2
      have hdiff : |F z-g z| ≤ l/128 := by
        change ‖F z-g z‖ₑ ≤ ENNReal.ofReal (l/128) at hEz
        rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ l/128),Real.norm_eq_abs] at hEz
        exact hEz
      obtain ⟨r,hr,hcont⟩ := Metric.continuousAt_iff.mp hgc.continuousAt (l/4) (by positivity)
      obtain ⟨q,hqz,hqsmall⟩ := exists_small_dyadicBox z hr
      have hqlo : (∫⁻ y in q.box, ‖f y‖ₑ) ≤ ENNReal.ofReal l * volume q.box := by
        by_contra! hbad
        exact hz.1 (highDyadicBox_covered hfi.hasFiniteIntegral.ne hl hbad hqz)
      have hqerr : (∫⁻ y in q.box, e y) ≤ ENNReal.ofReal (l/4) * volume q.box := by
        refine (lintegral_dyadicBox_le_boxMaximal e hqz).trans
          ((mul_le_mul_right hMz _).trans_eq ?_)
        change 32*volume q.box*ENNReal.ofReal (l/128) = _
        rw [mul_right_comm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
        congr 2
        ring
      have hpoint (y : Plane) (hy : y ∈ q.box) :
          ENNReal.ofReal (3*l/2) ≤ ‖f y‖ₑ + e y := by
        have hgy := hcont (hqsmall y hy)
        rw [Real.dist_eq] at hgy
        have hfz : 2*l < F z := hz.2
        have hr' : 3*l/2 ≤ F y + ‖F y-g y‖ := by
          rw [Real.norm_eq_abs]
          linarith [le_abs_self (F z-g z), neg_le_abs (g y-g z), neg_le_abs (F y-g y)]
        change ENNReal.ofReal (3*l/2) ≤ ‖f y‖ₑ + ‖F y-g y‖ₑ
        rw [← ofReal_norm (f y), ← ofReal_norm (F y-g y),
          ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hr'
      have hlow : ENNReal.ofReal (3*l/2) * volume q.box ≤
          (∫⁻ y in q.box, ‖f y‖ₑ) + (∫⁻ y in q.box,e y) := by
        rw [← lintegral_add_left hf.enorm, ← Measure.restrict_apply_univ, ← lintegral_const]
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem q.measurableSet_box] with y hy using hpoint y hy
      have hu := hlow.trans (add_le_add hqlo hqerr)
      rw [← add_mul, ← ENNReal.ofReal_add hl.le (by positivity)] at hu
      have hu' := (ENNReal.mul_le_mul_iff_left q.volume_box_ne_zero q.volume_box_ne_top).mp hu
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ l+l/4)).mp hu'
      linarith
    have ht := meas_ge_le_lintegral_div (μ := (volume : Measure Plane)) hem.aemeasurable hT hTf
    have hu := volume_parabolicBoxMaximal_gt_le e (by positivity : 0 < l/128)
    refine (measure_mono (μ := (volume : Measure Plane)) hcover).trans
      ((measure_union_le _ _).trans ?_)
    have he : (∫⁻ z, e z) / T ≤ ε/126 := by
      refine ((ENNReal.div_le_iff hT hTf).2 ?_)
      have hd' : δ = (ε/126)*T := by unfold δ; rw [div_eq_mul_inv,div_eq_mul_inv,mul_right_comm]
      rw [← hd']
      exact hgδ
    have hsmall : {z | T < e z} ⊆ {z | T ≤ e z} := fun z hz =>
      (show T < e z from hz).le
    refine (add_le_add ((measure_mono hsmall).trans (ht.trans he))
      (hu.trans (mul_le_mul_right he _))).trans_eq ?_
    calc
      _ = ((1:ℝ≥0∞)+125)*(ε/126) := by rw [add_mul,one_mul]
      _ = _ := by
        rw [show (1:ℝ≥0∞)+125=126 by norm_num, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  rw [ae_iff]
  simpa only [not_imp,not_le] using hE

private theorem exists_boxwise_constant_replacement {M : Set DyadicBoxIndex}
    (hM : M.PairwiseDisjoint DyadicBoxIndex.box) {f : Plane → ℂ} (hf : Measurable f) (c : M → ℂ) :
    ∃ g : Plane → ℂ, Measurable g ∧ (∀ z ∉ ⋃ q : M, q.1.box, g z = f z) ∧
      ∀ q : M, ∀ z ∈ q.1.box, g z = c q := by
  classical
  let U := ⋃ q : M, q.1.box
  let g (z : Plane) := if hz : ∃ q : M, z ∈ q.1.box then c (Classical.choose hz) else f z
  have hU : MeasurableSet U := MeasurableSet.iUnion (fun q => q.1.measurableSet_box)
  have hEq₀ (z : Plane) (hz : z ∉ U) : g z = f z := by
    unfold g
    rw [dite_eq_right (fun h => hz (mem_iUnion.mpr h))]
  have hEq₁ (q : M) (z : Plane) (hz : z ∈ q.1.box) : g z = c q := by
    have h : ∃ q : M, z ∈ q.1.box := ⟨q,hz⟩
    unfold g
    rw [dite_eq_left h]
    congr 1
    apply Subtype.ext
    by_contra hne
    have hD := hM (Classical.choose h).2 q.2 hne
    exact Set.disjoint_left.mp hD (Classical.choose_spec h) hz
  refine ⟨g,?_,hEq₀,hEq₁⟩
  intro s hs
  have he : g ⁻¹' s = (Uᶜ ∩ f ⁻¹' s) ∪ ⋃ q : M, if c q ∈ s then q.1.box else ∅ := by
    ext z
    by_cases hz : z ∈ U
    · obtain ⟨q,hqz⟩ := mem_iUnion.mp hz
      constructor
      · intro hz'
        have hc : c q ∈ s := by simpa only [mem_preimage,hEq₁ q z hqz] using hz'
        exact Or.inr (mem_iUnion.mpr ⟨q,by simp [hc,hqz]⟩)
      · rintro (⟨hbad,_⟩ | hsome)
        · exact False.elim (hbad hz)
        · obtain ⟨p,hp⟩ := mem_iUnion.mp hsome
          by_cases hps : c p ∈ s
          · rw [ite_eq_left hps] at hp
            simpa only [mem_preimage,hEq₁ p z hp] using hps
          · simp [hps] at hp
    · simp only [mem_preimage,hEq₀ z hz,mem_union,mem_inter_iff,mem_compl_iff,hz,not_false_eq_true,
        true_and,mem_iUnion]
      refine ⟨Or.inl, fun h => h.elim id ?_⟩
      rintro ⟨q,hq⟩
      by_cases hq' : c q ∈ s
      · exact False.elim (hz (mem_iUnion.mpr ⟨q,by simpa [hq'] using hq⟩))
      · simp [hq'] at hq
  rw [he]
  exact (hU.compl.inter (hf hs)).union (MeasurableSet.iUnion fun q => by
    split
    · exact q.1.measurableSet_box
    · exact MeasurableSet.empty)

private noncomputable def dyadicBoxMean (f : Plane → ℂ) (q : DyadicBoxIndex) : ℂ :=
  (volume.real q.box)⁻¹ • (∫ z in q.box, f z)

private theorem enorm_dyadicBoxMean_mul_volume_le (f : Plane → ℂ) (q : DyadicBoxIndex) :
    ‖dyadicBoxMean f q‖ₑ * volume q.box ≤ ∫⁻ z in q.box, ‖f z‖ₑ := by
  have hpos : 0 < volume.real q.box := ENNReal.toReal_pos q.volume_box_ne_zero q.volume_box_ne_top
  rw [← ofReal_norm,dyadicBoxMean,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), ENNReal.ofReal_inv_of_pos hpos, Measure.real,
    ENNReal.ofReal_toReal q.volume_box_ne_top, ofReal_norm]
  rw [mul_right_comm, ENNReal.inv_mul_cancel q.volume_box_ne_zero q.volume_box_ne_top, one_mul]
  exact enorm_integral_le_lintegral_enorm _

/-- Data of a dyadic Calderón–Zygmund splitting at threshold `l`. The bad
part is `f - good`, supported in the selected pairwise-disjoint boxes. -/
structure DyadicCZDecomposition (f : Plane → ℂ) (l : ℝ) where
  boxes : Set DyadicBoxIndex
  disjoint : boxes.PairwiseDisjoint DyadicBoxIndex.box
  good : Plane → ℂ
  good_measurable : Measurable good
  good_integrable : Integrable good
  good_bound : ∀ᵐ z ∂volume, ‖good z‖ ≤ 8*l
  good_l1 : (∫⁻ z : Plane, ‖good z‖ₑ) ≤ ∫⁻ z : Plane, ‖f z‖ₑ
  bad_support : ∀ z ∉ ⋃ q : boxes, q.1.box, (f-good) z = 0
  bad_cancels : ∀ q : boxes, (∫ z in q.1.box, (f-good) z) = 0
  mass_bound : ENNReal.ofReal l * (∑' q : boxes, volume q.1.box) ≤ ∫⁻ z : Plane, ‖f z‖ₑ

theorem exists_dyadicCZDecomposition {f : Plane → ℂ} (hf : Measurable f) (hfi : Integrable f)
    {l : ℝ} (hl : 0 < l) : Nonempty (DyadicCZDecomposition f l) := by
  let M := maximalDyadicBoxes (fun z => ‖f z‖ₑ) (ENNReal.ofReal l)
  let U := ⋃ q : M, q.1.box
  have hD : M.PairwiseDisjoint DyadicBoxIndex.box := maximalDyadicBoxes_disjoint _ _
  have hD' : Pairwise (fun q p : M => Disjoint q.1.box p.1.box) := hD.subtype _ _
  have hU : MeasurableSet U := MeasurableSet.iUnion (fun q => q.1.measurableSet_box)
  obtain ⟨g,hgm,hg₀,hg₁⟩ := exists_boxwise_constant_replacement hD hf (fun q => dyadicBoxMean f q.1)
  have hgq (q : M) : (∫⁻ z in q.1.box, ‖g z‖ₑ) ≤ ∫⁻ z in q.1.box, ‖f z‖ₑ := by
    rw [setLIntegral_congr_fun q.1.measurableSet_box (fun z hz => congrArg enorm (hg₁ q z hz)),
      lintegral_const, Measure.restrict_apply_univ]
    exact enorm_dyadicBoxMean_mul_volume_le f q.1
  have hgU : (∫⁻ z in U, ‖g z‖ₑ) ≤ ∫⁻ z in U, ‖f z‖ₑ := by
    simp only [U, lintegral_iUnion (fun q : M => q.1.measurableSet_box) hD']
    exact ENNReal.tsum_le_tsum hgq
  have hgl : (∫⁻ z : Plane, ‖g z‖ₑ) ≤ ∫⁻ z : Plane, ‖f z‖ₑ := by
    rw [← lintegral_add_compl _ hU, ← lintegral_add_compl (fun z : Plane => ‖f z‖ₑ) hU]
    exact add_le_add hgU ((setLIntegral_congr_fun hU.compl (fun z hz => congrArg enorm (hg₀ z hz))).le)
  have hgi : Integrable g :=
    ⟨hgm.aestronglyMeasurable, hgl.trans_lt hfi.hasFiniteIntegral⟩
  refine ⟨⟨M,hD,g,hgm,hgi,?_,hgl,?_,?_,?_⟩⟩
  · filter_upwards [norm_ae_le_off_maximalDyadicBoxes hf hfi hl] with z hz
    by_cases h : z ∈ U
    · obtain ⟨q,hq⟩ := mem_iUnion.mp h
      rw [hg₁ q z hq]
      have hb := (enorm_dyadicBoxMean_mul_volume_le f q.1).trans (maximalDyadicBox_upper q.2)
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)] at hb
      have h' := (ENNReal.mul_le_mul_iff_left q.1.volume_box_ne_zero q.1.volume_box_ne_top).mp hb
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h'
      exact h'
    · rw [hg₀ z h]
      apply (hz ?_).trans (by linarith)
      simpa only [biUnion_eq_iUnion] using h
  · intro z hz
    simp [hg₀ z hz]
  · intro q
    change (∫ z in q.1.box, f z - g z) = 0
    rw [integral_sub hfi.integrableOn hgi.integrableOn]
    have he : (∫ z in q.1.box, g z) = ∫ z in q.1.box, dyadicBoxMean f q.1 :=
      setIntegral_congr_fun q.1.measurableSet_box (hg₁ q)
    have hpos : 0 < volume.real q.1.box := ENNReal.toReal_pos q.1.volume_box_ne_zero q.1.volume_box_ne_top
    have hcancel : (volume q.1.box).toReal * (volume.real q.1.box)⁻¹ = 1 :=
      mul_inv_cancel₀ hpos.ne'
    rw [he, integral_const, Measure.real, Measure.restrict_apply_univ, dyadicBoxMean,
      smul_smul,hcancel,
      one_smul,sub_self]
  · rw [← ENNReal.tsum_mul_left]
    refine (ENNReal.tsum_le_tsum fun q : M => q.2.1.le).trans ?_
    rw [← lintegral_iUnion (fun q : M => q.1.measurableSet_box) hD']
    exact lintegral_mono' Measure.restrict_le_self le_rfl

private theorem planeConvolution_slice_integrable_L1 {K f : Plane → ℂ}
    (hKm : Measurable K) {B : ℝ} (hB : ∀ z, ‖K z‖ ≤ B)
    (hfm : Measurable f) (hfi : Integrable f) (z : Plane) :
    Integrable (fun y => f y * K (z-y)) := by
  apply (hfi.norm.mul_const B).mono'
    (hfm.mul (hKm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun y => (norm_mul ..).trans_le
    (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))

private theorem lintegral_planeConvolution_bad_off_boxes {f : Plane → ℂ}
    (hf : Measurable f) (hfi : Integrable f) {l : ℝ} (D : DyadicCZDecomposition f l)
    {K : Plane → ℂ} (hKm : Measurable K) {B : ℝ} (hB : ∀ z, ‖K z‖ ≤ B)
    {L : ℝ} (hL : 1 ≤ L) (A : ℝ≥0∞)
    (hD : ∀ {d : ℝ}, 0 < d → ∀ {h : Plane}, parabolicSize h ≤ d →
      (∫⁻ z in {z : Plane | L*d < parabolicSize z}, ‖K (z-h)-K z‖ₑ) ≤ A) :
    let V := ⋃ q : D.boxes, parabolicBox q.1.corner ((L+1)*q.1.width)
    (∫⁻ z in Vᶜ, ‖planeConvolution K (f-D.good) z‖ₑ) ≤
      (2*A) * ∫⁻ z : Plane, ‖f z‖ₑ := by
  let V := ⋃ q : D.boxes, parabolicBox q.1.corner ((L+1)*q.1.width)
  let U := ⋃ q : D.boxes, q.1.box
  let b := f-D.good
  have hbm : Measurable b := hf.sub D.good_measurable
  have hbi : Integrable b := hfi.sub D.good_integrable
  have hD' : Pairwise (fun q p : D.boxes => Disjoint q.1.box p.1.box) := D.disjoint.subtype _ _
  let J (q : D.boxes) (z : Plane) := ∫ y in q.1.box, b y * K (z-y)
  have hJmeas (q : D.boxes) : Measurable (J q) :=
    measurable_weightedTranslate (m := volume.restrict q.1.box) hbm measurable_id hKm
  have hJsum (z : Plane) : planeConvolution K b z = ∑' q : D.boxes, J q z := by
    unfold planeConvolution
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun y hy => by
      change (f-D.good) y * K (z-y) = 0
      rw [D.bad_support y hy,zero_mul])]
    exact integral_iUnion (fun q : D.boxes => q.1.measurableSet_box) hD'
      (planeConvolution_slice_integrable_L1 hKm hB hbm hbi z).integrableOn
  have hJ (q : D.boxes) : (∫⁻ z in Vᶜ, ‖J q z‖ₑ) ≤
      A * ∫⁻ y in q.1.box, ‖b y‖ₑ := by
    let c := q.1.corner
    let d := q.1.width
    let W := {z : Plane | L*d < parabolicSize z}
    let F (z y : Plane) := ‖b y‖ₑ * ‖K (z-y)-K (z-c)‖ₑ
    have hF : Measurable (Function.uncurry F) := by
      have ht : Measurable (fun p : Plane × Plane => K (p.1-p.2)) :=
        hKm.comp (measurable_fst.sub measurable_snd)
      have hu : Measurable (fun p : Plane × Plane => K (p.1-c)) :=
        hKm.comp (measurable_fst.sub_const c)
      exact (hbm.comp measurable_snd).enorm.mul (ht.sub hu).enorm
    have hW : MeasurableSet W := measurableSet_lt measurable_const (by unfold parabolicSize; fun_prop)
    have hsub : Vᶜ ⊆ (fun z => z-c) ⁻¹' W := by
      intro z hz
      change L*d < parabolicSize (z-c)
      by_contra! hn
      have hd : 0 < d := q.1.width_pos
      have hL₀ := zero_le_one.trans hL
      obtain ⟨h₁,h₂⟩ := (parabolicSize_le_iff (mul_nonneg hL₀ hd.le)).mp hn
      have hd' : L*d < (L+1)*d := by nlinarith
      have hd₂ : (L*d)^2 < ((L+1)*d)^2 := pow_lt_pow_left₀ hd' (mul_nonneg hL₀ hd.le) (by norm_num)
      exact hz (mem_iUnion.mpr ⟨q,mem_parabolicBox_iff.mpr ⟨h₁.trans_lt hd',h₂.trans_lt hd₂⟩⟩)
    have hpt (z : Plane) : ‖J q z‖ₑ ≤ ∫⁻ y in q.1.box, F z y := by
      have he : J q z = ∫ y in q.1.box, b y * (K (z-y)-K (z-c)) := by
        simp_rw [mul_sub]
        rw [integral_sub (planeConvolution_slice_integrable_L1 hKm hB hbm hbi z).integrableOn
          (hbi.mul_const _).integrableOn, integral_mul_const, D.bad_cancels q, zero_mul, sub_zero]
      rw [he]
      refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
      apply lintegral_congr
      intro y
      change ‖b y * (K (z-y)-K (z-c))‖ₑ = _
      rw [← ofReal_norm, norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]
      simp only [F,ofReal_norm]
    calc
      _ ≤ ∫⁻ z in Vᶜ, ∫⁻ y in q.1.box, F z y := lintegral_mono hpt
      _ = ∫⁻ y in q.1.box, ∫⁻ z in Vᶜ, F z y := lintegral_lintegral_swap (f := F) hF.aemeasurable
      _ ≤ ∫⁻ y in q.1.box, A * ‖b y‖ₑ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem q.1.measurableSet_box] with y hy
        let h := y-c
        have hshift : parabolicSize h ≤ d :=
          (parabolicSize_le_iff q.1.width_pos.le).2 (q.1.coordinate_dist_le hy q.1.corner_mem_box)
        let G (x : Plane) := ‖K (x-h)-K x‖ₑ
        have hG : Measurable G := ((hKm.comp (measurable_id.sub_const h)).sub hKm).enorm
        have he (z : Plane) : F z y = ‖b y‖ₑ * G (z-c) := by
          dsimp [F,G,h]
          rw [show z-c-(y-c) = z-y by abel]
        simp_rw [he]
        have hm : Measurable (fun z : Plane => G (z-c)) :=
          hG.comp (measurable_id.sub_const c)
        rw [lintegral_const_mul _ hm]
        change ‖b y‖ₑ * (∫⁻ z in Vᶜ, G (z-c)) ≤ A*‖b y‖ₑ
        rw [mul_comm A]
        exact mul_le_mul_right ((setLIntegral_sub_const_le hG c hW hsub).trans
          (hD q.1.width_pos hshift)) _
      _ = _ := lintegral_const_mul _ hbm.enorm
  have hb₁ : (∫⁻ z : Plane, ‖b z‖ₑ) ≤ 2*(∫⁻ z : Plane, ‖f z‖ₑ) := by
    rw [two_mul, ← lintegral_add_left hf.enorm]
    apply (lintegral_mono (g := fun z => ‖f z‖ₑ + ‖D.good z‖ₑ) fun _ => enorm_sub_le).trans
    rw [lintegral_add_left hf.enorm, lintegral_add_left hf.enorm]
    exact add_le_add_right D.good_l1 _
  change (∫⁻ z in Vᶜ, ‖planeConvolution K b z‖ₑ) ≤ _
  calc
    _ ≤ ∫⁻ z in Vᶜ, ∑' q : D.boxes, ‖J q z‖ₑ := by
      apply lintegral_mono
      intro z
      exact (congrArg enorm (hJsum z)).le.trans enorm_tsum_le_tsum_enorm
    _ = ∑' q : D.boxes, ∫⁻ z in Vᶜ, ‖J q z‖ₑ := lintegral_tsum fun q => (hJmeas q).enorm.aemeasurable
    _ ≤ ∑' q : D.boxes, A * ∫⁻ y in q.1.box, ‖b y‖ₑ := ENNReal.tsum_le_tsum hJ
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left, ← lintegral_iUnion (fun q : D.boxes => q.1.measurableSet_box) hD']
      calc
        _ ≤ A*(∫⁻ z : Plane, ‖b z‖ₑ) :=
          mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _
        _ ≤ A*(2*(∫⁻ z : Plane, ‖f z‖ₑ)) := mul_le_mul_right hb₁ _
        _ = _ := by ac_rfl

private theorem volume_dyadicCZ_enlargement_le {f : Plane → ℂ} {l L : ℝ} (hl : 0 < l)
    (hL : 1 ≤ L) (D : DyadicCZDecomposition f l) :
    volume (⋃ q : D.boxes, parabolicBox q.1.corner ((L+1)*q.1.width)) ≤
      ENNReal.ofReal (4*(L+1)^3) * ((∫⁻ z : Plane, ‖f z‖ₑ) / ENNReal.ofReal l) := by
  refine (measure_iUnion_le _).trans ?_
  have he (q : D.boxes) : volume (parabolicBox q.1.corner ((L+1)*q.1.width)) =
      ENNReal.ofReal (4*(L+1)^3) * volume q.1.box := by
    rw [volume_parabolicBox _ (mul_nonneg (by linarith) q.1.width_pos.le),q.1.volume_box,
      ← ENNReal.ofReal_mul (by positivity [(show 0 ≤ L+1 by linarith)])]
    congr 1
    ring
  simp_rw [he, ENNReal.tsum_mul_left]
  apply mul_le_mul_right
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hl))
    (Or.inl ENNReal.ofReal_ne_top)).2
  rw [mul_comm]
  exact D.mass_bound

private theorem eLpNorm_two_sq {g : Plane → ℂ} (hg : AEStronglyMeasurable g volume) :
    (eLpNorm g 2 volume)^2 = ∫⁻ z : Plane, ‖g z‖ₑ^2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hg,
    show (2:ℝ≥0∞).toReal = 2 by norm_num]
  simp_rw [← ENNReal.rpow_natCast, Nat.cast_ofNat]
  rw [← ENNReal.rpow_mul,show (1:ℝ)/2*2=1 by norm_num, ENNReal.rpow_one]

private theorem measure_norm_gt_le {g : Plane → ℂ} {m : Measure Plane}
    (hg : Measurable g) {s : ℝ} (hs : 0 < s) :
    m {z | ENNReal.ofReal s < ‖g z‖ₑ} ≤ (∫⁻ z, ‖g z‖ₑ ∂m) / ENNReal.ofReal s := by
  have hsub : {z | ENNReal.ofReal s < ‖g z‖ₑ} ⊆ {z | ENNReal.ofReal s ≤ ‖g z‖ₑ} :=
    fun z hz => (show ENNReal.ofReal s < ‖g z‖ₑ from hz).le
  refine (measure_mono hsub).trans ?_
  exact meas_ge_le_lintegral_div hg.enorm.aemeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hs) ENNReal.ofReal_ne_top

private theorem measure_norm_gt_le_sq {g : Plane → ℂ} {m : Measure Plane}
    (hg : Measurable g) {s : ℝ} (hs : 0 < s) :
    m {z | ENNReal.ofReal s < ‖g z‖ₑ} ≤ (∫⁻ z, ‖g z‖ₑ ^ 2 ∂m) / (ENNReal.ofReal s)^2 := by
  have hs₀ : ENNReal.ofReal s ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hs
  have hsub : {z | ENNReal.ofReal s < ‖g z‖ₑ} ⊆ {z | (ENNReal.ofReal s)^2 ≤ ‖g z‖ₑ^2} := by
    intro z hz
    exact pow_le_pow_left' (show ENNReal.ofReal s ≤ ‖g z‖ₑ from (show ENNReal.ofReal s < ‖g z‖ₑ from hz).le) 2
  refine (measure_mono hsub).trans ?_
  exact meas_ge_le_lintegral_div (hg.enorm.pow_const _).aemeasurable
    (pow_ne_zero _ hs₀) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

/-- Calderón–Zygmund weak type from an (L^2) bound and a uniform
spatial difference estimate (bp:base:signed). -/
theorem planeConvolution_weak_one_of_difference {K : Plane → ℂ} (hKm : Measurable K)
    {B : ℝ} (hB : ∀ z, ‖K z‖ ≤ B) {L : ℝ} (hL : 1 ≤ L) (B₂ A : ℝ≥0∞)
    (h₂ : ∀ {g : Plane → ℂ}, Measurable g → MemLp g 2 volume →
      eLpNorm (planeConvolution K g) 2 volume ≤ B₂*eLpNorm g 2 volume)
    (hD : ∀ {d : ℝ}, 0 < d → ∀ {v : Plane}, parabolicSize v ≤ d →
      (∫⁻ z in {z : Plane | L*d < parabolicSize z}, ‖K (z-v)-K z‖ₑ) ≤ A)
    {f : Plane → ℂ} (hf : Measurable f) (hfi : Integrable f) {l : ℝ} (hl : 0 < l) :
    volume {z | ENNReal.ofReal l < ‖planeConvolution K f z‖ₑ} ≤
      (ENNReal.ofReal (4*(L+1)^3) + 32*B₂^2 + 4*A) *
        ((∫⁻ z : Plane, ‖f z‖ₑ) / ENNReal.ofReal l) := by
  obtain ⟨D⟩ := exists_dyadicCZDecomposition hf hfi hl
  let M := ∫⁻ z : Plane, ‖f z‖ₑ
  let g := D.good
  let b := f-g
  let V := ⋃ q : D.boxes, parabolicBox q.1.corner ((L+1)*q.1.width)
  let G := {z | ENNReal.ofReal (l/2) < ‖planeConvolution K g z‖ₑ}
  let F := {z | ENNReal.ofReal (l/2) < ‖planeConvolution K b z‖ₑ}
  let T := ENNReal.ofReal l
  let H := ENNReal.ofReal (l/2)
  have hH : 0 < l/2 := by positivity
  have hT : T ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hl
  have hb : Measurable b := hf.sub D.good_measurable
  have hbi : Integrable b := hfi.sub D.good_integrable
  have hsplit (z : Plane) : planeConvolution K f z =
      planeConvolution K g z + planeConvolution K b z := by
    unfold planeConvolution
    rw [← integral_add (planeConvolution_slice_integrable_L1 hKm hB D.good_measurable D.good_integrable z)
      (planeConvolution_slice_integrable_L1 hKm hB hb hbi z)]
    apply integral_congr_ae
    filter_upwards with y
    change f y * K (z-y) = g y * K (z-y) + (f y-g y)*K (z-y)
    ring
  have hsub : {z | ENNReal.ofReal l < ‖planeConvolution K f z‖ₑ} ⊆ V ∪ (G ∪ (Vᶜ ∩ F)) := by
    intro z hz
    by_cases hVz : z ∈ V
    · exact Or.inl hVz
    by_cases hGz : z ∈ G
    · exact Or.inr (Or.inl hGz)
    refine Or.inr (Or.inr ⟨hVz,?_⟩)
    by_contra hFz
    have hGz' : ‖planeConvolution K g z‖ₑ ≤ H := le_of_not_gt hGz
    have hFz' : ‖planeConvolution K b z‖ₑ ≤ H := le_of_not_gt hFz
    have hh : H+H = T := by
      dsimp [H,T]
      rw [← ENNReal.ofReal_add hH.le hH.le]
      congr 1
      ring
    change T < ‖planeConvolution K f z‖ₑ at hz
    rw [hsplit] at hz
    exact hz.not_ge ((enorm_add_le _ _).trans ((add_le_add hGz' hFz').trans_eq hh))
  have hgq : (∫⁻ z : Plane, ‖g z‖ₑ^2) ≤ ENNReal.ofReal (8*l)*M := by
    rw [← lintegral_const_mul _ hf.enorm]
    have hle : (∫⁻ z : Plane, ‖g z‖ₑ^2) ≤ ∫⁻ z : Plane, ENNReal.ofReal (8*l) * ‖g z‖ₑ := by
      apply lintegral_mono_ae
      filter_upwards [D.good_bound] with z hz
      simp only [pow_two]
      apply mul_le_mul_left
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hz
    exact hle.trans (by
      rw [lintegral_const_mul _ D.good_measurable.enorm, lintegral_const_mul _ hf.enorm]
      exact mul_le_mul_right D.good_l1 _)
  have hg₂ : MemLp g 2 volume := by
    show eLpNorm g 2 volume < ⊤
    have hfi' : M < ⊤ := hfi.hasFiniteIntegral
    have hmem := hgq.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfi')
    by_contra! hg
    have hh : eLpNorm g 2 volume = ⊤ := top_le_iff.mp hg
    rw [← eLpNorm_two_sq D.good_measurable.aestronglyMeasurable,hh] at hmem
    simp at hmem
  have hGood : volume G ≤ 32*B₂^2*(M/T) := by
    have hTG := planeConvolution_measurable hKm D.good_measurable
    have hgood₂ := pow_le_pow_left' (h₂ D.good_measurable hg₂) 2
    rw [mul_pow,eLpNorm_two_sq hTG.aestronglyMeasurable,
      eLpNorm_two_sq D.good_measurable.aestronglyMeasurable] at hgood₂
    have hrat : ENNReal.ofReal (8*l) / H^2 = (32:ℝ≥0∞)/T := by
      dsimp [H,T]
      rw [← ENNReal.ofReal_pow hH.le, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_div_of_pos (pow_pos hH 2), ← ENNReal.ofReal_div_of_pos hl]
      congr 1
      field_simp
      ring
    calc
      _ ≤ (∫⁻ z : Plane, ‖planeConvolution K g z‖ₑ^2) / H^2 := measure_norm_gt_le_sq hTG hH
      _ ≤ (B₂^2*(ENNReal.ofReal (8*l)*M)) / H^2 := by
        unfold H
        gcongr
        exact hgood₂.trans (mul_le_mul_right hgq _)
      _ = (ENNReal.ofReal (8*l)/H^2)*(B₂^2*M) := by
        simp only [ENNReal.div_eq_inv_mul]
        ac_rfl
      _ = _ := by rw [hrat]; simp only [ENNReal.div_eq_inv_mul]; ac_rfl
  have hBad : volume (Vᶜ ∩ F) ≤ 4*A*(M/T) := by
    have hTF := planeConvolution_measurable hKm hb
    have hF : MeasurableSet F := measurableSet_lt measurable_const hTF.enorm
    have hTail := lintegral_planeConvolution_bad_off_boxes hf hfi D hKm hB hL A hD
    have hinv : H⁻¹ = 2*T⁻¹ := by
      dsimp [H,T]
      rw [← ENNReal.ofReal_inv_of_pos hH, ← ENNReal.ofReal_inv_of_pos hl,
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      field_simp
    calc
      _ = (volume.restrict Vᶜ) F := by rw [Measure.restrict_apply hF,inter_comm]
      _ ≤ (∫⁻ z in Vᶜ, ‖planeConvolution K b z‖ₑ) / H := measure_norm_gt_le hTF hH
      _ ≤ ((2*A)*M)/H := by
        apply ENNReal.div_le_div_right
        exact hTail
      _ = _ := by
        simp only [ENNReal.div_eq_inv_mul, hinv]
        have he : (2:ℝ≥0∞)*2=4 := by norm_num
        rw [← he]
        ac_rfl
  refine (measure_mono (μ := (volume : Measure Plane)) hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (volume_dyadicCZ_enlargement_le hl hL D)
    ((measure_union_le _ _).trans (add_le_add hGood hBad))).trans_eq ?_
  change _ = (ENNReal.ofReal (4*(L+1)^3) + 32*B₂^2 + 4*A) * (M/T)
  rw [add_assoc, add_mul, add_mul]

/-- Extended output magnitude used for interpolation on all measurable
inputs. Its value agrees with the convolution magnitude whenever the
corresponding Bochner slice is integrable. -/
noncomputable def planeConvolutionMagnitude (K f : Plane → ℂ) (z : Plane) : ℝ≥0∞ :=
  if (∫⁻ y : Plane, ‖f y * K (z-y)‖ₑ) < ⊤ then ‖planeConvolution K f z‖ₑ else ⊤

private theorem planeConvolutionMagnitude_eq {K f : Plane → ℂ} {z : Plane}
    (hi : Integrable (fun y => f y * K (z-y))) :
    planeConvolutionMagnitude K f z = ‖planeConvolution K f z‖ₑ := by
  rw [planeConvolutionMagnitude, ite_eq_left
    (show (∫⁻ y : Plane, ‖f y * K (z-y)‖ₑ) < ⊤ from hi.hasFiniteIntegral)]

private theorem measurable_planeConvolutionMagnitude {K f : Plane → ℂ}
    (hK : Measurable K) (hf : Measurable f) :
    Measurable (planeConvolutionMagnitude K f) := by
  have hF : Measurable (fun p : Plane × Plane => ‖f p.2 * K (p.1-p.2)‖ₑ) :=
    ((hf.comp measurable_snd).mul (hK.comp (measurable_fst.sub measurable_snd))).enorm
  exact Measurable.ite (measurableSet_lt (hF.lintegral_prod_right' (ν := volume)) measurable_const)
    (planeConvolution_measurable hK hf).enorm measurable_const

private theorem planeConvolutionMagnitude_add_le {K f g : Plane → ℂ}
    (hK : Measurable K) (hf : Measurable f) (hg : Measurable g) (z : Plane) :
    planeConvolutionMagnitude K (f+g) z ≤
      planeConvolutionMagnitude K f z + planeConvolutionMagnitude K g z := by
  by_cases hfi : (∫⁻ y : Plane, ‖f y * K (z-y)‖ₑ) < ⊤
  · by_cases hgi : (∫⁻ y : Plane, ‖g y * K (z-y)‖ₑ) < ⊤
    · have hm : Measurable (fun y : Plane => K (z-y)) := hK.comp (measurable_const.sub measurable_id)
      have hF : Integrable (fun y => f y * K (z-y)) := ⟨(hf.mul hm).aestronglyMeasurable,hfi⟩
      have hG : Integrable (fun y => g y * K (z-y)) := ⟨(hg.mul hm).aestronglyMeasurable,hgi⟩
      have hFG : Integrable (fun y => (f+g) y * K (z-y)) := by
        have he : (fun y => (f+g) y * K (z-y)) =
            (fun y => f y * K (z-y)) + (fun y => g y * K (z-y)) := by
          funext y
          simp only [Pi.add_apply,add_mul]
        rw [he]
        exact hF.add hG
      rw [planeConvolutionMagnitude_eq hF,planeConvolutionMagnitude_eq hG,
        planeConvolutionMagnitude_eq hFG]
      simp only [planeConvolution,Pi.add_apply,add_mul]
      rw [integral_add hF hG]
      exact enorm_add_le _ _
    · rw [show planeConvolutionMagnitude K g z = ⊤ from ite_eq_right hgi, add_top]
      exact le_top
  · rw [show planeConvolutionMagnitude K f z = ⊤ from ite_eq_right hfi, top_add]
    exact le_top

private theorem weakLpBound_planeConvolutionMagnitude_one {K : Plane → ℂ}
    (hK : Measurable K) {B : ℝ} (hB : ∀ z, ‖K z‖ ≤ B) {A : ℝ} (hA : 0 < A)
    (hweak : ∀ {f : Plane → ℂ}, Measurable f → Integrable f → ∀ {t : ℝ}, 0 < t →
      volume {z | ENNReal.ofReal t < ‖planeConvolution K f z‖ₑ} ≤
        ENNReal.ofReal (A/t) * ∫⁻ z : Plane, ‖f z‖ₑ) :
    WeakLpBound volume volume (planeConvolutionMagnitude K) 1 A := by
  intro f hf t ht
  simp only [Real.rpow_one,ENNReal.rpow_one]
  by_cases hfi : (∫⁻ z : Plane, ‖f z‖ₑ) < ⊤
  · have hI : Integrable f := ⟨hf.aestronglyMeasurable,hfi⟩
    have he (z : Plane) := planeConvolutionMagnitude_eq
      (planeConvolution_slice_integrable_L1 hK hB hf hI z)
    simp_rw [he]
    exact hweak hf hI ht
  · rw [top_le_iff.mp (le_of_not_gt hfi),
      ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (div_pos hA ht))]
    exact le_top

private theorem weakLpBound_planeConvolutionMagnitude_two {K : Plane → ℂ}
    (hKm : Measurable K) (hKi : Integrable K) {B : ℝ} (hB : ∀ z, ‖K z‖ ≤ B)
    {A : ℝ} (hA : 0 < A)
    (h₂ : ∀ {f : Plane → ℂ}, Measurable f → MemLp f 2 volume →
      eLpNorm (planeConvolution K f) 2 volume ≤ ENNReal.ofReal A * eLpNorm f 2 volume) :
    WeakLpBound volume volume (planeConvolutionMagnitude K) 2 A := by
  intro f hf t ht
  simp only [Real.rpow_ofNat,ENNReal.rpow_ofNat]
  by_cases hfi : (∫⁻ z : Plane, ‖f z‖ₑ^2) < ⊤
  · have hnorm := eLpNorm_two_sq hf.aestronglyMeasurable
    have hM : MemLp f 2 volume := by
      show eLpNorm f 2 volume < ⊤
      by_contra! hh
      rw [← hnorm,top_le_iff.mp hh] at hfi
      simp at hfi
    have he (z : Plane) := planeConvolutionMagnitude_eq
      (planeConvolution_slice_integrable_Lp hKi hB Real.HolderConjugate.two_two (by simpa using hM) z)
    simp_rw [he]
    have hm := planeConvolution_measurable hKm hf
    have hpow := pow_le_pow_left' (h₂ hf hM) 2
    rw [mul_pow,eLpNorm_two_sq hm.aestronglyMeasurable,hnorm] at hpow
    refine (measure_norm_gt_le_sq hm ht).trans
      ((ENNReal.div_le_div_right hpow ((ENNReal.ofReal t)^2)).trans_eq ?_)
    rw [ENNReal.ofReal_pow (div_nonneg hA.le ht.le), ENNReal.ofReal_div_of_pos ht]
    simp only [ENNReal.div_eq_inv_mul,mul_pow,ENNReal.inv_pow]
    ac_rfl
  · rw [top_le_iff.mp (le_of_not_gt hfi), ENNReal.mul_top
      (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos (div_pos hA ht) 2))]
    exact le_top

private theorem planeConvolution_eLpNorm_lt_two {K : Plane → ℂ}
    (hKm : Measurable K) (hKi : Integrable K) {B : ℝ} (hB : ∀ z, ‖K z‖ ≤ B)
    {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hweak : ∀ {f : Plane → ℂ}, Measurable f → Integrable f → ∀ {t : ℝ}, 0 < t →
      volume {z | ENNReal.ofReal t < ‖planeConvolution K f z‖ₑ} ≤
        ENNReal.ofReal (A₁/t) * ∫⁻ z : Plane, ‖f z‖ₑ)
    (h₂ : ∀ {f : Plane → ℂ}, Measurable f → MemLp f 2 volume →
      eLpNorm (planeConvolution K f) 2 volume ≤ ENNReal.ofReal A₂ * eLpNorm f 2 volume)
    {p : ℝ} (hp : 1 < p) (hp₂ : p < 2) {f : Plane → ℂ} (hf : Measurable f)
    (hfLp : MemLp f (ENNReal.ofReal p) volume) :
    let θ := 2*(p-1)/p
    eLpNorm (planeConvolution K f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (weakInterpolationConstant 1 p 2 * (A₁^(1-θ)*A₂^θ)) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  let θ := 2*(p-1)/p
  have hθ : 1/p=(1-θ)/1+θ/2 := by
    dsimp [θ]
    field_simp [ne_of_gt (zero_lt_one.trans hp)]
    ring
  have hb := weakInterpolationConstants volume volume (planeConvolutionMagnitude K)
    (fun _ hf => measurable_planeConvolutionMagnitude hKm hf)
    (fun f g hf hg => planeConvolutionMagnitude_add_le hKm hf hg) le_rfl hp hp₂ hθ hA₁ hA₂
    (weakLpBound_planeConvolutionMagnitude_one hKm hB hA₁ hweak)
    (weakLpBound_planeConvolutionMagnitude_two hKm hKi hB hA₂ h₂) hf
  have he : planeConvolutionMagnitude K f = fun z => ‖planeConvolution K f z‖ₑ := by
    funext z
    exact planeConvolutionMagnitude_eq
      (planeConvolution_slice_integrable_Lp hKi hB (Real.HolderConjugate.conjExponent hp) hfLp z)
  have hm := planeConvolution_measurable hKm hf
  have hpn : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (zero_lt_one.trans hp)
  rw [he,eLpNorm_eq_lintegral_rpow_enorm_toReal hpn ENNReal.ofReal_ne_top
    hm.enorm.aestronglyMeasurable] at hb
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpn ENNReal.ofReal_ne_top hm.aestronglyMeasurable]
  exact hb

/-- The conjugate-reflected kernel for the convolution adjoint. -/
def reflectedPlaneKernel (K : Plane → ℂ) (z : Plane) : ℂ := star (K (-z))

private theorem reflectedPlaneKernel_measurable {K : Plane → ℂ} (hK : Measurable K) :
    Measurable (reflectedPlaneKernel K) :=
  Complex.continuous_conj.measurable.comp (hK.comp measurable_neg)

private theorem measurePreserving_plane_neg : MeasurePreserving (Neg.neg : Plane → Plane)
    (volume : Measure Plane) volume := by
  simpa only [zero_sub] using (volume : Measure Plane).measurePreserving_sub_left (0 : Plane)

private theorem reflectedPlaneKernel_integrable {K : Plane → ℂ} (hK : Integrable K) :
    Integrable (reflectedPlaneKernel K) := by
  have hi := measurePreserving_plane_neg.integrable_comp_of_integrable hK
  refine hi.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hi.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z => ?_)
  simp [reflectedPlaneKernel,Function.comp_apply]

private theorem planeFourier_reflectedPlaneKernel (K : Plane → ℂ) (ξ : Plane) :
    planeFourier (reflectedPlaneKernel K) ξ = star (planeFourier K ξ) := by
  unfold planeFourier
  rw [← measurePreserving_plane_neg.integral_comp (Homeomorph.neg Plane).toMeasurableEquiv.measurableEmbedding]
  change (∫ z : Plane, star (K (- -z)) * quadraticCharacter (-planePairing ξ (-z))) =
    starRingEnd ℂ (∫ z : Plane, K z * quadraticCharacter (-planePairing ξ z))
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  rw [neg_neg,map_mul]
  congr 1
  unfold quadraticCharacter planePairing
  rw [← Complex.exp_conj]
  push_cast
  simp only [map_mul, map_add, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Prod.fst_neg, Prod.snd_neg, Complex.ofReal_neg]
  ring

private theorem planeConvolution_adjoint_of_bounded_test {K f g : Plane → ℂ}
    (hKi : Integrable K) (hf : Integrable f) (hgm : Measurable g) {B : ℝ}
    (hB : ∀ z, ‖g z‖ ≤ B) :
    (∫ z : Plane, planeConvolution K f z * star (g z)) =
      ∫ y : Plane, f y * star (planeConvolution (reflectedPlaneKernel K) g y) := by
  let J (p : Plane × Plane) := f p.1 * K (p.2-p.1)
  let F (p : Plane × Plane) := J p * star (g p.2)
  have hJ : Integrable J (volume.prod volume) := integrable_weightedTranslate_joint hf measurable_id hKi
  have hF : Integrable F (volume.prod volume) := by
    refine (hJ.norm.mul_const B).mono'
      (hJ.aestronglyMeasurable.mul
        ((Complex.continuous_conj.measurable.comp hgm).comp measurable_snd).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => ?_)
    change ‖J p * star (g p.2)‖ ≤ _
    rw [norm_mul,norm_star]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  calc
    _ = ∫ z : Plane, ∫ y : Plane, F (y,z) := by
      simp only [planeConvolution,F,J,integral_mul_const]
    _ = ∫ y : Plane, ∫ z : Plane, F (y,z) := by
      rw [← integral_prod_symm _ hF,integral_prod _ hF]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      change (∫ z : Plane, f y * K (z-y) * star (g z)) =
        f y * starRingEnd ℂ (∫ z : Plane, g z * star (K (-(y-z))))
      rw [← integral_conj, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      simp [neg_sub,mul_comm,mul_assoc]

private theorem enorm_integral_mul_star_le_of_holder {f g : Plane → ℂ}
    (hf : Measurable f) (hg : Measurable g) {p q : ℝ} (hpq : p.HolderConjugate q) :
    ‖∫ z : Plane, f z * star (g z)‖ₑ ≤
      eLpNorm f (ENNReal.ofReal p) volume * eLpNorm g (ENNReal.ofReal q) volume := by
  calc
    _ ≤ ∫⁻ z : Plane, ‖f z * star (g z)‖ₑ := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ z : Plane, ‖f z‖ₑ * ‖g z‖ₑ := by
      apply lintegral_congr
      intro z
      rw [← ofReal_norm,norm_mul,norm_star, ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm,ofReal_norm]
    _ ≤ ((∫⁻ z : Plane, ‖f z‖ₑ^p)^(1/p)) * ((∫⁻ z : Plane, ‖g z‖ₑ^q)^(1/q)) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq hf.enorm.aemeasurable hg.enorm.aemeasurable
    _ = _ := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hpq.pos)
        ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hpq.symm.pos)
        ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
        ENNReal.toReal_ofReal hpq.pos.le, ENNReal.toReal_ofReal hpq.symm.pos.le]

private theorem planeConvolution_eLpNorm_of_adjoint {K : Plane → ℂ}
    (hKm : Measurable K) (hKi : Integrable K) {B : ℝ} (hB : ∀ z, ‖K z‖ ≤ B)
    {p q : ℝ} (hp : 2 < p) (hpq : p.HolderConjugate q) {A : ℝ≥0∞}
    (hA : ∀ {g : Plane → ℂ}, Measurable g → MemLp g (ENNReal.ofReal q) volume →
      eLpNorm (planeConvolution (reflectedPlaneKernel K) g) (ENNReal.ofReal q) volume ≤
        A*eLpNorm g (ENNReal.ofReal q) volume)
    {f : Plane → ℂ} (hf : Measurable f) (hfLp : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (planeConvolution K f) (ENNReal.ofReal p) volume ≤ A*eLpNorm f (ENNReal.ofReal p) volume := by
  apply planeConvolution_eLpNorm_extend hKm hKi hB hpq _ hf hfLp
  intro f hf hfi hfLp
  let u := planeConvolution K f
  let g (z : Plane) := ‖u z‖^(p-2) • u z
  let I := ∫⁻ z : Plane, ‖u z‖ₑ ^ p
  let R := ENNReal.ofReal p
  let Q := ENNReal.ofReal q
  have hR : R ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hpq.pos
  have hQ : Q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hpq.symm.pos
  have hum : Measurable u := planeConvolution_measurable hKm hf
  have hgm : Measurable g := (hum.norm.pow_const _).smul hum
  have huI : Integrable u := planeConvolution_integrable hKi hfi
  let M := B * ∫ y : Plane, ‖f y‖
  have hM (z : Plane) : ‖u z‖ ≤ M := norm_planeConvolution_bound hfi hB z
  have hM₀ := (norm_nonneg (u 0)).trans (hM 0)
  have huLp : MemLp u R volume := memLp_of_integrable_bounded huI hM hpq.lt.le
  have hup : Integrable (fun z : Plane => ‖u z‖^p) := by
    simpa only [R,ENNReal.toReal_ofReal hpq.pos.le] using
      huLp.integrable_norm_rpow hR ENNReal.ofReal_ne_top
  have hIf : I ≠ ⊤ := by
    have hh := hup.lintegral_lt_top.ne
    simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _ ) hpq.pos.le, ofReal_norm] at hh
    exact hh
  have hgn (z : Plane) : ‖g z‖ = ‖u z‖^(p-1) := by
    unfold g
    rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    nth_rw 2 [← Real.rpow_one ‖u z‖]
    rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (sub_nonneg.mpr hp.le) (by norm_num),
      show p-2+1=p-1 by ring]
  have hgb (z : Plane) : ‖g z‖ ≤ M^(p-1) := by
    rw [hgn]
    exact Real.rpow_le_rpow (norm_nonneg _) (hM z) (sub_nonneg.mpr hpq.lt.le)
  have hgp : eLpNorm g Q volume = I^(1/q) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hQ ENNReal.ofReal_ne_top hgm.aestronglyMeasurable,
      show Q.toReal=q from ENNReal.toReal_ofReal hpq.symm.pos.le]
    congr 1
    apply lintegral_congr
    intro z
    rw [← ofReal_norm,hgn,← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (sub_nonneg.mpr hpq.lt.le),
      ofReal_norm,← ENNReal.rpow_mul,hpq.sub_one_mul_conj]
  have hGLp : MemLp g Q volume := by
    show eLpNorm g Q volume < ⊤
    rw [hgp]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hpq.symm.pos.le) hIf
  have hpair : ‖∫ z : Plane, u z * star (g z)‖ₑ = I := by
    have he (z : Plane) : u z * star (g z) = ((‖u z‖ ^ p : ℝ) : ℂ) := by
      let a := u z
      simp only [g,Complex.real_smul,star_mul,Complex.star_def,Complex.conj_ofReal]
      change a * (star a * (↑(‖a‖^(p-2)) : ℂ)) = _
      rw [← mul_assoc, show a * star a = ((‖a‖^2 : ℝ) : ℂ) by
          push_cast
          exact Complex.mul_conj' a,
        ← Complex.ofReal_mul, ← Real.rpow_natCast ‖a‖ 2, ← Real.rpow_add_of_nonneg (norm_nonneg _)
          (by norm_num) (sub_nonneg.mpr hp.le), show ((2:ℕ):ℝ)+(p-2)=p by push_cast; ring]
    simp_rw [he,integral_complex_ofReal]
    rw [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _),
      ofReal_integral_eq_lintegral_ofReal hup (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
    simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpq.pos.le,ofReal_norm]
    rfl
  have h := enorm_integral_mul_star_le_of_holder hf
    (planeConvolution_measurable (reflectedPlaneKernel_measurable hKm) hgm) hpq
  rw [← planeConvolution_adjoint_of_bounded_test hKi hfi hgm hgb, hpair] at h
  have hup' : eLpNorm u R volume = I^(1/p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hR ENNReal.ofReal_ne_top hum.aestronglyMeasurable,
      show R.toReal=p from ENNReal.toReal_ofReal hpq.pos.le]
  rw [hup']
  by_cases hI : I = 0
  · rw [hI, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpq.pos)]
    exact zero_le
  have hfactor : I^(1/p)*I^(1/q)=I := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (one_div_nonneg.mpr hpq.pos.le) (one_div_nonneg.mpr hpq.symm.pos.le),
      one_div,one_div,hpq.inv_add_inv_eq_one,ENNReal.rpow_one]
  have hr : 0 < I^(1/q) := ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI) hIf
  have hrt : I^(1/q) < ⊤ := ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hpq.symm.pos.le) hIf
  apply (ENNReal.mul_le_mul_iff_left hr.ne' hrt.ne).mp
  rw [hfactor]
  refine h.trans ?_
  have ht := hA hgm hGLp
  rw [hgp] at ht
  exact (mul_le_mul_right ht _).trans_eq (by ac_rfl)

theorem relativeBandDecay_pos_le_one (j : ℤ) :
    0 < relativeBandDecay j ∧ relativeBandDecay j ≤ 1 := by
  unfold relativeBandDecay
  have hpos : 0 < (2:ℝ)^j := by positivity
  split
  · rename_i h
    exact ⟨hpos,by simpa using zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) h⟩
  · rename_i h
    have hj : (1:ℝ) ≤ (2:ℝ)^j := by
      simpa using zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 0 ≤ j by omega)
    have hsq := Real.sqrt_le_sqrt hj
    rw [Real.sqrt_one] at hsq
    exact ⟨by positivity,inv_le_one_of_one_le₀ hsq⟩

private theorem relativeBandDecay_pow_le (j : ℤ) {θ : ℝ} (hθ : 0 ≤ θ) :
    relativeBandDecay j ^ θ ≤ (2:ℝ)^(-(θ/2)*(j.natAbs:ℝ)) := by
  unfold relativeBandDecay
  rw [Nat.cast_natAbs,Int.cast_abs]
  by_cases hj : j ≤ 0
  · rw [ite_eq_left hj, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      abs_of_nonpos (by exact_mod_cast hj)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    have hneg : (j:ℝ) ≤ 0 := by exact_mod_cast hj
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hθ hneg]
  · have hj' : (0:ℝ) ≤ (j:ℝ) := by exact_mod_cast (show 0 ≤ j by omega)
    rw [ite_eq_right hj, abs_of_nonneg hj', Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity),
      ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      show (j:ℝ)*(-(1/2))*θ = -(θ/2)*(j:ℝ) by ring]

private theorem relativeBandSignedLp_lt_two_both (μ : AnnulusMeasure) {p : ℝ}
    (hp : 1 < p) (hp₂ : p < 2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (j : ℤ) (I : Finset ℤ) (ε : ℤ → ℂ), (∀ i ∈ I, ‖ε i‖ ≤ 1) →
      ∀ {f : Plane → ℂ}, Measurable f → MemLp f (ENNReal.ofReal p) volume →
      let K := relativeBandSignedKernel μ j I ε
      let A := ENNReal.ofReal (C*(1+(j.natAbs:ℝ))*(2:ℝ)^(-c*(j.natAbs:ℝ))) *
        eLpNorm f (ENNReal.ofReal p) volume
      eLpNorm (planeConvolution K f) (ENNReal.ofReal p) volume ≤ A ∧
        eLpNorm (planeConvolution (reflectedPlaneKernel K) f) (ENNReal.ofReal p) volume ≤ A := by
  obtain ⟨C₂,hC₂,hFourier⟩ := relativeBandSignedKernel_fourier_bound μ
  obtain ⟨D,hD,hDf,hDiff⟩ := relativeBandSignedKernel_difference_le μ
  let L := μ.radius+2
  have hL : 1 ≤ L := by dsimp [L]; linarith [μ.one_le_radius]
  let P := ENNReal.ofReal (4*(L+1)^3)
  let W := P + 32*(ENNReal.ofReal C₂)^2 + 4*D
  have hP : 0 < P := ENNReal.ofReal_pos.mpr
    (mul_pos (by norm_num) (pow_pos (by linarith : 0 < L+1) 3))
  have hW : 0 < W := hP.trans_le (le_self_add.trans le_self_add)
  have hWf : W ≠ ⊤ := (ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.mul_lt_top (by norm_num)
      (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))⟩,
      ENNReal.mul_lt_top (by norm_num) hDf⟩).ne
  let C₁ := W.toReal
  have hC₁ : 0 < C₁ := ENNReal.toReal_pos hW.ne' hWf
  let θ := 2*(p-1)/p
  have hp' : 0 < p := zero_lt_one.trans hp
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ₁ : θ ≤ 1 := by
    dsimp [θ]
    apply (div_le_one hp').mpr
    linarith
  let C := weakInterpolationConstant 1 p 2 * (C₁^(1-θ)*C₂^θ)
  have hKc : 0 < weakInterpolationConstant 1 p 2 := by
    unfold weakInterpolationConstant
    have hp₀ := sub_pos.mpr hp
    have hp₁ := sub_pos.mpr hp₂
    positivity
  refine ⟨C,θ/2,by dsimp [C]; positivity,by positivity,?_⟩
  intro j I ε hε f hf hfLp
  let K := relativeBandSignedKernel μ j I ε
  let n : ℝ := j.natAbs
  let A₁ := C₁*(1+n)
  let A₂ := C₂*relativeBandDecay j
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hA₁ : 0 < A₁ := by dsimp [A₁]; positivity
  have hDec := relativeBandDecay_pos_le_one j
  have hA₂ : 0 < A₂ := mul_pos hC₂ hDec.1
  obtain ⟨B,hB⟩ := norm_relativeBandSignedKernel_bound μ j I ε
  have hKm := relativeBandSignedKernel_measurable μ j I ε
  have hKi := relativeBandSignedKernel_integrable μ j I ε
  have hone : (1:ℝ≥0∞) ≤ 1+(j.natAbs:ℝ≥0∞) := le_self_add
  have hWlarge : P+32*(ENNReal.ofReal C₂)^2+4*(D*(1+(j.natAbs:ℝ≥0∞))) ≤ ENNReal.ofReal A₁ := by
    have he : ENNReal.ofReal (1+n) = 1+(j.natAbs:ℝ≥0∞) := by
      unfold n
      rw [ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg _), ENNReal.ofReal_one, ENNReal.ofReal_natCast]
    rw [show A₁=C₁*(1+n) from rfl, ENNReal.ofReal_mul hC₁.le,
      show ENNReal.ofReal C₁ = W from ENNReal.ofReal_toReal hWf, he]
    unfold W
    rw [add_mul,mul_assoc]
    refine add_le_add ?_ le_rfl
    simpa only [mul_one] using mul_le_mul_right hone (P+32*(ENNReal.ofReal C₂)^2)
  have hFactor :
      weakInterpolationConstant 1 p 2*(A₁^(1-θ)*A₂^θ) ≤ C*(1+n)*(2:ℝ)^(-(θ/2)*n) := by
    have hpw : (1+n)^(1-θ) ≤ 1+n := by
      have hh : (1:ℝ) ≤ 1+n := by linarith
      simpa using Real.rpow_le_rpow_of_exponent_le hh (show 1-θ ≤ 1 by linarith)
    have hdw := relativeBandDecay_pow_le j hθ.le
    unfold A₁ A₂ C
    rw [Real.mul_rpow hC₁.le (by positivity),Real.mul_rpow hC₂.le hDec.1.le]
    calc
      _ = (weakInterpolationConstant 1 p 2*(C₁^(1-θ)*C₂^θ)) * ((1+n)^(1-θ)*relativeBandDecay j^θ) := by ring
      _ ≤ (weakInterpolationConstant 1 p 2*(C₁^(1-θ)*C₂^θ)) * ((1+n)*(2:ℝ)^(-(θ/2)*n)) := by
        gcongr
        exact Real.rpow_nonneg hDec.1.le _
      _ = _ := by ring
  have hAny (G : Plane → ℂ) (hGm : Measurable G) (hGi : Integrable G) (hGb : ∀ z, ‖G z‖ ≤ B)
      (hGF : ∀ ξ, ‖planeFourier G ξ‖ ≤ A₂)
      (hGD : ∀ {d : ℝ}, 0 < d → ∀ {h : Plane}, parabolicSize h ≤ d →
        (∫⁻ z in {z : Plane | L*d < parabolicSize z}, ‖G (z-h)-G z‖ₑ) ≤ D*(1+(j.natAbs:ℝ≥0∞))) :
      eLpNorm (planeConvolution G f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C*(1+n)*(2:ℝ)^(-(θ/2)*n))*eLpNorm f (ENNReal.ofReal p) volume := by
    have h₂ {g : Plane → ℂ} (hgm : Measurable g) (hg : MemLp g 2 volume) :
        eLpNorm (planeConvolution G g) 2 volume ≤ ENNReal.ofReal A₂ * eLpNorm g 2 volume :=
      planeConvolution_eLpNorm_two_le hGm hGi hGb hA₂.le hGF hgm hg
    have hWeak {g : Plane → ℂ} (hgm : Measurable g) (hgi : Integrable g) {t : ℝ} (ht : 0 < t) :
        volume {z | ENNReal.ofReal t < ‖planeConvolution G g z‖ₑ} ≤
          ENNReal.ofReal (A₁/t)*(∫⁻ z : Plane, ‖g z‖ₑ) := by
      have hUnif {g : Plane → ℂ} (hgm : Measurable g) (hg : MemLp g 2 volume) :
          eLpNorm (planeConvolution G g) 2 volume ≤ ENNReal.ofReal C₂ * eLpNorm g 2 volume :=
        (h₂ hgm hg).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (mul_le_of_le_one_right hC₂.le hDec.2)) _)
      refine (planeConvolution_weak_one_of_difference hGm hGb hL (ENNReal.ofReal C₂)
        (D*(1+(j.natAbs:ℝ≥0∞))) hUnif hGD hgm hgi ht).trans ?_
      rw [ENNReal.ofReal_div_of_pos ht]
      refine (mul_le_mul_left hWlarge _).trans_eq ?_
      simp only [ENNReal.div_eq_inv_mul]
      ac_rfl
    have hh := planeConvolution_eLpNorm_lt_two hGm hGi hGb hA₁ hA₂ hWeak h₂ hp hp₂ hf hfLp
    exact hh.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hFactor) _)
  refine ⟨hAny K hKm hKi hB (hFourier j I ε hε) (fun {d} hd {h} hh =>
    (hDiff j I ε hε hd hh).1),?_⟩
  apply hAny (reflectedPlaneKernel K) (reflectedPlaneKernel_measurable hKm) (reflectedPlaneKernel_integrable hKi)
    (fun z => by simpa [reflectedPlaneKernel] using hB (-z))
  · intro ξ
    rw [planeFourier_reflectedPlaneKernel,norm_star]
    exact hFourier j I ε hε ξ
  · intro d hd h hh
    exact (hDiff j I ε hε hd hh).2

/-- Strong type for signed finite relative bands, with uniform decay in
the relative frequency index (bp:base:signed). -/
theorem relativeBandSignedLp (μ : AnnulusMeasure) {p : ℝ} (hp : 1 < p) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (j : ℤ) (I : Finset ℤ) (ε : ℤ → ℂ), (∀ i ∈ I, ‖ε i‖ ≤ 1) →
      ∀ {f : Plane → ℂ}, Measurable f → MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (planeConvolution (relativeBandSignedKernel μ j I ε) f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C*(1+(j.natAbs:ℝ))*(2:ℝ)^(-c*(j.natAbs:ℝ))) *
          eLpNorm f (ENNReal.ofReal p) volume := by
  rcases lt_trichotomy p 2 with hp' | rfl | hp'
  · obtain ⟨C,c,hC,hc,h⟩ := relativeBandSignedLp_lt_two_both μ hp hp'
    exact ⟨C,c,hC,hc,fun j I ε hε f hf hfLp => (h j I ε hε hf hfLp).1⟩
  · obtain ⟨C,hC,h⟩ := relativeBandSignedLp_two μ
    refine ⟨C,1/2,hC,by norm_num,?_⟩
    intro j I ε hε f hf hfp
    have hdec := relativeBandDecay_pow_le j (θ := 1) zero_le_one
    rw [Real.rpow_one] at hdec
    rw [ENNReal.ofReal_ofNat] at hfp ⊢
    refine (h j I ε hε hf hfp).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    calc
      _ ≤ C*(2:ℝ)^(-(1/2)*(j.natAbs:ℝ)) := mul_le_mul_of_nonneg_left hdec hC.le
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right hC.le (by linarith [show (0:ℝ) ≤ j.natAbs by positivity]))
          (Real.rpow_nonneg (by norm_num) _)
  · let q := p.conjExponent
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
    have hq : q < 2 := by
      rw [hpq.conjugate_eq]
      apply (div_lt_iff₀ (sub_pos.mpr hp)).mpr
      linarith
    obtain ⟨C,c,hC,hc,h⟩ := relativeBandSignedLp_lt_two_both μ hpq.symm.lt hq
    refine ⟨C,c,hC,hc,?_⟩
    intro j I ε hε f hf hfLp
    obtain ⟨B,hB⟩ := norm_relativeBandSignedKernel_bound μ j I ε
    exact planeConvolution_eLpNorm_of_adjoint (relativeBandSignedKernel_measurable μ j I ε)
      (relativeBandSignedKernel_integrable μ j I ε) hB hp' hpq
      (fun {g} hgm hg => (h j I ε hε hgm hg).2) hf hfLp

private def boolSign (b : Bool) : ℂ := if b then 1 else -1

private theorem norm_boolSign (b : Bool) : ‖boolSign b‖ = 1 := by cases b <;> simp [boolSign]

private theorem norm_le_average_signed_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι → ℂ) (i : ι) :
    ‖h i‖ ≤ ((Fintype.card (ι → Bool) : ℝ)⁻¹) *
      ∑ σ : ι → Bool, ‖∑ k : ι, boolSign (σ k) * h k‖ := by
  classical
  let S (σ : ι → Bool) := ∑ k : ι, boolSign (σ k) * h k
  let flip (σ : ι → Bool) (k : ι) := if k=i then !(σ k) else σ k
  have hi : Function.Involutive flip := by
    intro σ
    funext k
    by_cases hk : k=i <;> simp [flip,hk]
  let e : (ι → Bool) ≃ (ι → Bool) := ⟨flip,flip,hi,hi⟩
  have hσ (σ : ι → Bool) : 2*‖h i‖ ≤ ‖S σ‖ + ‖S (flip σ)‖ := by
    have hd : S σ - S (flip σ) = (boolSign (σ i)-boolSign (!(σ i))) * h i := by
      unfold S
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i]
      · simp [flip,sub_mul]
      · intro k _ hk
        simp [flip,hk]
      · simp
    have he : ‖boolSign (σ i)-boolSign (!(σ i))‖ = 2 := by
      cases hsi : σ i <;> norm_num [boolSign,hsi,show (1:ℂ)-(-1)=2 by ring,
        show (-1:ℂ)-1=-2 by ring]
    have hh := norm_sub_le (S σ) (S (flip σ))
    rwa [hd,norm_mul,he] at hh
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ι → Bool))) (fun σ _ => hσ σ)
  have he : (∑ σ : ι → Bool, ‖S (flip σ)‖) = ∑ σ : ι → Bool, ‖S σ‖ :=
    e.sum_comp (fun σ => ‖S σ‖)
  rw [Finset.sum_add_distrib,he,Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at hsum
  have hcard : 0 < (Fintype.card (ι → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  change ‖h i‖ ≤ (Fintype.card (ι → Bool) : ℝ)⁻¹ * ∑ σ : ι → Bool, ‖S σ‖
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hcard).mpr (by linarith)

private theorem eLpNorm_enorm_eq_for_measurable {g : Plane → ℂ} (hg : Measurable g)
    {p : ℝ≥0∞} : eLpNorm (fun z => ‖g z‖ₑ) p volume = eLpNorm g p volume :=
  eLpNorm_congr_enorm_ae hg.enorm.aestronglyMeasurable hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => enorm_eq_self ..)

private theorem eLpNorm_norm_eq_for_measurable {g : Plane → ℂ} (hg : Measurable g)
    {p : ℝ≥0∞} : eLpNorm (fun z => ‖g z‖) p volume = eLpNorm g p volume :=
  eLpNorm_congr_enorm_ae hg.norm.aestronglyMeasurable hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by rw [← ofReal_norm,Real.norm_of_nonneg (norm_nonneg _) ,ofReal_norm])

private theorem eLpNorm_iSup_enorm_le_of_signed {ι : Type*} [Fintype ι] (F : ι → Plane → ℂ)
    (hF : ∀ i, Measurable (F i)) {p : ℝ≥0∞} (hp : 1 ≤ p) {A : ℝ≥0∞}
    (hA : ∀ σ : ι → Bool, eLpNorm (∑ i : ι, boolSign (σ i) • F i) p volume ≤ A) :
    eLpNorm (fun z => ⨆ i, ‖F i z‖ₑ) p volume ≤ A := by
  classical
  let S (σ : ι → Bool) : Plane → ℂ := ∑ i : ι, boolSign (σ i) • F i
  let M (σ : ι → Bool) (z : Plane) := ‖S σ z‖
  let N := Fintype.card (ι → Bool)
  let R : Plane → ℝ := (N : ℝ)⁻¹ • ∑ σ : ι → Bool, M σ
  let L (z : Plane) := ⨆ i, ‖F i z‖ₑ
  have hSm (σ : ι → Bool) : Measurable (S σ) := by
    have he : S σ = fun z => ∑ i : ι, (boolSign (σ i) • F i) z := by
      funext z
      exact Finset.sum_apply _ _ _
    rw [he]
    exact Finset.measurable_sum _ (fun i _ => (hF i).const_smul (boolSign (σ i)))
  have hLm : Measurable L := Measurable.iSup fun i => (hF i).enorm
  have hcard : 0 < (N:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpt (z : Plane) : L z ≤ ‖R z‖ₑ := by
    have hpos : 0 ≤ R z := by
      simp only [R,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
      exact mul_nonneg (inv_nonneg.mpr hcard.le) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    apply iSup_le
    intro i
    rw [← ofReal_norm (F i z), ← ofReal_norm (R z),Real.norm_of_nonneg hpos]
    apply ENNReal.ofReal_le_ofReal
    have h := norm_le_average_signed_sum (fun k : ι => F k z) i
    simpa only [R,M,S,N,Pi.smul_apply,smul_eq_mul,Finset.sum_apply] using h
  have hcomp : eLpNorm L p volume ≤ eLpNorm R p volume :=
    eLpNorm_mono_enorm hLm.aestronglyMeasurable (fun z => (enorm_eq_self (L z)).le.trans (hpt z))
  refine hcomp.trans ?_
  unfold R
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr hcard.le),
    ENNReal.ofReal_inv_of_pos hcard, ENNReal.ofReal_natCast]
  have hB : eLpNorm (∑ σ : ι → Bool, M σ) p volume ≤ (N:ℝ≥0∞)*A := by
    refine (eLpNorm_sum_le hp).trans ((Finset.sum_le_sum (g := fun _ => A) fun σ _ => ?_).trans_eq ?_)
    · exact (eLpNorm_norm_eq_for_measurable (hSm σ)).trans_le (hA σ)
    · rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  refine (mul_le_mul_right hB _).trans_eq ?_
  rw [← mul_assoc,ENNReal.inv_mul_cancel
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)) (ENNReal.natCast_ne_top _), one_mul]

theorem parabolicFrequencyCutoff_compact : HasCompactSupport parabolicFrequencyCutoff := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-2 : ℝ) 2 ×ˢ Icc (-4 : ℝ) 4))
  intro z hz
  have h : parabolicSize z ≤ 2 := by
    by_contra! h
    exact hz (parabolicFrequencyCutoff_eq_zero h.le)
  have he := (parabolicSize_le_iff (by norm_num : (0:ℝ) ≤ 2)).1 h
  exact ⟨abs_le.mp he.1,abs_le.mp (by norm_num at he; exact he.2)⟩

/-- The Schwartz approximate identity with parabolic low-pass symbol. -/
noncomputable def parabolicLowPassBump : 𝓢(Plane,ℂ) :=
  planeInverseFourierSchwartz (parabolicFrequencyCutoff_compact.toSchwartzMap parabolicFrequencyCutoff_smooth)

theorem planeFourier_parabolicLowPassBump (z : Plane) :
    planeFourier parabolicLowPassBump z = parabolicFrequencyCutoff z :=
  planeFourier_inverseSchwartz _ _

theorem integral_parabolicLowPassBump : (∫ z : Plane, parabolicLowPassBump z) = 1 := by
  have he : planeFourier parabolicLowPassBump 0 = ∫ z : Plane, parabolicLowPassBump z := by
    simp [planeFourier,planePairing,quadraticCharacter]
  rw [← he,planeFourier_parabolicLowPassBump]
  exact parabolicFrequencyCutoff_eq_one (by simp [parabolicSize])

theorem eLpNorm_ennreal_eq_rpow {f : Plane → ℝ≥0∞} (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) volume = (∫⁻ z : Plane, f z^p)^(1/p) := by
  simp [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable,ENNReal.toReal_ofReal hp.le,enorm_eq_self]

theorem eLpNorm_ennreal_const_mul {f : Plane → ℝ≥0∞} (hf : Measurable f) {p : ℝ} (hp : 0 < p)
    (C : ℝ≥0∞) (hC : C ≠ ⊤) :
    eLpNorm (fun z => C*f z) (ENNReal.ofReal p) volume = C * eLpNorm f (ENNReal.ofReal p) volume := by
  rw [eLpNorm_ennreal_eq_rpow (hf.const_mul _) hp,eLpNorm_ennreal_eq_rpow hf hp]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hp.le hC).ne,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne',ENNReal.rpow_one]

theorem eLpNorm_parabolicBoxMaximal_le {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Plane → ℝ≥0∞}, Measurable f →
      eLpNorm (parabolicBoxMaximal f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  let A := 250*p*(2^(p-1)/(p-1))
  have hp₀ := zero_lt_one.trans hp
  have hA : 0 < A := mul_pos (mul_pos (by norm_num) hp₀)
    (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (sub_pos.mpr hp))
  refine ⟨A^(1/p),Real.rpow_pos_of_pos hA _,?_⟩
  intro f hf
  have hE := ENNReal.rpow_le_rpow (parabolicBoxMaximal_strong hf hp) (one_div_nonneg.mpr hp₀.le)
  rw [eLpNorm_ennreal_eq_rpow (measurable_parabolicBoxMaximal f) hp₀,
    eLpNorm_ennreal_eq_rpow hf hp₀]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₀.le),
    ENNReal.ofReal_rpow_of_nonneg hA.le (one_div_nonneg.mpr hp₀.le)] at hE
  exact hE

theorem parabolicBoxMaximal_mono {f g : Plane → ℝ≥0∞} (h : ∀ z, f z ≤ g z) (z : Plane) :
    parabolicBoxMaximal f z ≤ parabolicBoxMaximal g z := by
  unfold parabolicBoxMaximal parabolicBoxAverage
  exact iSup_mono fun _ => ENNReal.div_le_div_right (lintegral_mono h) _

theorem planeConvolution_LowPass_enorm_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : ℝ}, 0 < s → ∀ {f : Plane → ℂ}, Measurable f →
      ∀ z, ‖planeConvolution (parabolicScaledKernel parabolicLowPassBump s) f z‖ₑ ≤
        ENNReal.ofReal C * parabolicBoxMaximal (fun y => ‖f y‖ₑ) z := by
  obtain ⟨C,hC,h⟩ := parabolicSchwartzConvolution_le_pointwise parabolicLowPassBump
  refine ⟨C,hC,?_⟩
  intro s hs f hf z
  simpa only [planeConvolution,mul_comm] using h hs hf z

theorem planeFourier_sub {f g : Plane → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : Plane) :
    planeFourier (f-g) ξ = planeFourier f ξ - planeFourier g ξ := by
  let χ (z : Plane) := quadraticCharacter (-planePairing ξ z)
  have hχ : Measurable χ := by unfold χ quadraticCharacter planePairing; fun_prop
  have hi {h : Plane → ℂ} (hh : Integrable h) : Integrable (fun z => h z * χ z) := by
    refine hh.norm.mono' (hh.aestronglyMeasurable.mul hχ.aestronglyMeasurable) ?_
    filter_upwards with z
    simp [χ,norm_quadraticCharacter]
  change (∫ z : Plane, (f z-g z)*χ z) = (∫ z : Plane, f z * χ z) - (∫ z : Plane, g z * χ z)
  simp_rw [sub_mul]
  exact integral_sub (hi hf) (hi hg)

private theorem ae_eq_zero_of_planeFourier {f : Plane → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2 volume)
    (h : ∀ ξ, planeFourier f ξ = 0) : f =ᵐ[volume] 0 := by
  apply (eLpNorm_eq_zero_iff (by norm_num : (2:ℝ≥0∞) ≠ 0)).mp
  rw [← planeFourier_eLpNorm_two hf hf₂,show planeFourier f = 0 from funext h,eLpNorm_zero]

private theorem parabolicDilation_comp (r s : ℝ) (z : Plane) :
    parabolicDilation r (parabolicDilation s z) = parabolicDilation (r*s) z := by
  apply Prod.ext <;> simp only [parabolicDilation_apply] <;> ring

private theorem planeConvolution_relativeBandSignedKernel {f : Plane → ℂ} (hf : Measurable f)
    (hfi : Integrable f) (μ : AnnulusMeasure) (j : ℤ) (I : Finset ℤ) (ε : ℤ → ℂ) :
    planeConvolution (relativeBandSignedKernel μ j I ε) f =
      ∑ i ∈ I, ε i • planeConvolution (relativeBandKernel μ ((2:ℝ)^i) j) f := by
  funext z
  let K (i : ℤ) := relativeBandKernel μ ((2:ℝ)^i) j
  have hInt (i : ℤ) (_ : i ∈ I) : Integrable (fun y : Plane => ε i * (f y * K i (z-y))) := by
    obtain ⟨B,hB⟩ := norm_relativeBandKernel_bound μ (r := (2:ℝ)^i) (by positivity) j
    exact (planeConvolution_slice_integrable_L1 (relativeBandKernel_measurable μ _ j) hB hf hfi z).const_mul _
  change (∫ y : Plane, f y * (∑ i ∈ I, ε i * K i (z-y))) = _
  simp_rw [Finset.mul_sum]
  have he (i : ℤ) (y : Plane) : f y * (ε i * K i (z-y)) = ε i * (f y * K i (z-y)) := by ring
  simp_rw [he,integral_finsetSum I hInt,integral_const_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

/-- Maximal single-shell estimate in a fixed relative band
(bp:base:curve-max). -/
theorem relativeBand_single_maximal_Lp (μ : AnnulusMeasure) {p : ℝ} (hp : 1 < p) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (j : ℤ) (I : Finset ℤ) {f : Plane → ℂ},
      Measurable f → Integrable f → MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (fun z => ⨆ i : I, ‖planeConvolution (relativeBandKernel μ ((2:ℝ)^(i:ℤ)) j) f z‖ₑ)
        (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C*(1+(j.natAbs:ℝ))*(2:ℝ)^(-c*(j.natAbs:ℝ))) *
          eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C,c,hC,hc,hBound⟩ := relativeBandSignedLp μ hp
  refine ⟨C,c,hC,hc,?_⟩
  intro j I f hf hfi hfLp
  let F (i : ℤ) := planeConvolution (relativeBandKernel μ ((2:ℝ)^i) j) f
  let G (i : I) := F i
  have hG (i : I) : Measurable (G i) :=
    planeConvolution_measurable (relativeBandKernel_measurable μ _ _) hf
  apply eLpNorm_iSup_enorm_le_of_signed G hG
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le)
  intro σ
  classical
  let ε (i : ℤ) := if hi : i ∈ I then boolSign (σ ⟨i,hi⟩) else 0
  have hε (i : ℤ) (hi : i ∈ I) : ‖ε i‖ ≤ 1 := by
    simp [ε,hi,norm_boolSign]
  have he : (∑ i : I, boolSign (σ i) • G i) = ∑ i ∈ I, ε i • F i := by
    rw [Finset.univ_eq_attach, ← Finset.sum_attach I (fun i => ε i • F i)]
    apply Finset.sum_congr rfl
    intro i _
    simp [ε,i.2,G]
  rw [he, ← planeConvolution_relativeBandSignedKernel hf hfi μ j I ε]
  exact hBound j I ε hε hf hfLp

theorem norm_parabolicScaledKernel_le (ψ : 𝓢(Plane,ℂ)) {s : ℝ} (hs : 0 < s) (z : Plane) :
    ‖parabolicScaledKernel ψ s z‖ ≤ s⁻¹^3 * SchwartzMap.seminorm ℝ 0 0 ψ := by
  change ‖s⁻¹^3 • ψ (parabolicDilation s⁻¹ z)‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ ψ 0 (parabolicDilation s⁻¹ z)

private theorem planeFourier_const_smul (v : ℂ) (f : Plane → ℂ) (ξ : Plane) :
    planeFourier (v • f) ξ = v * planeFourier f ξ := by
  simp only [planeFourier,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

private theorem planeConvolution_lowPass_ae_eq_of_symbol {f : Plane → ℂ} (hfi : Integrable f)
    {B : ℝ} (hB : ∀ z, ‖f z‖ ≤ B) {s : ℝ} (hs : 0 < s) {v : ℂ}
    (h : ∀ ξ : Plane, planeFourier f ξ * parabolicFrequencyCutoff (parabolicDilation s ξ) =
      v * planeFourier f ξ) :
    planeConvolution (parabolicScaledKernel parabolicLowPassBump s) f =ᵐ[volume] v • f := by
  let K := parabolicScaledKernel parabolicLowPassBump s
  let F := planeConvolution K f
  have hKi : Integrable K := integrable_parabolicScaledKernel _ hs
  have hFi : Integrable F := planeConvolution_integrable hKi hfi
  have hvi : Integrable (v • f) := hfi.smul v
  have hf₂ : MemLp f 2 volume := by
    simpa only [ENNReal.ofReal_ofNat] using memLp_of_integrable_bounded hfi hB (p := 2) (by norm_num)
  have hF₂ : MemLp F 2 volume := by
    simpa only [ENNReal.ofReal_ofNat] using memLp_of_integrable_bounded hFi
      (norm_planeConvolution_bound hfi (norm_parabolicScaledKernel_le _ hs)) (p := 2) (by norm_num)
  have hzero : F - v • f =ᵐ[volume] 0 := ae_eq_zero_of_planeFourier (hFi.sub hvi)
    (hF₂.sub (hf₂.const_smul v)) (fun ξ => by
      rw [planeFourier_sub hFi hvi, planeFourier_const_smul]
      change planeFourier (planeConvolution K f) ξ - _ = 0
      rw [planeConvolution_fourier hKi hfi, show planeFourier K ξ = _ from planeFourier_scaledKernel _ hs _,
        planeFourier_parabolicLowPassBump,h,sub_self])
  filter_upwards [hzero] with z hz
  exact sub_eq_zero.mp hz

private theorem planeConvolution_band_lowPass_ae {f : Plane → ℂ} (hfi : Integrable f)
    (μ : AnnulusMeasure) (i j n : ℤ) :
    let F := planeConvolution (relativeBandKernel μ ((2:ℝ)^i) j) f
    let P := planeConvolution (parabolicScaledKernel parabolicLowPassBump ((2:ℝ)^(n-j))) F
    (n+2 ≤ i → P =ᵐ[volume] F) ∧ (i ≤ n-3 → P =ᵐ[volume] 0) := by
  let K := relativeBandKernel μ ((2:ℝ)^i) j
  let F := planeConvolution K f
  let s := (2:ℝ)^(n-j)
  have hs : 0 < s := by dsimp [s]; positivity
  have hKi : Integrable K := relativeBandKernel_integrable μ (by positivity) j
  have hFi : Integrable F := planeConvolution_integrable hKi hfi
  obtain ⟨B,hB⟩ := norm_relativeBandKernel_bound μ (r := (2:ℝ)^i) (by positivity) j
  have hFbound := norm_planeConvolution_bound hfi hB
  have hband (ξ : Plane) (hne : planeFourier F ξ ≠ 0) :
      (2:ℝ)^(n-1-i) ≤ s*parabolicSize ξ ∧ s*parabolicSize ξ ≤ (2:ℝ)^(n+1-i) := by
    have hKn : planeFourier K ξ ≠ 0 := by
      intro hzero
      apply hne
      change planeFourier (planeConvolution K f) ξ = 0
      rw [planeConvolution_fourier hKi hfi,hzero,mul_zero]
    obtain ⟨hlo,hhi⟩ := relativeBandKernel_fourier_support μ (by positivity : 0 < (2:ℝ)^i) j
      (subset_tsupport _ hKn)
    have hpos : 0 < (2:ℝ)^i := by positivity
    have he (k : ℤ) : (2:ℝ)^(n+k-i) = (s*(2:ℝ)^(j+k))/((2:ℝ)^i) := by
      change _ = ((2:ℝ)^(n-j)*(2:ℝ)^(j+k)) / ((2:ℝ)^i)
      rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), ← zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
      congr 1
      omega
    refine ⟨?_,?_⟩
    · rw [show n-1-i=n+(-1)-i by omega,he (-1),div_le_iff₀ hpos]
      have h := mul_le_mul_of_nonneg_left hlo hs.le
      rw [mul_assoc,mul_comm (parabolicSize ξ)]
      simpa only [sub_eq_add_neg] using h
    · rw [he 1,le_div_iff₀ hpos]
      have h := mul_le_mul_of_nonneg_left hhi hs.le
      convert h using 1
      ring
  constructor
  · intro hi
    have hu := planeConvolution_lowPass_ae_eq_of_symbol hFi hFbound hs (v := 1) (fun ξ => by
      by_cases hne : planeFourier F ξ = 0
      · simp [hne]
      rw [parabolicFrequencyCutoff_eq_one, mul_one,one_mul]
      rw [parabolicSize_dilation hs.le]
      refine (hband ξ hne).2.trans ?_
      simpa using zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show n+1-i ≤ 0 by omega))
    simpa only [one_smul] using hu
  · intro hi
    have hu := planeConvolution_lowPass_ae_eq_of_symbol hFi hFbound hs (v := 0) (fun ξ => by
      by_cases hne : planeFourier F ξ = 0
      · simp [hne]
      rw [parabolicFrequencyCutoff_eq_zero,mul_zero,zero_mul]
      rw [parabolicSize_dilation hs.le]
      refine le_trans ?_ (hband ξ hne).1
      simpa using zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ n-1-i by omega))
    simpa only [zero_smul] using hu

private theorem planeConvolution_sum_input {X : Type*} (I : Finset X) {K : Plane → ℂ}
    (hKm : Measurable K) {B : ℝ} (hB : ∀ z, ‖K z‖ ≤ B) (F : X → Plane → ℂ)
    (hFm : ∀ i ∈ I, Measurable (F i)) (hFi : ∀ i ∈ I, Integrable (F i)) :
    planeConvolution K (∑ i ∈ I, F i) = ∑ i ∈ I, planeConvolution K (F i) := by
  funext z
  simp only [planeConvolution,Finset.sum_apply,Finset.sum_mul]
  exact integral_finsetSum I (fun i hi => planeConvolution_slice_integrable_L1 hKm hB (hFm i hi) (hFi i hi) z)

private theorem ae_relativeBand_one_sided_bound (μ : AnnulusMeasure) (j : ℤ)
    (I : Finset ℤ) {f : Plane → ℂ} (hf : Measurable f) (hfi : Integrable f)
    {C : ℝ} (hP : ∀ {s : ℝ}, 0 < s → ∀ {g : Plane → ℂ}, Measurable g →
      ∀ z, ‖planeConvolution (parabolicScaledKernel parabolicLowPassBump s) g z‖ₑ ≤
        ENNReal.ofReal C * parabolicBoxMaximal (fun y => ‖g y‖ₑ) z) :
    let F (i : ℤ) := planeConvolution (relativeBandKernel μ ((2:ℝ)^i) j) f
    let S := ∑ i ∈ I, F i
    let H (z : Plane) := ⨆ i : I, ‖F i z‖ₑ
    ∀ᵐ z : Plane ∂volume, ∀ n : ℤ,
      ‖∑ i ∈ I.filter (fun i => n ≤ i), F i z‖ₑ ≤ ENNReal.ofReal C * parabolicBoxMaximal
        (fun y => ‖S y‖ₑ) z + 4*(H z + ENNReal.ofReal C * parabolicBoxMaximal H z) := by
  let F (i : ℤ) := planeConvolution (relativeBandKernel μ ((2:ℝ)^i) j) f
  let S := ∑ i ∈ I, F i
  let H (z : Plane) := ⨆ i : I, ‖F i z‖ₑ
  let P (n : ℤ) := parabolicScaledKernel parabolicLowPassBump ((2:ℝ)^(n-j))
  have hFm (i : ℤ) : Measurable (F i) :=
    planeConvolution_measurable (relativeBandKernel_measurable μ _ j) hf
  have hFi (i : ℤ) : Integrable (F i) :=
    planeConvolution_integrable (relativeBandKernel_integrable μ (by positivity) j) hfi
  have hSm : Measurable S := by
    unfold S
    rw [show (∑ i ∈ I, F i) = (fun z => ∑ i ∈ I, F i z) by funext z; exact Finset.sum_apply _ _ _]
    exact Finset.measurable_sum _ fun i _ => hFm i
  have hAE : ∀ᵐ z : Plane ∂volume, ∀ n i : ℤ, i ≤ n-3 ∨ n+2 ≤ i →
      (if n ≤ i then F i z else 0) = planeConvolution (P n) (F i) z := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun i => ?_
    rcases planeConvolution_band_lowPass_ae hfi μ i j n with ⟨hlarge,hsmall⟩
    by_cases h₁ : i ≤ n-3
    · filter_upwards [hsmall h₁] with z hz _
      rw [ite_eq_right (by omega : ¬n ≤ i)]
      exact hz.symm
    by_cases h₂ : n+2 ≤ i
    · filter_upwards [hlarge h₂] with z hz _
      rw [ite_eq_left (by omega : n ≤ i)]
      exact hz.symm
    exact Filter.Eventually.of_forall fun _ h => False.elim (h.elim h₁ h₂)
  filter_upwards [hAE] with z hz n
  let J := I.filter (fun i => n-2 ≤ i ∧ i ≤ n+1)
  let T : ℂ := ∑ i ∈ I.filter (fun i => n ≤ i), F i z
  let D (i : ℤ) := (if n ≤ i then F i z else 0) - planeConvolution (P n) (F i) z
  have hsum : T - planeConvolution (P n) S z = ∑ i ∈ J, D i := by
    have he := planeConvolution_sum_input I (K := P n) (continuous_parabolicScaledKernel parabolicLowPassBump _).measurable
      (norm_parabolicScaledKernel_le parabolicLowPassBump (by positivity : 0 < (2:ℝ)^(n-j))) F (fun i _ => hFm i) (fun i _ => hFi i)
    rw [show planeConvolution (P n) S z = (∑ i ∈ I, planeConvolution (P n) (F i)) z from congrFun he z,
      Finset.sum_apply]
    unfold T
    rw [Finset.sum_filter,← Finset.sum_sub_distrib]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hJ
    unfold D
    have h' : ¬(n-2 ≤ i ∧ i ≤ n+1) := fun hh => hJ (Finset.mem_filter.mpr ⟨hi,hh⟩)
    exact sub_eq_zero.mpr (hz n i (by omega))
  have hCard : J.card ≤ 4 := by
    refine (Finset.card_le_card (show J ⊆ Finset.Icc (n-2) (n+1) from fun i hi =>
      Finset.mem_Icc.mpr (Finset.mem_filter.mp hi).2)).trans_eq ?_
    rw [Int.card_Icc]
    omega
  have hDiff : ‖T-planeConvolution (P n) S z‖ₑ ≤
      4*(H z + ENNReal.ofReal C*parabolicBoxMaximal H z) := by
    rw [hsum]
    refine (enorm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ =>
      H z + ENNReal.ofReal C * parabolicBoxMaximal H z) fun i hi => ?_).trans ?_)
    · have hiI := (Finset.mem_filter.mp hi).1
      have hHi (y : Plane) : ‖F i y‖ₑ ≤ H y := le_iSup (fun i : I => ‖F i y‖ₑ) ⟨i,hiI⟩
      have h₁ : ‖if n ≤ i then F i z else 0‖ₑ ≤ H z := by
        split
        · exact hHi z
        · simp
      have h₂ := (hP (by positivity : 0 < (2:ℝ)^(n-j)) (hFm i) z).trans
        (mul_le_mul_right (parabolicBoxMaximal_mono hHi z) _)
      exact (show ‖D i‖ₑ ≤ _ from enorm_sub_le).trans (add_le_add h₁ h₂)
    · rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_left (by exact_mod_cast hCard) _
  have hPc := hP (by positivity : 0 < (2:ℝ)^(n-j)) hSm z
  change ‖T‖ₑ ≤ _
  calc
    _ = ‖planeConvolution (P n) S z + (T-planeConvolution (P n) S z)‖ₑ := by
      congr 1; abel
    _ ≤ _ := (enorm_add_le _ _).trans (add_le_add hPc hDiff)

/-- Maximal consecutive sums at a fixed relative band (bp:base:curve-max). -/
theorem relativeBand_consecutive_maximal_Lp (μ : AnnulusMeasure) {p : ℝ} (hp : 1 < p) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (j : ℤ) (I : Finset ℤ) {f : Plane → ℂ},
      Measurable f → Integrable f → MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (fun z => ⨆ a : ℤ × ℤ,
        ‖∑ i ∈ I.filter (fun i => a.1 ≤ i ∧ i ≤ a.2),
          planeConvolution (relativeBandKernel μ ((2:ℝ)^i) j) f z‖ₑ) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C*(1+(j.natAbs:ℝ))*(2:ℝ)^(-c*(j.natAbs:ℝ))) *
          eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C,c,hC,hc,hB⟩ := relativeBand_single_maximal_Lp μ hp
  obtain ⟨C',c',hC',hc',hS⟩ := relativeBandSignedLp μ hp
  obtain ⟨P,hP,hPb⟩ := planeConvolution_LowPass_enorm_le
  obtain ⟨M,hM,hMb⟩ := eLpNorm_parabolicBoxMaximal_le hp
  let e := min c c'
  let A := max C C'
  let B := 2*(P*M+4*(1+P*M))*A
  have he : 0 < e := lt_min hc hc'
  have hA : 0 < A := hC.trans_le (le_max_left ..)
  have hB₀ : 0 < B := by unfold B; positivity
  refine ⟨B,e,hB₀,he,?_⟩
  intro j I f hf hfi hfLp
  let p₀ := ENNReal.ofReal p
  have hp' : 0 < p := zero_lt_one.trans hp
  have hp₁ : 1 ≤ p₀ := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  let F (i : ℤ) := planeConvolution (relativeBandKernel μ ((2:ℝ)^i) j) f
  let S := ∑ i ∈ I, F i
  let H (z : Plane) := ⨆ i : I, ‖F i z‖ₑ
  let U (z : Plane) := parabolicBoxMaximal (fun y => ‖S y‖ₑ) z
  let V (z : Plane) := parabolicBoxMaximal H z
  let R (z : Plane) := ENNReal.ofReal P * U z + 4*(H z + ENNReal.ofReal P * V z)
  let D := ENNReal.ofReal (A*(1+(j.natAbs:ℝ))*(2:ℝ)^(-e*(j.natAbs:ℝ))) * eLpNorm f p₀ volume
  have hFm (i : ℤ) : Measurable (F i) :=
    planeConvolution_measurable (relativeBandKernel_measurable μ _ j) hf
  have hSm : Measurable S := by
    unfold S
    rw [show (∑ i ∈ I, F i) = (fun z => ∑ i ∈ I, F i z) by funext z; exact Finset.sum_apply _ _ _]
    exact Finset.measurable_sum _ fun i _ => hFm i
  have hHm : Measurable H := Measurable.iSup fun i => (hFm i).enorm
  have hUm : Measurable U := measurable_parabolicBoxMaximal _
  have hVm : Measurable V := measurable_parabolicBoxMaximal _
  have hRm : Measurable R := (hUm.const_mul _).add ((hHm.add (hVm.const_mul _)).const_mul _)
  have hfct {C₀ c₀ : ℝ} (hC₀ : 0 ≤ C₀) (hCA : C₀ ≤ A) (hce : e ≤ c₀) :
      ENNReal.ofReal (C₀*(1+(j.natAbs:ℝ))*(2:ℝ)^(-c₀*(j.natAbs:ℝ)))*eLpNorm f p₀ volume ≤ D := by
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul (mul_le_mul_of_nonneg_right hCA (by positivity))
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (neg_le_neg hce) (by positivity)
  have hHn : eLpNorm H p₀ volume ≤ D := (hB j I hf hfi hfLp).trans
    (hfct hC.le (le_max_left ..) (min_le_left ..))
  have hSn : eLpNorm S p₀ volume ≤ D := by
    have hs := hS j I (fun _ => 1) (by simp) hf hfLp
    rw [planeConvolution_relativeBandSignedKernel hf hfi,show (∑ i ∈ I, (1:ℂ) • F i) = S by simp [S]] at hs
    exact hs.trans (hfct hC'.le (le_max_right ..) (min_le_right ..))
  have hUn : eLpNorm U p₀ volume ≤ ENNReal.ofReal M*D := by
    have hu := hMb hSm.enorm
    rw [eLpNorm_enorm_eq_for_measurable hSm] at hu
    exact hu.trans (mul_le_mul_right hSn _)
  have hVn : eLpNorm V p₀ volume ≤ ENNReal.ofReal M*D :=
    (hMb hHm).trans (mul_le_mul_right hHn _)
  have hPoint := ae_relativeBand_one_sided_bound μ j I hf hfi hPb
  let W (z : Plane) := ⨆ a : ℤ × ℤ, ‖∑ i ∈ I.filter (fun i => a.1 ≤ i ∧ i ≤ a.2), F i z‖ₑ
  have hWm : Measurable W := Measurable.iSup fun a =>
    (Finset.measurable_sum _ fun i _ => hFm i).enorm
  have hAE : ∀ᵐ z : Plane ∂volume, W z ≤ 2*R z := by
    filter_upwards [hPoint] with z hz
    apply iSup_le
    rintro ⟨a,b⟩
    by_cases hab : a ≤ b
    · have hleft : (I.filter (fun i => a ≤ i)).filter (fun i => i ≤ b) =
          I.filter (fun i => a ≤ i ∧ i ≤ b) := by rw [Finset.filter_filter]
      have hright : (I.filter (fun i => a ≤ i)).filter (fun i => ¬i ≤ b) =
          I.filter (fun i => b+1 ≤ i) := by
        rw [Finset.filter_filter]
        ext i
        simp only [Finset.mem_filter]
        constructor <;> rintro ⟨hi,hh⟩ <;> exact ⟨hi,by omega⟩
      have hs := Finset.sum_filter_add_sum_filter_not (I.filter (fun i => a ≤ i)) (fun i => i ≤ b) (fun i => F i z)
      rw [hleft,hright] at hs
      change ‖∑ i ∈ I.filter (fun i => a ≤ i ∧ i ≤ b), F i z‖ₑ ≤ _
      rw [eq_sub_of_add_eq hs,two_mul]
      exact (show ‖(∑ i ∈ I.filter (fun i => a ≤ i), F i z) -
          ∑ i ∈ I.filter (fun i => b+1 ≤ i), F i z‖ₑ ≤ _ from enorm_sub_le).trans
        (add_le_add (hz a) (hz (b+1)))
    · have he : I.filter (fun i => a ≤ i ∧ i ≤ b) = ∅ := Finset.filter_eq_empty_iff.mpr
        (fun i _ hi => hab (hi.1.trans hi.2))
      simp [he]
  have hWR : eLpNorm W p₀ volume ≤ 2*eLpNorm R p₀ volume := by
    refine (eLpNorm_mono_enorm_ae (g := fun z => 2*R z) hWm.aestronglyMeasurable ?_).trans_eq ?_
    · simpa only [enorm_eq_self] using hAE
    · exact eLpNorm_ennreal_const_mul hRm hp' _ (by norm_num)
  have hR : eLpNorm R p₀ volume ≤ (ENNReal.ofReal P*ENNReal.ofReal M+4*(1+ENNReal.ofReal P*ENNReal.ofReal M))*D := by
    have h₁ := eLpNorm_add_le (μ := volume) (f := fun z => ENNReal.ofReal P*U z)
      (g := fun z => 4*(H z+ENNReal.ofReal P*V z)) hp₁
    have h₂ := eLpNorm_add_le (μ := volume) (f := H) (g := fun z => ENNReal.ofReal P*V z) hp₁
    change eLpNorm R p₀ volume ≤
      (ENNReal.ofReal P*ENNReal.ofReal M+4*(1+ENNReal.ofReal P*ENNReal.ofReal M))*D
    refine h₁.trans ?_
    have hHV : Measurable (fun z => H z + ENNReal.ofReal P * V z) := hHm.add (hVm.const_mul _)
    rw [eLpNorm_ennreal_const_mul hUm hp' _ ENNReal.ofReal_ne_top,
      eLpNorm_ennreal_const_mul hHV hp' (4:ℝ≥0∞) (by norm_num)]
    have hHVn : eLpNorm (fun z => H z + ENNReal.ofReal P * V z) p₀ volume ≤
        D + ENNReal.ofReal P * (ENNReal.ofReal M * D) := by
      refine h₂.trans ?_
      rw [eLpNorm_ennreal_const_mul hVm hp' _ ENNReal.ofReal_ne_top]
      exact add_le_add hHn (mul_le_mul_right hVn _)
    calc
      _ ≤ ENNReal.ofReal P * (ENNReal.ofReal M * D) +
          4 * (D + ENNReal.ofReal P * (ENNReal.ofReal M * D)) :=
        add_le_add (mul_le_mul_right hUn _) (mul_le_mul_right hHVn _)
      _ = _ := by ring
  change eLpNorm W p₀ volume ≤ _
  refine (hWR.trans (mul_le_mul_right hR 2)).trans_eq ?_
  unfold B D
  repeat first | rw [ENNReal.ofReal_mul (by positivity)] | rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
  ring

private theorem planeFourier_add {f g : Plane → ℂ} (hf : Integrable f) (hg : Integrable g)
    (ξ : Plane) : planeFourier (fun z => f z + g z) ξ = planeFourier f ξ + planeFourier g ξ := by
  let χ (z : Plane) := quadraticCharacter (-planePairing ξ z)
  have hχ : Measurable χ := by unfold χ quadraticCharacter planePairing; fun_prop
  have hi {h : Plane → ℂ} (hh : Integrable h) : Integrable (fun z => h z * χ z) := by
    refine hh.norm.mono' (hh.aestronglyMeasurable.mul hχ.aestronglyMeasurable) ?_
    filter_upwards with z
    simp [χ,norm_quadraticCharacter]
  change (∫ z : Plane, (f z+g z)*χ z) = (∫ z : Plane, f z * χ z) + (∫ z : Plane, g z * χ z)
  simp_rw [add_mul]
  exact integral_add (hi hf) (hi hg)

private theorem eq_of_planeFourier_eq {f g : Plane → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hfc : Continuous f) (hgc : Continuous g) {A B : ℝ}
    (hA : ∀ z, ‖f z‖ ≤ A) (hB : ∀ z, ‖g z‖ ≤ B)
    (h : ∀ ξ, planeFourier f ξ = planeFourier g ξ) : f = g := by
  have hI : Integrable (f - g) := hf.sub hg
  have hLp := memLp_of_integrable_bounded hI
    (fun z => (norm_sub_le (f z) (g z)).trans (add_le_add (hA z) (hB z)))
    (show (1:ℝ) ≤ 2 by norm_num)
  have hZero := ae_eq_zero_of_planeFourier hI (by simpa using hLp) (fun ξ => by
    rw [planeFourier_sub hf hg, h, sub_self])
  exact (hfc.ae_eq_iff_eq volume hgc).mp (hZero.mono fun z hz => sub_eq_zero.mp hz)

private theorem continuous_weightedTranslate {X : Type*} [MeasurableSpace X] {m : Measure X}
    {g : X → ℂ} (hgm : Measurable g) (hg : Integrable g m)
    {ϕ : X → Plane} (hϕ : Measurable ϕ) {f : Plane → ℂ} (hf : Continuous f)
    {B : ℝ} (hB : ∀ z, ‖f z‖ ≤ B) :
    Continuous (fun z => ∫ t, g t * f (z - ϕ t) ∂m) := by
  apply continuous_of_dominated (bound := fun t => ‖g t‖ * B)
  · intro z
    exact (hgm.mul (hf.measurable.comp (measurable_const.sub hϕ))).aestronglyMeasurable
  · intro z
    exact Filter.Eventually.of_forall fun t => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  · exact hg.norm.mul_const B
  · exact Filter.Eventually.of_forall fun t => continuous_const.mul
      (hf.comp (continuous_id.sub continuous_const))

private theorem norm_weightedTranslate_le {X : Type*} [MeasurableSpace X] {m : Measure X}
    {g : X → ℂ} (hg : Integrable g m) (ϕ : X → Plane) {f : Plane → ℂ}
    {B : ℝ} (hB : ∀ z, ‖f z‖ ≤ B) (z : Plane) :
    ‖∫ t, g t * f (z - ϕ t) ∂m‖ ≤ (∫ t, ‖g t‖ ∂m) * B := by
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (hg.norm.mul_const B)
  exact Filter.Eventually.of_forall fun t => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

/-- The signed shell in physical space, including the smooth mass correction. -/
noncomputable def annulusMeasureApply (μ : AnnulusMeasure) (r : ℝ) (f : Plane → ℂ)
    (z : Plane) : ℂ :=
  (∫ t : ℝ, μ.curve t * f (z - parabola (r*t))) +
    (∫ y : Plane, μ.spatial y * f (z - parabolicDilation r y))

private theorem integrable_annulusMeasureApply (μ : AnnulusMeasure) (r : ℝ)
    {f : Plane → ℂ} (hf : Integrable f) : Integrable (annulusMeasureApply μ r f) := by
  have hϕ : Measurable (fun t : ℝ => parabola (r*t)) := by unfold parabola; fun_prop
  exact (integrable_weightedTranslate_joint μ.curve.integrable hϕ hf).integral_prod_right.add
    (integrable_weightedTranslate_joint μ.spatial.integrable
      (parabolicDilation r).continuous.measurable hf).integral_prod_right

private theorem continuous_annulusMeasureApply (μ : AnnulusMeasure) (r : ℝ)
    {f : Plane → ℂ} (hf : Continuous f) {B : ℝ} (hB : ∀ z, ‖f z‖ ≤ B) :
    Continuous (annulusMeasureApply μ r f) := by
  have hϕ : Measurable (fun t : ℝ => parabola (r*t)) := by unfold parabola; fun_prop
  exact (continuous_weightedTranslate μ.curve.continuous.measurable μ.curve.integrable hϕ hf hB).add
    (continuous_weightedTranslate μ.spatial.continuous.measurable μ.spatial.integrable
      (parabolicDilation r).continuous.measurable hf hB)

private theorem norm_annulusMeasureApply_le (μ : AnnulusMeasure) (r : ℝ) {f : Plane → ℂ}
    {B : ℝ} (hB : ∀ z, ‖f z‖ ≤ B) (z : Plane) :
    ‖annulusMeasureApply μ r f z‖ ≤
      ((∫ t : ℝ, ‖μ.curve t‖) + (∫ y : Plane, ‖μ.spatial y‖))*B := by
  unfold annulusMeasureApply
  rw [add_mul]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_weightedTranslate_le μ.curve.integrable _ hB z)
      (norm_weightedTranslate_le μ.spatial.integrable _ hB z))

private theorem planeFourier_annulusMeasureApply (μ : AnnulusMeasure) (r : ℝ)
    {f : Plane → ℂ} (hf : Integrable f) (ξ : Plane) :
    planeFourier (annulusMeasureApply μ r f) ξ =
      annulusMeasureSymbol μ (parabolicDilation r ξ) * planeFourier f ξ := by
  let ϕ₁ (t : ℝ) := parabola (r*t)
  let ϕ₂ := parabolicDilation r
  have hϕ₁ : Measurable ϕ₁ := by unfold ϕ₁ parabola; fun_prop
  have hϕ₂ : Measurable ϕ₂ := ϕ₂.continuous.measurable
  have hK₁ := (integrable_weightedTranslate_joint (μ.curve.integrable (μ := volume)) hϕ₁ hf).integral_prod_right
  have hK₂ := (integrable_weightedTranslate_joint (μ.spatial.integrable (μ := volume)) hϕ₂ hf).integral_prod_right
  unfold annulusMeasureApply
  rw [planeFourier_add hK₁ hK₂,
    planeFourier_weightedTranslate μ.curve.integrable hϕ₁ hf,
    planeFourier_weightedTranslate μ.spatial.integrable hϕ₂ hf]
  have hphi (t : ℝ) : ϕ₁ t = parabolicDilation r (parabola t) := by
    apply Prod.ext <;> simp [ϕ₁,parabola]; ring
  unfold ϕ₂
  simp_rw [hphi, planePairing_dilation, annulusMeasureSymbol, add_mul]

private theorem continuous_planeConvolution {K f : Plane → ℂ} (hf : Measurable f)
    (hfi : Integrable f) (hK : Continuous K) {B : ℝ} (hB : ∀ z, ‖K z‖ ≤ B) :
    Continuous (planeConvolution K f) :=
  continuous_weightedTranslate hf hfi measurable_id hK hB

private theorem planeConvolution_relativeBand_eq_lowPass_sub (μ : AnnulusMeasure)
    {r : ℝ} (hr : 0 < r) (j : ℤ) {f : Plane → ℂ} (hfc : Continuous f) (hfi : Integrable f)
    {B : ℝ} (hB : ∀ z, ‖f z‖ ≤ B) :
    let s := r*(2:ℝ)^(-j)
    planeConvolution (relativeBandKernel μ r j) f =
      planeConvolution (parabolicScaledKernel parabolicLowPassBump s) (annulusMeasureApply μ r f) -
      planeConvolution (parabolicScaledKernel parabolicLowPassBump (2*s)) (annulusMeasureApply μ r f) := by
  let s := r*(2:ℝ)^(-j)
  let F := annulusMeasureApply μ r f
  let G := planeConvolution (relativeBandKernel μ r j) f
  let L (v : ℝ) := parabolicScaledKernel parabolicLowPassBump v
  let P (v : ℝ) := planeConvolution (L v) F
  change G = P s - P (2*s)
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₂ : 0 < 2*s := by positivity
  have hLm (v : ℝ) : Continuous (L v) := continuous_parabolicScaledKernel _ _
  have hFn := integrable_annulusMeasureApply μ r hfi
  have hFc := continuous_annulusMeasureApply μ r hfc hB
  have hKi := relativeBandKernel_integrable μ hr j
  have hLi {v : ℝ} (hv : 0 < v) : Integrable (L v) := integrable_parabolicScaledKernel _ hv
  have hPi {v : ℝ} (hv : 0 < v) : Integrable (P v) := planeConvolution_integrable (hLi hv) hFn
  have hLc {v : ℝ} (hv : 0 < v) : ∃ C : ℝ, ∀ z, ‖L v z‖ ≤ C :=
    ⟨_, norm_parabolicScaledKernel_le parabolicLowPassBump hv⟩
  rcases hLc hs with ⟨A,hA⟩
  rcases hLc hs₂ with ⟨A',hA'⟩
  have hPc := (continuous_planeConvolution hFc.measurable hFn (hLm s) hA).sub
    (continuous_planeConvolution hFc.measurable hFn (hLm (2*s)) hA')
  obtain ⟨C,hC⟩ := norm_relativeBandKernel_bound μ hr j
  have hϕ : Measurable (fun t : ℝ => parabola (r*t)) := by unfold parabola; fun_prop
  have hKc : Continuous (relativeBandKernel μ r j) :=
    (continuous_weightedTranslate μ.curve.continuous.measurable μ.curve.integrable hϕ
      (continuous_parabolicScaledKernel relativeBandBump s)
      (norm_parabolicScaledKernel_le relativeBandBump hs)).add
    (continuous_weightedTranslate μ.spatial.continuous.measurable μ.spatial.integrable
      (parabolicDilation r).continuous.measurable
      (continuous_parabolicScaledKernel relativeBandBump s)
      (norm_parabolicScaledKernel_le relativeBandBump hs))
  have hGc := continuous_planeConvolution hfc.measurable hfi hKc hC
  apply eq_of_planeFourier_eq (planeConvolution_integrable hKi hfi) ((hPi hs).sub (hPi hs₂)) hGc hPc
    (fun z => norm_planeConvolution_bound hfi hC z)
    (fun z => (norm_sub_le _ _).trans (add_le_add (norm_planeConvolution_bound hFn hA z)
      (norm_planeConvolution_bound hFn hA' z)))
  intro ξ
  change planeFourier G ξ = planeFourier (P s-P (2*s)) ξ
  rw [planeFourier_sub (hPi hs) (hPi hs₂)]
  unfold G P
  rw [planeConvolution_fourier hKi hfi,planeConvolution_fourier (hLi hs) hFn,
    planeConvolution_fourier (hLi hs₂) hFn,planeFourier_relativeBandKernel_eq μ hr,
    planeFourier_annulusMeasureApply μ r hfi]
  unfold L
  rw [planeFourier_scaledKernel _ hs,planeFourier_scaledKernel _ hs₂]
  simp only [planeFourier_parabolicLowPassBump, parabolicDilation_comp]
  dsimp only [s]
  ring

private theorem planeConvolution_scaledKernel_eq (ψ : 𝓢(Plane,ℂ)) {s : ℝ} (hs : 0 < s)
    {f : Plane → ℂ} (hf : Measurable f) (z : Plane) :
    planeConvolution (parabolicScaledKernel ψ s) f z =
      ∫ u : Plane, f (z - parabolicDilation s u) * ψ u := by
  let F (y : Plane) := f (z-y) * parabolicScaledKernel ψ s y
  have hFm : Measurable F :=
    (hf.comp (measurable_const.sub measurable_id)).mul (continuous_parabolicScaledKernel _ _).measurable
  have hpre : planeConvolution (parabolicScaledKernel ψ s) f z = ∫ y : Plane, F y := by
    rw [← ((volume : Measure Plane).measurePreserving_sub_left z).integral_comp
      (MeasurableEquiv.subLeft z).measurableEmbedding]
    simp [F, planeConvolution]
  have hscale := integral_parabolicDilation hFm.stronglyMeasurable hs
  have hcancel (u : Plane) : parabolicDilation s⁻¹ (parabolicDilation s u) = u := by
    rw [parabolicDilation_comp, inv_mul_cancel₀ hs.ne']
    rcases u with ⟨x,y⟩
    simp
  have he : (∫ u : Plane, F (parabolicDilation s u)) =
      (s^3)⁻¹ • ∫ u : Plane, f (z - parabolicDilation s u) * ψ u := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with u
    change f (z-parabolicDilation s u) * (s⁻¹^3 • ψ (parabolicDilation s⁻¹ (parabolicDilation s u))) = _
    rw [hcancel,mul_smul_comm,inv_pow]
  rw [hpre]
  exact smul_right_injective ℂ (by positivity : 0 < (s^3)⁻¹).ne' (hscale.symm.trans he)

private theorem tendsto_planeConvolution_lowPass_small {s : ℕ → ℝ}
    (hs : ∀ n, 0 < s n) (hlim : Tendsto s atTop (𝓝 0))
    {f : Plane → ℂ} (hfc : Continuous f) {B : ℝ} (hB : ∀ z, ‖f z‖ ≤ B) (z : Plane) :
    Tendsto (fun n => planeConvolution (parabolicScaledKernel parabolicLowPassBump (s n)) f z)
      atTop (𝓝 (f z)) := by
  simp_rw [planeConvolution_scaledKernel_eq _ (hs _) hfc.measurable]
  have hI : (∫ u : Plane, f z * parabolicLowPassBump u) = f z := by
    rw [integral_const_mul,integral_parabolicLowPassBump,mul_one]
  rw [← hI]
  apply tendsto_integral_filter_of_dominated_convergence (fun u : Plane => B * ‖parabolicLowPassBump u‖)
  · exact Filter.Eventually.of_forall fun n =>
      ((hfc.measurable.comp (measurable_const.sub (parabolicDilation (s n)).continuous.measurable)).mul
        parabolicLowPassBump.continuous.measurable).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun n => Filter.Eventually.of_forall fun u => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  · exact parabolicLowPassBump.integrable.norm.const_mul _
  · filter_upwards with u
    have hu : Continuous (fun v : ℝ => f (z-parabolicDilation v u) * parabolicLowPassBump u) := by
      simp only [parabolicDilation_apply]
      fun_prop
    have ht := (hu.tendsto 0).comp hlim
    simpa [Function.comp_def,parabolicDilation_apply,show ((0,0):Plane) = 0 by rfl] using ht

private theorem tendsto_planeConvolution_lowPass_large {s : ℕ → ℝ}
    (hs : ∀ n, 0 < s n) (hlim : Tendsto s atTop atTop)
    {f : Plane → ℂ} (hfi : Integrable f) (z : Plane) :
    Tendsto (fun n => planeConvolution (parabolicScaledKernel parabolicLowPassBump (s n)) f z)
      atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    norm_planeConvolution_bound hfi (norm_parabolicScaledKernel_le parabolicLowPassBump (hs n)) z) ?_
  have hInv : Tendsto (fun n => (s n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hlim
  simpa only [zero_pow (by decide : (3:ℕ) ≠ 0),zero_mul] using
    ((hInv.pow 3).mul_const (SchwartzMap.seminorm ℝ 0 0 parabolicLowPassBump)).mul_const
      (∫ y, ‖f y‖)

private theorem tendsto_relativeBand_sum (μ : AnnulusMeasure) {r : ℝ} (hr : 0 < r)
    {f : Plane → ℂ} (hfc : Continuous f) (hfi : Integrable f) {B : ℝ}
    (hB : ∀ z, ‖f z‖ ≤ B) (z : Plane) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.Ico (-(n:ℤ)) n,
      planeConvolution (relativeBandKernel μ r j) f z)
      atTop (𝓝 (annulusMeasureApply μ r f z)) := by
  let F := annulusMeasureApply μ r f
  let P (j : ℤ) := planeConvolution (parabolicScaledKernel parabolicLowPassBump (r*(2:ℝ)^(-j))) F z
  have hterm (j : ℤ) : planeConvolution (relativeBandKernel μ r j) f z = P j - P (j-1) := by
    rw [congrFun (planeConvolution_relativeBand_eq_lowPass_sub μ hr j hfc hfi hB) z]
    change P j - planeConvolution (parabolicScaledKernel parabolicLowPassBump
      (2*(r*(2:ℝ)^(-j)))) F z = P j - P (j-1)
    unfold P
    rw [show -(j-1) = -j+1 by omega, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one]
    congr 2
    ring
  have hsum (n : ℕ) : (∑ j ∈ Finset.Ico (-(n:ℤ)) n,
        planeConvolution (relativeBandKernel μ r j) f z) = P ((n:ℤ)-1)-P (-(n:ℤ)-1) := by
    simp_rw [hterm]
    have h := Finset.sum_Ico_int_sub n (fun j => -P (j-1))
    simpa only [show ∀ j : ℤ, j + 1 - 1 = j by omega, neg_sub_neg] using h
  simp_rw [hsum]
  have hFc := continuous_annulusMeasureApply μ r hfc hB
  have hFi := integrable_annulusMeasureApply μ r hfi
  have hFb := norm_annulusMeasureApply_le μ r hB
  have hs (n : ℕ) : r*(2:ℝ)^(-((n:ℤ)-1)) = (r*2)*((2:ℝ)⁻¹)^n := by
    rw [show -((n:ℤ)-1) = -(n:ℤ)+1 by omega, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
      zpow_one,zpow_neg,zpow_natCast,inv_pow]
    ring
  have hl (n : ℕ) : r*(2:ℝ)^(-(-(n:ℤ)-1)) = (r*2)*(2:ℝ)^n := by
    rw [show -(-(n:ℤ)-1) = (n:ℤ)+1 by omega, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
      zpow_one,zpow_natCast]
    ring
  have ht₁ : Tendsto (fun n : ℕ => P ((n:ℤ)-1)) atTop (𝓝 (F z)) := by
    unfold P
    simp_rw [hs]
    apply tendsto_planeConvolution_lowPass_small (fun _ => by positivity) _ hFc hFb z
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
      (by norm_num : (2:ℝ)⁻¹ < 1)).const_mul (r*2)
  have ht₂ : Tendsto (fun n : ℕ => P (-(n:ℤ)-1)) atTop (𝓝 0) := by
    unfold P
    simp_rw [hl]
    apply tendsto_planeConvolution_lowPass_large (fun _ => by positivity) _ hFi z
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop (by positivity)
  simpa using ht₁.sub ht₂

private theorem summable_relativeBand_constants {C c : ℝ} (hc : 0 < c) :
    Summable (fun j : ℤ => C*(1+(j.natAbs:ℝ))*(2:ℝ)^(-c*(j.natAbs:ℝ))) := by
  let q : ℝ := (2:ℝ)^(-c)
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg (by dsimp [q]; positivity)]
    change (2:ℝ)^(-c) < 1
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) (neg_lt_zero.mpr hc)
    simpa using h
  have hn : Summable (fun n : ℕ => C*(1+(n:ℝ))*(2:ℝ)^(-c*(n:ℝ))) := by
    have he (n : ℕ) : C*(1+(n:ℝ))*(2:ℝ)^(-c*(n:ℝ)) = C*(q^n + (n:ℝ)*q^n) := by
      rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
      change C * (1 + (n:ℝ)) * q^n = _
      ring
    simp_rw [he]
    have hg := summable_geometric_of_norm_lt_one hq
    have hp := summable_pow_mul_geometric_of_norm_lt_one 1 hq
    exact (hg.add (by simpa only [pow_one] using hp)).mul_left C
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa using hn, by simpa using hn⟩

private theorem exists_subset_symmetric_Ico (J : Finset ℤ) :
    ∃ n : ℕ, J ⊆ Finset.Ico (-(n:ℤ)) n := by
  obtain ⟨N,hN⟩ := J.bddAbove
  obtain ⟨M,hM⟩ := J.bddBelow
  refine ⟨N.natAbs + M.natAbs + 1, fun j hj => Finset.mem_Ico.mpr ?_⟩
  have h₁ := hN hj
  have h₂ := hM hj
  omega

private theorem eLpNorm_iSup_monotone {G : ℕ → Plane → ℝ≥0∞}
    (hG : ∀ n, Measurable (G n)) (hmono : Monotone G) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun z => ⨆ n, G n z) (ENNReal.ofReal p) volume =
      ⨆ n, eLpNorm (G n) (ENNReal.ofReal p) volume := by
  have hp₀ := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hp₁ := ENNReal.ofReal_ne_top (r := p)
  have hn {F : Plane → ℝ≥0∞} (hF : Measurable F) :
      eLpNorm F (ENNReal.ofReal p) volume = (∫⁻ z, F z ^ p)^(1/p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp₁ hF.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp.le]
    simp only [enorm_eq_self]
  rw [hn (Measurable.iSup hG)]
  simp_rw [hn (hG _)]
  have hr (z : Plane) : (⨆ n, G n z)^p = ⨆ n, G n z ^ p :=
    (ENNReal.orderIsoRpow p hp).map_iSup _
  simp_rw [hr]
  rw [lintegral_iSup (fun n => (hG n).pow_const p) (fun m n h z =>
    ENNReal.rpow_le_rpow (hmono h z) hp.le)]
  exact (ENNReal.orderIsoRpow (1/p) (one_div_pos.mpr hp)).map_iSup _

private theorem eLpNorm_tsum_bands_le {G : ℤ → Plane → ℝ≥0∞}
    (hG : ∀ j, Measurable (G j)) {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun z => ∑' j, G j z) (ENNReal.ofReal p) volume ≤
      ∑' j, eLpNorm (G j) (ENNReal.ofReal p) volume := by
  let I (n : ℕ) := Finset.Ico (-(n:ℤ)) n
  have hI : Monotone I := by
    intro m n hmn j hj
    have h := Finset.mem_Ico.mp hj
    exact Finset.mem_Ico.mpr (by omega)
  let F (n : ℕ) (z : Plane) := ∑ j ∈ I n, G j z
  have hF (n : ℕ) : Measurable (F n) := Finset.measurable_sum _ fun j _ => hG j
  have hmono : Monotone F := fun m n h z => Finset.sum_le_sum_of_subset (hI h)
  have hp₀ : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le
  simp_rw [ENNReal.tsum_eq_iSup_sum' I exists_subset_symmetric_Ico]
  change eLpNorm (fun z => ⨆ n, F n z) (ENNReal.ofReal p) volume ≤ _
  rw [eLpNorm_iSup_monotone hF hmono (zero_lt_one.trans hp)]
  apply iSup_le
  intro n
  rw [show F n = ∑ j ∈ I n, G j by funext z; exact (Finset.sum_apply _ _ _).symm]
  exact (eLpNorm_sum_le hp₀).trans (le_iSup (fun n => ∑ j ∈ I n, eLpNorm (G j) _ volume) n)

private theorem annulusMeasure_consecutive_maximal_bounded (μ : AnnulusMeasure) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Finset ℤ) {f : Plane → ℂ} (hfc : Continuous f),
      Integrable f → (∃ B : ℝ, ∀ z, ‖f z‖ ≤ B) →
      eLpNorm (fun z => ⨆ a : ℤ × ℤ,
        ‖∑ i ∈ I.filter (fun i => a.1 ≤ i ∧ i ≤ a.2), annulusMeasureApply μ ((2:ℝ)^i) f z‖ₑ)
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C,c,hC,hc,h⟩ := relativeBand_consecutive_maximal_Lp μ hp
  let D (j : ℤ) := C*(1+(j.natAbs:ℝ))*(2:ℝ)^(-c*(j.natAbs:ℝ))
  have hD : Summable D := summable_relativeBand_constants hc
  have hD₀ : 0 ≤ ∑' j, D j := tsum_nonneg fun j => by dsimp [D]; positivity
  refine ⟨1 + ∑' j, D j, by linarith, ?_⟩
  intro I f hfc hfi ⟨B,hB⟩
  let p₀ := ENNReal.ofReal p
  let J (a : ℤ × ℤ) := I.filter (fun i => a.1 ≤ i ∧ i ≤ a.2)
  let T (i : ℤ) := annulusMeasureApply μ ((2:ℝ)^i) f
  let F (j i : ℤ) := planeConvolution (relativeBandKernel μ ((2:ℝ)^i) j) f
  let G (j : ℤ) (z : Plane) := ⨆ a : ℤ × ℤ, ‖∑ i ∈ J a, F j i z‖ₑ
  let H (z : Plane) := ⨆ a : ℤ × ℤ, ‖∑ i ∈ J a, T i z‖ₑ
  have hfLp := memLp_of_integrable_bounded hfi hB hp.le
  have hG (j : ℤ) : Measurable (G j) := Measurable.iSup fun a =>
    (Finset.measurable_sum _ fun i _ =>
      planeConvolution_measurable (relativeBandKernel_measurable μ _ j) hfc.measurable).enorm
  have hH : Measurable H := Measurable.iSup fun a =>
    (Finset.measurable_sum _ fun i _ => (continuous_annulusMeasureApply μ _ hfc hB).measurable).enorm
  have hpoint (z : Plane) : H z ≤ ∑' j, G j z := by
    apply iSup_le
    intro a
    have hlim : Tendsto (fun n : ℕ => ∑ j ∈ Finset.Ico (-(n:ℤ)) n, ∑ i ∈ J a, F j i z)
        atTop (𝓝 (∑ i ∈ J a, T i z)) := by
      simp_rw [Finset.sum_comm (s := Finset.Ico _ _)]
      exact tendsto_finsetSum _ fun i _ => tendsto_relativeBand_sum μ (by positivity) hfc hfi hB z
    apply le_of_tendsto hlim.enorm
    exact Filter.Eventually.of_forall fun n => (enorm_sum_le _ _).trans
      ((Finset.sum_le_sum fun j _ => le_iSup (fun a => ‖∑ i ∈ J a, F j i z‖ₑ) a).trans
        (ENNReal.sum_le_tsum _))
  calc
    eLpNorm H p₀ volume ≤ eLpNorm (fun z => ∑' j, G j z) p₀ volume :=
      eLpNorm_mono_enorm_ae hH.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by simpa using hpoint z)
    _ ≤ ∑' j, eLpNorm (G j) p₀ volume := eLpNorm_tsum_bands_le hG hp
    _ ≤ ∑' j, ENNReal.ofReal (D j) * eLpNorm f p₀ volume :=
      ENNReal.tsum_le_tsum fun j => h j I hfc.measurable hfi hfLp
    _ ≤ ENNReal.ofReal (1+∑' j, D j) * eLpNorm f p₀ volume := by
      rw [ENNReal.tsum_mul_right,← ENNReal.ofReal_tsum_of_nonneg (fun j => by dsimp [D]; positivity) hD]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

/-- An integrable weight on a measurable family of translations acts boundedly on Lp. -/
theorem weightedTranslate_Lp {X : Type*} [MeasurableSpace X] {m : Measure X}
    [SFinite m] {g : X → ℂ} (hgm : Measurable g) (hg : Integrable g m)
    {ϕ : X → Plane} (hϕ : Measurable ϕ) {f : Plane → ℂ} (hfm : Measurable f)
    {p : ℝ} (hp : 1 < p) (hf : MemLp f (ENNReal.ofReal p) volume) :
    (∀ᵐ z : Plane ∂volume, Integrable (fun t => g t * f (z-ϕ t)) m) ∧
    eLpNorm (fun z => ∫ t, g t * f (z-ϕ t) ∂m) (ENNReal.ofReal p) volume ≤
      (∫⁻ t, ‖g t‖ₑ ∂m) * eLpNorm f (ENNReal.ofReal p) volume := by
  let ν := m.withDensity fun t => ‖g t‖ₑ
  let M := ∫⁻ t, ‖g t‖ₑ ∂m
  have hν : ν univ = M := by rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hM : M < ⊤ := hg.hasFiniteIntegral
  let : IsFiniteMeasure ν := ⟨hν ▸ hM⟩
  let A (z : Plane) := ∫⁻ t, ‖f (z-ϕ t)‖ₑ ^ p ∂ν
  let L := ∫⁻ z : Plane, ‖f z‖ₑ ^ p
  have hp' : 0 < p := zero_lt_one.trans hp
  have hp₀ := ENNReal.ofReal_ne_zero_iff.mpr hp'
  have hp₁ := ENNReal.ofReal_ne_top (r := p)
  have hLp : eLpNorm f (ENNReal.ofReal p) volume = L^(1/p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp₁ hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp'.le]
  have hL : L < ⊤ := by
    have h := hf.eLpNorm_lt_top
    rw [hLp] at h
    by_contra! hh
    rw [top_le_iff.mp hh, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp')] at h
    exact lt_irrefl _ h
  let J (a : Plane × X) := ‖f (a.1 - ϕ a.2)‖ₑ ^ p
  have hJ : Measurable J :=
    ((hfm.comp (measurable_fst.sub (hϕ.comp measurable_snd))).enorm).pow_const _
  have hA : Measurable A := hJ.lintegral_prod_right
  have hIA : (∫⁻ z : Plane, A z) = M * L := by
    change (∫⁻ z : Plane, ∫⁻ t, J (z,t) ∂ν) = _
    have htr (t : X) : (∫⁻ z : Plane, J (z,t)) = L := by
      change (∫⁻ z : Plane, ‖f (z-ϕ t)‖ₑ ^ p) = _
      exact (measurePreserving_add_right (volume : Measure Plane) (-ϕ t)).lintegral_comp
        ((hfm.enorm).pow_const _)
    calc
      _ = (∫⁻ t, ∫⁻ z : Plane, J (z,t) ∂volume ∂ν) :=
        lintegral_lintegral_swap (μ := volume) (ν := ν) (f := fun z t => J (z,t)) hJ.aemeasurable
      _ = _ := by simp [htr,hν,mul_comm]
  let q := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hpq' : (1/q)*p = p-1 := by
    have he := hpq.inv_add_inv_eq_one
    rw [← one_div,← one_div] at he
    calc
      (1/q)*p = (1-1/p)*p := by congr 1; linarith
      _ = _ := by field_simp
  have hbound (z : Plane) :
      (∫⁻ t, ‖g t * f (z-ϕ t)‖ₑ ∂m) ≤ A z^(1/p) * M^(1/q) := by
    have hZ : Measurable (fun t => ‖f (z-ϕ t)‖ₑ) :=
      (hfm.comp (measurable_const.sub hϕ)).enorm
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hZ.aemeasurable
      (g := fun _ => 1) aemeasurable_const
    simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_const,hν] at h
    rw [show (∫⁻ t, ‖g t * f (z-ϕ t)‖ₑ ∂m) = ∫⁻ t, ‖f (z-ϕ t)‖ₑ ∂ν by
      rw [lintegral_withDensity_eq_lintegral_mul m hgm.enorm hZ]
      simp only [Pi.mul_apply,enorm_mul]]
    simpa only [one_mul] using h
  refine ⟨?_,?_⟩
  · have hFin := ae_lt_top' hA.aemeasurable (hIA.trans_lt (ENNReal.mul_lt_top hM hL)).ne
    filter_upwards [hFin] with z hz
    refine ⟨(hgm.mul (hfm.comp (measurable_const.sub hϕ))).aestronglyMeasurable, ?_⟩
    exact (hbound z).trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp'.le) hz.ne)
      (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hpq.symm.nonneg) hM.ne))
  · have hT := measurable_weightedTranslate (m := m) hgm hϕ hfm
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp₁ hT.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp'.le,hLp]
    have hpow (z : Plane) : ‖∫ t, g t * f (z-ϕ t) ∂m‖ₑ ^ p ≤ M^(p-1) * A z := by
      refine (ENNReal.rpow_le_rpow ((enorm_integral_le_lintegral_enorm (μ := m) (fun t => g t * f (z-ϕ t))).trans (hbound z)) hp'.le).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp'.le,← ENNReal.rpow_mul,← ENNReal.rpow_mul,
        one_div_mul_cancel hp'.ne',hpq',ENNReal.rpow_one,mul_comm]
    have htotal := lintegral_mono (μ := volume) hpow
    have hMp : M^(p-1)*M = M^p := by
      simpa only [ENNReal.rpow_one, show p-1+1=p by ring] using
        (ENNReal.rpow_add_of_nonneg (x := M) (p-1) 1 (sub_nonneg.mpr hp.le) (by norm_num)).symm
    rw [lintegral_const_mul'' _ hA.aemeasurable,hIA,← mul_assoc,hMp] at htotal
    refine (ENNReal.rpow_le_rpow htotal (one_div_nonneg.mpr hp'.le)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp'.le),← ENNReal.rpow_mul,
      mul_one_div_cancel hp'.ne',ENNReal.rpow_one]

private theorem annulusMeasureApply_measurable (μ : AnnulusMeasure) (r : ℝ) {f : Plane → ℂ}
    (hf : Measurable f) : Measurable (annulusMeasureApply μ r f) := by
  have hϕ : Measurable (fun t : ℝ => parabola (r*t)) := by unfold parabola; fun_prop
  exact (measurable_weightedTranslate μ.curve.continuous.measurable hϕ hf).add
    (measurable_weightedTranslate μ.spatial.continuous.measurable
      (parabolicDilation r).continuous.measurable hf)

private theorem annulusMeasureApply_Lp (μ : AnnulusMeasure) (r : ℝ) {f : Plane → ℂ}
    (hf : Measurable f) {p : ℝ} (hp : 1 < p) (hfp : MemLp f (ENNReal.ofReal p) volume) :
    (∀ᵐ z : Plane ∂volume,
      Integrable (fun t : ℝ => μ.curve t * f (z - parabola (r*t))) ∧
      Integrable (fun y : Plane => μ.spatial y * f (z - parabolicDilation r y))) ∧
    eLpNorm (annulusMeasureApply μ r f) (ENNReal.ofReal p) volume ≤
      ((∫⁻ t : ℝ, ‖μ.curve t‖ₑ) + (∫⁻ y : Plane, ‖μ.spatial y‖ₑ)) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  have hϕ : Measurable (fun t : ℝ => parabola (r*t)) := by unfold parabola; fun_prop
  obtain ⟨h₁,h₁p⟩ := weightedTranslate_Lp (m := volume) μ.curve.continuous.measurable μ.curve.integrable hϕ hf hp hfp
  obtain ⟨h₂,h₂p⟩ := weightedTranslate_Lp (m := volume) μ.spatial.continuous.measurable μ.spatial.integrable
    (parabolicDilation r).continuous.measurable hf hp hfp
  refine ⟨h₁.and h₂,?_⟩
  rw [add_mul]
  have hpp : 1 ≤ ENNReal.ofReal p := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  refine (eLpNorm_add_le (μ := volume) (f := fun z => ∫ t : ℝ, μ.curve t * f (z - parabola (r*t)))
    (g := fun z => ∫ y : Plane, μ.spatial y * f (z - parabolicDilation r y)) hpp).trans ?_
  exact add_le_add h₁p h₂p

private theorem ae_annulusMeasureApply_sub (μ : AnnulusMeasure) (r : ℝ)
    {f g : Plane → ℂ} (hf : Measurable f) (hg : Measurable g) {p : ℝ}
    (hp : 1 < p) (hfp : MemLp f (ENNReal.ofReal p) volume) (hgp : MemLp g (ENNReal.ofReal p) volume) :
    annulusMeasureApply μ r (f-g) =ᵐ[volume] annulusMeasureApply μ r f - annulusMeasureApply μ r g := by
  filter_upwards [(annulusMeasureApply_Lp μ r hf hp hfp).1,
    (annulusMeasureApply_Lp μ r hg hp hgp).1] with z h₁ h₂
  simp only [annulusMeasureApply,Pi.sub_apply,mul_sub,integral_sub h₁.1 h₂.1,integral_sub h₁.2 h₂.2]
  abel

private theorem eLpNorm_annulusMeasure_consecutive_finite (μ : AnnulusMeasure) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Finset ℤ) {f : Plane → ℂ},
      Measurable f → MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (fun z => ⨆ a : ℤ × ℤ,
        ‖∑ i ∈ I.filter (fun i => a.1 ≤ i ∧ i ≤ a.2), annulusMeasureApply μ ((2:ℝ)^i) f z‖ₑ)
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C,hC,hbound⟩ := annulusMeasure_consecutive_maximal_bounded μ hp
  refine ⟨C,hC,?_⟩
  intro I f hf hfp
  let p₀ := ENNReal.ofReal p
  let M := (∫⁻ t : ℝ, ‖μ.curve t‖ₑ) + (∫⁻ y : Plane, ‖μ.spatial y‖ₑ)
  have hM : M < ⊤ := ENNReal.add_lt_top.2
    ⟨μ.curve.integrable.hasFiniteIntegral,μ.spatial.integrable.hasFiniteIntegral⟩
  have hpp : 1 ≤ p₀ := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  let T (u : Plane → ℂ) (i : ℤ) := annulusMeasureApply μ ((2:ℝ)^i) u
  let J (a : ℤ × ℤ) := I.filter (fun i => a.1 ≤ i ∧ i ≤ a.2)
  let H (u : Plane → ℂ) (z : Plane) := ⨆ a : ℤ × ℤ, ‖∑ i ∈ J a, T u i z‖ₑ
  have hH {u : Plane → ℂ} (hu : Measurable u) : Measurable (H u) :=
    Measurable.iSup fun a => (Finset.measurable_sum _ fun i _ =>
      annulusMeasureApply_measurable μ _ hu).enorm
  change eLpNorm (H f) p₀ volume ≤ _
  apply ENNReal.le_of_forall_pos_le_add
  intro δ hδ _
  let K : ℝ≥0∞ := ENNReal.ofReal C + I.card * M
  have hK₀ : K ≠ 0 := (show 0 < K from
    (ENNReal.ofReal_pos.mpr hC).trans_le le_self_add).ne'
  have hK₁ : K ≠ ⊤ := (ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top (by simp) hM⟩).ne
  have hε : (δ:ℝ≥0∞)/K ≠ 0 := (ENNReal.div_pos (by simpa using hδ.ne') hK₁).ne'
  obtain ⟨g,hgc,hfg,hg,hgp⟩ := hfp.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofReal_ne_top hε
  have hgB : ∃ B : ℝ, ∀ z, ‖g z‖ ≤ B := by
    obtain ⟨B,hB⟩ := hgc.isCompact.exists_bound_of_continuousOn hg.continuousOn
    refine ⟨max B 0,fun z => ?_⟩
    by_cases hz : z ∈ tsupport g
    · exact (hB z hz).trans (le_max_left ..)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  let E (z : Plane) := ∑ i ∈ I, ‖T (f-g) i z‖ₑ
  have hE : Measurable E := Finset.measurable_sum _ fun i _ =>
    (annulusMeasureApply_measurable μ _ (hf.sub hg.measurable)).enorm
  have hAE : ∀ᵐ z : Plane ∂volume, H f z ≤ H g z + E z := by
    have hs := ae_all_iff.2 fun i : ℤ => ae_annulusMeasureApply_sub μ ((2:ℝ)^i) hf hg.measurable hp hfp hgp
    filter_upwards [hs] with z hz
    apply iSup_le
    intro a
    have he (i : ℤ) : T f i z = T g i z + T (f-g) i z := by
      have hi : T (f-g) i z = T f i z - T g i z := hz i
      rw [hi]
      abel
    change ‖∑ i ∈ J a, T f i z‖ₑ ≤ _
    simp_rw [he]
    rw [Finset.sum_add_distrib]
    refine (enorm_add_le _ _).trans (add_le_add (le_iSup (fun a => ‖∑ i ∈ J a, T g i z‖ₑ) a) ?_)
    exact (enorm_sum_le _ _).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  have hEn : eLpNorm E p₀ volume ≤ (I.card * M)*eLpNorm (f-g) p₀ volume := by
    rw [show E = ∑ i ∈ I, fun z => ‖T (f-g) i z‖ₑ by
      funext z
      unfold E
      rw [Finset.sum_apply]]
    refine (eLpNorm_sum_le hpp).trans ((Finset.sum_le_sum (g := fun _ => M*eLpNorm (f-g) p₀ volume)
      fun i _ => ?_).trans_eq ?_)
    · rw [eLpNorm_enorm_eq_for_measurable (annulusMeasureApply_measurable μ _ (hf.sub hg.measurable))]
      exact (annulusMeasureApply_Lp μ _ (hf.sub hg.measurable) hp (hfp.sub hgp)).2
    · rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
  have hG := hbound I hg (hg.integrable_of_hasCompactSupport hgc) hgB
  have hgn : eLpNorm g p₀ volume ≤ eLpNorm f p₀ volume + eLpNorm (f-g) p₀ volume := by
    have he : g = f + -(f-g) := by abel
    conv_lhs => rw [he]
    simpa only [eLpNorm_neg] using eLpNorm_add_le (μ := volume) (f := f) (g := -(f-g)) hpp
  calc
    eLpNorm (H f) p₀ volume ≤ eLpNorm (H g + E) p₀ volume :=
      eLpNorm_mono_enorm_ae (hH hf).aestronglyMeasurable (by simpa only [enorm_eq_self,Pi.add_apply] using hAE)
    _ ≤ eLpNorm (H g) p₀ volume + eLpNorm E p₀ volume := eLpNorm_add_le hpp
    _ ≤ ENNReal.ofReal C*(eLpNorm f p₀ volume + eLpNorm (f-g) p₀ volume) +
          (I.card*M)*eLpNorm (f-g) p₀ volume :=
      add_le_add (hG.trans (mul_le_mul_right hgn _)) hEn
    _ = ENNReal.ofReal C*eLpNorm f p₀ volume + K*eLpNorm (f-g) p₀ volume := by unfold K; ring
    _ ≤ ENNReal.ofReal C*eLpNorm f p₀ volume + δ := by
      refine add_le_add (le_refl _) ?_
      exact (mul_le_mul_right hfg K).trans_eq (by rw [mul_comm,ENNReal.div_mul_cancel hK₀ hK₁])

/-- Maximal consecutive sums of the physical mass-cancelling shells. -/
theorem annulusMeasure_consecutive_maximal_Lp (μ : AnnulusMeasure) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Plane → ℂ}, Measurable f → MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (fun z => ⨆ a : ℤ × ℤ,
        ‖∑ i ∈ Finset.Icc a.1 a.2, annulusMeasureApply μ ((2:ℝ)^i) f z‖ₑ)
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C,hC,hbound⟩ := eLpNorm_annulusMeasure_consecutive_finite μ hp
  refine ⟨C,hC,?_⟩
  intro f hf hfp
  let T (i : ℤ) := annulusMeasureApply μ ((2:ℝ)^i) f
  let I (n : ℕ) := Finset.Ico (-(n:ℤ)) n
  let H (n : ℕ) (z : Plane) := ⨆ a : ℤ × ℤ,
    ‖∑ i ∈ (I n).filter (fun i => a.1 ≤ i ∧ i ≤ a.2), T i z‖ₑ
  have hIcc (n : ℕ) (a : ℤ × ℤ) :
      (I n).filter (fun i => a.1 ≤ i ∧ i ≤ a.2) =
        Finset.Icc (max (-(n:ℤ)) a.1) (min ((n:ℤ)-1) a.2) := by
    ext i
    simp only [I,Finset.mem_filter,Finset.mem_Ico,Finset.mem_Icc,max_le_iff,le_min_iff]
    omega
  have hEq (z : Plane) : (⨆ a : ℤ × ℤ, ‖∑ i ∈ Finset.Icc a.1 a.2, T i z‖ₑ) = ⨆ n, H n z := by
    apply le_antisymm
    · apply iSup_le
      intro a
      obtain ⟨n,hn⟩ := exists_subset_symmetric_Ico (Finset.Icc a.1 a.2)
      refine (show ‖∑ i ∈ Finset.Icc a.1 a.2, T i z‖ₑ ≤ H n z from ?_).trans (le_iSup (fun n => H n z) n)
      have hF : (I n).filter (fun i => a.1 ≤ i ∧ i ≤ a.2) = Finset.Icc a.1 a.2 := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_Icc]
        exact ⟨And.right,fun hi => ⟨hn (Finset.mem_Icc.mpr hi),hi⟩⟩
      have h := le_iSup (fun a : ℤ × ℤ => ‖∑ i ∈ (I n).filter (fun i => a.1 ≤ i ∧ i ≤ a.2), T i z‖ₑ) a
      rwa [hF] at h
    · refine iSup_le fun n => iSup_le fun a => ?_
      rw [hIcc]
      exact le_iSup (fun a : ℤ × ℤ => ‖∑ i ∈ Finset.Icc a.1 a.2, T i z‖ₑ)
        (max (-(n:ℤ)) a.1,min ((n:ℤ)-1) a.2)
  have hmono : Monotone H := by
    intro m n hmn z
    refine iSup_le fun a => ?_
    rw [hIcc m]
    let b : ℤ × ℤ := (max (-(m:ℤ)) a.1,min ((m:ℤ)-1) a.2)
    have hb : (I n).filter (fun i => b.1 ≤ i ∧ i ≤ b.2) = Finset.Icc b.1 b.2 := by
      ext i
      simp only [b,I,Finset.mem_filter,Finset.mem_Ico,Finset.mem_Icc,max_le_iff,le_min_iff]
      omega
    have h := le_iSup (fun a : ℤ × ℤ => ‖∑ i ∈ (I n).filter (fun i => a.1 ≤ i ∧ i ≤ a.2), T i z‖ₑ) b
    rwa [hb] at h
  have hHm (n : ℕ) : Measurable (H n) :=
    Measurable.iSup fun a => (Finset.measurable_sum _ fun i _ =>
      annulusMeasureApply_measurable μ _ hf).enorm
  change eLpNorm (fun z => ⨆ a : ℤ × ℤ, ‖∑ i ∈ Finset.Icc a.1 a.2, T i z‖ₑ) _ _ ≤ _
  simp_rw [hEq]
  rw [eLpNorm_iSup_monotone hHm hmono (zero_lt_one.trans hp)]
  exact iSup_le fun n => hbound (I n) hf hfp

private theorem annulusMeasure_single_maximal_Lp (μ : AnnulusMeasure) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Plane → ℂ}, Measurable f → MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (fun z => ⨆ i : ℤ, ‖annulusMeasureApply μ ((2:ℝ)^i) f z‖ₑ)
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C,hC,h⟩ := annulusMeasure_consecutive_maximal_Lp μ hp
  refine ⟨C,hC,?_⟩
  intro f hf hfp
  refine (eLpNorm_mono_enorm_ae
    (Measurable.iSup fun _ => (annulusMeasureApply_measurable μ _ hf).enorm).aestronglyMeasurable ?_).trans
    (h hf hfp)
  filter_upwards with z
  simp only [enorm_eq_self]
  refine iSup_le fun i => ?_
  have hi := le_iSup (fun a : ℤ × ℤ =>
    ‖∑ k ∈ Finset.Icc a.1 a.2, annulusMeasureApply μ ((2:ℝ)^k) f z‖ₑ) (i,i)
  simpa only [Finset.Icc_self,Finset.sum_singleton] using hi

theorem exists_curve_support_radius {b : ℝ → ℂ} (hb : HasCompactSupport b) :
    ∃ R : ℝ, 2 ≤ R ∧ ∀ t ∉ Icc (-R) R, b t = 0 := by
  obtain ⟨R,hR⟩ := hb.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨max R 2, le_max_right .., fun t ht => ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  intro ht'
  apply ht
  have hh := (hR t ht').trans (le_max_left R 2)
  exact abs_le.mp (by simpa only [id_eq, Real.norm_eq_abs] using hh)

private noncomputable def massCorrectionBump : ContDiffBump (0 : Plane) :=
  ⟨1,2,by norm_num,by norm_num⟩

private noncomputable def massCorrectionSchwartz : 𝓢(Plane,ℂ) :=
  ((massCorrectionBump.hasCompactSupport_normed (μ := volume)).comp_left
    (show ((0:ℝ):ℂ) = 0 by norm_num)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp massCorrectionBump.contDiff_normed)

private theorem integral_massCorrectionSchwartz : (∫ y : Plane, massCorrectionSchwartz y) = 1 := by
  change (∫ y : Plane, (massCorrectionBump.normed volume y : ℂ)) = 1
  rw [integral_complex_ofReal,massCorrectionBump.integral_normed]
  norm_num

private theorem massCorrectionSchwartz_zero (z : Plane) (hz : z ∉ Icc (-2:ℝ) 2 ×ˢ Icc (-2:ℝ) 2) :
    massCorrectionSchwartz z = 0 := by
  change ((massCorrectionBump.normed volume z : ℝ) : ℂ) = 0
  have h : z ∉ Function.support (massCorrectionBump.normed volume) := by
    rw [massCorrectionBump.support_normed_eq]
    intro h
    apply hz
    have hn : ‖z‖ ≤ 2 := (by simpa [massCorrectionBump,Metric.mem_ball,dist_zero_right] using h : ‖z‖ < 2).le
    have hh := norm_prod_le_iff.mp hn
    exact ⟨abs_le.mp (by simpa only [Real.norm_eq_abs] using hh.1),
      abs_le.mp (by simpa only [Real.norm_eq_abs] using hh.2)⟩
  simpa using (Function.notMem_support.mp h)

private theorem exists_mass_subtracted_annulus (b : 𝓢(ℝ,ℂ)) (hb : HasCompactSupport b) :
    ∃ μ : AnnulusMeasure, μ.curve = b ∧ μ.spatial = (-(∫ t : ℝ, b t)) • massCorrectionSchwartz := by
  obtain ⟨R,hR,hzero⟩ := exists_curve_support_radius hb
  let c := -(∫ t : ℝ, b t)
  refine ⟨⟨b,c • massCorrectionSchwartz,R,by linarith,hzero,?_,?_⟩,rfl,rfl⟩
  · intro z hz
    change c * massCorrectionSchwartz z = 0
    rw [massCorrectionSchwartz_zero z (fun ht => hz ⟨
      ⟨by linarith [ht.1.1],ht.1.2.trans hR⟩, ⟨by linarith [ht.2.1],ht.2.2.trans hR⟩⟩),mul_zero]
  · change (∫ t : ℝ, b t) + (∫ y : Plane, c * massCorrectionSchwartz y) = 0
    rw [integral_const_mul,integral_massCorrectionSchwartz,mul_one]
    exact add_neg_cancel _

/-- The nonnegative dyadic parabola maximal average for a window. -/
noncomputable def parabolaPositiveMaximal (b : ℝ → ℝ) (f : Plane → ℂ) (z : Plane) : ℝ≥0∞ :=
  ⨆ i : ℤ, ∫⁻ t : ℝ, ENNReal.ofReal (b t) * ‖f (z - parabola (((2:ℝ)^i)*t))‖ₑ

theorem measurable_parabolaPositiveMaximal {b : ℝ → ℝ} (hb : Measurable b)
    {f : Plane → ℂ} (hf : Measurable f) : Measurable (parabolaPositiveMaximal b f) := by
  apply Measurable.iSup
  intro i
  have hϕ : Measurable (fun t : ℝ => parabola (((2:ℝ)^i)*t)) := by unfold parabola; fun_prop
  have hm : Measurable (fun q : Plane × ℝ =>
      ENNReal.ofReal (b q.2) * ‖f (q.1-parabola (((2:ℝ)^i)*q.2))‖ₑ) :=
    (hb.comp measurable_snd).ennreal_ofReal.mul
      (hf.comp (measurable_fst.sub (hϕ.comp measurable_snd))).enorm
  exact hm.lintegral_prod_right

/-- Strong bounds for nonnegative, smooth, compactly supported parabola averages. -/
theorem parabolaPositiveMaximal_Lp (b : ℝ → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hbc : HasCompactSupport b) (hb₀ : ∀ t, 0 ≤ b t) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Plane → ℂ}, Measurable f → MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (parabolaPositiveMaximal b f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  let β : 𝓢(ℝ,ℂ) := (hbc.comp_left (show ((0:ℝ):ℂ) = 0 by norm_num)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hb)
  have hβ : HasCompactSupport β := hbc.comp_left (show ((0:ℝ):ℂ) = 0 by norm_num)
  obtain ⟨μ,hμ,hμ'⟩ := exists_mass_subtracted_annulus β hβ
  obtain ⟨C,hC,hCbound⟩ := annulusMeasure_single_maximal_Lp μ hp
  obtain ⟨D,hD,hDbound⟩ := parabolicSchwartzConvolution_le_pointwise massCorrectionSchwartz
  obtain ⟨M,hM,hMbound⟩ := eLpNorm_parabolicBoxMaximal_le hp
  let a := ∫ t : ℝ, β t
  let A := C + ‖a‖*D*M
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro f hf hfp
  let F (z : Plane) := (‖f z‖ : ℂ)
  let p₀ := ENNReal.ofReal p
  have hF : Measurable F := Complex.continuous_ofReal.measurable.comp hf.norm
  have hFe (z : Plane) : ‖F z‖ₑ = ‖f z‖ₑ := by
    change ‖(‖f z‖:ℂ)‖ₑ = _
    rw [← ofReal_norm,← ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have hFn : eLpNorm F p₀ volume = eLpNorm f p₀ volume := eLpNorm_congr_enorm_ae
    hF.aestronglyMeasurable hf.aestronglyMeasurable (Filter.Eventually.of_forall hFe)
  have hFp : MemLp F p₀ volume := by
    show eLpNorm F p₀ volume < ⊤
    rw [hFn]
    exact hfp.eLpNorm_lt_top
  let T (i : ℤ) (z : Plane) := ∫ t : ℝ, β t * F (z - parabola (((2:ℝ)^i)*t))
  let U (z : Plane) := ⨆ i : ℤ, ‖annulusMeasureApply μ ((2:ℝ)^i) F z‖ₑ
  let V (z : Plane) := parabolicBoxMaximal (fun y => ‖F y‖ₑ) z
  have hV : Measurable V := measurable_parabolicBoxMaximal _
  have hϕ (i : ℤ) : Measurable (fun t : ℝ => parabola (((2:ℝ)^i)*t)) := by unfold parabola; fun_prop
  have hInt : ∀ᵐ z : Plane ∂volume, ∀ i : ℤ,
      Integrable (fun t : ℝ => β t * F (z - parabola (((2:ℝ)^i)*t))) :=
    ae_all_iff.2 fun i => (weightedTranslate_Lp (m := volume) β.continuous.measurable β.integrable
      (hϕ i) hF hp hFp).1
  have hPos : ∀ᵐ z : Plane ∂volume, ∀ i : ℤ,
      (∫⁻ t : ℝ, ENNReal.ofReal (b t) * ‖f (z - parabola (((2:ℝ)^i)*t))‖ₑ) = ‖T i z‖ₑ := by
    filter_upwards [hInt] with z hz i
    let g (t : ℝ) := b t * ‖f (z - parabola (((2:ℝ)^i)*t))‖
    have hg₀ (t : ℝ) : 0 ≤ g t := mul_nonneg (hb₀ t) (norm_nonneg _)
    have hgC : (fun t => (g t : ℂ)) = fun t => β t * F (z - parabola (((2:ℝ)^i)*t)) := by
      funext t
      exact Complex.ofReal_mul _ _
    have hg : Integrable g := by
      have h := (show Integrable (fun t => (g t : ℂ)) by rw [hgC]; exact hz i).re
      exact h
    have hEq : T i z = Complex.ofReal (∫ t : ℝ, g t) := by unfold T; rw [← hgC,integral_complex_ofReal]
    rw [hEq,← ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg hg₀),
      ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall hg₀)]
    apply lintegral_congr
    intro t
    rw [← ofReal_norm,← ENNReal.ofReal_mul (hb₀ t)]
  have hT (i : ℤ) (z : Plane) :
      T i z = annulusMeasureApply μ ((2:ℝ)^i) F z +
        a * planeConvolution (parabolicScaledKernel massCorrectionSchwartz ((2:ℝ)^i)) F z := by
    let r : ℝ := (2:ℝ)^i
    let K := planeConvolution (parabolicScaledKernel massCorrectionSchwartz r) F z
    have hsp : (∫ y : Plane, μ.spatial y * F (z-parabolicDilation r y)) = (-a)*K := by
      unfold K
      rw [planeConvolution_scaledKernel_eq _ (by dsimp [r]; positivity) hF, hμ']
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      change (-a * massCorrectionSchwartz y) * F (z-parabolicDilation r y) = _
      ring
    change T i z = annulusMeasureApply μ r F z + a*K
    unfold annulusMeasureApply
    rw [hμ,hsp]
    change T i z = T i z + (-a)*K + a*K
    ring
  have hB : ∀ᵐ z : Plane ∂volume, parabolaPositiveMaximal b f z ≤ U z + ENNReal.ofReal (‖a‖*D)*V z := by
    filter_upwards [hPos] with z hz
    apply iSup_le
    intro i
    rw [hz i,hT]
    refine (enorm_add_le _ _).trans (add_le_add (le_iSup (fun i => ‖annulusMeasureApply μ ((2:ℝ)^i) F z‖ₑ) i) ?_)
    rw [enorm_mul,← ofReal_norm,ENNReal.ofReal_mul (norm_nonneg _),mul_assoc]
    apply mul_le_mul_right
    simpa only [planeConvolution,mul_comm] using hDbound (by positivity : 0 < (2:ℝ)^i) hF z
  have hbm := measurable_parabolaPositiveMaximal hb.continuous.measurable hf
  have hp₀ : 1 ≤ p₀ := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hVn : eLpNorm V p₀ volume ≤ ENNReal.ofReal M*eLpNorm f p₀ volume := by
    have h := hMbound hF.enorm
    rw [eLpNorm_enorm_eq_for_measurable hF,hFn] at h
    exact h
  calc
    _ ≤ eLpNorm (U + fun z => ENNReal.ofReal (‖a‖*D)*V z) p₀ volume :=
      eLpNorm_mono_enorm_ae hbm.aestronglyMeasurable (by simpa only [enorm_eq_self,Pi.add_apply] using hB)
    _ ≤ eLpNorm U p₀ volume + eLpNorm (fun z => ENNReal.ofReal (‖a‖*D)*V z) p₀ volume :=
      eLpNorm_add_le hp₀
    _ ≤ ENNReal.ofReal C*eLpNorm f p₀ volume + ENNReal.ofReal (‖a‖*D)*(ENNReal.ofReal M*eLpNorm f p₀ volume) := by
      rw [eLpNorm_ennreal_const_mul hV (zero_lt_one.trans hp) _ ENNReal.ofReal_ne_top]
      exact add_le_add ((hCbound hF hFp).trans_eq (by rw [hFn])) (mul_le_mul_right hVn _)
    _ = _ := by
      unfold A
      rw [ENNReal.ofReal_add hC.le (by positivity),add_mul]
      repeat rw [ENNReal.ofReal_mul (by positivity)]
      ring

/-- Convolution with a single curve shell, at physical width r. -/
noncomputable def parabolaShell (k : ℝ → ℂ) (r : ℝ) (f : Plane → ℂ) (z : Plane) : ℂ :=
  ∫ t : ℝ, k t * f (z - parabola (r*t))

/-- The modulus of the largest consecutive finite sum of odd dyadic shells. -/
noncomputable def parabolaOddShellMaximal (k : ℝ → ℂ) (f : Plane → ℂ) (z : Plane) : ℝ≥0∞ :=
  ⨆ a : ℤ × ℤ, ‖∑ i ∈ Finset.Icc a.1 a.2, parabolaShell k ((2:ℝ)^i) f z‖ₑ

/-- Odd smooth compactly supported curve shells have strong maximal truncation bounds. -/
theorem parabolaOddShellMaximal_Lp (k : ℝ → ℂ) (hk : ContDiff ℝ (⊤ : ℕ∞) k)
    (hkc : HasCompactSupport k) (hko : ∀ t, k (-t) = -k t) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Plane → ℂ}, Measurable f → MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (parabolaOddShellMaximal k f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨R,hR,hkzero⟩ := exists_curve_support_radius hkc
  have hmass : (∫ t : ℝ, k t) = 0 := by
    have hpres : MeasurePreserving (fun t : ℝ => -t) volume volume := by
      simpa only [zero_sub] using (volume : Measure ℝ).measurePreserving_sub_left 0
    have h := hpres.integral_comp (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding (g := k)
    change (∫ t : ℝ, k (-t)) = ∫ t : ℝ, k t at h
    simp_rw [hko, integral_neg] at h
    linear_combination -h/2
  let μ : AnnulusMeasure :=
    ⟨hkc.toSchwartzMap hk,0,R,by linarith,hkzero,by simp,by simpa using hmass⟩
  obtain ⟨C,hC,h⟩ := annulusMeasure_consecutive_maximal_Lp μ hp
  refine ⟨C,hC,?_⟩
  intro f hf hfp
  unfold parabolaOddShellMaximal parabolaShell
  simpa [μ,annulusMeasureApply] using h hf hfp

private noncomputable def sharpAnnulusMajorantBump : ContDiffBump (3/2 : ℝ) :=
  ⟨1/2,3/4,by norm_num,by norm_num⟩

/-- A smooth majorant for the normalized annular window from 1 to 2 in absolute value. -/
private noncomputable def sharpAnnulusMajorant (t : ℝ) : ℝ :=
  sharpAnnulusMajorantBump t + sharpAnnulusMajorantBump (-t)

private theorem one_le_sharpAnnulusMajorant {t : ℝ} (h₁ : 1 ≤ |t|) (h₂ : |t| ≤ 2) :
    1 ≤ sharpAnnulusMajorant t := by
  have hpos {v : ℝ} (hv₁ : 1 ≤ v) (hv₂ : v ≤ 2) :
      sharpAnnulusMajorantBump v = 1 := by
    apply sharpAnnulusMajorantBump.one_of_mem_closedBall
    change dist v (3/2) ≤ 1/2
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht] at h₁ h₂
    exact le_add_of_le_of_nonneg (hpos h₁ h₂).ge sharpAnnulusMajorantBump.nonneg
  · rw [abs_of_neg (lt_of_not_ge ht)] at h₁ h₂
    exact le_add_of_nonneg_of_le sharpAnnulusMajorantBump.nonneg (hpos h₁ h₂).ge

/-- The maximal average over the physical sharp dyadic annulus with measure dt/r. -/
noncomputable def parabolaSharpMaximal (f : Plane → ℂ) (z : Plane) : ℝ≥0∞ :=
  ⨆ i : ℤ, (ENNReal.ofReal (((2:ℝ)^i)⁻¹)) *
    ∫⁻ t in {t : ℝ | (2:ℝ)^i ≤ |t| ∧ |t| ≤ 2*(2:ℝ)^i}, ‖f (z - parabola t)‖ₑ

private theorem parabolaSharpMaximal_eq (f : Plane → ℂ) (hf : Measurable f) :
    parabolaSharpMaximal f = parabolaPositiveMaximal
      ({v : ℝ | 1 ≤ |v| ∧ |v| ≤ 2}.indicator (fun _ => (1:ℝ))) f := by
  funext z
  unfold parabolaSharpMaximal parabolaPositiveMaximal
  congr 1
  funext i
  let r : ℝ := (2:ℝ)^i
  have hr : 0 < r := by dsimp [r]; positivity
  let V : Set ℝ := {t | r ≤ |t| ∧ |t| ≤ 2*r}
  have hVm : MeasurableSet V := (measurableSet_le measurable_const (continuous_abs.measurable (α := ℝ))).inter
    (measurableSet_le (continuous_abs.measurable (α := ℝ)) measurable_const)
  let G (t : ℝ) := V.indicator (fun t => ‖f (z - parabola t)‖ₑ) t
  have hG : Measurable G := by
    apply Measurable.indicator _ hVm
    exact (hf.comp (by unfold parabola; fun_prop)).enorm
  have heq : (∫⁻ v : ℝ, G (r*v)) = ENNReal.ofReal r⁻¹ * ∫⁻ t in V, ‖f (z-parabola t)‖ₑ := by
    have hm : Measurable (fun v : ℝ => r*v) := by fun_prop
    rw [← lintegral_map hG hm, Real.map_volume_mul_left hr.ne',
      abs_of_pos (inv_pos.mpr hr),lintegral_smul_measure, smul_eq_mul, lintegral_indicator hVm]
  change ENNReal.ofReal r⁻¹ * (∫⁻ t in V, ‖f (z-parabola t)‖ₑ) = _
  rw [← heq]
  apply lintegral_congr
  intro v
  have hv : r*v ∈ V ↔ 1 ≤ |v| ∧ |v| ≤ 2 := by
    change r ≤ |r*v| ∧ |r*v| ≤ 2*r ↔ _
    rw [abs_mul,abs_of_pos hr]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨by nlinarith,by nlinarith⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨by nlinarith,by nlinarith⟩
  by_cases h : 1 ≤ |v| ∧ |v| ≤ 2
  · simp [G,Set.indicator_of_mem (hv.mpr h),h,r]
  · simp [G,Set.indicator_of_notMem (mt hv.mp h),h]

/-- Strong bounds for dyadic sharp annular averages with weight 1/r. -/
theorem parabolaSharpMaximal_Lp {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Plane → ℂ}, Measurable f → MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (parabolaSharpMaximal f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) sharpAnnulusMajorant := by
    unfold sharpAnnulusMajorant
    exact sharpAnnulusMajorantBump.contDiff.add (sharpAnnulusMajorantBump.contDiff.comp contDiff_id.neg)
  have hc : HasCompactSupport sharpAnnulusMajorant := by
    have hneg : HasCompactSupport (fun t : ℝ => sharpAnnulusMajorantBump (-t)) := by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-3:ℝ)) (b := 3))
      intro t ht
      by_contra h
      apply Function.mem_support.mp ht
      apply sharpAnnulusMajorantBump.zero_of_le_dist
      change 3/4 ≤ dist (-t) (3/2)
      rw [Real.dist_eq]
      have h' : t < -3 ∨ 3 < t := by
        simp only [mem_Icc,not_and_or,not_le] at h
        exact h
      rcases h' with h' | h'
      · exact le_trans (by linarith) (le_abs_self _)
      · exact le_trans (by linarith) (neg_le_abs _)
    exact sharpAnnulusMajorantBump.hasCompactSupport.add hneg
  obtain ⟨C,hC,h⟩ := parabolaPositiveMaximal_Lp sharpAnnulusMajorant hs hc
    (fun _ => add_nonneg sharpAnnulusMajorantBump.nonneg sharpAnnulusMajorantBump.nonneg) hp
  refine ⟨C,hC,?_⟩
  intro f hf hfp
  rw [parabolaSharpMaximal_eq f hf]
  let V : Set ℝ := {v | 1 ≤ |v| ∧ |v| ≤ 2}
  have hV : MeasurableSet V := (measurableSet_le measurable_const (continuous_abs.measurable (α := ℝ))).inter
    (measurableSet_le (continuous_abs.measurable (α := ℝ)) measurable_const)
  refine (eLpNorm_mono_enorm_ae (measurable_parabolaPositiveMaximal
    (measurable_const.indicator hV) hf).aestronglyMeasurable ?_).trans (h hf hfp)
  filter_upwards with z
  simp only [enorm_eq_self]
  apply iSup_mono
  intro i
  apply lintegral_mono
  intro t
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  by_cases ht : t ∈ V
  · rw [Set.indicator_of_mem ht]
    exact one_le_sharpAnnulusMajorant ht.1 ht.2
  · rw [Set.indicator_of_notMem ht]
    exact add_nonneg sharpAnnulusMajorantBump.nonneg sharpAnnulusMajorantBump.nonneg

/-- The unit odd shell obtained from the difference of two even cutoffs. -/
noncomputable def dyadicOddShellWeight (t : ℝ) : ℝ :=
  (cutoffHorizontal t - cutoffHorizontal (2*t))/t

theorem dyadicOddShellWeight_eq_zero_small {t : ℝ} (ht : |t| ≤ 1/2) :
    dyadicOddShellWeight t = 0 := by
  have h₁ : t ∈ Metric.closedBall (0:ℝ) cutoffHorizontal.rIn := by
    change dist t 0 ≤ 1
    rw [Real.dist_eq,sub_zero]
    linarith
  have h₂ : 2*t ∈ Metric.closedBall (0:ℝ) cutoffHorizontal.rIn := by
    change dist (2*t) 0 ≤ 1
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  simp [dyadicOddShellWeight,cutoffHorizontal.one_of_mem_closedBall h₁,
    cutoffHorizontal.one_of_mem_closedBall h₂]

theorem dyadicOddShellWeight_eq_zero_large {t : ℝ} (ht : 2 ≤ |t|) :
    dyadicOddShellWeight t = 0 := by
  have h₁ : cutoffHorizontal.rOut ≤ dist t 0 := by
    change 2 ≤ dist t 0
    rwa [Real.dist_eq,sub_zero]
  have h₂ : cutoffHorizontal.rOut ≤ dist (2*t) 0 := by
    change 2 ≤ dist (2*t) 0
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  simp [dyadicOddShellWeight,cutoffHorizontal.zero_of_le_dist h₁,cutoffHorizontal.zero_of_le_dist h₂]

theorem dyadicOddShellWeight_smooth : ContDiff ℝ (⊤ : ℕ∞) dyadicOddShellWeight := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst t
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    have h : ∀ᶠ x : ℝ in 𝓝 0, x ∈ Metric.ball (0:ℝ) (1/2) :=
      Metric.ball_mem_nhds _ (by norm_num)
    filter_upwards [h] with x hx
    apply dyadicOddShellWeight_eq_zero_small
    rw [Metric.mem_ball, Real.dist_eq,sub_zero] at hx
    exact hx.le
  · unfold dyadicOddShellWeight
    have h : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => 2*x) := by fun_prop
    exact (cutoffHorizontal.contDiff.sub (cutoffHorizontal.contDiff.comp h)).contDiffAt.div
      contDiffAt_id ht

theorem dyadicOddShellWeight_compact : HasCompactSupport dyadicOddShellWeight := by
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  intro t ht
  by_contra h
  apply (Function.mem_support.mp ht)
  exact dyadicOddShellWeight_eq_zero_large (le_of_lt (not_le.mp (mt abs_le.mp h)))

theorem dyadicOddShellWeight_odd (t : ℝ) : dyadicOddShellWeight (-t) = -dyadicOddShellWeight t := by
  unfold dyadicOddShellWeight
  rw [mul_neg,cutoffHorizontal.neg,cutoffHorizontal.neg,div_neg]

/-- The normalized odd shells give a locally finite partition of 1/t away from zero. -/
theorem eventually_dyadicOddShellWeight_sum_eq {t : ℝ} (ht : t ≠ 0) :
    ∀ᶠ n : ℕ in atTop, (∑ j ∈ Finset.Ico (-(n:ℤ)) n,
      ((2:ℝ)^j)⁻¹ * dyadicOddShellWeight (t / (2:ℝ)^j)) = t⁻¹ := by
  let Q (j : ℤ) := cutoffHorizontal (t / (2:ℝ)^j)
  have hs (j : ℤ) : ((2:ℝ)^j)⁻¹ * dyadicOddShellWeight (t / (2:ℝ)^j) =
      (Q j - Q (j-1))/t := by
    have hpow : 0 < (2:ℝ)^j := by positivity
    have he : 2*(t/(2:ℝ)^j) = t/(2:ℝ)^(j-1) := by
      rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one]
      ring
    unfold dyadicOddShellWeight Q
    rw [he]
    field_simp
  simp_rw [hs,← Finset.sum_div]
  have htel (n : ℕ) : (∑ j ∈ Finset.Ico (-(n:ℤ)) n, (Q j - Q (j-1))) =
      Q ((n:ℤ)-1) - Q (-(n:ℤ)-1) := by
    simpa only [show ∀ j : ℤ, j + 1 - 1 = j by omega, neg_sub_neg] using
      Finset.sum_Ico_int_sub n (fun j => -Q (j-1))
  simp_rw [htel]
  have hpow : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlarge : ∀ᶠ n : ℕ in atTop, 2 / |t| ≤ 2*(2:ℝ)^n :=
    (hpow.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually_ge_atTop _
  have hsmall : ∀ᶠ n : ℕ in atTop, 2*|t| ≤ (2:ℝ)^n := hpow.eventually_ge_atTop _
  filter_upwards [hlarge,hsmall] with n hn hn'
  have hQ₁ : Q ((n:ℤ)-1) = 1 := by
    apply cutoffHorizontal.one_of_mem_closedBall
    change dist (t/(2:ℝ)^((n:ℤ)-1)) 0 ≤ 1
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (show 0 < (2:ℝ)^((n:ℤ)-1) by positivity),
      zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,zpow_natCast,div_le_one₀ (by positivity)]
    linarith
  have hQ₂ : Q (-(n:ℤ)-1) = 0 := by
    apply cutoffHorizontal.zero_of_le_dist
    change 2 ≤ dist (t/(2:ℝ)^(-(n:ℤ)-1)) 0
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (show 0 < (2:ℝ)^(-(n:ℤ)-1) by positivity),
      zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,zpow_neg,zpow_natCast]
    have ht' : 0 < |t| := abs_pos.mpr ht
    have hn'' := (div_le_iff₀ ht').mp hn
    have htwo : ((2:ℝ)^n) ≠ 0 := by positivity
    rw [show ((2:ℝ)^n)⁻¹/2 = (2*(2:ℝ)^n)⁻¹ by field_simp]
    rw [div_inv_eq_mul]
    nlinarith
  rw [hQ₁,hQ₂,sub_zero,one_div]

/-- The three unmodulated strong estimates in bp:base:curve-max. -/
theorem curveMaximalEstimates {p : ℝ} (hp : 1 < p) :
    (∀ (b : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) b → HasCompactSupport b → (∀ t, 0 ≤ b t) →
      ∃ C : ℝ, 0 < C ∧ ∀ {f : Plane → ℂ}, Measurable f → MemLp f (ENNReal.ofReal p) volume →
        eLpNorm (parabolaPositiveMaximal b f) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume) ∧
    (∀ (k : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) k → HasCompactSupport k → (∀ t, k (-t) = -k t) →
      ∃ C : ℝ, 0 < C ∧ ∀ {f : Plane → ℂ}, Measurable f → MemLp f (ENNReal.ofReal p) volume →
        eLpNorm (parabolaOddShellMaximal k f) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ {f : Plane → ℂ}, Measurable f → MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (parabolaSharpMaximal f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume) :=
  ⟨fun b hb hbc hb₀ => parabolaPositiveMaximal_Lp b hb hbc hb₀ hp,
    fun k hk hkc hko => parabolaOddShellMaximal_Lp k hk hkc hko hp, parabolaSharpMaximal_Lp hp⟩

end Auto