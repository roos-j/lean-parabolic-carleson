/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import ParabolicCarleson.Auto.QuadraticOscillation

/-!
# Packing large quadratic chirp correlations

A finite Gram-matrix bound controls the cardinality of separated
correlations. A maximal separated set then gives the covering in
bp:ann:chirps.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace Auto

private theorem finiteCorrelation_bound {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : Finset ι) (f : H) (V : ι → H)
    {τ D e : ℝ} (hτ : 0 < τ) (hD : 0 ≤ D) (he : 0 ≤ e)
    (hV : ∀ i ∈ T, τ ≤ ‖inner ℂ f (V i)‖)
    (hdiag : ∀ i ∈ T, ‖inner ℂ (V i) (V i)‖ ≤ D)
    (hoff : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ‖inner ℂ (V i) (V j)‖ ≤ e)
    (hSmall : e * ‖f‖ ^ 2 ≤ τ ^ 2 / 2) :
    (T.card : ℝ) ≤ 2 * D * (‖f‖ / τ) ^ 2 := by
  classical
  let c (i : ι) := star (inner ℂ f (V i)) / (‖inner ℂ f (V i)‖ : ℂ)
  have hc (i : ι) (hi : i ∈ T) : ‖c i‖ = 1 := by
    unfold c
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (hτ.trans_le (hV i hi)).ne']
  have hval (i : ι) (hi : i ∈ T) :
      c i * inner ℂ f (V i) = (‖inner ℂ f (V i)‖ : ℂ) := by
    unfold c
    change (starRingEnd ℂ) (inner ℂ f (V i)) / _ * _ = _
    rw [div_mul_eq_mul_div, mul_comm ((starRingEnd ℂ) (inner ℂ f (V i))), Complex.mul_conj,
      ← Complex.sq_norm, ← Complex.ofReal_div]
    congr 1
    rw [sq]
    exact mul_div_cancel_right₀ _ (hτ.trans_le (hV i hi)).ne'
  let w := ∑ i ∈ T, c i • V i
  have hsum : inner ℂ f w = ((∑ i ∈ T, ‖inner ℂ f (V i)‖ : ℝ) : ℂ) := by
    unfold w
    rw [inner_sum]
    push_cast
    exact Finset.sum_congr rfl fun i hi => by rw [inner_smul_right, hval i hi]
  have hlow : (T.card : ℝ) * τ ≤ ‖inner ℂ f w‖ := by
    rw [hsum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hV
  have hGram (i j : ι) (hi : i ∈ T) (hj : j ∈ T) :
      ‖inner ℂ (c i • V i) (c j • V j)‖ ≤ e + if i = j then D else 0 := by
    rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, show ‖(starRingEnd ℂ) (c i)‖ = ‖c i‖ from norm_star _, hc i hi, hc j hj, one_mul, one_mul]
    by_cases hij : i = j
    · subst j
      simpa using (hdiag i hi).trans (show D ≤ e + D by linarith)
    · simp only [ite_eq_right hij, add_zero]
      exact hoff i hi j hj hij
  have henergy : ‖w‖ ^ 2 ≤ (T.card : ℝ) * D + (T.card : ℝ) ^ 2 * e := by
    have hn : ‖inner ℂ w w‖ = ‖w‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow]
      change ‖((‖w‖ : ℝ) : ℂ)‖ ^ 2 = ‖w‖ ^ 2
      simp [Complex.norm_real]
    have hinner : inner ℂ w w = ∑ i ∈ T, ∑ j ∈ T, inner ℂ (c i • V i) (c j • V j) := by
      unfold w
      simp only [sum_inner, inner_sum]
      exact Finset.sum_comm
    rw [← hn, hinner]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ T, ∑ j ∈ T, ‖inner ℂ (c i • V i) (c j • V j)‖ :=
        Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ ≤ ∑ i ∈ T, ∑ j ∈ T, (e + if i = j then D else 0) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hGram i j hi hj
      _ = _ := by
        have hrow (i : ι) (hi : i ∈ T) :
            (∑ j ∈ T, (e + if i = j then D else 0)) = (T.card : ℝ) * e + D := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          congr 1
          rw [Finset.sum_eq_single i]
          · simp
          · intro j hj hij
            simp [Ne.symm hij]
          · exact fun h => (h hi).elim
        rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
        ring
  have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ (T.card : ℝ) * τ)
    (hlow.trans (norm_inner_le_norm f w)) 2
  rw [mul_pow, mul_pow] at hsquare
  by_cases h0 : T.card = 0
  · simp [h0]
    positivity
  have ht : 0 < (T.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hk : (T.card : ℝ) ^ 2 * (τ ^ 2 / 2) ≤ (T.card : ℝ) * (D * ‖f‖ ^ 2) := by
    have h := hsquare.trans (mul_le_mul_of_nonneg_left henergy (sq_nonneg _))
    have h' := mul_le_mul_of_nonneg_left hSmall (sq_nonneg (T.card : ℝ))
    nlinarith only [h,h']
  have h := (mul_le_mul_iff_right₀ ht).mp (show (T.card : ℝ) * ((T.card : ℝ) * (τ ^ 2 / 2)) ≤
      (T.card : ℝ) * (D * ‖f‖ ^ 2) from by simpa only [pow_two, mul_assoc] using hk)
  apply (le_div_iff₀ (show 0 < τ ^ 2 / 2 by positivity)).mpr at h
  convert h using 1
  field_simp [hτ.ne']

private theorem quadraticCharacter_neg (x : ℝ) :
    quadraticCharacter (-x) = (starRingEnd ℂ) (quadraticCharacter x) := by
  unfold quadraticCharacter
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.ofReal_neg]
  ring

/-- The separated large correlations of one function with quadratic
characters have uniformly bounded cardinality (bp:ann:chirps). -/
theorem packChirpCorrelations {B : ℝ} (hB : 1 ≤ B) (f : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Icc (-B) B))) {M τ : ℝ}
    (hM : ‖hf.toLp f‖ ≤ M) (hτ : 0 < τ) :
    let I := Icc (-B) B
    let C := 16 * (1 + B)
    let H := (1 + 2 * C * (M / τ) ^ 2) ^ 2
    let V : Set (ℝ × ℝ) := {p | τ ≤ ‖∫ t in I, f t * quadraticCharacter (p.1 * t + p.2 * t ^ 2)‖}
    ∃ T : Finset (ℝ × ℝ), (↑T : Set (ℝ × ℝ)) ⊆ V ∧
      (T.card : ℝ) ≤ 4 * B * (M / τ) ^ 2 ∧
      ∀ p ∈ V, ∃ q ∈ T, ‖p - q‖ ≤ H := by
  classical
  let I := Icc (-B) B
  let μ := (volume : Measure ℝ).restrict I
  let C := 16 * (1 + B)
  let H := (1 + 2 * C * (M / τ) ^ 2) ^ 2
  let e := C / Real.sqrt (1 + H)
  let N := 4 * B * (M / τ) ^ 2
  let F : Lp ℂ 2 μ := hf.toLp f
  let V : Set (ℝ × ℝ) := {p | τ ≤ ‖∫ t in I, f t * quadraticCharacter (p.1 * t + p.2 * t ^ 2)‖}
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hI : MeasurableSet I := measurableSet_Icc
  have hμ : IsFiniteMeasure μ := ⟨by
    change (volume.restrict I) univ < ∞
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  have hC : 0 ≤ C := by unfold C; positivity
  have hH : 0 ≤ H := sq_nonneg _
  have he : 0 ≤ e := by unfold e; positivity
  have hN : 0 ≤ N := by unfold N; positivity
  let phase (p : ℝ × ℝ) (t : ℝ) := p.1 * t + p.2 * t ^ 2
  let Fp (p : ℝ × ℝ) (t : ℝ) := quadraticCharacter (-(phase p t))
  have hFp (p : ℝ × ℝ) : MemLp (Fp p) 2 μ := by
    have hm : Continuous (Fp p) := by unfold Fp phase quadraticCharacter; fun_prop
    exact MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun _ => (norm_quadraticCharacter _).le)
  let G (p : ℝ × ℝ) : Lp ℂ 2 μ := (hFp p).toLp _
  have hG (p : ℝ × ℝ) : (G p : ℝ → ℂ) =ᵐ[μ] Fp p := (hFp p).coeFn_toLp
  have hF : (F : ℝ → ℂ) =ᵐ[μ] f := hf.coeFn_toLp
  have hCorr (p : ℝ × ℝ) :
      inner ℂ (G p) F = ∫ t in I, f t * quadraticCharacter (p.1 * t + p.2 * t ^ 2) := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hG p, hF] with t ht ht'
    rw [ht, ht', RCLike.inner_apply]
    change f t * (starRingEnd ℂ) (quadraticCharacter (-(phase p t))) = _
    rw [← quadraticCharacter_neg, neg_neg]
  have hPair (p q : ℝ × ℝ) :
      inner ℂ (G p) (G q) = ∫ t in I, quadraticCharacter (phase (p - q) t) := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hG p, hG q] with t hp hq
    rw [hp,hq,RCLike.inner_apply]
    change quadraticCharacter (-(phase q t)) * (starRingEnd ℂ) (quadraticCharacter (-(phase p t))) = _
    rw [← quadraticCharacter_neg, neg_neg, ← quadraticCharacter_add]
    congr 1
    unfold phase
    change -(q.1 * t + q.2 * t ^ 2) + (p.1 * t + p.2 * t ^ 2) =
      (p.1 - q.1) * t + (p.2 - q.2) * t ^ 2
    ring
  have hdiag (p : ℝ × ℝ) : ‖inner ℂ (G p) (G p)‖ ≤ 2 * B := by
    rw [hPair, sub_self]
    have heq (t : ℝ) : quadraticCharacter (phase (0 : ℝ × ℝ) t) = 1 := by
      simp [phase, quadraticCharacter]
    simp_rw [heq]
    rw [integral_const, measureReal_restrict_apply_univ, Complex.real_smul, mul_one, Complex.norm_real,
      Real.norm_of_nonneg measureReal_nonneg, Real.volume_real_Icc,
      max_eq_left (by linarith : 0 ≤ B - -B)]
    linarith
  have hoff (p q : ℝ × ℝ) (hpq : H < ‖p - q‖) : ‖inner ℂ (G p) (G q)‖ ≤ e := by
    rw [hPair, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -B ≤ B)]
    let c := (p - q).2
    let l := (p - q).1
    have h := quadraticCompactOscillation_interval (a := -B) (b := B) (by linarith) le_rfl le_rfl hB
      c l 0 (A := fun _ => (1 : ℂ)) contDiff_const
      (M := 1) (N := 0) (by simp) (by simp)
    simp only [one_mul, add_zero, mul_zero] at h
    have hc : max |c| |l| = ‖p - q‖ := by rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_comm]
    change ‖∫ t in -B..B, quadraticCharacter (l * t + c * t ^ 2)‖ ≤ e
    simp_rw [add_comm (l * _)]
    refine h.trans ?_
    rw [hc, mul_one]
    change C / Real.sqrt (1 + ‖p - q‖) ≤ C / Real.sqrt (1 + H)
    exact div_le_div_of_nonneg_left hC (by positivity) (Real.sqrt_le_sqrt (add_le_add_right hpq.le 1))
  have hSmall : e * ‖F‖ ^ 2 ≤ τ ^ 2 / 2 := by
    have hroot : (1 + 2 * C * (M / τ) ^ 2) ≤ Real.sqrt (1 + H) := by
      have h := Real.sqrt_le_sqrt (show H ≤ 1 + H by linarith)
      rw [show Real.sqrt H = 1 + 2 * C * (M / τ) ^ 2 by unfold H; rw [Real.sqrt_sq (by positivity)]] at h
      exact h
    have hs : 2 * C * M ^ 2 ≤ τ ^ 2 * Real.sqrt (1 + H) := by
      have h := mul_le_mul_of_nonneg_left hroot (sq_nonneg τ)
      have heq : τ ^ 2 * (1 + 2 * C * (M / τ) ^ 2) = τ ^ 2 + 2 * C * M ^ 2 := by
        field_simp [hτ.ne']
      rw [heq] at h
      linarith [sq_nonneg τ]
    calc
      _ ≤ e * M ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hM 2) he
      _ ≤ _ := by
        unfold e
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity : 0 < 1 + H))).2
        linarith
  let good (T : Finset (ℝ × ℝ)) := (↑T : Set (ℝ × ℝ)) ⊆ V ∧
    (↑T : Set (ℝ × ℝ)).Pairwise (fun p q => H < ‖p - q‖)
  have hbound (T : Finset (ℝ × ℝ)) (hT : good T) : (T.card : ℝ) ≤ N := by
    have h := finiteCorrelation_bound T F G hτ (by positivity : 0 ≤ 2 * B) he
      (fun p hp => by rw [norm_inner_symm F, hCorr]; exact hT.1 hp)
      (fun p _ => hdiag p) (fun p hp q hq ne => hoff p q (hT.2 hp hq ne)) hSmall
    refine h.trans ?_
    unfold N
    calc
      _ ≤ 2 * (2 * B) * (M / τ) ^ 2 := by gcongr
      _ = _ := by ring
  let cardGood (n : ℕ) := ∃ T : Finset (ℝ × ℝ), good T ∧ T.card = n
  have hzero : cardGood 0 := ⟨∅, by simp [good], rfl⟩
  let n := Nat.findGreatest cardGood ⌊N⌋₊
  obtain ⟨T,hT,hTc⟩ : cardGood n := Nat.findGreatest_spec (Nat.zero_le _) hzero
  refine ⟨T,hT.1,hbound T hT,?_⟩
  intro p hp
  by_contra! hsep
  have hp' : p ∉ T := fun h => (not_lt_of_ge hH) (by simpa using hsep p h)
  have hT' : good (insert p T) := by
    constructor
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqT
      · exact hp
      · exact hT.1 hqT
    · intro q hq r hr hqr
      rcases Finset.mem_insert.mp hq with rfl | hqT
      · rcases Finset.mem_insert.mp hr with rfl | hr
        · exact (hqr rfl).elim
        · exact hsep r hr
      · rcases Finset.mem_insert.mp hr with rfl | hrT
        · rw [norm_sub_rev]
          exact hsep q hqT
        · exact hT.2 hqT hrT hqr
  have hTc' : (insert p T).card = n + 1 := by rw [Finset.card_insert_of_notMem hp', hTc]
  have hnext : cardGood (n + 1) := ⟨insert p T, hT', hTc'⟩
  have hle : n + 1 ≤ n := Nat.le_findGreatest (hTc' ▸ (Nat.le_floor_iff hN).mpr (hbound _ hT')) hnext
  omega
end Auto
