/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Polynomial control of quantitative thresholds

Nonnegative arithmetic expressions built from fixed coefficients, the
threshold, and reciprocal preserve two-sided polynomial bounds.
-/

@[expose] public section

namespace Auto

/-- A nonnegative quantity and its reciprocal each grow at most like
a fixed power of the reciprocal threshold. Zero values are allowed. -/
def PowerControlled (f : ℝ → ℝ) : Prop :=
  ∃ (C : ℝ) (n : ℕ), 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    0 ≤ f ε ∧ f ε ≤ C * ε⁻¹ ^ n ∧ (f ε)⁻¹ ≤ C * ε⁻¹ ^ n

namespace PowerControlled

theorem constant {c : ℝ} (hc : 0 ≤ c) : PowerControlled (fun _ => c) := by
  have hi : 0 ≤ c⁻¹ := inv_nonneg.mpr hc
  refine ⟨1 + c + c⁻¹, 0, by positivity, fun ε hε hε' => ⟨hc, ?_, ?_⟩⟩ <;>
    rw [pow_zero, mul_one] <;> linarith

theorem threshold : PowerControlled id := by
  refine ⟨1, 1, by norm_num, fun ε hε hε' => ⟨hε.le, ?_, ?_⟩⟩
  · simp only [id_eq, pow_one, one_mul]
    exact hε'.trans (one_le_inv₀ hε |>.mpr hε')
  · simp

private theorem inv_pow_mono {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    {a b : ℕ} (h : a ≤ b) : ε⁻¹ ^ a ≤ ε⁻¹ ^ b :=
  pow_le_pow_right₀ ((one_le_inv₀ hε).mpr hε') h

theorem add {f g : ℝ → ℝ} (hf : PowerControlled f) (hg : PowerControlled g) :
    PowerControlled (fun ε => f ε + g ε) := by
  obtain ⟨C,n,hC,hf⟩ := hf
  obtain ⟨D,m,hD,hg⟩ := hg
  refine ⟨C + D,n + m,by positivity,?_⟩
  intro ε hε hε'
  obtain ⟨hf₀,hf₁,hf₂⟩ := hf ε hε hε'
  obtain ⟨hg₀,hg₁,hg₂⟩ := hg ε hε hε'
  have hE := inv_pow_mono hε hε' (Nat.le_add_right n m)
  have hF := inv_pow_mono hε hε' (Nat.le_add_left m n)
  have hCU : C * ε⁻¹ ^ n ≤ (C + D) * ε⁻¹ ^ (n + m) :=
    mul_le_mul (by linarith) hE (by positivity) (by linarith)
  have hDU : D * ε⁻¹ ^ m ≤ (C + D) * ε⁻¹ ^ (n + m) :=
    mul_le_mul (by linarith) hF (by positivity) (by linarith)
  refine ⟨add_nonneg hf₀ hg₀, ?_, ?_⟩
  · rw [add_mul]
    exact add_le_add (hf₁.trans (mul_le_mul_of_nonneg_left hE hC.le))
      (hg₁.trans (mul_le_mul_of_nonneg_left hF hD.le))
  · by_cases hz : f ε = 0
    · simpa only [hz,zero_add] using hg₂.trans hDU
    · have hfP := lt_of_le_of_ne hf₀ (Ne.symm hz)
      exact ((inv_anti₀ hfP (le_add_of_nonneg_right hg₀)).trans hf₂).trans hCU

theorem mul {f g : ℝ → ℝ} (hf : PowerControlled f) (hg : PowerControlled g) :
    PowerControlled (fun ε => f ε * g ε) := by
  obtain ⟨C,n,hC,hf⟩ := hf
  obtain ⟨D,m,hD,hg⟩ := hg
  refine ⟨C * D,n + m,by positivity,?_⟩
  intro ε hε hε'
  obtain ⟨hf₀,hf₁,hf₂⟩ := hf ε hε hε'
  obtain ⟨hg₀,hg₁,hg₂⟩ := hg ε hε hε'
  have he : C * ε⁻¹ ^ n * (D * ε⁻¹ ^ m) = C * D * ε⁻¹ ^ (n + m) := by rw [pow_add]; ring
  refine ⟨mul_nonneg hf₀ hg₀, ?_, ?_⟩
  · exact (mul_le_mul hf₁ hg₁ hg₀ (by positivity)).trans_eq he
  · rw [mul_inv]
    exact (mul_le_mul hf₂ hg₂ (inv_nonneg.mpr hg₀) (by positivity)).trans_eq he

theorem inv {f : ℝ → ℝ} (hf : PowerControlled f) : PowerControlled (fun ε => (f ε)⁻¹) := by
  obtain ⟨C,n,hC,hf⟩ := hf
  refine ⟨C,n,hC,?_⟩
  intro ε hε hε'
  obtain ⟨h₀,h₁,h₂⟩ := hf ε hε hε'
  exact ⟨inv_nonneg.mpr h₀,h₂,by simpa only [inv_inv] using h₁⟩

theorem div {f g : ℝ → ℝ} (hf : PowerControlled f) (hg : PowerControlled g) :
    PowerControlled (fun ε => f ε / g ε) := by simpa only [div_eq_mul_inv] using hf.mul hg.inv

theorem pow {f : ℝ → ℝ} (hf : PowerControlled f) (n : ℕ) :
    PowerControlled (fun ε => f ε ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using constant (c := 1) zero_le_one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

private theorem choose_value {f g h : ℝ → ℝ} (hf : PowerControlled f) (hg : PowerControlled g)
    (hh : ∀ ε, h ε = f ε ∨ h ε = g ε) : PowerControlled h := by
  obtain ⟨C,n,hC,hf⟩ := hf
  obtain ⟨D,m,hD,hg⟩ := hg
  refine ⟨C+D,n+m,by positivity,?_⟩
  intro ε hε hε'
  have hn := inv_pow_mono hε hε' (Nat.le_add_right n m)
  have hm := inv_pow_mono hε hε' (Nat.le_add_left m n)
  rcases hh ε with he | he
  · obtain ⟨h₀,h₁,h₂⟩ := hf ε hε hε'
    have hs : C * ε⁻¹ ^ n ≤ (C + D) * ε⁻¹ ^ (n+m) :=
      mul_le_mul (by linarith) hn (by positivity) (by linarith)
    exact ⟨he ▸ h₀, he ▸ h₁.trans hs, he ▸ h₂.trans hs⟩
  · obtain ⟨h₀,h₁,h₂⟩ := hg ε hε hε'
    have hs : D * ε⁻¹ ^ m ≤ (C + D) * ε⁻¹ ^ (n+m) :=
      mul_le_mul (by linarith) hm (by positivity) (by linarith)
    exact ⟨he ▸ h₀, he ▸ h₁.trans hs, he ▸ h₂.trans hs⟩

theorem min {f g : ℝ → ℝ} (hf : PowerControlled f) (hg : PowerControlled g) :
    PowerControlled (fun ε => min (f ε) (g ε)) :=
  choose_value hf hg fun ε => min_choice (f ε) (g ε)

theorem max {f g : ℝ → ℝ} (hf : PowerControlled f) (hg : PowerControlled g) :
    PowerControlled (fun ε => max (f ε) (g ε)) :=
  choose_value hf hg fun ε => max_choice (f ε) (g ε)

theorem lower {f : ℝ → ℝ} (hf : PowerControlled f)
    (hPos : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 0 < f ε) :
    ∃ (c : ℝ) (n : ℕ), 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → c * ε ^ n ≤ f ε := by
  obtain ⟨C,n,hC,h⟩ := hf
  refine ⟨C⁻¹,n,by positivity,?_⟩
  intro ε hε hε'
  have hu := (h ε hε hε').2.2
  have hh := inv_anti₀ (inv_pos.mpr (hPos ε hε hε')) hu
  simpa only [mul_inv, inv_pow, inv_inv] using hh

theorem nonneg {f : ℝ → ℝ} (hf : PowerControlled f) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1) : 0 ≤ f ε := by
  obtain ⟨C,n,hC,hf⟩ := hf
  exact (hf ε hε hε').1

theorem congr_on {f g : ℝ → ℝ} (hf : PowerControlled f)
    (h : ∀ ε, 0 < ε → ε ≤ 1 → f ε = g ε) : PowerControlled g := by
  obtain ⟨C,n,hC,hf⟩ := hf
  exact ⟨C,n,hC,fun ε hε hε' => h ε hε hε' ▸ hf ε hε hε'⟩

end PowerControlled

macro "power_control" : tactic => `(tactic|
  repeat' first
  | assumption
  | exact PowerControlled.threshold
  | (apply PowerControlled.constant; positivity)
  | apply PowerControlled.add
  | apply PowerControlled.mul
  | apply PowerControlled.div
  | apply PowerControlled.inv
  | apply PowerControlled.pow
  | apply PowerControlled.min
  | apply PowerControlled.max)

end Auto
