/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Stereographic Half-Angle Rational Parameterization

Exact algebraic identities converting `cos (2 * arctan s)` and `sin (2 * arctan s)` (and
2-angle / 3-angle sums) into rational functions with strictly positive denominators `1 + s²`.
-/

@[expose] public section

namespace SoundCIRIS

lemma one_add_sq_pos (s : ℝ) : 0 < 1 + s ^ 2 := by positivity
lemma one_add_sq_ne_zero (s : ℝ) : 1 + s ^ 2 ≠ 0 := ne_of_gt (one_add_sq_pos s)

/-- Exact rational cosine under stereographic half-angle parameterization `θ = 2 arctan s`. -/
theorem cos_two_arctan (s : ℝ) :
    Real.cos (2 * Real.arctan s) = (1 - s ^ 2) / (1 + s ^ 2) := by
  rw [Real.cos_two_mul, Real.cos_arctan]
  have hpos : 0 < 1 + s ^ 2 := one_add_sq_pos s
  have hsq : (1 / Real.sqrt (1 + s ^ 2)) ^ 2 = 1 / (1 + s ^ 2) := by
    rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
  rw [hsq]
  field_simp [hpos.ne']
  ring

/-- Exact rational sine under stereographic half-angle parameterization `θ = 2 arctan s`. -/
theorem sin_two_arctan (s : ℝ) :
    Real.sin (2 * Real.arctan s) = (2 * s) / (1 + s ^ 2) := by
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hpos : 0 < 1 + s ^ 2 := one_add_sq_pos s
  have hmul : s / Real.sqrt (1 + s ^ 2) * (1 / Real.sqrt (1 + s ^ 2)) = s / (1 + s ^ 2) := by
    rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt hpos.le]
  calc
    2 * (s / Real.sqrt (1 + s ^ 2)) * (1 / Real.sqrt (1 + s ^ 2))
        = 2 * (s / Real.sqrt (1 + s ^ 2) * (1 / Real.sqrt (1 + s ^ 2))) := by ring
    _ = 2 * (s / (1 + s ^ 2)) := by rw [hmul]
    _ = (2 * s) / (1 + s ^ 2) := by ring

/-- Exact rational formula for `cos(2 arctan s₂ + 2 arctan s₃)` using `u = 1 - s₂ s₃`, `v = s₂ + s₃`. -/
theorem cos_two_arctan_add (s2 s3 : ℝ) :
    Real.cos (2 * Real.arctan s2 + 2 * Real.arctan s3) =
      ((1 - s2 * s3) ^ 2 - (s2 + s3) ^ 2) / ((1 + s2 ^ 2) * (1 + s3 ^ 2)) := by
  rw [Real.cos_add, cos_two_arctan, cos_two_arctan, sin_two_arctan, sin_two_arctan]
  have h2 := one_add_sq_ne_zero s2
  have h3 := one_add_sq_ne_zero s3
  field_simp [h2, h3]
  ring

/-- Exact rational formula for `sin(2 arctan s₂ + 2 arctan s₃)` using `u = 1 - s₂ s₃`, `v = s₂ + s₃`. -/
theorem sin_two_arctan_add (s2 s3 : ℝ) :
    Real.sin (2 * Real.arctan s2 + 2 * Real.arctan s3) =
      (2 * (1 - s2 * s3) * (s2 + s3)) / ((1 + s2 ^ 2) * (1 + s3 ^ 2)) := by
  rw [Real.sin_add, cos_two_arctan, cos_two_arctan, sin_two_arctan, sin_two_arctan]
  have h2 := one_add_sq_ne_zero s2
  have h3 := one_add_sq_ne_zero s3
  field_simp [h2, h3]
  ring

/-- Exact rational formula for `cos(2 arctan s₂ + 2 arctan s₃ + 2 arctan s₄)`. -/
theorem cos_two_arctan_add3 (s2 s3 s4 : ℝ) :
    Real.cos (2 * Real.arctan s2 + 2 * Real.arctan s3 + 2 * Real.arctan s4) =
      ((1 - s2 * s3 - s2 * s4 - s3 * s4) ^ 2 - (s2 + s3 + s4 - s2 * s3 * s4) ^ 2) /
        ((1 + s2 ^ 2) * (1 + s3 ^ 2) * (1 + s4 ^ 2)) := by
  rw [Real.cos_add, cos_two_arctan_add, sin_two_arctan_add, cos_two_arctan, sin_two_arctan]
  have h2 := one_add_sq_ne_zero s2
  have h3 := one_add_sq_ne_zero s3
  have h4 := one_add_sq_ne_zero s4
  field_simp [h2, h3, h4]
  ring

/-- Exact rational formula for `sin(2 arctan s₂ + 2 arctan s₃ + 2 arctan s₄)`. -/
theorem sin_two_arctan_add3 (s2 s3 s4 : ℝ) :
    Real.sin (2 * Real.arctan s2 + 2 * Real.arctan s3 + 2 * Real.arctan s4) =
      (2 * (1 - s2 * s3 - s2 * s4 - s3 * s4) * (s2 + s3 + s4 - s2 * s3 * s4)) /
        ((1 + s2 ^ 2) * (1 + s3 ^ 2) * (1 + s4 ^ 2)) := by
  rw [Real.sin_add, cos_two_arctan_add, sin_two_arctan_add, cos_two_arctan, sin_two_arctan]
  have h2 := one_add_sq_ne_zero s2
  have h3 := one_add_sq_ne_zero s3
  have h4 := one_add_sq_ne_zero s4
  field_simp [h2, h3, h4]
  ring

/-- 1D algebraic lower bound for `sin (2 arctan s)` on a positive interval `0 < l ≤ s ≤ u`. -/
theorem sin_two_arctan_ge_of_bounds {s l u m : ℝ} (hl : l ≤ s) (hu : s ≤ u) (hm : 0 ≤ m)
    (hql : 0 ≤ 2 * l - m * (1 + l ^ 2)) (hqu : 0 ≤ 2 * u - m * (1 + u ^ 2)) :
    m ≤ Real.sin (2 * Real.arctan s) := by
  rw [sin_two_arctan, le_div_iff₀ (one_add_sq_pos s)]
  by_cases hlu : l = u
  · subst hlu
    have hs : s = l := le_antisymm hu hl
    subst hs
    linarith
  · have hlt : 0 < u - l := sub_pos.mpr (lt_of_le_of_ne (le_trans hl hu) hlu)
    have h1 : 0 ≤ (u - s) * (2 * l - m * (1 + l ^ 2)) := mul_nonneg (by linarith) hql
    have h2 : 0 ≤ (s - l) * (2 * u - m * (1 + u ^ 2)) := mul_nonneg (by linarith) hqu
    have h3 : 0 ≤ (u - l) * m * (s - l) * (u - s) := by
      have : 0 ≤ (u - l) * m := mul_nonneg hlt.le hm
      have : 0 ≤ (u - l) * m * (s - l) := mul_nonneg this (by linarith)
      exact mul_nonneg this (by linarith)
    have hid : (u - l) * (2 * s - m * (1 + s ^ 2)) =
        (u - l) * m * (s - l) * (u - s) +
        (u - s) * (2 * l - m * (1 + l ^ 2)) +
        (s - l) * (2 * u - m * (1 + u ^ 2)) := by ring
    have hnonneg : 0 ≤ (u - l) * (2 * s - m * (1 + s ^ 2)) := by linarith
    have : 0 ≤ 2 * s - m * (1 + s ^ 2) := nonneg_of_mul_nonneg_right hnonneg hlt
    linarith

end SoundCIRIS
