/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Companion Odense Robotics Theorem: MiR Bounded-Curvature Safe Corridor

Proves an exact sufficient analytical lateral-deviation envelope for an arc-length parameterized
nonholonomic autonomous mobile robot (Odense Robotics MiR250 / MiR600 class) with footprint
radius `R`, bounded steering curvature `|φ(t) - φ(0)| ≤ κ · t`, initial lateral offset `y(0)`,
and initial heading `φ(0)`:

  `|y(0)| + L · |sin(φ(0))| + κ · L² / 2 + R ≤ w`
    ⟹ `∀ t ∈ [0, L], ∀ py, |py - y(t)| ≤ R → |py| ≤ w`.
-/

@[expose] public section

namespace SoundCIRIS

private lemma abs_sin_sub_le (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.sin) (f' := Real.cos)
    (s := Set.univ) (C := 1)
    (fun x _ => (Real.hasDerivAt_sin x).hasDerivWithinAt)
    (fun x _ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one x)
    convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using h

private lemma hasDerivAt_quad (A κ τ : ℝ) :
    HasDerivAt (fun x : ℝ => A * x + κ * x ^ 2 / 2) (A + κ * τ) τ := by
  have h1 : HasDerivAt (fun x : ℝ => A * x) (A * 1) τ := (hasDerivAt_id τ).const_mul A
  have h2 : HasDerivAt (fun x : ℝ => κ * x ^ 2 / 2) (κ * (2 * τ ^ 1) / 2) τ := by
    simpa [mul_assoc] using (((hasDerivAt_pow 2 τ).const_mul κ).div_const 2)
  convert h1.add h2 using 1
  ring

private lemma sub_le_of_deriv_le_linear {f : ℝ → ℝ} {A κ t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ τ ∈ Set.Icc (0 : ℝ) t, ∃ f' : ℝ, HasDerivAt f f' τ ∧ f' ≤ A + κ * τ) :
    f t - f 0 ≤ A * t + κ * t ^ 2 / 2 := by
  let g : ℝ → ℝ := fun τ => A * τ + κ * τ ^ 2 / 2 - f τ
  have hg_cont : ContinuousOn g (Set.Icc 0 t) := by
    intro τ hτ
    rcases hf τ hτ with ⟨f', hf', _⟩
    exact ((hasDerivAt_quad A κ τ).sub hf').continuousAt.continuousWithinAt
  have h0t : g 0 ≤ g t := by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · exact le_rfl
    · have hmvt := exists_deriv_eq_slope g hpos hg_cont (fun τ hτ => by
        rcases hf τ (Set.Ioo_subset_Icc_self hτ) with ⟨f', hf', _⟩
        exact ((hasDerivAt_quad A κ τ).sub hf').differentiableAt.differentiableWithinAt)
      rcases hmvt with ⟨c, hc, hslope⟩
      rcases hf c (Set.Ioo_subset_Icc_self hc) with ⟨f', hf', hle⟩
      have hdg : HasDerivAt g (A + κ * c - f') c := (hasDerivAt_quad A κ c).sub hf'
      rw [hdg.deriv] at hslope
      have hnonneg : 0 ≤ (g t - g 0) / (t - 0) := by linarith
      have hsub : 0 ≤ g t - g 0 := by
        have ht0 : 0 < t - 0 := by linarith
        exact (div_nonneg_iff.mp hnonneg).elim (fun h => h.1) (fun h => by linarith)
      linarith
  simp only [g, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, zero_sub] at h0t
  linarith

/-- **MiR Bounded-Curvature Safe Corridor Theorem:**
For any arc-length parameterized trajectory `y, φ : ℝ → ℝ` on `[0, L]` with `y'(t) = sin(φ(t))`
and bounded steering curvature `|φ(t) - φ(0)| ≤ κ · t`, if the worst-case lateral envelope
`|y(0)| + L · |sin(φ(0))| + κ · L² / 2 + R ≤ w`, then the entire robot footprint disk of
radius `R` remains inside the factory aisle `|p_y| ≤ w` for all `t ∈ [0, L]`. -/
theorem mir_bounded_curvature_corridor_proof
    {L κ R w : ℝ} (hL : 0 ≤ L) (hκ : 0 ≤ κ)
    (y φ : ℝ → ℝ)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) L, HasDerivAt y (Real.sin (φ t)) t)
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) L, |φ t - φ 0| ≤ κ * t)
    (hsafe : |y 0| + L * |Real.sin (φ 0)| + κ * L ^ 2 / 2 + R ≤ w) :
    ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ py : ℝ, |py - y t| ≤ R → |py| ≤ w := by
  intro t ht py hpy
  have ht0 : 0 ≤ t := ht.1
  have htL : t ≤ L := ht.2
  have h_upper : y t - y 0 ≤ |Real.sin (φ 0)| * t + κ * t ^ 2 / 2 := by
    apply sub_le_of_deriv_le_linear ht0
    intro τ hτ
    have hτL : τ ∈ Set.Icc (0 : ℝ) L := ⟨hτ.1, le_trans hτ.2 htL⟩
    refine ⟨Real.sin (φ τ), hy τ hτL, ?_⟩
    have h1 : Real.sin (φ τ) - Real.sin (φ 0) ≤ |Real.sin (φ τ) - Real.sin (φ 0)| := le_abs_self _
    have h2 : |Real.sin (φ τ) - Real.sin (φ 0)| ≤ |φ τ - φ 0| := abs_sin_sub_le (φ τ) (φ 0)
    have h3 : |φ τ - φ 0| ≤ κ * τ := hφ τ hτL
    have h4 : Real.sin (φ 0) ≤ |Real.sin (φ 0)| := le_abs_self _
    linarith
  have h_lower : (-y t) - (-y 0) ≤ |Real.sin (φ 0)| * t + κ * t ^ 2 / 2 := by
    apply sub_le_of_deriv_le_linear ht0
    intro τ hτ
    have hτL : τ ∈ Set.Icc (0 : ℝ) L := ⟨hτ.1, le_trans hτ.2 htL⟩
    refine ⟨-Real.sin (φ τ), (hy τ hτL).neg, ?_⟩
    have h1 : Real.sin (φ 0) - Real.sin (φ τ) ≤ |Real.sin (φ τ) - Real.sin (φ 0)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have h2 : |Real.sin (φ τ) - Real.sin (φ 0)| ≤ |φ τ - φ 0| := abs_sin_sub_le (φ τ) (φ 0)
    have h3 : |φ τ - φ 0| ≤ κ * τ := hφ τ hτL
    have h4 : -Real.sin (φ 0) ≤ |Real.sin (φ 0)| := neg_le_abs _
    linarith
  have h_abs_yt : |y t| ≤ |y 0| + |Real.sin (φ 0)| * t + κ * t ^ 2 / 2 := by
    rw [abs_le]
    have hy0_hi : y 0 ≤ |y 0| := le_abs_self _
    have hy0_lo : -|y 0| ≤ y 0 := neg_abs_le _
    constructor <;> linarith
  have h_t_le : |Real.sin (φ 0)| * t ≤ L * |Real.sin (φ 0)| := by
    have := mul_le_mul_of_nonneg_left htL (abs_nonneg (Real.sin (φ 0)))
    linarith
  have h_t2_le : κ * t ^ 2 / 2 ≤ κ * L ^ 2 / 2 := by
    have hsq : t ^ 2 ≤ L ^ 2 := by nlinarith
    have : κ * t ^ 2 ≤ κ * L ^ 2 := mul_le_mul_of_nonneg_left hsq hκ
    linarith
  have h_tri : |py| ≤ |py - y t| + |y t| := by
    calc |py| = |(py - y t) + y t| := by ring_nf
      _ ≤ |py - y t| + |y t| := abs_add_le _ _
  linarith

end SoundCIRIS
