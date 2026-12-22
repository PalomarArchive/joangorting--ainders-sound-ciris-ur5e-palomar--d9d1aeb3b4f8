/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import SoundCIRIS.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Closed-Form Forward Kinematics of the Universal Robots UR5e

Proves exact closed-form expressions for every DH homogeneous frame `ur5eFrame θ k`,
joint origin `ur5eOrigin θ k` (`k = 0 .. 6`), and joint axis `ur5eAxis θ k` (`k = 0 .. 5`)
directly from the canonical `4 × 4` Denavit–Hartenberg matrix products in `SoundCIRIS.Defs`.
-/

@[expose] public section

namespace SoundCIRIS

/-- Planar radial projection `ρ(θ₂, θ₃) = a₂ cos θ₂ + a₃ cos(θ₂ + θ₃)`. -/
noncomputable def ur5eRho (θ : Fin 6 → ℝ) : ℝ :=
  ur5e_a2 * Real.cos (θ 1) + ur5e_a3 * Real.cos (θ 1 + θ 2)

/-- Shoulder singularity radial factor `r(θ₂, θ₃, θ₄) = a₂ cos θ₂ + a₃ cos(θ₂ + θ₃) + d₅ sin(θ₂ + θ₃ + θ₄)`. -/
noncomputable def ur5eRadialR (θ : Fin 6 → ℝ) : ℝ :=
  ur5eRho θ + ur5e_d5 * Real.sin (θ 1 + θ 2 + θ 3)

private lemma dh_pi_div_two (θ d a : ℝ) :
    dhMatrix θ d a (Real.pi / 2) =
      !![Real.cos θ, 0, Real.sin θ, a * Real.cos θ;
         Real.sin θ, 0, -Real.cos θ, a * Real.sin θ;
         0, 1, 0, d;
         0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dhMatrix, Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma dh_neg_pi_div_two (θ d a : ℝ) :
    dhMatrix θ d a (-(Real.pi / 2)) =
      !![Real.cos θ, 0, -Real.sin θ, a * Real.cos θ;
         Real.sin θ, 0, Real.cos θ, a * Real.sin θ;
         0, -1, 0, d;
         0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dhMatrix, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma dh_zero (θ d a : ℝ) :
    dhMatrix θ d a 0 =
      !![Real.cos θ, -Real.sin θ, 0, a * Real.cos θ;
         Real.sin θ,  Real.cos θ, 0, a * Real.sin θ;
         0, 0, 1, d;
         0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dhMatrix, Real.cos_zero, Real.sin_zero]

private lemma ur5eA_0 (θ : Fin 6 → ℝ) :
    ur5eA θ 0 =
      !![Real.cos (θ 0), 0, Real.sin (θ 0), 0;
         Real.sin (θ 0), 0, -Real.cos (θ 0), 0;
         0, 1, 0, ur5e_d1;
         0, 0, 0, 1] := by
  simpa [ur5eA] using dh_pi_div_two (θ 0) ur5e_d1 0

private lemma ur5eA_1 (θ : Fin 6 → ℝ) :
    ur5eA θ 1 =
      !![Real.cos (θ 1), -Real.sin (θ 1), 0, ur5e_a2 * Real.cos (θ 1);
         Real.sin (θ 1),  Real.cos (θ 1), 0, ur5e_a2 * Real.sin (θ 1);
         0, 0, 1, 0;
         0, 0, 0, 1] := by
  simpa [ur5eA] using dh_zero (θ 1) 0 ur5e_a2

private lemma ur5eA_2 (θ : Fin 6 → ℝ) :
    ur5eA θ 2 =
      !![Real.cos (θ 2), -Real.sin (θ 2), 0, ur5e_a3 * Real.cos (θ 2);
         Real.sin (θ 2),  Real.cos (θ 2), 0, ur5e_a3 * Real.sin (θ 2);
         0, 0, 1, 0;
         0, 0, 0, 1] := by
  simpa [ur5eA] using dh_zero (θ 2) 0 ur5e_a3

private lemma ur5eA_3 (θ : Fin 6 → ℝ) :
    ur5eA θ 3 =
      !![Real.cos (θ 3), 0, Real.sin (θ 3), 0;
         Real.sin (θ 3), 0, -Real.cos (θ 3), 0;
         0, 1, 0, ur5e_d4;
         0, 0, 0, 1] := by
  simpa [ur5eA] using dh_pi_div_two (θ 3) ur5e_d4 0

private lemma ur5eA_4 (θ : Fin 6 → ℝ) :
    ur5eA θ 4 =
      !![Real.cos (θ 4), 0, -Real.sin (θ 4), 0;
         Real.sin (θ 4), 0,  Real.cos (θ 4), 0;
         0, -1, 0, ur5e_d5;
         0, 0, 0, 1] := by
  simpa [ur5eA] using dh_neg_pi_div_two (θ 4) ur5e_d5 0

private lemma ur5eA_5 (θ : Fin 6 → ℝ) :
    ur5eA θ 5 =
      !![Real.cos (θ 5), -Real.sin (θ 5), 0, 0;
         Real.sin (θ 5),  Real.cos (θ 5), 0, 0;
         0, 0, 1, ur5e_d6;
         0, 0, 0, 1] := by
  simpa [ur5eA] using dh_zero (θ 5) ur5e_d6 0

/-! ### Exact Closed-Form Cumulative Frames `T₁ .. T₆` -/

lemma ur5eFrame_1 (θ : Fin 6 → ℝ) :
    ur5eFrame θ 1 =
      !![Real.cos (θ 0), 0, Real.sin (θ 0), 0;
         Real.sin (θ 0), 0, -Real.cos (θ 0), 0;
         0, 1, 0, ur5e_d1;
         0, 0, 0, 1] := ur5eA_0 θ

lemma ur5eFrame_2 (θ : Fin 6 → ℝ) :
    ur5eFrame θ 2 =
      !![Real.cos (θ 0) * Real.cos (θ 1), -Real.cos (θ 0) * Real.sin (θ 1), Real.sin (θ 0),
           ur5e_a2 * Real.cos (θ 0) * Real.cos (θ 1);
         Real.sin (θ 0) * Real.cos (θ 1), -Real.sin (θ 0) * Real.sin (θ 1), -Real.cos (θ 0),
           ur5e_a2 * Real.sin (θ 0) * Real.cos (θ 1);
         Real.sin (θ 1), Real.cos (θ 1), 0, ur5e_d1 + ur5e_a2 * Real.sin (θ 1);
         0, 0, 0, 1] := by
  change ur5eA θ 0 * ur5eA θ 1 = _
  rw [ur5eA_0, ur5eA_1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

lemma ur5eFrame_3 (θ : Fin 6 → ℝ) :
    ur5eFrame θ 3 =
      !![Real.cos (θ 0) * Real.cos (θ 1 + θ 2), -Real.cos (θ 0) * Real.sin (θ 1 + θ 2), Real.sin (θ 0),
           Real.cos (θ 0) * ur5eRho θ;
         Real.sin (θ 0) * Real.cos (θ 1 + θ 2), -Real.sin (θ 0) * Real.sin (θ 1 + θ 2), -Real.cos (θ 0),
           Real.sin (θ 0) * ur5eRho θ;
         Real.sin (θ 1 + θ 2), Real.cos (θ 1 + θ 2), 0,
           ur5e_d1 + ur5e_a2 * Real.sin (θ 1) + ur5e_a3 * Real.sin (θ 1 + θ 2);
         0, 0, 0, 1] := by
  change ur5eFrame θ 2 * ur5eA θ 2 = _
  rw [ur5eFrame_2, ur5eA_2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, ur5eRho, Real.cos_add, Real.sin_add] <;> ring

lemma ur5eFrame_4 (θ : Fin 6 → ℝ) :
    ur5eFrame θ 4 =
      !![Real.cos (θ 0) * Real.cos (θ 1 + θ 2 + θ 3), Real.sin (θ 0),
           Real.cos (θ 0) * Real.sin (θ 1 + θ 2 + θ 3),
           Real.cos (θ 0) * ur5eRho θ + ur5e_d4 * Real.sin (θ 0);
         Real.sin (θ 0) * Real.cos (θ 1 + θ 2 + θ 3), -Real.cos (θ 0),
           Real.sin (θ 0) * Real.sin (θ 1 + θ 2 + θ 3),
           Real.sin (θ 0) * ur5eRho θ - ur5e_d4 * Real.cos (θ 0);
         Real.sin (θ 1 + θ 2 + θ 3), 0, -Real.cos (θ 1 + θ 2 + θ 3),
           ur5e_d1 + ur5e_a2 * Real.sin (θ 1) + ur5e_a3 * Real.sin (θ 1 + θ 2);
         0, 0, 0, 1] := by
  change ur5eFrame θ 3 * ur5eA θ 3 = _
  rw [ur5eFrame_3, ur5eA_3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Real.cos_add, Real.sin_add] <;> ring

lemma ur5eFrame_5 (θ : Fin 6 → ℝ) :
    ur5eFrame θ 5 =
      !![Real.cos (θ 0) * Real.cos (θ 1 + θ 2 + θ 3) * Real.cos (θ 4) + Real.sin (θ 0) * Real.sin (θ 4),
         -Real.cos (θ 0) * Real.sin (θ 1 + θ 2 + θ 3),
         -Real.cos (θ 0) * Real.cos (θ 1 + θ 2 + θ 3) * Real.sin (θ 4) + Real.sin (θ 0) * Real.cos (θ 4),
         Real.cos (θ 0) * ur5eRadialR θ + ur5e_d4 * Real.sin (θ 0);
         Real.sin (θ 0) * Real.cos (θ 1 + θ 2 + θ 3) * Real.cos (θ 4) - Real.cos (θ 0) * Real.sin (θ 4),
         -Real.sin (θ 0) * Real.sin (θ 1 + θ 2 + θ 3),
         -Real.sin (θ 0) * Real.cos (θ 1 + θ 2 + θ 3) * Real.sin (θ 4) - Real.cos (θ 0) * Real.cos (θ 4),
         Real.sin (θ 0) * ur5eRadialR θ - ur5e_d4 * Real.cos (θ 0);
         Real.sin (θ 1 + θ 2 + θ 3) * Real.cos (θ 4),
         Real.cos (θ 1 + θ 2 + θ 3),
         -Real.sin (θ 1 + θ 2 + θ 3) * Real.sin (θ 4),
         ur5e_d1 + ur5e_a2 * Real.sin (θ 1) + ur5e_a3 * Real.sin (θ 1 + θ 2) - ur5e_d5 * Real.cos (θ 1 + θ 2 + θ 3);
         0, 0, 0, 1] := by
  change ur5eFrame θ 4 * ur5eA θ 4 = _
  rw [ur5eFrame_4, ur5eA_4]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, ur5eRadialR] <;> ring

/-! ### Closed-Form Joint Origins `p₀ .. p₆` and Joint Axes `z₀ .. z₅` -/

lemma ur5eOrigin_0 (θ : Fin 6 → ℝ) : ur5eOrigin θ 0 = mkE3 0 0 0 := by
  ext i; fin_cases i <;> simp [ur5eOrigin, ur5eFrame, mkE3]

lemma ur5eOrigin_1 (θ : Fin 6 → ℝ) : ur5eOrigin θ 1 = mkE3 0 0 ur5e_d1 := by
  ext i; fin_cases i <;> simp [ur5eOrigin, ur5eFrame_1, mkE3]

lemma ur5eOrigin_2 (θ : Fin 6 → ℝ) :
    ur5eOrigin θ 2 =
      mkE3 (ur5e_a2 * Real.cos (θ 0) * Real.cos (θ 1))
           (ur5e_a2 * Real.sin (θ 0) * Real.cos (θ 1))
           (ur5e_d1 + ur5e_a2 * Real.sin (θ 1)) := by
  ext i; fin_cases i <;> simp [ur5eOrigin, ur5eFrame_2, mkE3]

lemma ur5eOrigin_3 (θ : Fin 6 → ℝ) :
    ur5eOrigin θ 3 =
      mkE3 (Real.cos (θ 0) * ur5eRho θ)
           (Real.sin (θ 0) * ur5eRho θ)
           (ur5e_d1 + ur5e_a2 * Real.sin (θ 1) + ur5e_a3 * Real.sin (θ 1 + θ 2)) := by
  ext i; fin_cases i <;> simp [ur5eOrigin, ur5eFrame_3, mkE3]

lemma ur5eOrigin_4 (θ : Fin 6 → ℝ) :
    ur5eOrigin θ 4 =
      mkE3 (Real.cos (θ 0) * ur5eRho θ + ur5e_d4 * Real.sin (θ 0))
           (Real.sin (θ 0) * ur5eRho θ - ur5e_d4 * Real.cos (θ 0))
           (ur5e_d1 + ur5e_a2 * Real.sin (θ 1) + ur5e_a3 * Real.sin (θ 1 + θ 2)) := by
  ext i; fin_cases i <;> simp [ur5eOrigin, ur5eFrame_4, mkE3]

lemma ur5eOrigin_5 (θ : Fin 6 → ℝ) :
    ur5eOrigin θ 5 =
      mkE3 (Real.cos (θ 0) * ur5eRadialR θ + ur5e_d4 * Real.sin (θ 0))
           (Real.sin (θ 0) * ur5eRadialR θ - ur5e_d4 * Real.cos (θ 0))
           (ur5e_d1 + ur5e_a2 * Real.sin (θ 1) + ur5e_a3 * Real.sin (θ 1 + θ 2) -
             ur5e_d5 * Real.cos (θ 1 + θ 2 + θ 3)) := by
  ext i; fin_cases i <;> simp [ur5eOrigin, ur5eFrame_5, mkE3]

lemma ur5eAxis_0 (θ : Fin 6 → ℝ) : ur5eAxis θ 0 = mkE3 0 0 1 := by
  ext i; fin_cases i <;> simp [ur5eAxis, ur5eFrame, mkE3]

lemma ur5eAxis_1 (θ : Fin 6 → ℝ) :
    ur5eAxis θ 1 = mkE3 (Real.sin (θ 0)) (-Real.cos (θ 0)) 0 := by
  ext i; fin_cases i <;> simp [ur5eAxis, ur5eFrame_1, mkE3]

lemma ur5eAxis_2 (θ : Fin 6 → ℝ) :
    ur5eAxis θ 2 = mkE3 (Real.sin (θ 0)) (-Real.cos (θ 0)) 0 := by
  ext i; fin_cases i <;> simp [ur5eAxis, ur5eFrame_2, mkE3]

lemma ur5eAxis_3 (θ : Fin 6 → ℝ) :
    ur5eAxis θ 3 = mkE3 (Real.sin (θ 0)) (-Real.cos (θ 0)) 0 := by
  ext i; fin_cases i <;> simp [ur5eAxis, ur5eFrame_3, mkE3]

lemma ur5eAxis_4 (θ : Fin 6 → ℝ) :
    ur5eAxis θ 4 =
      mkE3 (Real.cos (θ 0) * Real.sin (θ 1 + θ 2 + θ 3))
           (Real.sin (θ 0) * Real.sin (θ 1 + θ 2 + θ 3))
           (-Real.cos (θ 1 + θ 2 + θ 3)) := by
  ext i; fin_cases i <;> simp [ur5eAxis, ur5eFrame_4, mkE3]

lemma ur5eAxis_5 (θ : Fin 6 → ℝ) :
    ur5eAxis θ 5 =
      mkE3 (-Real.cos (θ 0) * Real.cos (θ 1 + θ 2 + θ 3) * Real.sin (θ 4) +
              Real.sin (θ 0) * Real.cos (θ 4))
           (-Real.sin (θ 0) * Real.cos (θ 1 + θ 2 + θ 3) * Real.sin (θ 4) -
              Real.cos (θ 0) * Real.cos (θ 4))
           (-Real.sin (θ 1 + θ 2 + θ 3) * Real.sin (θ 4)) := by
  ext i; fin_cases i <;> simp [ur5eAxis, ur5eFrame_5, mkE3]

/-- Tool flange origin `p₆ = p₅ + d₆ · z₅` (independent of `θ₆`). -/
lemma ur5eOrigin_6_eq (θ : Fin 6 → ℝ) :
    ur5eOrigin θ 6 = ur5eOrigin θ 5 + ur5e_d6 • ur5eAxis θ 5 := by
  have hF : ur5eFrame θ 6 = ur5eFrame θ 5 * ur5eA θ 5 := rfl
  ext i
  fin_cases i <;>
    simp [ur5eOrigin, ur5eAxis, hF, ur5eFrame_5, ur5eA_5, mkE3, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring

lemma ur5eOrigin_6 (θ : Fin 6 → ℝ) :
    ur5eOrigin θ 6 =
      mkE3 (Real.cos (θ 0) * ur5eRadialR θ + ur5e_d4 * Real.sin (θ 0) +
              ur5e_d6 * (-Real.cos (θ 0) * Real.cos (θ 1 + θ 2 + θ 3) * Real.sin (θ 4) +
                Real.sin (θ 0) * Real.cos (θ 4)))
           (Real.sin (θ 0) * ur5eRadialR θ - ur5e_d4 * Real.cos (θ 0) +
              ur5e_d6 * (-Real.sin (θ 0) * Real.cos (θ 1 + θ 2 + θ 3) * Real.sin (θ 4) -
                Real.cos (θ 0) * Real.cos (θ 4)))
           (ur5e_d1 + ur5e_a2 * Real.sin (θ 1) + ur5e_a3 * Real.sin (θ 1 + θ 2) -
              ur5e_d5 * Real.cos (θ 1 + θ 2 + θ 3) -
              ur5e_d6 * Real.sin (θ 1 + θ 2 + θ 3) * Real.sin (θ 4)) := by
  rw [ur5eOrigin_6_eq, ur5eOrigin_5, ur5eAxis_5]
  ext i; fin_cases i <;> simp [mkE3]
  ring

end SoundCIRIS
