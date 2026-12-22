/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import SoundCIRIS.Defs
public import SoundCIRIS.FK
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Closed-form determinant of the UR5e geometric Jacobian


We use the unimodular factorization `M₂ * M₁ * J * C = J₂ * C`, written in the equivalent form
`J = M₁⁻¹ * (M₂⁻¹ * J₂)`, where

* `M₁⁻¹ = diag(Rz(θ₀), Rz(θ₀))` is `rotInv` (`det = 1`);
* `M₂⁻¹ = [[I, -[w]ₓ], [0, I]]` with `w = d₆ z₅` in the shoulder frame is `shiftInv` (`det = 1`);
  it moves the reference point between `p₅` and `p₆`;
* `C` subtracts column `2` from column `1` and column `3` from column `2` (`colOps`, `det = 1`).

The swap of rows `0` and `1` (`det = -1`) is the sign `(-1) ^ (1 + 0)` in the Laplace expansion
along row `1`.

Correction to the informal plan: after the swap, column `0` is *not* zero below the diagonal. It
contains `d₄` (row `1`) and the `z₀` entry `1` (row `5`). It is *row* `0` that equals
`[r, 0, 0, 0, 0, 0]`, so we expand along that row. The remaining `5 × 5` minor is block
upper-triangular with diagonal blocks of sizes `2` and `3`.
-/

@[expose] public section

set_option autoImplicit false

namespace SoundCIRIS

namespace JacobianDet

/-! ### The matrices of the factorization -/

/-- `M₁⁻¹ = diag(Rz, Rz)` with `c = cos θ₀`, `s = sin θ₀`. -/
noncomputable def rotInv (c s : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![c, -s, 0, 0,  0, 0;
     s,  c, 0, 0,  0, 0;
     0,  0, 1, 0,  0, 0;
     0,  0, 0, c, -s, 0;
     0,  0, 0, s,  c, 0;
     0,  0, 0, 0,  0, 1]

/-- `M₂⁻¹ = [[I, [v]ₓ], [0, I]]` with `v = (x, y, z)`. -/
noncomputable def shiftInv (x y z : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 0, 0,  0, -z,  y;
     0, 1, 0,  z,  0, -x;
     0, 0, 1, -y,  x,  0;
     0, 0, 0,  1,  0,  0;
     0, 0, 0,  0,  1,  0;
     0, 0, 0,  0,  0,  1]

/-- `C`: column operations `col₁ -= col₂` and `col₂ -= col₃`. -/
noncomputable def colOps : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1,  0,  0, 0, 0, 0;
     0,  1,  0, 0, 0, 0;
     0, -1,  1, 0, 0, 0;
     0,  0, -1, 1, 0, 0;
     0,  0,  0, 0, 1, 0;
     0,  0,  0, 0, 0, 1]

/-- Shape of the Jacobian in the shoulder frame with reference point `p₅`. -/
noncomputable def J2 (d X1 X2 X3 Y1 Y2 Y3 s c s5 c5 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![d,  -Y1, -Y2, -Y3, 0,  0;
     X1, 0,   0,   0,   0,  0;
     0,  X1,  X2,  X3,  0,  0;
     0,  0,   0,   0,   s,  -(s5 * c);
     0,  -1,  -1,  -1,  0,  -c5;
     1,  0,   0,   0,   -c, -(s5 * s)]

/-- Shape of the Jacobian in the shoulder frame with reference point `p₆`. -/
noncomputable def J1 (d X1 X2 X3 Y1 Y2 Y3 s c s5 c5 x y z : ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  !![d + y,  -Y1 + z, -Y2 + z, -Y3 + z, -(y * c),      z * c5 - y * (s5 * s);
     X1 - x, 0,       0,       0,       z * s + x * c, x * (s5 * s) - z * (s5 * c);
     0,      X1 - x,  X2 - x,  X3 - x,  -(y * s),      y * (s5 * c) - x * c5;
     0,      0,       0,       0,       s,             -(s5 * c);
     0,      -1,      -1,      -1,      0,             -c5;
     1,      0,       0,       0,       -c,            -(s5 * s)]

/-- `J₂ * C`. -/
noncomputable def J2C (d X1 X2 X3 Y1 Y2 Y3 s c s5 c5 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![d,  -Y1 + Y2, -Y2 + Y3, -Y3, 0,  0;
     X1, 0,        0,        0,   0,  0;
     0,  X1 - X2,  X2 - X3,  X3,  0,  0;
     0,  0,        0,        0,   s,  -(s5 * c);
     0,  0,        0,        -1,  0,  -c5;
     1,  0,        0,        0,   -c, -(s5 * s)]

/-- The minor of `J₂ * C` obtained by deleting row `1` and column `0`. -/
noncomputable def minor5 (X1 X2 X3 Y1 Y2 Y3 s c s5 c5 : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-Y1 + Y2, -Y2 + Y3, -Y3, 0,  0;
     X1 - X2,  X2 - X3,  X3,  0,  0;
     0,        0,        0,   s,  -(s5 * c);
     0,        0,        -1,  0,  -c5;
     0,        0,        0,   -c, -(s5 * s)]

/-! ### Determinants of the unimodular factors -/

/-- Index splitting `6 = 3 + 3`. -/
def e6 : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv

/-- Index splitting `5 = 2 + 3`. -/
def e5 : Fin 2 ⊕ Fin 3 ≃ Fin 5 := finSumFinEquiv

theorem det_one3 : (!![1, 0, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := by
  simp [Matrix.det_fin_three]

theorem det_rot3 (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (!![c, -s, 0; s, c, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := by
  rw [Matrix.det_fin_three]
  change c * c * 1 - c * 0 * 0 - (-s) * s * 1 + (-s) * 0 * 0 + 0 * s * 0 - 0 * c * 0 = 1
  linear_combination h

theorem det_rotInv (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : (rotInv c s).det = 1 := by
  have hb : (rotInv c s).submatrix e6 e6 =
      Matrix.fromBlocks (!![c, -s, 0; s, c, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ)
        (!![0, 0, 0; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) 0
        (!![c, -s, 0; s, c, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl
  rw [← Matrix.det_submatrix_equiv_self e6, hb, Matrix.det_fromBlocks_zero₂₁,
    det_rot3 c s h, one_mul]

theorem det_shiftInv (x y z : ℝ) : (shiftInv x y z).det = 1 := by
  have hb : (shiftInv x y z).submatrix e6 e6 =
      Matrix.fromBlocks (!![1, 0, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ)
        (!![0, -z, y; z, 0, -x; -y, x, 0] : Matrix (Fin 3) (Fin 3) ℝ) 0
        (!![1, 0, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl
  rw [← Matrix.det_submatrix_equiv_self e6, hb, Matrix.det_fromBlocks_zero₂₁,
    det_one3, one_mul]

theorem det_colOps : colOps.det = 1 := by
  have hA : (!![1, 0, 0; 0, 1, 0; 0, -1, 1] : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := by
    simp [Matrix.det_fin_three]
  have hb : colOps.submatrix e6 e6 =
      Matrix.fromBlocks (!![1, 0, 0; 0, 1, 0; 0, -1, 1] : Matrix (Fin 3) (Fin 3) ℝ) 0
        (!![0, 0, -1; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ)
        (!![1, 0, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl
  rw [← Matrix.det_submatrix_equiv_self e6, hb, Matrix.det_fromBlocks_zero₁₂,
    hA, det_one3, one_mul]

/-! ### The block-triangular determinant -/

/-- Laplace expansion along row `1` when only its column-`0` entry can be nonzero. -/
theorem det_expand_row_one (M : Matrix (Fin 6) (Fin 6) ℝ)
    (h : ∀ k : Fin 6, k = 0 ∨ M 1 k = 0) :
    M.det = -(M 1 0 *
      (M.submatrix (Fin.succAbove (1 : Fin 6)) (Fin.succAbove (0 : Fin 6))).det) := by
  refine (Matrix.det_succ_row (n := 5) M (1 : Fin 6)).trans
    ((Finset.sum_eq_single (0 : Fin 6) ?_ ?_).trans ?_)
  · intro k _ hk
    have hk0 : M 1 k = 0 := (h k).resolve_left hk
    change (-1 : ℝ) ^ (_ : ℕ) * M 1 k * _ = 0
    rw [hk0, mul_zero, zero_mul]
  · intro hn
    exact absurd (Finset.mem_univ _) hn
  · change (-1 : ℝ) ^ (1 : ℕ) * M 1 0 *
      (M.submatrix (Fin.succAbove (1 : Fin 6)) (Fin.succAbove (0 : Fin 6))).det = _
    rw [pow_one]
    ring

theorem det_minor5 (X1 X2 X3 Y1 Y2 Y3 s c s5 c5 : ℝ) :
    (minor5 X1 X2 X3 Y1 Y2 Y3 s c s5 c5).det =
      ((-Y1 + Y2) * (X2 - X3) - (-Y2 + Y3) * (X1 - X2)) * -(s5 * (s ^ 2 + c ^ 2)) := by
  have hA : (!![-Y1 + Y2, -Y2 + Y3; X1 - X2, X2 - X3] : Matrix (Fin 2) (Fin 2) ℝ).det =
      (-Y1 + Y2) * (X2 - X3) - (-Y2 + Y3) * (X1 - X2) := by
    rw [Matrix.det_fin_two]
    rfl
  have hD : (!![0, s, -(s5 * c); -1, 0, -c5; 0, -c, -(s5 * s)] :
      Matrix (Fin 3) (Fin 3) ℝ).det = -(s5 * (s ^ 2 + c ^ 2)) := by
    rw [Matrix.det_fin_three]
    change (0 : ℝ) * 0 * (-(s5 * s)) - 0 * (-c5) * (-c) - s * (-1) * (-(s5 * s))
      + s * (-c5) * 0 + (-(s5 * c)) * (-1) * (-c) - (-(s5 * c)) * 0 * 0 = _
    ring
  have hb : (minor5 X1 X2 X3 Y1 Y2 Y3 s c s5 c5).submatrix e5 e5 =
      Matrix.fromBlocks
        (!![-Y1 + Y2, -Y2 + Y3; X1 - X2, X2 - X3] : Matrix (Fin 2) (Fin 2) ℝ)
        (!![-Y3, 0, 0; X3, 0, 0] : Matrix (Fin 2) (Fin 3) ℝ) 0
        (!![0, s, -(s5 * c); -1, 0, -c5; 0, -c, -(s5 * s)] : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl
  rw [← Matrix.det_submatrix_equiv_self e5, hb, Matrix.det_fromBlocks_zero₂₁, hA, hD]

theorem det_J2C (d X1 X2 X3 Y1 Y2 Y3 s c s5 c5 : ℝ) :
    (J2C d X1 X2 X3 Y1 Y2 Y3 s c s5 c5).det =
      X1 * ((-Y1 + Y2) * (X2 - X3) - (-Y2 + Y3) * (X1 - X2)) * (s5 * (s ^ 2 + c ^ 2)) := by
  have hrow : ∀ k : Fin 6, k = 0 ∨ J2C d X1 X2 X3 Y1 Y2 Y3 s c s5 c5 1 k = 0 := by
    intro k
    fin_cases k <;> first | exact Or.inl rfl | exact Or.inr rfl
  have hentry : J2C d X1 X2 X3 Y1 Y2 Y3 s c s5 c5 1 0 = X1 := rfl
  have hminor : (J2C d X1 X2 X3 Y1 Y2 Y3 s c s5 c5).submatrix
      (Fin.succAbove (1 : Fin 6)) (Fin.succAbove (0 : Fin 6)) =
        minor5 X1 X2 X3 Y1 Y2 Y3 s c s5 c5 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [det_expand_row_one _ hrow, hentry, hminor, det_minor5]
  ring

set_option maxHeartbeats 1600000 in
theorem J2_mul_colOps (d X1 X2 X3 Y1 Y2 Y3 s c s5 c5 : ℝ) :
    J2 d X1 X2 X3 Y1 Y2 Y3 s c s5 c5 * colOps = J2C d X1 X2 X3 Y1 Y2 Y3 s c s5 c5 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J2, colOps, J2C, Matrix.mul_apply, Fin.sum_univ_six,
      -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
    ring

theorem det_J2 (d X1 X2 X3 Y1 Y2 Y3 s c s5 c5 : ℝ) :
    (J2 d X1 X2 X3 Y1 Y2 Y3 s c s5 c5).det =
      X1 * ((-Y1 + Y2) * (X2 - X3) - (-Y2 + Y3) * (X1 - X2)) * (s5 * (s ^ 2 + c ^ 2)) := by
  have h := congrArg Matrix.det (J2_mul_colOps d X1 X2 X3 Y1 Y2 Y3 s c s5 c5)
  rw [Matrix.det_mul, det_colOps, mul_one, det_J2C] at h
  exact h

/-! ### The factorization of the Jacobian -/

set_option maxHeartbeats 1600000 in
theorem shiftInv_mul_J2 (d X1 X2 X3 Y1 Y2 Y3 s c s5 c5 x y z : ℝ) :
    shiftInv x y z * J2 d X1 X2 X3 Y1 Y2 Y3 s c s5 c5 =
      J1 d X1 X2 X3 Y1 Y2 Y3 s c s5 c5 x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shiftInv, J2, J1, Matrix.mul_apply, Fin.sum_univ_six,
      -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
    ring

/-- Entries of column `j` of the Jacobian from closed forms of `z_j`, `p_j` and `p₆`. -/
theorem jacobian_col (θ : Fin 6 → ℝ) (j : Fin 6) {z0 z1 z2 p0 p1 p2 q0 q1 q2 : ℝ}
    (hz : ur5eAxis θ j.castSucc = mkE3 z0 z1 z2)
    (hp : ur5eOrigin θ j.castSucc = mkE3 p0 p1 p2)
    (hq : ur5eOrigin θ 6 = mkE3 q0 q1 q2) :
    ur5eJacobian θ 0 j = z1 * (q2 - p2) - z2 * (q1 - p1) ∧
    ur5eJacobian θ 1 j = z2 * (q0 - p0) - z0 * (q2 - p2) ∧
    ur5eJacobian θ 2 j = z0 * (q1 - p1) - z1 * (q0 - p0) ∧
    ur5eJacobian θ 3 j = z0 ∧
    ur5eJacobian θ 4 j = z1 ∧
    ur5eJacobian θ 5 j = z2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change cross3 (ur5eAxis θ j.castSucc) (ur5eOrigin θ 6 - ur5eOrigin θ j.castSucc) 0 = _
    rw [hz, hp, hq]
    rfl
  · change cross3 (ur5eAxis θ j.castSucc) (ur5eOrigin θ 6 - ur5eOrigin θ j.castSucc) 1 = _
    rw [hz, hp, hq]
    rfl
  · change cross3 (ur5eAxis θ j.castSucc) (ur5eOrigin θ 6 - ur5eOrigin θ j.castSucc) 2 = _
    rw [hz, hp, hq]
    rfl
  · change ur5eAxis θ j.castSucc 0 = _
    rw [hz]
    rfl
  · change ur5eAxis θ j.castSucc 1 = _
    rw [hz]
    rfl
  · change ur5eAxis θ j.castSucc 2 = _
    rw [hz]
    rfl

set_option maxHeartbeats 4000000 in
/-- `J = M₁⁻¹ * (M₂⁻¹ * J₂)`. -/
theorem jacobian_eq (θ : Fin 6 → ℝ) :
    ur5eJacobian θ =
      rotInv (Real.cos (θ 0)) (Real.sin (θ 0)) *
        (shiftInv (ur5e_d6 * (Real.sin (θ 4) * Real.cos (θ 1 + θ 2 + θ 3)))
            (ur5e_d6 * Real.cos (θ 4))
            (ur5e_d6 * (Real.sin (θ 4) * Real.sin (θ 1 + θ 2 + θ 3))) *
          J2 ur5e_d4
            (ur5e_a2 * Real.cos (θ 1) + ur5e_a3 * Real.cos (θ 1 + θ 2) +
              ur5e_d5 * Real.sin (θ 1 + θ 2 + θ 3))
            (ur5e_a3 * Real.cos (θ 1 + θ 2) + ur5e_d5 * Real.sin (θ 1 + θ 2 + θ 3))
            (ur5e_d5 * Real.sin (θ 1 + θ 2 + θ 3))
            (ur5e_a2 * Real.sin (θ 1) + ur5e_a3 * Real.sin (θ 1 + θ 2) -
              ur5e_d5 * Real.cos (θ 1 + θ 2 + θ 3))
            (ur5e_a3 * Real.sin (θ 1 + θ 2) - ur5e_d5 * Real.cos (θ 1 + θ 2 + θ 3))
            (-(ur5e_d5 * Real.cos (θ 1 + θ 2 + θ 3)))
            (Real.sin (θ 1 + θ 2 + θ 3)) (Real.cos (θ 1 + θ 2 + θ 3))
            (Real.sin (θ 4)) (Real.cos (θ 4))) := by
  have h := Real.cos_sq_add_sin_sq (θ 0)
  have c0 := jacobian_col θ 0 (ur5eAxis_0 θ) (ur5eOrigin_0 θ) (ur5eOrigin_6 θ)
  have c1 := jacobian_col θ 1 (ur5eAxis_1 θ) (ur5eOrigin_1 θ) (ur5eOrigin_6 θ)
  have c2 := jacobian_col θ 2 (ur5eAxis_2 θ) (ur5eOrigin_2 θ) (ur5eOrigin_6 θ)
  have c3 := jacobian_col θ 3 (ur5eAxis_3 θ) (ur5eOrigin_3 θ) (ur5eOrigin_6 θ)
  have c4 := jacobian_col θ 4 (ur5eAxis_4 θ) (ur5eOrigin_4 θ) (ur5eOrigin_6 θ)
  have c5 := jacobian_col θ 5 (ur5eAxis_5 θ) (ur5eOrigin_5 θ) (ur5eOrigin_6 θ)
  rw [shiftInv_mul_J2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [c0, c1, c2, c3, c4, c5, ur5eRho, ur5eRadialR, rotInv, J1, Matrix.mul_apply,
      Fin.sum_univ_six, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
    first
    | ring1
    | linear_combination
        (ur5e_a2 * Real.cos (θ 1) + ur5e_a3 * Real.cos (θ 1 + θ 2) +
          ur5e_d5 * Real.sin (θ 1 + θ 2 + θ 3) -
          ur5e_d6 * (Real.sin (θ 4) * Real.cos (θ 1 + θ 2 + θ 3))) * h
    | linear_combination
        (ur5e_a3 * Real.cos (θ 1 + θ 2) + ur5e_d5 * Real.sin (θ 1 + θ 2 + θ 3) -
          ur5e_d6 * (Real.sin (θ 4) * Real.cos (θ 1 + θ 2 + θ 3))) * h
    | linear_combination
        (ur5e_d5 * Real.sin (θ 1 + θ 2 + θ 3) -
          ur5e_d6 * (Real.sin (θ 4) * Real.cos (θ 1 + θ 2 + θ 3))) * h
    | linear_combination
        (-(ur5e_d6 * Real.cos (θ 4) * Real.sin (θ 1 + θ 2 + θ 3))) * h


end JacobianDet

open JacobianDet in
/-- Closed-form determinant of the UR5e geometric Jacobian: the product of the elbow factor
`sin θ₂`, the wrist factor `sin θ₄` and the shoulder radial factor. -/
theorem ur5eJacobian_det (theta : Fin 6 → Real) :
    (ur5eJacobian theta).det =
      ur5e_a2 * ur5e_a3 * Real.sin (theta 2) * Real.sin (theta 4) *
        (ur5e_a2 * Real.cos (theta 1) + ur5e_a3 * Real.cos (theta 1 + theta 2) +
          ur5e_d5 * Real.sin (theta 1 + theta 2 + theta 3)) := by
  have hs : Real.sin (theta 2) =
      Real.sin (theta 1 + theta 2) * Real.cos (theta 1) -
        Real.cos (theta 1 + theta 2) * Real.sin (theta 1) := by
    rw [← Real.sin_sub, add_sub_cancel_left]
  have hψ := Real.sin_sq_add_cos_sq (theta 1 + theta 2 + theta 3)
  rw [jacobian_eq, Matrix.det_mul, Matrix.det_mul,
    det_rotInv _ _ (Real.cos_sq_add_sin_sq (theta 0)), det_shiftInv, det_J2, hs]
  linear_combination
    (ur5e_a2 * ur5e_a3 *
      (Real.sin (theta 1 + theta 2) * Real.cos (theta 1) -
        Real.cos (theta 1 + theta 2) * Real.sin (theta 1)) * Real.sin (theta 4) *
      (ur5e_a2 * Real.cos (theta 1) + ur5e_a3 * Real.cos (theta 1 + theta 2) +
        ur5e_d5 * Real.sin (theta 1 + theta 2 + theta 3))) * hψ

end SoundCIRIS
