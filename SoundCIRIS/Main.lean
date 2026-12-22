/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import SoundCIRIS.Defs
public import SoundCIRIS.FK
public import SoundCIRIS.HalfAngle
public import SoundCIRIS.JacobianDet
public import SoundCIRIS.Geometry
public import SoundCIRIS.MiR
import SoundCIRIS.Cert.Cert1Shoulder
import SoundCIRIS.Cert.Cert2Rho
import SoundCIRIS.Cert.Cert3TableP3
import SoundCIRIS.Cert.Cert4TableP5
import SoundCIRIS.Cert.Cert5TableP6
import SoundCIRIS.Cert.Cert6WallP6
import SoundCIRIS.Cert.Cert7CamP3
import SoundCIRIS.Cert.Cert8CamP5
import SoundCIRIS.Cert.Cert9CamP6
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Sound C-IRIS Master Assembly (`SoundCIRIS.Main`)

Combines the 9 kernel-verified Putinar/Schmüdgen SOS + `CholeskyNat` certificates with
closed-form UR5e Denavit–Hartenberg forward kinematics, exact 6×6 Jacobian determinant
factorization, and separating-plane capsule clearance geometry to prove:
- `ur5e_sound_ciris_certified_proof`: simultaneous quantitative collision clearance against
  `O_table`, `O_wall`, and `O_cam` across all physical UR5e capsules AND uniform
  singularity-freeness `|(ur5eJacobian (thetaOfS s)).det| ≥ 26 / 1000` for every `s ∈ PolytopeP`.
-/

@[expose] public section

namespace SoundCIRIS

/-! ### Elementary Box & Stereographic Bounds on `PolytopeP` -/

private lemma poly_bounds {s : Fin 6 → ℝ} (hs : s ∈ PolytopeP) :
    -(3 : ℝ) / 5 ≤ s 0 ∧ s 0 ≤ (3 : ℝ) / 5 ∧
    (-1 : ℝ) ≤ s 1 ∧ s 1 ≤ -(2 : ℝ) / 5 ∧
    (2 : ℝ) / 5 ≤ s 2 ∧ s 2 ≤ (1 : ℝ) ∧
    -(11 : ℝ) / 10 ≤ s 3 ∧ s 3 ≤ -(1 : ℝ) / 2 ∧
    (2 : ℝ) / 5 ≤ s 4 ∧ s 4 ≤ (11 : ℝ) / 10 ∧
    (-1 : ℝ) ≤ s 5 ∧ s 5 ≤ (1 : ℝ) ∧
    s 1 + s 2 ≤ (3 : ℝ) / 10 := hs

private lemma cos_s0_nonneg {s0 : ℝ} (hlo : -(3 : ℝ) / 5 ≤ s0) (hhi : s0 ≤ (3 : ℝ) / 5) :
    0 ≤ Real.cos (2 * Real.arctan s0) := by
  rw [cos_two_arctan]
  exact div_nonneg (by nlinarith) (one_add_sq_pos s0).le

private lemma sin_s0_le {s0 : ℝ} (_hlo : -(3 : ℝ) / 5 ≤ s0) (hhi : s0 ≤ (3 : ℝ) / 5) :
    Real.sin (2 * Real.arctan s0) ≤ (15 : ℝ) / 17 := by
  rw [sin_two_arctan, div_le_iff₀ (one_add_sq_pos s0)]
  have hq : 0 ≤ (3 - 5 * s0) * (5 - 3 * s0) := mul_nonneg (by linarith) (by linarith)
  nlinarith

private lemma cos_s1_nonneg {s1 : ℝ} (hlo : (-1 : ℝ) ≤ s1) (hhi : s1 ≤ -(2 : ℝ) / 5) :
    0 ≤ Real.cos (2 * Real.arctan s1) := by
  rw [cos_two_arctan]
  exact div_nonneg (by nlinarith) (one_add_sq_pos s1).le

private lemma sin_s1_le_neg {s1 : ℝ} (hlo : (-1 : ℝ) ≤ s1) (hhi : s1 ≤ -(2 : ℝ) / 5) :
    Real.sin (2 * Real.arctan s1) ≤ -(20 : ℝ) / 29 := by
  have h := sin_two_arctan_ge_of_bounds (s := -s1) (l := (2 : ℝ) / 5) (u := 1) (m := (20 : ℝ) / 29)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  rw [Real.arctan_neg, mul_neg, Real.sin_neg] at h
  linarith

private lemma sin_s2_ge {s2 : ℝ} (hlo : (2 : ℝ) / 5 ≤ s2) (hhi : s2 ≤ 1) :
    (20 : ℝ) / 29 ≤ Real.sin (2 * Real.arctan s2) :=
  sin_two_arctan_ge_of_bounds hlo hhi (by norm_num) (by norm_num) (by norm_num)

private lemma sin_s4_ge {s4 : ℝ} (hlo : (2 : ℝ) / 5 ≤ s4) (hhi : s4 ≤ (11 : ℝ) / 10) :
    (20 : ℝ) / 29 ≤ Real.sin (2 * Real.arctan s4) :=
  sin_two_arctan_ge_of_bounds hlo hhi (by norm_num) (by norm_num) (by norm_num)

/-! ### Helper Variable Maps for Evaluating `PExpr` Certificates -/

private def env23 (s : Fin 6 → ℝ) : Nat → ℝ
  | 0 => s 1 | 1 => s 2 | _ => 0

private def env234 (s : Fin 6 → ℝ) : Nat → ℝ
  | 0 => s 1 | 1 => s 2 | 2 => s 3 | _ => 0

private def env2345 (s : Fin 6 → ℝ) : Nat → ℝ
  | 0 => s 1 | 1 => s 2 | 2 => s 3 | 3 => s 4 | _ => 0

private def env12345 (s : Fin 6 → ℝ) : Nat → ℝ
  | 0 => s 0 | 1 => s 1 | 2 => s 2 | 3 => s 3 | 4 => s 4 | _ => 0

/-! ### Bridging Each Verified SOS Certificate to Exact UR5e Kinematics -/

private lemma cert1_shoulder_bound {s : Fin 6 → ℝ} (hs : s ∈ PolytopeP) :
    ur5eRadialR (thetaOfS s) ≤ -(33 : ℝ) / 100 := by
  have hb := poly_bounds hs
  have hF := Cert.Cert1Shoulder.F_nonneg (env234 s) (by
    intro t ht
    simp only [Cert.Cert1Shoulder.bs, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Cert.Cert1Shoulder.g_s2, PExpr.eval, SNat.toReal, env234, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert1Shoulder.g_s3, PExpr.eval, SNat.toReal, env234, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert1Shoulder.g_s4, PExpr.eval, SNat.toReal, env234, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert1Shoulder.g_s2_s3, Cert.Cert1Shoulder.g_s2, Cert.Cert1Shoulder.g_s3,
        PExpr.eval, SNat.toReal, env234, Nat.cast_ofNat, Nat.cast_one]
      exact mul_nonneg (by nlinarith) (by nlinarith)
    · simp only [Cert.Cert1Shoulder.g_s2_s4, Cert.Cert1Shoulder.g_s2, Cert.Cert1Shoulder.g_s4,
        PExpr.eval, SNat.toReal, env234, Nat.cast_ofNat, Nat.cast_one]
      exact mul_nonneg (by nlinarith) (by nlinarith)
    · simp only [Cert.Cert1Shoulder.g_s3_s4, Cert.Cert1Shoulder.g_s3, Cert.Cert1Shoulder.g_s4,
        PExpr.eval, SNat.toReal, env234, Nat.cast_ofNat, Nat.cast_one]
      exact mul_nonneg (by nlinarith) (by nlinarith))
  simp only [Cert.Cert1Shoulder.F, Cert.Cert1Shoulder.N_sh, Cert.Cert1Shoulder.N_rho,
    Cert.Cert1Shoulder.C23, Cert.Cert1Shoulder.S234, Cert.Cert1Shoulder.u23, Cert.Cert1Shoulder.v23,
    Cert.Cert1Shoulder.U234, Cert.Cert1Shoulder.V234, Cert.Cert1Shoulder.E_s2, Cert.Cert1Shoulder.E_s3,
    Cert.Cert1Shoulder.E_s4, Cert.Cert1Shoulder.C_s2, PExpr.eval, SNat.toReal, env234, Nat.cast_ofNat, Nat.cast_one] at hF
  have h2 := one_add_sq_pos (s 1)
  have h3 := one_add_sq_pos (s 2)
  have h4 := one_add_sq_pos (s 3)
  have hden : 0 < 10000 * ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2)) := by positivity
  simp only [ur5eRadialR, ur5eRho, thetaOfS, ur5e_a2, ur5e_a3, ur5e_d5,
    cos_two_arctan, cos_two_arctan_add, sin_two_arctan_add3]
  have hid : (-(33 : ℝ) / 100) -
      (-(4250 : ℝ) / 10000 * ((1 - s 1 ^ 2) / (1 + s 1 ^ 2)) +
       -(3922 : ℝ) / 10000 * (((1 - s 1 * s 2) ^ 2 - (s 1 + s 2) ^ 2) / ((1 + s 1 ^ 2) * (1 + s 2 ^ 2))) +
       (997 : ℝ) / 10000 * (2 * (1 - s 1 * s 2 - s 1 * s 3 - s 2 * s 3) *
         (s 1 + s 2 + s 3 - s 1 * s 2 * s 3) / ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2)))) =
      (Cert.Cert1Shoulder.F.eval (env234 s)) /
        (10000 * ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2))) := by
    simp only [Cert.Cert1Shoulder.F, Cert.Cert1Shoulder.N_sh, Cert.Cert1Shoulder.N_rho,
      Cert.Cert1Shoulder.C23, Cert.Cert1Shoulder.S234, Cert.Cert1Shoulder.u23, Cert.Cert1Shoulder.v23,
      Cert.Cert1Shoulder.U234, Cert.Cert1Shoulder.V234, Cert.Cert1Shoulder.E_s2, Cert.Cert1Shoulder.E_s3,
      Cert.Cert1Shoulder.E_s4, Cert.Cert1Shoulder.C_s2, PExpr.eval, SNat.toReal, env234, Nat.cast_ofNat, Nat.cast_one]
    field_simp [h2.ne', h3.ne', h4.ne']
    ring
  have hnonneg : 0 ≤ (Cert.Cert1Shoulder.F.eval (env234 s)) /
      (10000 * ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2))) := by
    apply div_nonneg _ hden.le
    simpa only [Cert.Cert1Shoulder.F, Cert.Cert1Shoulder.N_sh, Cert.Cert1Shoulder.N_rho,
      Cert.Cert1Shoulder.C23, Cert.Cert1Shoulder.S234, Cert.Cert1Shoulder.u23, Cert.Cert1Shoulder.v23,
      Cert.Cert1Shoulder.U234, Cert.Cert1Shoulder.V234, Cert.Cert1Shoulder.E_s2, Cert.Cert1Shoulder.E_s3,
      Cert.Cert1Shoulder.E_s4, Cert.Cert1Shoulder.C_s2, PExpr.eval, SNat.toReal, env234, Nat.cast_ofNat, Nat.cast_one] using hF
  linarith

private lemma cert2_rho_bound {s : Fin 6 → ℝ} (hs : s ∈ PolytopeP) :
    ur5eRho (thetaOfS s) ≤ -(15 : ℝ) / 100 := by
  have hb := poly_bounds hs
  have hF := Cert.Cert2Rho.F_nonneg (env23 s) (by
    intro t ht
    simp only [Cert.Cert2Rho.bs, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · simp only [Cert.Cert2Rho.g_s2, PExpr.eval, SNat.toReal, env23, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert2Rho.g_s3, PExpr.eval, SNat.toReal, env23, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert2Rho.g_s2_s3, Cert.Cert2Rho.g_s2, Cert.Cert2Rho.g_s3,
        PExpr.eval, SNat.toReal, env23, Nat.cast_ofNat, Nat.cast_one]
      exact mul_nonneg (by nlinarith) (by nlinarith))
  have h2 := one_add_sq_pos (s 1)
  have h3 := one_add_sq_pos (s 2)
  have hden : 0 < 10000 * ((1 + s 1 ^ 2) * (1 + s 2 ^ 2)) := by positivity
  simp only [ur5eRho, thetaOfS, ur5e_a2, ur5e_a3, cos_two_arctan, cos_two_arctan_add]
  have hid : (-(15 : ℝ) / 100) -
      (-(4250 : ℝ) / 10000 * ((1 - s 1 ^ 2) / (1 + s 1 ^ 2)) +
       -(3922 : ℝ) / 10000 * (((1 - s 1 * s 2) ^ 2 - (s 1 + s 2) ^ 2) / ((1 + s 1 ^ 2) * (1 + s 2 ^ 2)))) =
      (Cert.Cert2Rho.F.eval (env23 s)) / (10000 * ((1 + s 1 ^ 2) * (1 + s 2 ^ 2))) := by
    simp only [Cert.Cert2Rho.F, Cert.Cert2Rho.N_rho, Cert.Cert2Rho.C23, Cert.Cert2Rho.u23,
      Cert.Cert2Rho.v23, Cert.Cert2Rho.E_s2, Cert.Cert2Rho.E_s3, Cert.Cert2Rho.C_s2,
      PExpr.eval, SNat.toReal, env23, Nat.cast_ofNat, Nat.cast_one]
    field_simp [h2.ne', h3.ne']
    ring
  have hnn : 0 ≤ (Cert.Cert2Rho.F.eval (env23 s)) / (10000 * ((1 + s 1 ^ 2) * (1 + s 2 ^ 2))) :=
    div_nonneg hF hden.le
  linarith

private lemma cert3_table_p3 {s : Fin 6 → ℝ} (hs : s ∈ PolytopeP) :
    (15 : ℝ) / 100 ≤ (ur5eOrigin (thetaOfS s) 3) 2 := by
  have hb := poly_bounds hs
  have hF := Cert.Cert3TableP3.F_nonneg (env23 s) (by
    intro t ht
    simp only [Cert.Cert3TableP3.bs, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · simp only [Cert.Cert3TableP3.g_s2, PExpr.eval, SNat.toReal, env23, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert3TableP3.g_s3, PExpr.eval, SNat.toReal, env23, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert3TableP3.g_s2_s3, Cert.Cert3TableP3.g_s2, Cert.Cert3TableP3.g_s3,
        PExpr.eval, SNat.toReal, env23, Nat.cast_ofNat, Nat.cast_one]
      exact mul_nonneg (by nlinarith) (by nlinarith)
    · simp only [Cert.Cert3TableP3.g_coup, PExpr.eval, SNat.toReal, env23, Nat.cast_ofNat, Nat.cast_one]; linarith)
  have h2 := one_add_sq_pos (s 1)
  have h3 := one_add_sq_pos (s 2)
  have hden : 0 < 10000 * ((1 + s 1 ^ 2) * (1 + s 2 ^ 2)) := by positivity
  rw [ur5eOrigin_3]
  simp only [mkE3, Matrix.cons_val, thetaOfS, ur5e_d1, ur5e_a2, ur5e_a3,
    sin_two_arctan, sin_two_arctan_add]
  have hid : ((1625 : ℝ) / 10000 + -(4250 : ℝ) / 10000 * (2 * s 1 / (1 + s 1 ^ 2)) +
      -(3922 : ℝ) / 10000 * (2 * (1 - s 1 * s 2) * (s 1 + s 2) / ((1 + s 1 ^ 2) * (1 + s 2 ^ 2)))) -
      (15 : ℝ) / 100 =
      (Cert.Cert3TableP3.F.eval (env23 s)) / (10000 * ((1 + s 1 ^ 2) * (1 + s 2 ^ 2))) := by
    simp only [Cert.Cert3TableP3.F, Cert.Cert3TableP3.N_z3, Cert.Cert3TableP3.S23,
      Cert.Cert3TableP3.u23, Cert.Cert3TableP3.v23, Cert.Cert3TableP3.E_s2, Cert.Cert3TableP3.E_s3,
      Cert.Cert3TableP3.S_s2, PExpr.eval, SNat.toReal, env23, Nat.cast_ofNat, Nat.cast_one]
    field_simp [h2.ne', h3.ne']
    ring
  have hnn : 0 ≤ (Cert.Cert3TableP3.F.eval (env23 s)) / (10000 * ((1 + s 1 ^ 2) * (1 + s 2 ^ 2))) :=
    div_nonneg hF hden.le
  linarith

private lemma cert4_table_p5 {s : Fin 6 → ℝ} (hs : s ∈ PolytopeP) :
    (15 : ℝ) / 100 ≤ (ur5eOrigin (thetaOfS s) 5) 2 := by
  have hb := poly_bounds hs
  have hF := Cert.Cert4TableP5.F_nonneg (env234 s) (by
    intro t ht
    simp only [Cert.Cert4TableP5.bs, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Cert.Cert4TableP5.g_s2, PExpr.eval, SNat.toReal, env234, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert4TableP5.g_s3, PExpr.eval, SNat.toReal, env234, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert4TableP5.g_s4, PExpr.eval, SNat.toReal, env234, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert4TableP5.g_s2_s3, Cert.Cert4TableP5.g_s2, Cert.Cert4TableP5.g_s3,
        PExpr.eval, SNat.toReal, env234, Nat.cast_ofNat, Nat.cast_one]
      exact mul_nonneg (by nlinarith) (by nlinarith)
    · simp only [Cert.Cert4TableP5.g_s2_s4, Cert.Cert4TableP5.g_s2, Cert.Cert4TableP5.g_s4,
        PExpr.eval, SNat.toReal, env234, Nat.cast_ofNat, Nat.cast_one]
      exact mul_nonneg (by nlinarith) (by nlinarith)
    · simp only [Cert.Cert4TableP5.g_s3_s4, Cert.Cert4TableP5.g_s3, Cert.Cert4TableP5.g_s4,
        PExpr.eval, SNat.toReal, env234, Nat.cast_ofNat, Nat.cast_one]
      exact mul_nonneg (by nlinarith) (by nlinarith)
    · simp only [Cert.Cert4TableP5.g_coup, PExpr.eval, SNat.toReal, env234, Nat.cast_ofNat, Nat.cast_one]; linarith)
  have h2 := one_add_sq_pos (s 1)
  have h3 := one_add_sq_pos (s 2)
  have h4 := one_add_sq_pos (s 3)
  have hden : 0 < 10000 * ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2)) := by positivity
  rw [ur5eOrigin_5]
  simp only [mkE3, Matrix.cons_val, thetaOfS, ur5e_d1, ur5e_a2, ur5e_a3, ur5e_d5,
    sin_two_arctan, sin_two_arctan_add, cos_two_arctan_add3]
  have hid : ((1625 : ℝ) / 10000 + -(4250 : ℝ) / 10000 * (2 * s 1 / (1 + s 1 ^ 2)) +
      -(3922 : ℝ) / 10000 * (2 * (1 - s 1 * s 2) * (s 1 + s 2) / ((1 + s 1 ^ 2) * (1 + s 2 ^ 2))) -
      (997 : ℝ) / 10000 * (((1 - s 1 * s 2 - s 1 * s 3 - s 2 * s 3) ^ 2 -
        (s 1 + s 2 + s 3 - s 1 * s 2 * s 3) ^ 2) / ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2)))) -
      (15 : ℝ) / 100 =
      (Cert.Cert4TableP5.F.eval (env234 s)) /
        (10000 * ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2))) := by
    simp only [Cert.Cert4TableP5.F, Cert.Cert4TableP5.N_z5, Cert.Cert4TableP5.N_z3,
      Cert.Cert4TableP5.S23, Cert.Cert4TableP5.C234, Cert.Cert4TableP5.u23, Cert.Cert4TableP5.v23,
      Cert.Cert4TableP5.U234, Cert.Cert4TableP5.V234, Cert.Cert4TableP5.E_s2, Cert.Cert4TableP5.E_s3,
      Cert.Cert4TableP5.E_s4, Cert.Cert4TableP5.S_s2, PExpr.eval, SNat.toReal, env234, Nat.cast_ofNat, Nat.cast_one]
    field_simp [h2.ne', h3.ne', h4.ne']
    ring
  have hnn : 0 ≤ (Cert.Cert4TableP5.F.eval (env234 s)) /
      (10000 * ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2))) :=
    div_nonneg hF hden.le
  linarith

private lemma cert5_table_p6 {s : Fin 6 → ℝ} (hs : s ∈ PolytopeP) :
    (15 : ℝ) / 100 ≤ (ur5eOrigin (thetaOfS s) 6) 2 := by
  have hb := poly_bounds hs
  have hF := Cert.Cert5TableP6.F_nonneg (env2345 s) (by
    intro t ht
    simp only [Cert.Cert5TableP6.bs, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Cert.Cert5TableP6.g_s2, PExpr.eval, SNat.toReal, env2345, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert5TableP6.g_s3, PExpr.eval, SNat.toReal, env2345, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert5TableP6.g_s4, PExpr.eval, SNat.toReal, env2345, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert5TableP6.g_s5, PExpr.eval, SNat.toReal, env2345, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert5TableP6.g_s2_s3, Cert.Cert5TableP6.g_s2, Cert.Cert5TableP6.g_s3,
        PExpr.eval, SNat.toReal, env2345, Nat.cast_ofNat, Nat.cast_one]; exact mul_nonneg (by nlinarith) (by nlinarith)
    · simp only [Cert.Cert5TableP6.g_s2_s4, Cert.Cert5TableP6.g_s2, Cert.Cert5TableP6.g_s4,
        PExpr.eval, SNat.toReal, env2345, Nat.cast_ofNat, Nat.cast_one]; exact mul_nonneg (by nlinarith) (by nlinarith)
    · simp only [Cert.Cert5TableP6.g_s2_s5, Cert.Cert5TableP6.g_s2, Cert.Cert5TableP6.g_s5,
        PExpr.eval, SNat.toReal, env2345, Nat.cast_ofNat, Nat.cast_one]; exact mul_nonneg (by nlinarith) (by nlinarith)
    · simp only [Cert.Cert5TableP6.g_s3_s4, Cert.Cert5TableP6.g_s3, Cert.Cert5TableP6.g_s4,
        PExpr.eval, SNat.toReal, env2345, Nat.cast_ofNat, Nat.cast_one]; exact mul_nonneg (by nlinarith) (by nlinarith)
    · simp only [Cert.Cert5TableP6.g_s3_s5, Cert.Cert5TableP6.g_s3, Cert.Cert5TableP6.g_s5,
        PExpr.eval, SNat.toReal, env2345, Nat.cast_ofNat, Nat.cast_one]; exact mul_nonneg (by nlinarith) (by nlinarith)
    · simp only [Cert.Cert5TableP6.g_s4_s5, Cert.Cert5TableP6.g_s4, Cert.Cert5TableP6.g_s5,
        PExpr.eval, SNat.toReal, env2345, Nat.cast_ofNat, Nat.cast_one]; exact mul_nonneg (by nlinarith) (by nlinarith)
    · simp only [Cert.Cert5TableP6.g_coup, PExpr.eval, SNat.toReal, env2345, Nat.cast_ofNat, Nat.cast_one]; linarith)
  have h2 := one_add_sq_pos (s 1)
  have h3 := one_add_sq_pos (s 2)
  have h4 := one_add_sq_pos (s 3)
  have h5 := one_add_sq_pos (s 4)
  have hden : 0 < 10000 * ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2) * (1 + s 4 ^ 2)) := by positivity
  rw [ur5eOrigin_6]
  simp only [mkE3, Matrix.cons_val, thetaOfS, ur5e_d1, ur5e_a2, ur5e_a3, ur5e_d5, ur5e_d6,
    sin_two_arctan, sin_two_arctan_add, cos_two_arctan_add3, sin_two_arctan_add3]
  have hid : ((1625 : ℝ) / 10000 + -(4250 : ℝ) / 10000 * (2 * s 1 / (1 + s 1 ^ 2)) +
      -(3922 : ℝ) / 10000 * (2 * (1 - s 1 * s 2) * (s 1 + s 2) / ((1 + s 1 ^ 2) * (1 + s 2 ^ 2))) -
      (997 : ℝ) / 10000 * (((1 - s 1 * s 2 - s 1 * s 3 - s 2 * s 3) ^ 2 -
        (s 1 + s 2 + s 3 - s 1 * s 2 * s 3) ^ 2) / ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2))) -
      (996 : ℝ) / 10000 * (2 * (1 - s 1 * s 2 - s 1 * s 3 - s 2 * s 3) *
        (s 1 + s 2 + s 3 - s 1 * s 2 * s 3) / ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2))) *
        (2 * s 4 / (1 + s 4 ^ 2))) -
      (15 : ℝ) / 100 =
      (Cert.Cert5TableP6.F.eval (env2345 s)) /
        (10000 * ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2) * (1 + s 4 ^ 2))) := by
    simp only [Cert.Cert5TableP6.F, Cert.Cert5TableP6.N_z6, Cert.Cert5TableP6.N_z5,
      Cert.Cert5TableP6.N_z3, Cert.Cert5TableP6.S23, Cert.Cert5TableP6.C234, Cert.Cert5TableP6.S234,
      Cert.Cert5TableP6.u23, Cert.Cert5TableP6.v23, Cert.Cert5TableP6.U234, Cert.Cert5TableP6.V234,
      Cert.Cert5TableP6.E_s2, Cert.Cert5TableP6.E_s3, Cert.Cert5TableP6.E_s4, Cert.Cert5TableP6.E_s5,
      Cert.Cert5TableP6.S_s2, Cert.Cert5TableP6.S_s5, PExpr.eval, SNat.toReal, env2345, Nat.cast_ofNat, Nat.cast_one]
    field_simp [h2.ne', h3.ne', h4.ne', h5.ne']
    ring
  have hnn : 0 ≤ (Cert.Cert5TableP6.F.eval (env2345 s)) /
      (10000 * ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2) * (1 + s 4 ^ 2))) :=
    div_nonneg hF hden.le
  linarith

private lemma cert6_wall_p6 {s : Fin 6 → ℝ} (hs : s ∈ PolytopeP) :
    (ur5eOrigin (thetaOfS s) 6) 0 ≤ (145 : ℝ) / 1000 := by
  have hb := poly_bounds hs
  have hF := Cert.Cert6WallP6.F_nonneg (env12345 s) (by
    intro t ht
    simp only [Cert.Cert6WallP6.bs, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · simp only [Cert.Cert6WallP6.g_s1, PExpr.eval, SNat.toReal, env12345, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert6WallP6.g_s2, PExpr.eval, SNat.toReal, env12345, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert6WallP6.g_s3, PExpr.eval, SNat.toReal, env12345, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert6WallP6.g_s4, PExpr.eval, SNat.toReal, env12345, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert6WallP6.g_s5, PExpr.eval, SNat.toReal, env12345, Nat.cast_ofNat, Nat.cast_one]; nlinarith)
  have h1 := one_add_sq_pos (s 0)
  have h2 := one_add_sq_pos (s 1)
  have h3 := one_add_sq_pos (s 2)
  have h4 := one_add_sq_pos (s 3)
  have h5 := one_add_sq_pos (s 4)
  have hden : 0 < 10000 * ((1 + s 0 ^ 2) * (1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2) * (1 + s 4 ^ 2)) := by
    positivity
  rw [ur5eOrigin_6]
  simp only [mkE3, Matrix.cons_val_zero, ur5eRadialR, ur5eRho, thetaOfS,
    ur5e_a2, ur5e_a3, ur5e_d4, ur5e_d5, ur5e_d6,
    cos_two_arctan, sin_two_arctan, cos_two_arctan_add, cos_two_arctan_add3, sin_two_arctan_add3]
  have hid : (145 : ℝ) / 1000 -
      (((1 - s 0 ^ 2) / (1 + s 0 ^ 2)) *
        (-(4250 : ℝ) / 10000 * ((1 - s 1 ^ 2) / (1 + s 1 ^ 2)) +
         -(3922 : ℝ) / 10000 * (((1 - s 1 * s 2) ^ 2 - (s 1 + s 2) ^ 2) / ((1 + s 1 ^ 2) * (1 + s 2 ^ 2))) +
         (997 : ℝ) / 10000 * (2 * (1 - s 1 * s 2 - s 1 * s 3 - s 2 * s 3) *
           (s 1 + s 2 + s 3 - s 1 * s 2 * s 3) / ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2)))) +
       (1333 : ℝ) / 10000 * (2 * s 0 / (1 + s 0 ^ 2)) +
       (996 : ℝ) / 10000 *
         (-((1 - s 0 ^ 2) / (1 + s 0 ^ 2)) *
            (((1 - s 1 * s 2 - s 1 * s 3 - s 2 * s 3) ^ 2 -
              (s 1 + s 2 + s 3 - s 1 * s 2 * s 3) ^ 2) / ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2))) *
            (2 * s 4 / (1 + s 4 ^ 2)) +
          (2 * s 0 / (1 + s 0 ^ 2)) * ((1 - s 4 ^ 2) / (1 + s 4 ^ 2)))) =
      (Cert.Cert6WallP6.F.eval (env12345 s)) /
        (10000 * ((1 + s 0 ^ 2) * (1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2) * (1 + s 4 ^ 2))) := by
    simp only [Cert.Cert6WallP6.F, Cert.Cert6WallP6.N_x6, Cert.Cert6WallP6.N_sh,
      Cert.Cert6WallP6.N_rho, Cert.Cert6WallP6.C23, Cert.Cert6WallP6.C234, Cert.Cert6WallP6.S234,
      Cert.Cert6WallP6.u23, Cert.Cert6WallP6.v23, Cert.Cert6WallP6.U234, Cert.Cert6WallP6.V234,
      Cert.Cert6WallP6.E234, Cert.Cert6WallP6.E_s1, Cert.Cert6WallP6.E_s2, Cert.Cert6WallP6.E_s3,
      Cert.Cert6WallP6.E_s4, Cert.Cert6WallP6.E_s5, Cert.Cert6WallP6.C_s1, Cert.Cert6WallP6.C_s2,
      Cert.Cert6WallP6.C_s5, Cert.Cert6WallP6.S_s1, Cert.Cert6WallP6.S_s5,
      PExpr.eval, SNat.toReal, env12345, Nat.cast_ofNat, Nat.cast_one]
    field_simp [h1.ne', h2.ne', h3.ne', h4.ne', h5.ne']
    ring
  have hnn : 0 ≤ (Cert.Cert6WallP6.F.eval (env12345 s)) /
      (10000 * ((1 + s 0 ^ 2) * (1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2) * (1 + s 4 ^ 2))) :=
    div_nonneg hF hden.le
  linarith

private lemma cert7_cam_p3 {s : Fin 6 → ℝ} (hs : s ∈ PolytopeP) :
    4 * ur5eRho (thetaOfS s) + 3 * (ur5eOrigin (thetaOfS s) 3) 2 ≤ (2075 : ℝ) / 1000 := by
  have hb := poly_bounds hs
  have hF := Cert.Cert7CamP3.F_nonneg (env23 s) (by
    intro t ht
    simp only [Cert.Cert7CamP3.bs, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · simp only [Cert.Cert7CamP3.g_s2, PExpr.eval, SNat.toReal, env23, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert7CamP3.g_s3, PExpr.eval, SNat.toReal, env23, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert7CamP3.g_s2_s3, Cert.Cert7CamP3.g_s2, Cert.Cert7CamP3.g_s3,
        PExpr.eval, SNat.toReal, env23, Nat.cast_ofNat, Nat.cast_one]
      exact mul_nonneg (by nlinarith) (by nlinarith))
  have h2 := one_add_sq_pos (s 1)
  have h3 := one_add_sq_pos (s 2)
  have hden : 0 < 10000 * ((1 + s 1 ^ 2) * (1 + s 2 ^ 2)) := by positivity
  rw [ur5eOrigin_3]
  simp only [mkE3, Matrix.cons_val, ur5eRho, thetaOfS, ur5e_d1, ur5e_a2, ur5e_a3,
    cos_two_arctan, sin_two_arctan, cos_two_arctan_add, sin_two_arctan_add]
  have hid : (2075 : ℝ) / 1000 -
      (4 * (-(4250 : ℝ) / 10000 * ((1 - s 1 ^ 2) / (1 + s 1 ^ 2)) +
            -(3922 : ℝ) / 10000 * (((1 - s 1 * s 2) ^ 2 - (s 1 + s 2) ^ 2) / ((1 + s 1 ^ 2) * (1 + s 2 ^ 2)))) +
       3 * ((1625 : ℝ) / 10000 + -(4250 : ℝ) / 10000 * (2 * s 1 / (1 + s 1 ^ 2)) +
            -(3922 : ℝ) / 10000 * (2 * (1 - s 1 * s 2) * (s 1 + s 2) / ((1 + s 1 ^ 2) * (1 + s 2 ^ 2))))) =
      (Cert.Cert7CamP3.F.eval (env23 s)) / (10000 * ((1 + s 1 ^ 2) * (1 + s 2 ^ 2))) := by
    simp only [Cert.Cert7CamP3.F, Cert.Cert7CamP3.N_rho, Cert.Cert7CamP3.N_z3,
      Cert.Cert7CamP3.C23, Cert.Cert7CamP3.S23, Cert.Cert7CamP3.u23, Cert.Cert7CamP3.v23,
      Cert.Cert7CamP3.E_s2, Cert.Cert7CamP3.E_s3, Cert.Cert7CamP3.C_s2, Cert.Cert7CamP3.S_s2,
      PExpr.eval, SNat.toReal, env23, Nat.cast_ofNat, Nat.cast_one]
    field_simp [h2.ne', h3.ne']
    ring
  have hnn : 0 ≤ (Cert.Cert7CamP3.F.eval (env23 s)) / (10000 * ((1 + s 1 ^ 2) * (1 + s 2 ^ 2))) :=
    div_nonneg hF hden.le
  linarith

private lemma cert8_cam_p5 {s : Fin 6 → ℝ} (hs : s ∈ PolytopeP) :
    4 * ur5eRadialR (thetaOfS s) + 3 * (ur5eOrigin (thetaOfS s) 5) 2 ≤ (2075 : ℝ) / 1000 := by
  have hb := poly_bounds hs
  have hF := Cert.Cert8CamP5.F_nonneg (env234 s) (by
    intro t ht
    simp only [Cert.Cert8CamP5.bs, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Cert.Cert8CamP5.g_s2, PExpr.eval, SNat.toReal, env234, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert8CamP5.g_s3, PExpr.eval, SNat.toReal, env234, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert8CamP5.g_s4, PExpr.eval, SNat.toReal, env234, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert8CamP5.g_s2_s3, Cert.Cert8CamP5.g_s2, Cert.Cert8CamP5.g_s3,
        PExpr.eval, SNat.toReal, env234, Nat.cast_ofNat, Nat.cast_one]; exact mul_nonneg (by nlinarith) (by nlinarith)
    · simp only [Cert.Cert8CamP5.g_s2_s4, Cert.Cert8CamP5.g_s2, Cert.Cert8CamP5.g_s4,
        PExpr.eval, SNat.toReal, env234, Nat.cast_ofNat, Nat.cast_one]; exact mul_nonneg (by nlinarith) (by nlinarith)
    · simp only [Cert.Cert8CamP5.g_s3_s4, Cert.Cert8CamP5.g_s3, Cert.Cert8CamP5.g_s4,
        PExpr.eval, SNat.toReal, env234, Nat.cast_ofNat, Nat.cast_one]; exact mul_nonneg (by nlinarith) (by nlinarith))
  have h2 := one_add_sq_pos (s 1)
  have h3 := one_add_sq_pos (s 2)
  have h4 := one_add_sq_pos (s 3)
  have hden : 0 < 10000 * ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2)) := by positivity
  rw [ur5eOrigin_5]
  simp only [mkE3, Matrix.cons_val, ur5eRadialR, ur5eRho, thetaOfS, ur5e_d1, ur5e_a2, ur5e_a3, ur5e_d5,
    cos_two_arctan, sin_two_arctan, cos_two_arctan_add, sin_two_arctan_add,
    cos_two_arctan_add3, sin_two_arctan_add3]
  have hid : (2075 : ℝ) / 1000 -
      (4 * (-(4250 : ℝ) / 10000 * ((1 - s 1 ^ 2) / (1 + s 1 ^ 2)) +
            -(3922 : ℝ) / 10000 * (((1 - s 1 * s 2) ^ 2 - (s 1 + s 2) ^ 2) / ((1 + s 1 ^ 2) * (1 + s 2 ^ 2))) +
            (997 : ℝ) / 10000 * (2 * (1 - s 1 * s 2 - s 1 * s 3 - s 2 * s 3) *
              (s 1 + s 2 + s 3 - s 1 * s 2 * s 3) / ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2)))) +
       3 * ((1625 : ℝ) / 10000 + -(4250 : ℝ) / 10000 * (2 * s 1 / (1 + s 1 ^ 2)) +
            -(3922 : ℝ) / 10000 * (2 * (1 - s 1 * s 2) * (s 1 + s 2) / ((1 + s 1 ^ 2) * (1 + s 2 ^ 2))) -
            (997 : ℝ) / 10000 * (((1 - s 1 * s 2 - s 1 * s 3 - s 2 * s 3) ^ 2 -
              (s 1 + s 2 + s 3 - s 1 * s 2 * s 3) ^ 2) / ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2))))) =
      (Cert.Cert8CamP5.F.eval (env234 s)) /
        (10000 * ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2))) := by
    simp only [Cert.Cert8CamP5.F, Cert.Cert8CamP5.N_sh, Cert.Cert8CamP5.N_rho,
      Cert.Cert8CamP5.N_z5, Cert.Cert8CamP5.N_z3, Cert.Cert8CamP5.C23, Cert.Cert8CamP5.S23,
      Cert.Cert8CamP5.C234, Cert.Cert8CamP5.S234, Cert.Cert8CamP5.u23, Cert.Cert8CamP5.v23,
      Cert.Cert8CamP5.U234, Cert.Cert8CamP5.V234, Cert.Cert8CamP5.E_s2, Cert.Cert8CamP5.E_s3,
      Cert.Cert8CamP5.E_s4, Cert.Cert8CamP5.C_s2, Cert.Cert8CamP5.S_s2, PExpr.eval, SNat.toReal, env234, Nat.cast_ofNat, Nat.cast_one]
    field_simp [h2.ne', h3.ne', h4.ne']
    ring
  have hnn : 0 ≤ (Cert.Cert8CamP5.F.eval (env234 s)) /
      (10000 * ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2))) :=
    div_nonneg hF hden.le
  linarith

private lemma cert9_cam_p6 {s : Fin 6 → ℝ} (hs : s ∈ PolytopeP) :
    4 * (ur5eRadialR (thetaOfS s) -
          ur5e_d6 * Real.sin (thetaOfS s 4) * Real.cos (thetaOfS s 1 + thetaOfS s 2 + thetaOfS s 3)) +
      3 * (ur5eOrigin (thetaOfS s) 6) 2 ≤ (2075 : ℝ) / 1000 := by
  have hb := poly_bounds hs
  have hF := Cert.Cert9CamP6.F_nonneg (env2345 s) (by
    intro t ht
    simp only [Cert.Cert9CamP6.bs, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Cert.Cert9CamP6.g_s2, PExpr.eval, SNat.toReal, env2345, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert9CamP6.g_s3, PExpr.eval, SNat.toReal, env2345, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert9CamP6.g_s4, PExpr.eval, SNat.toReal, env2345, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert9CamP6.g_s5, PExpr.eval, SNat.toReal, env2345, Nat.cast_ofNat, Nat.cast_one]; nlinarith
    · simp only [Cert.Cert9CamP6.g_s2_s3, Cert.Cert9CamP6.g_s2, Cert.Cert9CamP6.g_s3,
        PExpr.eval, SNat.toReal, env2345, Nat.cast_ofNat, Nat.cast_one]; exact mul_nonneg (by nlinarith) (by nlinarith)
    · simp only [Cert.Cert9CamP6.g_s2_s4, Cert.Cert9CamP6.g_s2, Cert.Cert9CamP6.g_s4,
        PExpr.eval, SNat.toReal, env2345, Nat.cast_ofNat, Nat.cast_one]; exact mul_nonneg (by nlinarith) (by nlinarith)
    · simp only [Cert.Cert9CamP6.g_s2_s5, Cert.Cert9CamP6.g_s2, Cert.Cert9CamP6.g_s5,
        PExpr.eval, SNat.toReal, env2345, Nat.cast_ofNat, Nat.cast_one]; exact mul_nonneg (by nlinarith) (by nlinarith)
    · simp only [Cert.Cert9CamP6.g_s3_s4, Cert.Cert9CamP6.g_s3, Cert.Cert9CamP6.g_s4,
        PExpr.eval, SNat.toReal, env2345, Nat.cast_ofNat, Nat.cast_one]; exact mul_nonneg (by nlinarith) (by nlinarith)
    · simp only [Cert.Cert9CamP6.g_s3_s5, Cert.Cert9CamP6.g_s3, Cert.Cert9CamP6.g_s5,
        PExpr.eval, SNat.toReal, env2345, Nat.cast_ofNat, Nat.cast_one]; exact mul_nonneg (by nlinarith) (by nlinarith)
    · simp only [Cert.Cert9CamP6.g_s4_s5, Cert.Cert9CamP6.g_s4, Cert.Cert9CamP6.g_s5,
        PExpr.eval, SNat.toReal, env2345, Nat.cast_ofNat, Nat.cast_one]; exact mul_nonneg (by nlinarith) (by nlinarith))
  have h2 := one_add_sq_pos (s 1)
  have h3 := one_add_sq_pos (s 2)
  have h4 := one_add_sq_pos (s 3)
  have h5 := one_add_sq_pos (s 4)
  have hden : 0 < 10000 * ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2) * (1 + s 4 ^ 2)) := by positivity
  rw [ur5eOrigin_6]
  simp only [mkE3, Matrix.cons_val, ur5eRadialR, ur5eRho, thetaOfS,
    ur5e_d1, ur5e_a2, ur5e_a3, ur5e_d5, ur5e_d6,
    cos_two_arctan, sin_two_arctan, cos_two_arctan_add, sin_two_arctan_add,
    cos_two_arctan_add3, sin_two_arctan_add3]
  have hid : (2075 : ℝ) / 1000 -
      (4 * (-(4250 : ℝ) / 10000 * ((1 - s 1 ^ 2) / (1 + s 1 ^ 2)) +
            -(3922 : ℝ) / 10000 * (((1 - s 1 * s 2) ^ 2 - (s 1 + s 2) ^ 2) / ((1 + s 1 ^ 2) * (1 + s 2 ^ 2))) +
            (997 : ℝ) / 10000 * (2 * (1 - s 1 * s 2 - s 1 * s 3 - s 2 * s 3) *
              (s 1 + s 2 + s 3 - s 1 * s 2 * s 3) / ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2))) -
            (996 : ℝ) / 10000 * (2 * s 4 / (1 + s 4 ^ 2)) *
              (((1 - s 1 * s 2 - s 1 * s 3 - s 2 * s 3) ^ 2 -
                (s 1 + s 2 + s 3 - s 1 * s 2 * s 3) ^ 2) / ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2)))) +
       3 * ((1625 : ℝ) / 10000 + -(4250 : ℝ) / 10000 * (2 * s 1 / (1 + s 1 ^ 2)) +
            -(3922 : ℝ) / 10000 * (2 * (1 - s 1 * s 2) * (s 1 + s 2) / ((1 + s 1 ^ 2) * (1 + s 2 ^ 2))) -
            (997 : ℝ) / 10000 * (((1 - s 1 * s 2 - s 1 * s 3 - s 2 * s 3) ^ 2 -
              (s 1 + s 2 + s 3 - s 1 * s 2 * s 3) ^ 2) / ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2))) -
            (996 : ℝ) / 10000 * (2 * (1 - s 1 * s 2 - s 1 * s 3 - s 2 * s 3) *
              (s 1 + s 2 + s 3 - s 1 * s 2 * s 3) / ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2))) *
              (2 * s 4 / (1 + s 4 ^ 2)))) =
      (Cert.Cert9CamP6.F.eval (env2345 s)) /
        (10000 * ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2) * (1 + s 4 ^ 2))) := by
    simp only [Cert.Cert9CamP6.F, Cert.Cert9CamP6.N_R6, Cert.Cert9CamP6.N_sh, Cert.Cert9CamP6.N_rho,
      Cert.Cert9CamP6.N_z6, Cert.Cert9CamP6.N_z5, Cert.Cert9CamP6.N_z3, Cert.Cert9CamP6.C23,
      Cert.Cert9CamP6.S23, Cert.Cert9CamP6.C234, Cert.Cert9CamP6.S234, Cert.Cert9CamP6.u23,
      Cert.Cert9CamP6.v23, Cert.Cert9CamP6.U234, Cert.Cert9CamP6.V234, Cert.Cert9CamP6.E_s2,
      Cert.Cert9CamP6.E_s3, Cert.Cert9CamP6.E_s4, Cert.Cert9CamP6.E_s5, Cert.Cert9CamP6.C_s2,
      Cert.Cert9CamP6.S_s2, Cert.Cert9CamP6.S_s5, PExpr.eval, SNat.toReal, env2345, Nat.cast_ofNat, Nat.cast_one]
    field_simp [h2.ne', h3.ne', h4.ne', h5.ne']
    ring
  have hnn : 0 ≤ (Cert.Cert9CamP6.F.eval (env2345 s)) /
      (10000 * ((1 + s 1 ^ 2) * (1 + s 2 ^ 2) * (1 + s 3 ^ 2) * (1 + s 4 ^ 2))) :=
    div_nonneg hF hden.le
  linarith

/-! ### Axial Projection Identities (Exact Cancellation of `θ₁` in `camNormal`) -/

private lemma axial_proj_offset (θ : Fin 6 → ℝ) (p : E3) (δ : ℝ) :
    (p + δ • ur5eAxis θ 1) 0 * Real.cos (θ 0) + (p + δ • ur5eAxis θ 1) 1 * Real.sin (θ 0) =
      p 0 * Real.cos (θ 0) + p 1 * Real.sin (θ 0) := by
  rw [ur5eAxis_1]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkE3,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma z_offset_eq (θ : Fin 6 → ℝ) (p : E3) (δ : ℝ) :
    (p + δ • ur5eAxis θ 1) 2 = p 2 := by
  rw [ur5eAxis_1]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkE3, Matrix.cons_val]
  ring

private lemma axial_proj_p1 (θ : Fin 6 → ℝ) :
    (ur5eOrigin θ 1) 0 * Real.cos (θ 0) + (ur5eOrigin θ 1) 1 * Real.sin (θ 0) = 0 := by
  rw [ur5eOrigin_1]; simp [mkE3]

private lemma axial_proj_p2 (θ : Fin 6 → ℝ) :
    (ur5eOrigin θ 2) 0 * Real.cos (θ 0) + (ur5eOrigin θ 2) 1 * Real.sin (θ 0) =
      ur5e_a2 * Real.cos (θ 1) := by
  rw [ur5eOrigin_2]
  simp only [mkE3, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := Real.cos_sq_add_sin_sq (θ 0)
  linear_combination (ur5e_a2 * Real.cos (θ 1)) * h

private lemma axial_proj_p3 (θ : Fin 6 → ℝ) :
    (ur5eOrigin θ 3) 0 * Real.cos (θ 0) + (ur5eOrigin θ 3) 1 * Real.sin (θ 0) = ur5eRho θ := by
  rw [ur5eOrigin_3]
  simp only [mkE3, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := Real.cos_sq_add_sin_sq (θ 0)
  linear_combination (ur5eRho θ) * h

private lemma axial_proj_p4 (θ : Fin 6 → ℝ) :
    (ur5eOrigin θ 4) 0 * Real.cos (θ 0) + (ur5eOrigin θ 4) 1 * Real.sin (θ 0) = ur5eRho θ := by
  rw [ur5eOrigin_4]
  simp only [mkE3, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := Real.cos_sq_add_sin_sq (θ 0)
  linear_combination (ur5eRho θ) * h

private lemma axial_proj_p5 (θ : Fin 6 → ℝ) :
    (ur5eOrigin θ 5) 0 * Real.cos (θ 0) + (ur5eOrigin θ 5) 1 * Real.sin (θ 0) = ur5eRadialR θ := by
  rw [ur5eOrigin_5]
  simp only [mkE3, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := Real.cos_sq_add_sin_sq (θ 0)
  linear_combination (ur5eRadialR θ) * h

private lemma axial_proj_p6 (θ : Fin 6 → ℝ) :
    (ur5eOrigin θ 6) 0 * Real.cos (θ 0) + (ur5eOrigin θ 6) 1 * Real.sin (θ 0) =
      ur5eRadialR θ - ur5e_d6 * Real.sin (θ 4) * Real.cos (θ 1 + θ 2 + θ 3) := by
  rw [ur5eOrigin_6]
  simp only [mkE3, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := Real.cos_sq_add_sin_sq (θ 0)
  linear_combination (ur5eRadialR θ - ur5e_d6 * Real.sin (θ 4) * Real.cos (θ 1 + θ 2 + θ 3)) * h

/-! ### Modular Proofs of the Four Safety & Nonsingularity Pillars -/

private lemma ur5e_table_cleared {s : Fin 6 → ℝ} (hs : s ∈ PolytopeP) :
    ∀ k : Fin 8, k ≠ 0 → setClearance (ur5eCapsule (thetaOfS s) k) O_table ((10 : ℝ) / 100) := by
  set θ := thetaOfS s
  have hb := poly_bounds hs
  have hs1 : Real.sin (θ 1) ≤ -(20 : ℝ) / 29 := sin_s1_le_neg hb.2.2.1 hb.2.2.2.1
  have hz1 : (ur5eOrigin θ 1) 2 = (1625 : ℝ) / 10000 := by
    rw [ur5eOrigin_1]; simp [mkE3, ur5e_d1]
  have hz2 : (45 : ℝ) / 100 ≤ (ur5eOrigin θ 2) 2 := by
    rw [ur5eOrigin_2]; simp only [mkE3, Matrix.cons_val, ur5e_d1, ur5e_a2]; linarith
  have hz3 : (15 : ℝ) / 100 ≤ (ur5eOrigin θ 3) 2 := cert3_table_p3 hs
  have hz4 : (ur5eOrigin θ 4) 2 = (ur5eOrigin θ 3) 2 := by
    rw [ur5eOrigin_4, ur5eOrigin_3]; simp [mkE3]
  have hz5 : (15 : ℝ) / 100 ≤ (ur5eOrigin θ 5) 2 := cert4_table_p5 hs
  have hz6 : (15 : ℝ) / 100 ≤ (ur5eOrigin θ 6) 2 := cert5_table_p6 hs
  intro k hk
  fin_cases k
  · exact absurd rfl hk
  · exact capsule_clearance_table (by norm_num) (by linarith) (by rw [z_offset_eq]; linarith)
  · exact capsule_clearance_table (by norm_num)
      (by rw [z_offset_eq]; linarith) (by rw [z_offset_eq]; linarith)
  · exact capsule_clearance_table (by norm_num)
      (by rw [z_offset_eq]; linarith) (by rw [z_offset_eq]; linarith)
  · exact capsule_clearance_table (by norm_num)
      (by rw [z_offset_eq]; linarith) (by rw [z_offset_eq]; linarith)
  · exact capsule_clearance_table (by norm_num)
      (by rw [z_offset_eq]; linarith) (by rw [hz4]; linarith)
  · exact capsule_clearance_table (by norm_num) (by rw [hz4]; linarith) (by linarith)
  · exact capsule_clearance_table (by norm_num) (by linarith) (by linarith)

private lemma ur5e_wall_cleared {s : Fin 6 → ℝ} (hs : s ∈ PolytopeP) :
    ∀ k : Fin 8, setClearance (ur5eCapsule (thetaOfS s) k) O_wall ((1 : ℝ) / 100) := by
  set θ := thetaOfS s
  have hb := poly_bounds hs
  have hc0 : 0 ≤ Real.cos (θ 0) := cos_s0_nonneg hb.1 hb.2.1
  have hs0 : Real.sin (θ 0) ≤ (15 : ℝ) / 17 := sin_s0_le hb.1 hb.2.1
  have hc1 : 0 ≤ Real.cos (θ 1) := cos_s1_nonneg hb.2.2.1 hb.2.2.2.1
  have hsh : ur5eRadialR θ ≤ -(33 : ℝ) / 100 := cert1_shoulder_bound hs
  have hrho : ur5eRho θ ≤ -(15 : ℝ) / 100 := cert2_rho_bound hs
  have hx0 : (ur5eOrigin θ 0) 0 = 0 := by rw [ur5eOrigin_0]; simp [mkE3]
  have hx1 : (ur5eOrigin θ 1) 0 = 0 := by rw [ur5eOrigin_1]; simp [mkE3]
  have hx_q1 : (ur5eOrigin θ 1 + ur5e_delta_sh • ur5eAxis θ 1) 0 ≤ (13 : ℝ) / 100 := by
    rw [ur5eOrigin_1, ur5eAxis_1]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkE3, Matrix.cons_val_zero, ur5e_delta_sh]
    linarith
  have hx_p2_nonpos : (ur5eOrigin θ 2) 0 ≤ 0 := by
    rw [ur5eOrigin_2]
    simp only [mkE3, Matrix.cons_val_zero]
    have hprod : 0 ≤ Real.cos (θ 0) * Real.cos (θ 1) := mul_nonneg hc0 hc1
    have hmul : ur5e_a2 * (Real.cos (θ 0) * Real.cos (θ 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by norm_num [ur5e_a2]) hprod
    linarith
  have hx_q2 : (ur5eOrigin θ 2 + ur5e_delta_sh • ur5eAxis θ 1) 0 ≤ (13 : ℝ) / 100 := by
    rw [ur5eAxis_1]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkE3, Matrix.cons_val_zero, ur5e_delta_sh]
    linarith
  have hx_q2p : (ur5eOrigin θ 2 + ur5e_delta_fa • ur5eAxis θ 1) 0 ≤ (13 : ℝ) / 100 := by
    rw [ur5eAxis_1]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkE3, Matrix.cons_val_zero, ur5e_delta_fa]
    linarith
  have hx_p3_nonpos : (ur5eOrigin θ 3) 0 ≤ 0 := by
    rw [ur5eOrigin_3]; simp only [mkE3, Matrix.cons_val_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hc0 (by linarith)
  have hx_q3 : (ur5eOrigin θ 3 + ur5e_delta_fa • ur5eAxis θ 1) 0 ≤ (145 : ℝ) / 1000 := by
    rw [ur5eAxis_1]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkE3, Matrix.cons_val_zero, ur5e_delta_fa]
    linarith
  have hx_p4 : (ur5eOrigin θ 4) 0 ≤ (145 : ℝ) / 1000 := by
    rw [ur5eOrigin_4]; simp only [mkE3, Matrix.cons_val_zero, ur5e_d4]
    have hmul : Real.cos (θ 0) * ur5eRho θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc0 (by linarith)
    linarith
  have hx_p5 : (ur5eOrigin θ 5) 0 ≤ (145 : ℝ) / 1000 := by
    rw [ur5eOrigin_5]; simp only [mkE3, Matrix.cons_val_zero, ur5e_d4]
    have hmul : Real.cos (θ 0) * ur5eRadialR θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc0 (by linarith)
    linarith
  have hx6 : (ur5eOrigin θ 6) 0 ≤ (145 : ℝ) / 1000 := cert6_wall_p6 hs
  intro k
  fin_cases k
  · exact capsule_clearance_wall (by norm_num) (by linarith) (by linarith)
  · exact capsule_clearance_wall (by norm_num) (by linarith) (by linarith)
  · exact capsule_clearance_wall (by norm_num) (by linarith) (by linarith)
  · exact capsule_clearance_wall (by norm_num) (by linarith) (by linarith)
  · exact capsule_clearance_wall (by norm_num) (by linarith) (by linarith)
  · exact capsule_clearance_wall (by norm_num) (by linarith) (by linarith)
  · exact capsule_clearance_wall (by norm_num) (by linarith) (by linarith)
  · exact capsule_clearance_wall (by norm_num) (by linarith) (by linarith)

private lemma ur5e_cam_cleared {s : Fin 6 → ℝ} (hs : s ∈ PolytopeP) :
    ∀ k : Fin 8, setClearance (ur5eCapsule (thetaOfS s) k) O_cam ((1 : ℝ) / 100) := by
  set θ := thetaOfS s
  have hb := poly_bounds hs
  have hs0_lo := hb.1
  have hs0_hi := hb.2.1
  have hc1 : 0 ≤ Real.cos (θ 1) := cos_s1_nonneg hb.2.2.1 hb.2.2.2.1
  have hz1 : (ur5eOrigin θ 1) 2 = (1625 : ℝ) / 10000 := by
    rw [ur5eOrigin_1]; simp [mkE3, ur5e_d1]
  have hz2_hi : (ur5eOrigin θ 2) 2 ≤ (59 : ℝ) / 100 := by
    rw [ur5eOrigin_2]; simp only [mkE3, Matrix.cons_val, ur5e_d1, ur5e_a2]
    have hge : -1 ≤ Real.sin (θ 1) := Real.neg_one_le_sin (θ 1)
    linarith
  have hz4 : (ur5eOrigin θ 4) 2 = (ur5eOrigin θ 3) 2 := by
    rw [ur5eOrigin_4, ur5eOrigin_3]; simp [mkE3]
  have hcam_p0 : 4 * ((ur5eOrigin θ 0) 0 * Real.cos (θ 0) + (ur5eOrigin θ 0) 1 * Real.sin (θ 0)) +
      3 * (ur5eOrigin θ 0) 2 ≤ (1975 : ℝ) / 1000 := by
    rw [ur5eOrigin_0]; simp [mkE3]; norm_num
  have hcam_p1 : 4 * ((ur5eOrigin θ 1) 0 * Real.cos (θ 0) + (ur5eOrigin θ 1) 1 * Real.sin (θ 0)) +
      3 * (ur5eOrigin θ 1) 2 ≤ (1975 : ℝ) / 1000 := by
    rw [axial_proj_p1, hz1]; norm_num
  have hcam_q1 : 4 * ((ur5eOrigin θ 1 + ur5e_delta_sh • ur5eAxis θ 1) 0 * Real.cos (θ 0) +
        (ur5eOrigin θ 1 + ur5e_delta_sh • ur5eAxis θ 1) 1 * Real.sin (θ 0)) +
      3 * (ur5eOrigin θ 1 + ur5e_delta_sh • ur5eAxis θ 1) 2 ≤ (2050 : ℝ) / 1000 := by
    rw [axial_proj_offset, axial_proj_p1, z_offset_eq, hz1]; norm_num
  have hcam_p2 : 4 * (ur5e_a2 * Real.cos (θ 1)) + 3 * (ur5eOrigin θ 2) 2 ≤ (2075 : ℝ) / 1000 := by
    have ha2c1 : ur5e_a2 * Real.cos (θ 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num [ur5e_a2]) hc1
    linarith
  have hcam_q2 : 4 * ((ur5eOrigin θ 2 + ur5e_delta_sh • ur5eAxis θ 1) 0 * Real.cos (θ 0) +
        (ur5eOrigin θ 2 + ur5e_delta_sh • ur5eAxis θ 1) 1 * Real.sin (θ 0)) +
      3 * (ur5eOrigin θ 2 + ur5e_delta_sh • ur5eAxis θ 1) 2 ≤ (2075 : ℝ) / 1000 := by
    rw [axial_proj_offset, axial_proj_p2, z_offset_eq]; exact hcam_p2
  have hcam_q2p : 4 * ((ur5eOrigin θ 2 + ur5e_delta_fa • ur5eAxis θ 1) 0 * Real.cos (θ 0) +
        (ur5eOrigin θ 2 + ur5e_delta_fa • ur5eAxis θ 1) 1 * Real.sin (θ 0)) +
      3 * (ur5eOrigin θ 2 + ur5e_delta_fa • ur5eAxis θ 1) 2 ≤ (2075 : ℝ) / 1000 := by
    rw [axial_proj_offset, axial_proj_p2, z_offset_eq]; exact hcam_p2
  have hcam_q3 : 4 * ((ur5eOrigin θ 3 + ur5e_delta_fa • ur5eAxis θ 1) 0 * Real.cos (θ 0) +
        (ur5eOrigin θ 3 + ur5e_delta_fa • ur5eAxis θ 1) 1 * Real.sin (θ 0)) +
      3 * (ur5eOrigin θ 3 + ur5e_delta_fa • ur5eAxis θ 1) 2 ≤ (2075 : ℝ) / 1000 := by
    rw [axial_proj_offset, axial_proj_p3, z_offset_eq]; exact cert7_cam_p3 hs
  have hcam_p4 : 4 * ((ur5eOrigin θ 4) 0 * Real.cos (θ 0) + (ur5eOrigin θ 4) 1 * Real.sin (θ 0)) +
      3 * (ur5eOrigin θ 4) 2 ≤ (2075 : ℝ) / 1000 := by
    rw [axial_proj_p4, hz4]; exact cert7_cam_p3 hs
  have hcam_p5 : 4 * ((ur5eOrigin θ 5) 0 * Real.cos (θ 0) + (ur5eOrigin θ 5) 1 * Real.sin (θ 0)) +
      3 * (ur5eOrigin θ 5) 2 ≤ (2075 : ℝ) / 1000 := by
    rw [axial_proj_p5]; exact cert8_cam_p5 hs
  have hcam_p6 : 4 * ((ur5eOrigin θ 6) 0 * Real.cos (θ 0) + (ur5eOrigin θ 6) 1 * Real.sin (θ 0)) +
      3 * (ur5eOrigin θ 6) 2 ≤ (2075 : ℝ) / 1000 := by
    rw [axial_proj_p6]; exact cert9_cam_p6 hs
  intro k
  fin_cases k
  · exact capsule_clearance_cam hs0_lo hs0_hi (by norm_num) (hcam_p0.trans (by norm_num)) (hcam_p1.trans (by norm_num))
  · exact capsule_clearance_cam hs0_lo hs0_hi (by norm_num) (hcam_p1.trans (by norm_num)) (hcam_q1.trans (by norm_num))
  · exact capsule_clearance_cam hs0_lo hs0_hi (by norm_num) (hcam_q1.trans (by norm_num)) (hcam_q2.trans (by norm_num))
  · exact capsule_clearance_cam hs0_lo hs0_hi (by norm_num) (hcam_q2.trans (by norm_num)) (hcam_q2p.trans (by norm_num))
  · exact capsule_clearance_cam hs0_lo hs0_hi (by norm_num) (hcam_q2p.trans (by norm_num)) (hcam_q3.trans (by norm_num))
  · exact capsule_clearance_cam hs0_lo hs0_hi (by norm_num) (hcam_q3.trans (by norm_num)) (hcam_p4.trans (by norm_num))
  · exact capsule_clearance_cam hs0_lo hs0_hi (by norm_num) (hcam_p4.trans (by norm_num)) (hcam_p5.trans (by norm_num))
  · exact capsule_clearance_cam hs0_lo hs0_hi (by norm_num) (hcam_p5.trans (by norm_num)) (hcam_p6.trans (by norm_num))

private lemma ur5e_singularity_free {s : Fin 6 → ℝ} (hs : s ∈ PolytopeP) :
    (26 : ℝ) / 1000 ≤ |(ur5eJacobian (thetaOfS s)).det| := by
  set θ := thetaOfS s
  have hb := poly_bounds hs
  have hs2 : (20 : ℝ) / 29 ≤ Real.sin (θ 2) := sin_s2_ge hb.2.2.2.2.1 hb.2.2.2.2.2.1
  have hs4 : (20 : ℝ) / 29 ≤ Real.sin (θ 4) := sin_s4_ge hb.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.1
  have hsh : ur5eRadialR θ ≤ -(33 : ℝ) / 100 := cert1_shoulder_bound hs
  rw [ur5eJacobian_det]
  have hfactor :
      ur5e_a2 * ur5e_a3 * Real.sin (θ 2) * Real.sin (θ 4) *
        (ur5e_a2 * Real.cos (θ 1) + ur5e_a3 * Real.cos (θ 1 + θ 2) +
          ur5e_d5 * Real.sin (θ 1 + θ 2 + θ 3)) =
      -(ur5e_a2 * ur5e_a3 * Real.sin (θ 2) * Real.sin (θ 4) * (-ur5eRadialR θ)) := by
    simp only [ur5eRadialR, ur5eRho]; ring
  rw [hfactor, abs_neg]
  have ha23 : ur5e_a2 * ur5e_a3 = (33337 : ℝ) / 200000 := by
    simp only [ur5e_a2, ur5e_a3]; norm_num
  have hneg_r : (33 : ℝ) / 100 ≤ -ur5eRadialR θ := by linarith
  have hprod_pos : 0 ≤ ur5e_a2 * ur5e_a3 * Real.sin (θ 2) * Real.sin (θ 4) * (-ur5eRadialR θ) := by
    rw [ha23]; positivity
  rw [abs_of_nonneg hprod_pos, ha23]
  have h1 : (33337 : ℝ) / 200000 * ((20 : ℝ) / 29) ≤ (33337 : ℝ) / 200000 * Real.sin (θ 2) :=
    mul_le_mul_of_nonneg_left hs2 (by norm_num)
  have h2 : (33337 : ℝ) / 200000 * ((20 : ℝ) / 29) * ((20 : ℝ) / 29) ≤
      (33337 : ℝ) / 200000 * Real.sin (θ 2) * Real.sin (θ 4) :=
    mul_le_mul h1 hs4 (by norm_num) (by positivity)
  have h3 : (33337 : ℝ) / 200000 * ((20 : ℝ) / 29) * ((20 : ℝ) / 29) * ((33 : ℝ) / 100) ≤
      (33337 : ℝ) / 200000 * Real.sin (θ 2) * Real.sin (θ 4) * (-ur5eRadialR θ) :=
    mul_le_mul h2 hneg_r (by norm_num) (by positivity)
  linarith

/-- **Main Certified Sound C-IRIS Theorem for the Canonical 6-DOF Universal Robots UR5e.** -/
theorem ur5e_sound_ciris_certified_proof :
    ∀ s ∈ PolytopeP,
      let θ := thetaOfS s
      (∀ k : Fin 8, k ≠ 0 → setClearance (ur5eCapsule θ k) O_table ((10 : ℝ) / 100)) ∧
      (∀ k : Fin 8, setClearance (ur5eCapsule θ k) O_wall ((1 : ℝ) / 100)) ∧
      (∀ k : Fin 8, setClearance (ur5eCapsule θ k) O_cam ((1 : ℝ) / 100)) ∧
      (26 : ℝ) / 1000 ≤ |(ur5eJacobian θ).det| := fun _ hs =>
  ⟨ur5e_table_cleared hs, ur5e_wall_cleared hs, ur5e_cam_cleared hs, ur5e_singularity_free hs⟩

end SoundCIRIS
