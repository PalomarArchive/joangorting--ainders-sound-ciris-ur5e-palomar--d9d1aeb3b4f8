/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import SoundCIRIS.Defs
public import SoundCIRIS.FK
public import SoundCIRIS.HalfAngle
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Capsule-Obstacle Separating-Plane Clearance & Static-Plane Impossibility

1. `capsule_clearance_of_plane`: if a hyperplane `(a, b)` satisfies `‖a‖ ≤ 1`,
   `inner ℝ a A + b ≥ r + ε₁`, `inner ℝ a B + b ≥ r + ε₁`, and
   `∀ y ∈ O, inner ℝ a y + b ≤ -ε₂`, then `setClearance (capsule A B r) O (ε₁ + ε₂)`.
2. Concrete specializations for the workbench table `O_table`, rear wall `O_wall`, and the
   configuration-dependent rotating C-IRIS plane `a(θ₁) = (-4/5 cos θ₁, -4/5 sin θ₁, -3/5)`
   for the 3D overhead vision-camera box `O_cam`.
3. `no_static_plane_for_cam`: proves mathematically via an explicit 2-point rational witness
   `sA, sB ∈ PolytopeP` that **no static separating hyperplane** `(a, b)` separates
   `{p₆(θ(s)) : s ∈ PolytopeP}` from `O_cam`.
-/

@[expose] public section

namespace SoundCIRIS

lemma inner_mkE3 (a b : E3) :
    inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma norm_le_one_of_sq_sum_le_one (a : E3)
    (h : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 ≤ 1) : ‖a‖ ≤ 1 := by
  have hsq : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have hle : ‖a‖ ^ 2 ≤ 1 ^ 2 := by linarith
  nlinarith [norm_nonneg a]

/-- **Core Separating-Plane Capsule Clearance Theorem:**
If `‖a‖ ≤ 1`, both capsule endpoints satisfy `⟨a, A⟩ + b ≥ r + ε₁` and `⟨a, B⟩ + b ≥ r + ε₁`,
and every obstacle point satisfies `⟨a, y⟩ + b ≤ -ε₂`, then the entire capsule has uniform
Euclidean clearance `ε₁ + ε₂` from `O`. -/
theorem capsule_clearance_of_plane {A B a : E3} {b r ε₁ ε₂ : ℝ} {O : Set E3}
    (ha : ‖a‖ ≤ 1) (_hr : 0 ≤ r)
    (hA : r + ε₁ ≤ inner ℝ a A + b)
    (hB : r + ε₁ ≤ inner ℝ a B + b)
    (hO : ∀ y ∈ O, inner ℝ a y + b ≤ -ε₂) :
    setClearance (capsule A B r) O (ε₁ + ε₂) := by
  intro x hx y hy
  rcases hx with ⟨t, ht0, ht1, hdist⟩
  set w : E3 := (1 - t) • A + t • B
  have hw : r + ε₁ ≤ inner ℝ a w + b := by
    have hlin : inner ℝ a w = (1 - t) * inner ℝ a A + t * inner ℝ a B := by
      simp only [w, inner_add_right, inner_smul_right]
    have h1 : (1 - t) * (r + ε₁) ≤ (1 - t) * (inner ℝ a A + b) :=
      mul_le_mul_of_nonneg_left hA (by linarith)
    have h2 : t * (r + ε₁) ≤ t * (inner ℝ a B + b) :=
      mul_le_mul_of_nonneg_left hB ht0
    linarith
  have hcs1 : |inner ℝ a (x - w)| ≤ ‖a‖ * ‖x - w‖ := abs_real_inner_le_norm a (x - w)
  have hcs1' : -(r) ≤ inner ℝ a (x - w) := by
    have h1 : ‖a‖ * ‖x - w‖ ≤ 1 * r :=
      mul_le_mul ha hdist (norm_nonneg _) (by norm_num)
    have h2 : -|inner ℝ a (x - w)| ≤ inner ℝ a (x - w) := neg_abs_le _
    linarith
  have hx_plane : ε₁ ≤ inner ℝ a x + b := by
    have hsplit : inner ℝ a x = inner ℝ a w + inner ℝ a (x - w) := by
      rw [← inner_add_right]; congr 1; abel
    linarith
  have hy_plane : inner ℝ a y + b ≤ -ε₂ := hO y hy
  have hdiff : ε₁ + ε₂ ≤ inner ℝ a (x - y) := by
    rw [inner_sub_right]
    linarith
  have hcs2 : inner ℝ a (x - y) ≤ ‖a‖ * ‖x - y‖ := real_inner_le_norm a (x - y)
  have hle : ‖a‖ * ‖x - y‖ ≤ 1 * ‖x - y‖ :=
    mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  linarith

/-- Positive clearance immediately implies set disjointness. -/
theorem disjoint_of_setClearance {S₁ S₂ : Set E3} {ε : ℝ}
    (hε : 0 < ε) (h : setClearance S₁ S₂ ε) : Disjoint S₁ S₂ := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hle := h x hx1 x hx2
  simp at hle
  linarith

/-- Table clearance specialization: if `A 2 ≥ r + ε` and `B 2 ≥ r + ε`, then
`setClearance (capsule A B r) O_table ε`. -/
theorem capsule_clearance_table {A B : E3} {r ε : ℝ} (hr : 0 ≤ r)
    (hA : r + ε ≤ A 2) (hB : r + ε ≤ B 2) :
    setClearance (capsule A B r) O_table ε := by
  have h := capsule_clearance_of_plane (A := A) (B := B) (a := mkE3 0 0 1) (b := 0)
    (r := r) (ε₁ := ε) (ε₂ := 0) (O := O_table)
    (norm_le_one_of_sq_sum_le_one _ (by simp [mkE3])) hr
    (by rw [inner_mkE3]; simp [mkE3]; linarith)
    (by rw [inner_mkE3]; simp [mkE3]; linarith)
    (fun y hy => by rw [inner_mkE3]; simp [mkE3]; exact hy)
  simpa using h

/-- Rear wall clearance specialization: if `A 0 ≤ 20/100 - r - ε` and `B 0 ≤ 20/100 - r - ε`,
then `setClearance (capsule A B r) O_wall ε`. -/
theorem capsule_clearance_wall {A B : E3} {r ε : ℝ} (hr : 0 ≤ r)
    (hA : A 0 ≤ (20 : ℝ) / 100 - r - ε) (hB : B 0 ≤ (20 : ℝ) / 100 - r - ε) :
    setClearance (capsule A B r) O_wall ε := by
  have h := capsule_clearance_of_plane (A := A) (B := B) (a := mkE3 (-1) 0 0)
    (b := (20 : ℝ) / 100) (r := r) (ε₁ := ε) (ε₂ := 0) (O := O_wall)
    (norm_le_one_of_sq_sum_le_one _ (by simp [mkE3])) hr
    (by rw [inner_mkE3]; simp [mkE3]; linarith)
    (by rw [inner_mkE3]; simp [mkE3]; linarith)
    (fun y hy => by rw [inner_mkE3]; simp [mkE3]; change (20 : ℝ) / 100 ≤ y 0 at hy; linarith)
  simpa using h

/-- Configuration-dependent rotating unit normal for the 3D overhead vision-camera box `O_cam`:
`a(θ₁) = (-4/5 cos θ₁, -4/5 sin θ₁, -3/5)`. -/
noncomputable def camNormal (θ1 : ℝ) : E3 :=
  mkE3 (-(4 : ℝ) / 5 * Real.cos θ1) (-(4 : ℝ) / 5 * Real.sin θ1) (-(3 : ℝ) / 5)

lemma camNormal_norm_le_one (θ1 : ℝ) : ‖camNormal θ1‖ ≤ 1 := by
  apply norm_le_one_of_sq_sum_le_one
  simp only [camNormal, mkE3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hcs := Real.sin_sq_add_cos_sq θ1
  nlinarith

/-- On `s₁ ∈ [-3/5, 3/5]`, every point `y ∈ O_cam` satisfies
`⟨camNormal (2 arctan s₁), y⟩ + 47/100 ≤ -(1/100)`. -/
lemma camNormal_obs_sep {s1 : ℝ} (hs1_lo : -(3 : ℝ) / 5 ≤ s1) (hs1_hi : s1 ≤ (3 : ℝ) / 5)
    {y : E3} (hy : y ∈ O_cam) :
    inner ℝ (camNormal (2 * Real.arctan s1)) y + (47 : ℝ) / 100 ≤ -((1 : ℝ) / 100) := by
  rw [inner_mkE3]
  simp only [camNormal, mkE3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [cos_two_arctan, sin_two_arctan]
  rcases hy with ⟨hx0, _, hy0, hy1, hz0, _⟩
  have hE : 0 < 1 + s1 ^ 2 := one_add_sq_pos s1
  have h1ms : 0 ≤ 1 - s1 ^ 2 := by nlinarith
  have hx_bd : -(12 : ℝ) / 100 * (1 - s1 ^ 2) ≤ y 0 * (1 - s1 ^ 2) :=
    mul_le_mul_of_nonneg_right hx0 h1ms
  have hy_abs : |y 1| ≤ (6 : ℝ) / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hy_bd : -((12 : ℝ) / 100 * |s1|) ≤ y 1 * (2 * s1) := by
    have h1 : |y 1 * (2 * s1)| ≤ (6 : ℝ) / 100 * (2 * |s1|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_right hy_abs (by positivity)
    have h2 := neg_abs_le (y 1 * (2 * s1))
    linarith
  have hsq : |s1| ^ 2 = s1 ^ 2 := sq_abs s1
  -- Clear positive denominator (1 + s1^2):
  have hnum : -(4 : ℝ) / 5 * (y 0 * (1 - s1 ^ 2)) + -(4 : ℝ) / 5 * (y 1 * (2 * s1)) +
      (-(3 : ℝ) / 5 * y 2 + (47 : ℝ) / 100 + (1 : ℝ) / 100) * (1 + s1 ^ 2) ≤ 0 := by
    have hquad : (0 : ℝ) ≤ (18 * |s1| - 4) ^ 2 := sq_nonneg _
    nlinarith
  have hlhs : -(4 : ℝ) / 5 * ((1 - s1 ^ 2) / (1 + s1 ^ 2)) * y 0 +
      -(4 : ℝ) / 5 * (2 * s1 / (1 + s1 ^ 2)) * y 1 + -(3 : ℝ) / 5 * y 2 + (47 : ℝ) / 100 +
      (1 : ℝ) / 100 =
      (-(4 : ℝ) / 5 * (y 0 * (1 - s1 ^ 2)) + -(4 : ℝ) / 5 * (y 1 * (2 * s1)) +
        (-(3 : ℝ) / 5 * y 2 + (47 : ℝ) / 100 + (1 : ℝ) / 100) * (1 + s1 ^ 2)) / (1 + s1 ^ 2) := by
    field_simp [hE.ne']
    ring
  have hdiv : (-(4 : ℝ) / 5 * (y 0 * (1 - s1 ^ 2)) + -(4 : ℝ) / 5 * (y 1 * (2 * s1)) +
      (-(3 : ℝ) / 5 * y 2 + (47 : ℝ) / 100 + (1 : ℝ) / 100) * (1 + s1 ^ 2)) / (1 + s1 ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum hE.le
  linarith

/-- Rotating C-IRIS plane clearance for `O_cam`: if both endpoints satisfy
`4 * (A 0 * cos θ₁ + A 1 * sin θ₁) + 3 * A 2 ≤ 5 * (47/100 - r)`,
then `setClearance (capsule A B r) O_cam (1 / 100)`. -/
theorem capsule_clearance_cam {s1 r : ℝ} {A B : E3}
    (hs1_lo : -(3 : ℝ) / 5 ≤ s1) (hs1_hi : s1 ≤ (3 : ℝ) / 5) (hr : 0 ≤ r)
    (hA : 4 * (A 0 * Real.cos (2 * Real.arctan s1) + A 1 * Real.sin (2 * Real.arctan s1)) +
          3 * A 2 ≤ 5 * ((47 : ℝ) / 100 - r))
    (hB : 4 * (B 0 * Real.cos (2 * Real.arctan s1) + B 1 * Real.sin (2 * Real.arctan s1)) +
          3 * B 2 ≤ 5 * ((47 : ℝ) / 100 - r)) :
    setClearance (capsule A B r) O_cam ((1 : ℝ) / 100) := by
  have h := capsule_clearance_of_plane (A := A) (B := B)
    (a := camNormal (2 * Real.arctan s1)) (b := (47 : ℝ) / 100)
    (r := r) (ε₁ := 0) (ε₂ := (1 : ℝ) / 100) (O := O_cam)
    (camNormal_norm_le_one _) hr
    (by
      rw [inner_mkE3]
      simp only [camNormal, mkE3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith)
    (by
      rw [inner_mkE3]
      simp only [camNormal, mkE3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith)
    (fun y hy => camNormal_obs_sep hs1_lo hs1_hi hy)
  simpa using h

/-! ### Formal Impossibility Theorem: No Static Separating Hyperplane Exists for `O_cam` -/

/-- Explicit rational witness configuration `sA ∈ PolytopeP`. -/
noncomputable def witnessSA : Fin 6 → ℝ :=
  ![-(3 : ℝ) / 5, -1, (2 : ℝ) / 5, -1, (11 : ℝ) / 10, 0]

/-- Explicit rational witness configuration `sB ∈ PolytopeP`. -/
noncomputable def witnessSB : Fin 6 → ℝ :=
  ![(3 : ℝ) / 5, -1, (2 : ℝ) / 5, -(11 : ℝ) / 10, (9 : ℝ) / 10, 0]

lemma witnessSA_mem : witnessSA ∈ PolytopeP := by
  simp only [PolytopeP, Set.mem_ofPred_eq, witnessSA,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

lemma witnessSB_mem : witnessSB ∈ PolytopeP := by
  simp only [PolytopeP, Set.mem_ofPred_eq, witnessSB,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- **No Static Separating Plane Exists for `O_cam`:**
The midpoint `½ (p₆(θ(sA)) + p₆(θ(sB)))` lies inside `O_cam`, so no configuration-independent
hyperplane `(a, b) ∈ ℝ³ × ℝ` can separate `{p₆(θ(s)) : s ∈ PolytopeP}` from `O_cam`.
Thus no single configuration-independent hyperplane separates the swept tool flange over all of `PolytopeP` without subdividing `PolytopeP` or using configuration-dependent / non-planar certificates. -/
theorem no_static_plane_for_cam_proof :
    ¬ ∃ (a : E3) (b : ℝ),
        (∀ s ∈ PolytopeP, 0 < inner ℝ a (ur5eOrigin (thetaOfS s) 6) + b) ∧
        (∀ y ∈ O_cam, inner ℝ a y + b ≤ 0) := by
  rintro ⟨a, b, hrob, hobs⟩
  set pA := ur5eOrigin (thetaOfS witnessSA) 6
  set pB := ur5eOrigin (thetaOfS witnessSB) 6
  set mid : E3 := ((1 : ℝ) / 2) • pA + ((1 : ℝ) / 2) • pB
  have hmid_mem : mid ∈ O_cam := by
    have hpA : pA =
        mkE3 (Real.cos (2 * Real.arctan (-(3 : ℝ) / 5)) * ur5eRadialR (thetaOfS witnessSA) +
                ur5e_d4 * Real.sin (2 * Real.arctan (-(3 : ℝ) / 5)) +
                ur5e_d6 * (-Real.cos (2 * Real.arctan (-(3 : ℝ) / 5)) *
                  Real.cos (2 * Real.arctan (-1) + 2 * Real.arctan ((2 : ℝ) / 5) + 2 * Real.arctan (-1)) *
                  Real.sin (2 * Real.arctan ((11 : ℝ) / 10)) +
                  Real.sin (2 * Real.arctan (-(3 : ℝ) / 5)) * Real.cos (2 * Real.arctan ((11 : ℝ) / 10))))
             (Real.sin (2 * Real.arctan (-(3 : ℝ) / 5)) * ur5eRadialR (thetaOfS witnessSA) -
                ur5e_d4 * Real.cos (2 * Real.arctan (-(3 : ℝ) / 5)) +
                ur5e_d6 * (-Real.sin (2 * Real.arctan (-(3 : ℝ) / 5)) *
                  Real.cos (2 * Real.arctan (-1) + 2 * Real.arctan ((2 : ℝ) / 5) + 2 * Real.arctan (-1)) *
                  Real.sin (2 * Real.arctan ((11 : ℝ) / 10)) -
                  Real.cos (2 * Real.arctan (-(3 : ℝ) / 5)) * Real.cos (2 * Real.arctan ((11 : ℝ) / 10))))
             (ur5e_d1 + ur5e_a2 * Real.sin (2 * Real.arctan (-1)) +
                ur5e_a3 * Real.sin (2 * Real.arctan (-1) + 2 * Real.arctan ((2 : ℝ) / 5)) -
                ur5e_d5 * Real.cos (2 * Real.arctan (-1) + 2 * Real.arctan ((2 : ℝ) / 5) + 2 * Real.arctan (-1)) -
                ur5e_d6 * Real.sin (2 * Real.arctan (-1) + 2 * Real.arctan ((2 : ℝ) / 5) + 2 * Real.arctan (-1)) *
                  Real.sin (2 * Real.arctan ((11 : ℝ) / 10))) := by
      simpa [pA, thetaOfS, witnessSA] using ur5eOrigin_6 (thetaOfS witnessSA)
    have hpB : pB =
        mkE3 (Real.cos (2 * Real.arctan ((3 : ℝ) / 5)) * ur5eRadialR (thetaOfS witnessSB) +
                ur5e_d4 * Real.sin (2 * Real.arctan ((3 : ℝ) / 5)) +
                ur5e_d6 * (-Real.cos (2 * Real.arctan ((3 : ℝ) / 5)) *
                  Real.cos (2 * Real.arctan (-1) + 2 * Real.arctan ((2 : ℝ) / 5) + 2 * Real.arctan (-(11 : ℝ) / 10)) *
                  Real.sin (2 * Real.arctan ((9 : ℝ) / 10)) +
                  Real.sin (2 * Real.arctan ((3 : ℝ) / 5)) * Real.cos (2 * Real.arctan ((9 : ℝ) / 10))))
             (Real.sin (2 * Real.arctan ((3 : ℝ) / 5)) * ur5eRadialR (thetaOfS witnessSB) -
                ur5e_d4 * Real.cos (2 * Real.arctan ((3 : ℝ) / 5)) +
                ur5e_d6 * (-Real.sin (2 * Real.arctan ((3 : ℝ) / 5)) *
                  Real.cos (2 * Real.arctan (-1) + 2 * Real.arctan ((2 : ℝ) / 5) + 2 * Real.arctan (-(11 : ℝ) / 10)) *
                  Real.sin (2 * Real.arctan ((9 : ℝ) / 10)) -
                  Real.cos (2 * Real.arctan ((3 : ℝ) / 5)) * Real.cos (2 * Real.arctan ((9 : ℝ) / 10))))
             (ur5e_d1 + ur5e_a2 * Real.sin (2 * Real.arctan (-1)) +
                ur5e_a3 * Real.sin (2 * Real.arctan (-1) + 2 * Real.arctan ((2 : ℝ) / 5)) -
                ur5e_d5 * Real.cos (2 * Real.arctan (-1) + 2 * Real.arctan ((2 : ℝ) / 5) + 2 * Real.arctan (-(11 : ℝ) / 10)) -
                ur5e_d6 * Real.sin (2 * Real.arctan (-1) + 2 * Real.arctan ((2 : ℝ) / 5) + 2 * Real.arctan (-(11 : ℝ) / 10)) *
                  Real.sin (2 * Real.arctan ((9 : ℝ) / 10))) := by
      simpa [pB, thetaOfS, witnessSB] using ur5eOrigin_6 (thetaOfS witnessSB)
    simp only [O_cam, Set.mem_ofPred_eq, mid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hpA, hpB]
    simp only [mkE3, ur5eRadialR, ur5eRho, thetaOfS, witnessSA, witnessSB,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ur5e_d1, ur5e_a2, ur5e_a3, ur5e_d4, ur5e_d5, ur5e_d6,
      cos_two_arctan, sin_two_arctan, cos_two_arctan_add, sin_two_arctan_add,
      cos_two_arctan_add3, sin_two_arctan_add3]
    norm_num
  have h1 : 0 < inner ℝ a pA + b := hrob witnessSA witnessSA_mem
  have h2 : 0 < inner ℝ a pB + b := hrob witnessSB witnessSB_mem
  have h3 : inner ℝ a mid + b ≤ 0 := hobs mid hmid_mem
  have hlin : inner ℝ a mid = ((1 : ℝ) / 2) * inner ℝ a pA + ((1 : ℝ) / 2) * inner ℝ a pB := by
    simp only [mid, inner_add_right, inner_smul_right]
  linarith

end SoundCIRIS
