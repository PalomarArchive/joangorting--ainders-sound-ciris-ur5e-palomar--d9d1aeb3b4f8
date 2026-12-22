/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Challenge: Sound C-IRIS — Exact Rational-SOS & Pure Lean v4.36.0 Certified Joint Collision-Free + Singularity-Free 6-DOF UR5e Motion Polytope & MiR Safe Corridor

Defines:
1. Canonical Universal Robots UR5e standard Denavit–Hartenberg kinematics, physical 8-capsule
   link model (including official ROS `ur_description` lateral offsets), and exact `6 × 6`
   geometric Jacobian `ur5eJacobian`.
2. Non-axis-aligned coupled 6-DOF stereographic C-space polytope `PolytopeP ⊂ ℝ⁶` and three
   3D workcell obstacles (`O_table`, `O_wall`, `O_cam`).
3. Three formal theorem challenges:
   - `ur5e_sound_ciris_certified`: joint quantitative collision clearance against all three
     obstacles AND uniform singularity-freeness `|(ur5eJacobian θ).det| ≥ 26/1000`.
   - `no_static_plane_for_cam`: formal proof that no static separating hyperplane separates
     the swept UR5e tool flange from `O_cam` over all of `PolytopeP` (ruling out any single
     configuration-independent planar certificate without subdividing `PolytopeP`).
   - `mir_bounded_curvature_corridor`: exact Odense Robotics MiR bounded-curvature mobile-robot
     safe-corridor theorem.
-/

@[expose] public section

namespace SoundCIRIS

/-- Three-dimensional Euclidean space `ℝ³` with standard `ℓ₂` norm. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Helper constructor for a point in `E3`. -/
noncomputable def mkE3 (x y z : ℝ) : E3 := !₂[x, y, z]

/-- Closed capsule of radius `r` around the line segment `[A, B]` in `ℝ³`. -/
def capsule (A B : E3) (r : ℝ) : Set E3 :=
  {x : E3 | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ‖x - ((1 - t) • A + t • B)‖ ≤ r}

/-- Uniform Euclidean clearance `ε` between two sets `S₁, S₂ ⊆ ℝ³`.
For `0 < ε`, this implies `Disjoint S₁ S₂` with quantitative safety margin `ε`. -/
def setClearance (S₁ S₂ : Set E3) (ε : ℝ) : Prop :=
  ∀ x ∈ S₁, ∀ y ∈ S₂, ε ≤ ‖x - y‖

/-- Standard 3D cross product on `E3`. -/
noncomputable def cross3 (u v : E3) : E3 :=
  mkE3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

/-- UR5e base-to-shoulder height `d₁ = 0.1625 m`. -/
noncomputable def ur5e_d1 : ℝ := (1625 : ℝ) / 10000
/-- UR5e upper-arm link length `a₂ = -0.4250 m`. -/
noncomputable def ur5e_a2 : ℝ := -(4250 : ℝ) / 10000
/-- UR5e forearm link length `a₃ = -0.3922 m`. -/
noncomputable def ur5e_a3 : ℝ := -(3922 : ℝ) / 10000
/-- UR5e wrist-1 lateral offset `d₄ = 0.1333 m`. -/
noncomputable def ur5e_d4 : ℝ := (1333 : ℝ) / 10000
/-- UR5e wrist-2 offset `d₅ = 0.0997 m`. -/
noncomputable def ur5e_d5 : ℝ := (997 : ℝ) / 10000
/-- UR5e wrist-3 / tool-flange offset `d₆ = 0.0996 m`. -/
noncomputable def ur5e_d6 : ℝ := (996 : ℝ) / 10000

/-- UR5e physical shoulder lateral housing offset `δ_sh = 0.1380 m` along `z₁` (ROS `ur_description`). -/
noncomputable def ur5e_delta_sh : ℝ := (1380 : ℝ) / 10000
/-- UR5e physical forearm lateral offset `δ_fa = 0.0070 m` along `z₁` (ROS `ur_description`). -/
noncomputable def ur5e_delta_fa : ℝ := (70 : ℝ) / 10000

/-- Standard Denavit–Hartenberg homogeneous transformation matrix
`A(θ, d, a, α) = Rz(θ) · Tz(d) · Tx(a) · Rx(α)`. -/
noncomputable def dhMatrix (θ d a α : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cos θ, -Real.sin θ * Real.cos α,  Real.sin θ * Real.sin α, a * Real.cos θ;
     Real.sin θ,  Real.cos θ * Real.cos α, -Real.cos θ * Real.sin α, a * Real.sin θ;
     0,           Real.sin α,               Real.cos α,              d;
     0,           0,                        0,                       1]

/-- Individual UR5e joint transformation matrices `A₁ .. A₆`. -/
noncomputable def ur5eA (θ : Fin 6 → ℝ) : Fin 6 → Matrix (Fin 4) (Fin 4) ℝ
  | ⟨0, _⟩ => dhMatrix (θ 0) ur5e_d1 0       (Real.pi / 2)
  | ⟨1, _⟩ => dhMatrix (θ 1) 0       ur5e_a2 0
  | ⟨2, _⟩ => dhMatrix (θ 2) 0       ur5e_a3 0
  | ⟨3, _⟩ => dhMatrix (θ 3) ur5e_d4 0       (Real.pi / 2)
  | ⟨4, _⟩ => dhMatrix (θ 4) ur5e_d5 0       (-(Real.pi / 2))
  | ⟨5, _⟩ => dhMatrix (θ 5) ur5e_d6 0       0

/-- Cumulative UR5e forward-kinematics frames `T₀ = I`, `T_{k+1} = T_k * A_{k+1}`. -/
noncomputable def ur5eFrame (θ : Fin 6 → ℝ) : Fin 7 → Matrix (Fin 4) (Fin 4) ℝ
  | ⟨0, _⟩ => (1 : Matrix (Fin 4) (Fin 4) ℝ)
  | ⟨1, _⟩ => ur5eA θ 0
  | ⟨2, _⟩ => ur5eA θ 0 * ur5eA θ 1
  | ⟨3, _⟩ => ur5eA θ 0 * ur5eA θ 1 * ur5eA θ 2
  | ⟨4, _⟩ => ur5eA θ 0 * ur5eA θ 1 * ur5eA θ 2 * ur5eA θ 3
  | ⟨5, _⟩ => ur5eA θ 0 * ur5eA θ 1 * ur5eA θ 2 * ur5eA θ 3 * ur5eA θ 4
  | ⟨6, _⟩ => ur5eA θ 0 * ur5eA θ 1 * ur5eA θ 2 * ur5eA θ 3 * ur5eA θ 4 * ur5eA θ 5

/-- Joint origin `p_k(θ) ∈ ℝ³` (translation column of `T_k(θ)`). -/
noncomputable def ur5eOrigin (θ : Fin 6 → ℝ) (k : Fin 7) : E3 :=
  let T := ur5eFrame θ k
  mkE3 (T 0 3) (T 1 3) (T 2 3)

/-- Joint `z`-axis `z_k(θ) ∈ ℝ³` (third column of `T_k(θ)`). -/
noncomputable def ur5eAxis (θ : Fin 6 → ℝ) (k : Fin 7) : E3 :=
  let T := ur5eFrame θ k
  mkE3 (T 0 2) (T 1 2) (T 2 2)

/-- Exact `6 × 6` geometric manipulator Jacobian `J_UR5e(θ)` at the tool flange `p₆(θ)`:
column `j` is `[z_j × (p₆ - p_j); z_j]`. -/
noncomputable def ur5eJacobian (θ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    let zj := ur5eAxis θ j.castSucc
    let pj := ur5eOrigin θ j.castSucc
    let p6 := ur5eOrigin θ 6
    let lin := cross3 zj (p6 - pj)
    match i with
    | ⟨0, _⟩ => lin 0
    | ⟨1, _⟩ => lin 1
    | ⟨2, _⟩ => lin 2
    | ⟨3, _⟩ => zj 0
    | ⟨4, _⟩ => zj 1
    | ⟨5, _⟩ => zj 2

/-- Idealized 8-capsule UR5e robot link envelopes (base pedestal, shoulder housing,
upper arm, elbow bridge, forearm, wrist 1, wrist 2, wrist 3 / tool flange). -/
noncomputable def ur5eCapsule (θ : Fin 6 → ℝ) : Fin 8 → Set E3
  | ⟨0, _⟩ => capsule (ur5eOrigin θ 0) (ur5eOrigin θ 1) ((75 : ℝ) / 1000)
  | ⟨1, _⟩ =>
      let p1 := ur5eOrigin θ 1
      let q1 := p1 + ur5e_delta_sh • ur5eAxis θ 1
      capsule p1 q1 ((60 : ℝ) / 1000)
  | ⟨2, _⟩ =>
      let q1 := ur5eOrigin θ 1 + ur5e_delta_sh • ur5eAxis θ 1
      let q2 := ur5eOrigin θ 2 + ur5e_delta_sh • ur5eAxis θ 1
      capsule q1 q2 ((55 : ℝ) / 1000)
  | ⟨3, _⟩ =>
      let q2 := ur5eOrigin θ 2 + ur5e_delta_sh • ur5eAxis θ 1
      let q2p := ur5eOrigin θ 2 + ur5e_delta_fa • ur5eAxis θ 1
      capsule q2 q2p ((55 : ℝ) / 1000)
  | ⟨4, _⟩ =>
      let q2p := ur5eOrigin θ 2 + ur5e_delta_fa • ur5eAxis θ 1
      let q3 := ur5eOrigin θ 3 + ur5e_delta_fa • ur5eAxis θ 1
      capsule q2p q3 ((45 : ℝ) / 1000)
  | ⟨5, _⟩ =>
      let q3 := ur5eOrigin θ 3 + ur5e_delta_fa • ur5eAxis θ 1
      capsule q3 (ur5eOrigin θ 4) ((45 : ℝ) / 1000)
  | ⟨6, _⟩ => capsule (ur5eOrigin θ 4) (ur5eOrigin θ 5) ((45 : ℝ) / 1000)
  | ⟨7, _⟩ => capsule (ur5eOrigin θ 5) (ur5eOrigin θ 6) ((45 : ℝ) / 1000)

/-- Inverse stereographic half-angle map `θ_i = 2 arctan(s_i)` from tangent configuration space
`ℝ⁶` into joint-angle space `(-π, π)⁶`. -/
noncomputable def thetaOfS (s : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun i => 2 * Real.arctan (s i)

/-- Non-axis-aligned coupled 6-DOF C-space polytope `P ⊂ ℝ⁶` in stereographic coordinates:
12 box bounds plus the coupled shoulder-elbow facet `s₂ + s₃ ≤ 3 / 10`. -/
def PolytopeP : Set (Fin 6 → ℝ) :=
  {s : Fin 6 → ℝ |
    -(3 : ℝ) / 5 ≤ s 0 ∧ s 0 ≤ (3 : ℝ) / 5 ∧
    (-1 : ℝ) ≤ s 1 ∧ s 1 ≤ -(2 : ℝ) / 5 ∧
    (2 : ℝ) / 5 ≤ s 2 ∧ s 2 ≤ (1 : ℝ) ∧
    -(11 : ℝ) / 10 ≤ s 3 ∧ s 3 ≤ -(1 : ℝ) / 2 ∧
    (2 : ℝ) / 5 ≤ s 4 ∧ s 4 ≤ (11 : ℝ) / 10 ∧
    (-1 : ℝ) ≤ s 5 ∧ s 5 ≤ (1 : ℝ) ∧
    s 1 + s 2 ≤ (3 : ℝ) / 10}

/-- Obstacle 1: Workbench table half-space `z ≤ 0`. -/
def O_table : Set E3 :=
  {x : E3 | x 2 ≤ 0}

/-- Obstacle 2: Rear operator safety screen half-space `x ≥ 0.20 m`. -/
def O_wall : Set E3 :=
  {x : E3 | (20 : ℝ) / 100 ≤ x 0}

/-- Obstacle 3: 3D overhead vision-camera box `[-0.12, 0.04] × [-0.06, 0.02] × [1.00, 1.16]`. -/
def O_cam : Set E3 :=
  {x : E3 |
    -(12 : ℝ) / 100 ≤ x 0 ∧ x 0 ≤ (4 : ℝ) / 100 ∧
    -(6 : ℝ) / 100 ≤ x 1 ∧ x 1 ≤ (2 : ℝ) / 100 ∧
    (100 : ℝ) / 100 ≤ x 2 ∧ x 2 ≤ (116 : ℝ) / 100}

/-- Main Challenge 1: Joint collision-free and singularity-free 6-DOF UR5e motion polytope. -/
theorem ur5e_sound_ciris_certified :
    ∀ s ∈ PolytopeP,
      let θ := thetaOfS s
      (∀ k : Fin 8, k ≠ 0 → setClearance (ur5eCapsule θ k) O_table ((10 : ℝ) / 100)) ∧
      (∀ k : Fin 8, setClearance (ur5eCapsule θ k) O_wall ((1 : ℝ) / 100)) ∧
      (∀ k : Fin 8, setClearance (ur5eCapsule θ k) O_cam ((1 : ℝ) / 100)) ∧
      (26 : ℝ) / 1000 ≤ |(ur5eJacobian θ).det| := by
  sorry

/-- Main Challenge 2: No static separating hyperplane exists for `O_cam`. -/
theorem no_static_plane_for_cam :
    ¬ ∃ (a : E3) (b : ℝ),
        (∀ s ∈ PolytopeP, 0 < inner ℝ a (ur5eOrigin (thetaOfS s) 6) + b) ∧
        (∀ y ∈ O_cam, inner ℝ a y + b ≤ 0) := by
  sorry

/-- Main Challenge 3: Companion Odense Robotics MiR bounded-curvature safe corridor theorem. -/
theorem mir_bounded_curvature_corridor
    {L κ R w : ℝ} (hL : 0 ≤ L) (hκ : 0 ≤ κ)
    (y φ : ℝ → ℝ)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) L, HasDerivAt y (Real.sin (φ t)) t)
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) L, |φ t - φ 0| ≤ κ * t)
    (hsafe : |y 0| + L * |Real.sin (φ 0)| + κ * L ^ 2 / 2 + R ≤ w) :
    ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ py : ℝ, |py - y t| ≤ R → |py| ≤ w := by
  sorry

end SoundCIRIS
