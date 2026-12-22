/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import SoundCIRIS.Defs
import SoundCIRIS.Main

/-!
# Solution: Sound C-IRIS — Exact Rational-SOS & Pure Lean v4.36.0 Certified Joint Collision-Free + Singularity-Free 6-DOF UR5e Motion Polytope & MiR Safe Corridor

Exposes the exact `Challenge.lean` definitions (via `SoundCIRIS.Defs`) and proves:
- `SoundCIRIS.ur5e_sound_ciris_certified`
- `SoundCIRIS.no_static_plane_for_cam`
- `SoundCIRIS.mir_bounded_curvature_corridor`

Zero `sorry`, zero `native_decide`, zero floating-point arithmetic, standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`). Does not import `Challenge.lean`.
-/

@[expose] public section

namespace SoundCIRIS

/-- Main Result 1: Joint collision-free and singularity-free 6-DOF UR5e motion polytope. -/
theorem ur5e_sound_ciris_certified :
    ∀ s ∈ PolytopeP,
      let θ := thetaOfS s
      (∀ k : Fin 8, k ≠ 0 → setClearance (ur5eCapsule θ k) O_table ((10 : ℝ) / 100)) ∧
      (∀ k : Fin 8, setClearance (ur5eCapsule θ k) O_wall ((1 : ℝ) / 100)) ∧
      (∀ k : Fin 8, setClearance (ur5eCapsule θ k) O_cam ((1 : ℝ) / 100)) ∧
      (26 : ℝ) / 1000 ≤ |(ur5eJacobian θ).det| :=
  ur5e_sound_ciris_certified_proof

/-- Main Result 2: No static separating hyperplane exists for `O_cam`. -/
theorem no_static_plane_for_cam :
    ¬ ∃ (a : E3) (b : ℝ),
        (∀ s ∈ PolytopeP, 0 < inner ℝ a (ur5eOrigin (thetaOfS s) 6) + b) ∧
        (∀ y ∈ O_cam, inner ℝ a y + b ≤ 0) :=
  no_static_plane_for_cam_proof

/-- Main Result 3: Companion Odense Robotics MiR bounded-curvature safe corridor theorem. -/
theorem mir_bounded_curvature_corridor
    {L κ R w : ℝ} (hL : 0 ≤ L) (hκ : 0 ≤ κ)
    (y φ : ℝ → ℝ)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) L, HasDerivAt y (Real.sin (φ t)) t)
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) L, |φ t - φ 0| ≤ κ * t)
    (hsafe : |y 0| + L * |Real.sin (φ 0)| + κ * L ^ 2 / 2 + R ≤ w) :
    ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ py : ℝ, |py - y t| ≤ R → |py| ≤ w :=
  mir_bounded_curvature_corridor_proof hL hκ y φ hy hφ hsafe

end SoundCIRIS
