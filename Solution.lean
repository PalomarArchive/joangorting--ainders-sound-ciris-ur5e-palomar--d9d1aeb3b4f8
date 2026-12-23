/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import SoundCIRIS.Defs
import SoundCIRIS.Main

/-!
# Solution: Sound C-IRIS — Exact Rational-SOS & Pure Lean v4.36.0 Certified Joint Collision-Free + Singularity-Free 6-DOF UR5e Motion Polytope

Exposes the exact `Challenge.lean` definitions (via `SoundCIRIS.Defs`) and proves:
- `SoundCIRIS.ur5e_sound_ciris_certified`
- `SoundCIRIS.no_static_plane_for_cam`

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

end SoundCIRIS
