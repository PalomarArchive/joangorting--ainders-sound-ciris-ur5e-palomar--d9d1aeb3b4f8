# Sound C-IRIS: Exact Rational-SOS & Lean 4.36.0 Certified Joint Collision-Free + Singularity-Free 6-DOF UR5e Motion Polytopes

Formal verification in Lean `v4.36.0` / Mathlib `v4.36.0` proving three theorems for the Odense Robotics ecosystem (**Universal Robots UR5e** and **MiR**):

1. **`SoundCIRIS.ur5e_sound_ciris_certified`**: For every stereographic configuration `s ∈ PolytopeP ⊂ ℝ⁶` (`θ_i = 2 arctan(s_i)`, coupled 6-DOF polytope with numerical angular volume `2.6144 rad⁶`, `+50.9%` larger than the largest inscribed axis-aligned box, computed outside Lean):
   - All 7 mobile UR5e link capsules (`k ∈ {1..7}`, excluding the table-mounted base pedestal `k = 0`) in our idealized 8-capsule model (official nominal DH parameters + ROS `ur_description` lateral shoulder/forearm offsets `0.1380 m` / `0.0070 m`, representative radii `75/60/55/45 mm`) maintain `≥ 0.10 m` Euclidean clearance above the workbench table `O_table` (`z ≤ 0`).
   - All 8 capsules maintain `≥ 0.01 m` clearance from the rear operator safety screen `O_wall` (`x ≥ 0.20 m`).
   - All 8 capsules maintain `≥ 0.01 m` clearance from the 3D overhead vision-camera box `O_cam` (`[-0.12, 0.04] × [-0.06, 0.02] × [1.00, 1.16]`), certified via a configuration-dependent rotating C-IRIS plane `a(θ₁) = (-4/5 cos θ₁, -4/5 sin θ₁, -3/5)`.
   - The exact `6 × 6` geometric manipulator Jacobian satisfies `|(ur5eJacobian θ).det| ≥ 26/1000 = 0.026 m³` (`98.76%` of the unformalized numerical estimate `0.0263263... m³` (`≤ 0.026327 m³`) at the numerically identified minimizing-face witness on `PolytopeP`), simultaneously excluding shoulder, elbow, and wrist singularities.
2. **`SoundCIRIS.no_static_plane_for_cam`**: Proves via an explicit rational 2-point witness in `PolytopeP` that no single configuration-independent hyperplane separates the swept UR5e tool flange from `O_cam` over all of `PolytopeP`.
3. **`SoundCIRIS.mir_bounded_curvature_corridor`**: Proves the exact sufficient analytical safe-corridor envelope `|y(0)| + L|sin φ(0)| + κL²/2 + R ≤ w ⟹ ∀ t ∈ [0, L], |p_y - y(t)| ≤ R → |p_y| ≤ w` for bounded-curvature arc-length parameterized mobile robots.

## Repository Layout

- `Challenge.lean` — Standalone challenge specification (exact definitions + 3 `sorry` theorem stubs).
- `Solution.lean` — Verified solution entry point exporting the 3 proved theorems (zero `sorry`, zero `native_decide`, zero `Float`, standard axioms only).
- `SoundCIRIS/Defs.lean` — Shared definitions matching `Challenge.lean` verbatim.
- `SoundCIRIS/HalfAngle.lean` — Exact stereographic half-angle rational trigonometric identities.
- `SoundCIRIS/FK.lean` — Closed-form forward kinematics proved from `4 × 4` DH matrix multiplication.
- `SoundCIRIS/JacobianDet.lean` — Exact 3-factor closed-form `6 × 6` geometric Jacobian determinant theorem.
- `SoundCIRIS/Geometry.lean` — Capsule separating-plane clearance & `no_static_plane_for_cam_proof`.
- `SoundCIRIS/CholeskyNat.lean` — Pure-`Nat` signed-magnitude (`SNat`) PSD checker via a scaled integer Cholesky approximation and an exact integer diagonal-dominance check on the symmetric residual (`E = S2 * W - DEN * R * R^T`).
- `SoundCIRIS/KroneckerMV.lean` — Pure-`Nat` multivariate Kronecker polynomial identity engine + Putinar soundness.
- `SoundCIRIS/MiR.lean` — MiR bounded-curvature safe-corridor proof.
- `SoundCIRIS/Cert/Cert1Shoulder.lean` .. `Cert9CamP6.lean` — 9 kernel-verified exact-integer Putinar/Schmüdgen SOS certificates.
- `SoundCIRIS/Main.lean` — Master assembly.
- `comparator.json`, `formalization.yaml`, `SHA256SUMS.txt` — Palomar Registry metadata and integrity manifest.

## Build & Verification

```bash
lake --wfail build Solution
lake --wfail build
```

External multi-kernel verification scripts (`verify_all.sh`, `CheckAxioms.lean`, `Fidelity.lean`, `negative_controls.sh`) live in the sibling `../scripts/` directory outside the Lean package root, keeping `repo/` minimal and self-contained for Palomar Registry submission.

## Scope & Physical Deployment Caveats

The Lean theorems certify the official nominal UR5e DH model with idealized link capsules (`75/60/55/45 mm`); formal CAD mesh containment and self-collision between non-adjacent links are outside the theorem scope. Because Universal Robots documents possible centimeter-scale errors without factory calibration (and capsule radii do not enter `ur5eJacobian`), physical deployment on a specific unit requires re-synthesizing and re-verifying certificates using that unit's factory-calibrated DH parameters.
