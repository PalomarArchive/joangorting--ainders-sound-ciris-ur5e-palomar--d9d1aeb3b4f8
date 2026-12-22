/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import SoundCIRIS.KroneckerMV

@[expose] public section

namespace SoundCIRIS.Cert.Cert7CamP3

def E_s2 : PExpr := (.add (.const (.p 1)) (.mul (.var 0) (.var 0)))
def C_s2 : PExpr := (.add (.const (.p 1)) (.mul (.const (.m 1)) (.mul (.var 0) (.var 0))))
def S_s2 : PExpr := (.mul (.const (.p 2)) (.var 0))
def E_s3 : PExpr := (.add (.const (.p 1)) (.mul (.var 1) (.var 1)))
def C_s3 : PExpr := (.add (.const (.p 1)) (.mul (.const (.m 1)) (.mul (.var 1) (.var 1))))
def S_s3 : PExpr := (.mul (.const (.p 2)) (.var 1))
def u23 : PExpr := (.add (.const (.p 1)) (.mul (.const (.m 1)) (.mul (.var 0) (.var 1))))
def v23 : PExpr := (.add (.var 0) (.var 1))
def C23 : PExpr := .add (.mul u23 u23) (.mul (.const (.m 1)) (.mul v23 v23))
def S23 : PExpr := .mul (.const (.p 2)) (.mul u23 v23)
def N_rho : PExpr := .add (.mul (.const (.m 4250)) (.mul C_s2 E_s3)) (.mul (.const (.m 3922)) C23)
def N_z3 : PExpr := .add (.add (.mul (.const (.p 1625)) (.mul E_s2 E_s3)) (.mul (.const (.m 4250)) (.mul S_s2 E_s3))) (.mul (.const (.m 3922)) S23)
def F : PExpr := .add (.mul (.const (.p 20750)) (.mul E_s2 E_s3)) (.mul (.const (.m 1)) (.add (.mul (.const (.p 4)) N_rho) (.mul (.const (.p 3)) N_z3)))

def g_s2 : PExpr := (.mul (.add (.var 0) (.const (.p 1))) (.add (.const (.m 2)) (.mul (.const (.m 1)) (.mul (.const (.p 5)) (.var 0)))))
def g_s3 : PExpr := (.mul (.add (.mul (.const (.p 5)) (.var 1)) (.mul (.const (.m 1)) (.const (.p 2)))) (.add (.const (.p 1)) (.mul (.const (.m 1)) (.var 1))))
def g_s2_s3 : PExpr := .mul g_s2 g_s3

def b0 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 12870502460, .p 1632658150, .p 10111206901, .p 6753190173],
    [.p 1632658150, .p 7355911920, .p 5153136286, .m 2156331774],
    [.p 10111206901, .p 5153136286, .p 11893658854, .p 2474049203],
    [.p 6753190173, .m 2156331774, .p 2474049203, .p 9252345376]
  ]
  R := [
    [.p 7331550843, .p 0, .p 0, .p 0],
    [.p 956443392, .p 5399246964, .p 0, .p 0],
    [.p 5923344719, .p 3049908258, .p 2273361691, .p 0],
    [.p 3956152192, .m 2416116573, .m 2392386090, .p 3316549524]
  ]
  mons := [[0, 0], [0, 1], [1, 0], [1, 1]]

def b1 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 3378011930, .m 174192070],
    [.m 174192070, .p 2865052398]
  ]
  R := [
    [.p 2910466823, .p 0],
    [.m 257054723, .p 2490300300]
  ]
  mons := [[0, 0], [0, 1]]

def b2 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 1661198640, .p 663924186],
    [.p 663924186, .p 3070116640]
  ]
  R := [
    [.p 2033072651, .p 0],
    [.p 1402572931, .p 2866606061]
  ]
  mons := [[0, 0], [1, 0]]

def b3 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 893292054]
  ]
  R := [
    [.p 1385037934]
  ]
  mons := [[0, 0]]

def bs : List (SOSBlock × PExpr) := [(b1, g_s2), (b2, g_s3), (b3, g_s2_s3)]

lemma check_id : checkPutinarIdentity 2 3 288230376151711744 131072 F b0 bs = true := by
  decide +kernel

lemma check_b0 : b0.check = true := by decide +kernel
lemma check_b1 : b1.check = true := by decide +kernel
lemma check_b2 : b2.check = true := by decide +kernel
lemma check_b3 : b3.check = true := by decide +kernel

lemma check_blks : checkPutinarBlocks b0 bs = true := by
  simp only [checkPutinarBlocks, bs, List.all_cons, List.all_nil, Bool.and_true, check_b0, check_b1, check_b2, check_b3]

theorem F_nonneg (x : Nat → ℝ) (hg : ∀ t ∈ bs, 0 ≤ t.2.eval x) : 0 ≤ F.eval x :=
  putinar_sound_fast (n := 2) (D := 3) (B := 288230376151711744) (S := 131072) check_id check_blks x hg

end SoundCIRIS.Cert.Cert7CamP3
