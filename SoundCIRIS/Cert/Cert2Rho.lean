/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import SoundCIRIS.KroneckerMV

@[expose] public section

namespace SoundCIRIS.Cert.Cert2Rho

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
def F : PExpr := .add (.mul (.const (.m 1)) N_rho) (.mul (.const (.m 1500)) (.mul E_s2 E_s3))

def g_s2 : PExpr := (.mul (.add (.var 0) (.const (.p 1))) (.add (.const (.m 2)) (.mul (.const (.m 1)) (.mul (.const (.p 5)) (.var 0)))))
def g_s3 : PExpr := (.mul (.add (.mul (.const (.p 5)) (.var 1)) (.mul (.const (.m 1)) (.const (.p 2)))) (.add (.const (.p 1)) (.mul (.const (.m 1)) (.var 1))))
def g_s2_s3 : PExpr := .mul g_s2 g_s3

def b0 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 2054137392, .p 184935611, .p 1503665721, .p 1166314119],
    [.p 184935611, .p 532364442, .p 415204902, .m 201228662],
    [.p 1503665721, .p 415204902, .p 1552654410, .p 687528548],
    [.p 1166314119, .m 201228662, .p 687528548, .p 1153653134]
  ]
  R := [
    [.p 2912614651, .p 0, .p 0, .p 0],
    [.p 272707686, .p 1368572091, .p 0, .p 0],
    [.p 2217318757, .p 861198044, .p 819332995, .p 0],
    [.p 1719857104, .m 974218882, .m 26318226, .p 841469029]
  ]
  mons := [[0, 0], [0, 1], [1, 0], [1, 1]]

def b1 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 504631154, .p 241535168],
    [.p 241535168, .p 130037038]
  ]
  R := [
    [.p 1463650957, .p 0],
    [.p 708765736, .p 176226502]
  ]
  mons := [[0, 0], [0, 1]]

def b2 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 100974138, .m 103634280],
    [.m 103634280, .p 188095482]
  ]
  R := [
    [.p 603910825, .p 0],
    [.m 737039021, .p 442340468]
  ]
  mons := [[0, 0], [1, 0]]

def b3 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 7896394]
  ]
  R := [
    [.p 130220494]
  ]
  mons := [[0, 0]]

def bs : List (SOSBlock × PExpr) := [(b1, g_s2), (b2, g_s3), (b3, g_s2_s3)]

lemma check_id : checkPutinarIdentity 2 3 36028797018963968 131072 F b0 bs = true := by
  decide +kernel

lemma check_b0 : b0.check = true := by decide +kernel
lemma check_b1 : b1.check = true := by decide +kernel
lemma check_b2 : b2.check = true := by decide +kernel
lemma check_b3 : b3.check = true := by decide +kernel

lemma check_blks : checkPutinarBlocks b0 bs = true := by
  simp only [checkPutinarBlocks, bs, List.all_cons, List.all_nil, Bool.and_true, check_b0, check_b1, check_b2, check_b3]

theorem F_nonneg (x : Nat → ℝ) (hg : ∀ t ∈ bs, 0 ≤ t.2.eval x) : 0 ≤ F.eval x :=
  putinar_sound_fast (n := 2) (D := 3) (B := 36028797018963968) (S := 131072) check_id check_blks x hg

end SoundCIRIS.Cert.Cert2Rho
