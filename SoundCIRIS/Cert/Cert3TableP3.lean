/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import SoundCIRIS.KroneckerMV

@[expose] public section

namespace SoundCIRIS.Cert.Cert3TableP3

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
def F : PExpr := .add N_z3 (.mul (.const (.m 1500)) (.mul E_s2 E_s3))

def g_s2 : PExpr := (.mul (.add (.var 0) (.const (.p 1))) (.add (.const (.m 2)) (.mul (.const (.m 1)) (.mul (.const (.p 5)) (.var 0)))))
def g_s3 : PExpr := (.mul (.add (.mul (.const (.p 5)) (.var 1)) (.mul (.const (.m 1)) (.const (.p 2)))) (.add (.const (.p 1)) (.mul (.const (.m 1)) (.var 1))))
def g_s2_s3 : PExpr := .mul g_s2 g_s3
def g_coup : PExpr := (.add (.add (.const (.p 3)) (.mul (.const (.m 1)) (.mul (.const (.p 10)) (.var 0)))) (.mul (.const (.m 1)) (.mul (.const (.p 10)) (.var 1))))

def b0 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 435880708, .p 127283897, .p 677312799, .p 318205597],
    [.p 127283897, .p 224757070, .p 318211450, .p 149498104],
    [.p 677312799, .p 318211450, .p 1858248234, .p 795518287],
    [.p 318205597, .p 149498104, .p 795518287, .p 538697460]
  ]
  R := [
    [.p 1232010884, .p 0, .p 0, .p 0],
    [.p 443729988, .p 643572370, .p 0, .p 0],
    [.p 2361209920, .p 495621217, .p 1343845284, .p 0],
    [.p 1109310519, .p 232848909, .p 507502741, .p 645831195]
  ]
  mons := [[0, 0], [0, 1], [1, 0], [1, 1]]

def b1 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 347955622, .p 92020924],
    [.p 92020924, .p 53419630]
  ]
  R := [
    [.p 1198500628, .p 0],
    [.p 329767753, .p 250268919]
  ]
  mons := [[0, 0], [0, 1]]

def b2 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 36805462, .p 29976928],
    [.p 29976928, .p 92289812]
  ]
  R := [
    [.p 327376545, .p 0],
    [.p 393277794, .p 436819697]
  ]
  mons := [[0, 0], [1, 0]]

def b3 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 8249350]
  ]
  R := [
    [.p 133099002]
  ]
  mons := [[0, 0]]

def b4 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 105676020]
  ]
  R := [
    [.p 476379602]
  ]
  mons := [[0, 0]]

def bs : List (SOSBlock × PExpr) := [(b1, g_s2), (b2, g_s3), (b3, g_s2_s3), (b4, g_coup)]

lemma check_id : checkPutinarIdentity 2 3 18014398509481984 131072 F b0 bs = true := by
  decide +kernel

lemma check_b0 : b0.check = true := by decide +kernel
lemma check_b1 : b1.check = true := by decide +kernel
lemma check_b2 : b2.check = true := by decide +kernel
lemma check_b3 : b3.check = true := by decide +kernel
lemma check_b4 : b4.check = true := by decide +kernel

lemma check_blks : checkPutinarBlocks b0 bs = true := by
  simp only [checkPutinarBlocks, bs, List.all_cons, List.all_nil, Bool.and_true, check_b0, check_b1, check_b2, check_b3, check_b4]

theorem F_nonneg (x : Nat → ℝ) (hg : ∀ t ∈ bs, 0 ≤ t.2.eval x) : 0 ≤ F.eval x :=
  putinar_sound_fast (n := 2) (D := 3) (B := 18014398509481984) (S := 131072) check_id check_blks x hg

end SoundCIRIS.Cert.Cert3TableP3
