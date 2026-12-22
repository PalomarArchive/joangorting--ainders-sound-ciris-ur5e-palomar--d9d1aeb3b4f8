/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import SoundCIRIS.KroneckerMV

@[expose] public section

namespace SoundCIRIS.Cert.Cert8CamP5

def E_s2 : PExpr := (.add (.const (.p 1)) (.mul (.var 0) (.var 0)))
def C_s2 : PExpr := (.add (.const (.p 1)) (.mul (.const (.m 1)) (.mul (.var 0) (.var 0))))
def S_s2 : PExpr := (.mul (.const (.p 2)) (.var 0))
def E_s3 : PExpr := (.add (.const (.p 1)) (.mul (.var 1) (.var 1)))
def C_s3 : PExpr := (.add (.const (.p 1)) (.mul (.const (.m 1)) (.mul (.var 1) (.var 1))))
def S_s3 : PExpr := (.mul (.const (.p 2)) (.var 1))
def E_s4 : PExpr := (.add (.const (.p 1)) (.mul (.var 2) (.var 2)))
def C_s4 : PExpr := (.add (.const (.p 1)) (.mul (.const (.m 1)) (.mul (.var 2) (.var 2))))
def S_s4 : PExpr := (.mul (.const (.p 2)) (.var 2))
def u23 : PExpr := (.add (.const (.p 1)) (.mul (.const (.m 1)) (.mul (.var 0) (.var 1))))
def v23 : PExpr := (.add (.var 0) (.var 1))
def C23 : PExpr := .add (.mul u23 u23) (.mul (.const (.m 1)) (.mul v23 v23))
def S23 : PExpr := .mul (.const (.p 2)) (.mul u23 v23)
def N_rho : PExpr := .add (.mul (.const (.m 4250)) (.mul C_s2 E_s3)) (.mul (.const (.m 3922)) C23)
def N_z3 : PExpr := .add (.add (.mul (.const (.p 1625)) (.mul E_s2 E_s3)) (.mul (.const (.m 4250)) (.mul S_s2 E_s3))) (.mul (.const (.m 3922)) S23)
def U234 : PExpr := (.add (.add (.add (.const (.p 1)) (.mul (.const (.m 1)) (.mul (.var 0) (.var 1)))) (.mul (.const (.m 1)) (.mul (.var 0) (.var 2)))) (.mul (.const (.m 1)) (.mul (.var 1) (.var 2))))
def V234 : PExpr := (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.mul (.const (.m 1)) (.mul (.mul (.var 0) (.var 1)) (.var 2))))
def C234 : PExpr := .add (.mul U234 U234) (.mul (.const (.m 1)) (.mul V234 V234))
def S234 : PExpr := .mul (.const (.p 2)) (.mul U234 V234)
def N_sh : PExpr := .add (.mul N_rho E_s4) (.mul (.const (.p 997)) S234)
def N_z5 : PExpr := .add (.mul N_z3 E_s4) (.mul (.const (.m 997)) C234)
def F : PExpr := .add (.mul (.const (.p 20750)) (.mul E_s2 (.mul E_s3 E_s4))) (.mul (.const (.m 1)) (.add (.mul (.const (.p 4)) N_sh) (.mul (.const (.p 3)) N_z5)))

def g_s2 : PExpr := (.mul (.add (.var 0) (.const (.p 1))) (.add (.const (.m 2)) (.mul (.const (.m 1)) (.mul (.const (.p 5)) (.var 0)))))
def g_s3 : PExpr := (.mul (.add (.mul (.const (.p 5)) (.var 1)) (.mul (.const (.m 1)) (.const (.p 2)))) (.add (.const (.p 1)) (.mul (.const (.m 1)) (.var 1))))
def g_s4 : PExpr := (.mul (.add (.mul (.const (.p 10)) (.var 2)) (.const (.p 11))) (.add (.const (.m 1)) (.mul (.const (.m 1)) (.mul (.const (.p 2)) (.var 2)))))
def g_s2_s3 : PExpr := .mul g_s2 g_s3
def g_s2_s4 : PExpr := .mul g_s2 g_s4
def g_s3_s4 : PExpr := .mul g_s3 g_s4

def b0 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 9572807340, .m 5382562024, .p 1601085047, .p 304384070, .p 5012351504, .m 6157894892, .p 3731264778, .m 4536433656],
    [.m 5382562024, .p 8565852536, .p 126578756, .p 2512139198, .m 5567774278, .p 5510985118, .m 4469207180, .p 3736488803],
    [.p 1601085047, .p 126578756, .p 4138492194, .m 2547609874, .p 2246467506, .m 3173188164, .m 2423107071, .p 1863098278],
    [.p 304384070, .p 2512139198, .m 2547609874, .p 6032243792, .m 3530944256, .p 3658286260, .p 1752377804, .m 2366267790],
    [.p 5012351504, .m 5567774278, .p 2246467506, .m 3530944256, .p 6280082312, .m 6154026134, .p 1577738286, .m 1440985616],
    [.m 6157894892, .p 5510985118, .m 3173188164, .p 3658286260, .m 6154026134, .p 7852990368, .m 1214604216, .p 1406431976],
    [.p 3731264778, .m 4469207180, .m 2423107071, .p 1752377804, .p 1577738286, .m 1214604216, .p 5666347754, .m 4584042170],
    [.m 4536433656, .p 3736488803, .p 1863098278, .m 2366267790, .m 1440985616, .p 1406431976, .m 4584042170, .p 5358490074]
  ]
  R := [
    [.p 6289419179, .p 0, .p 0, .p 0, .p 0, .p 0, .p 0, .p 0],
    [.m 3675685656, .p 4660610542, .p 0, .p 0, .p 0, .p 0, .p 0, .p 0],
    [.p 1093361361, .p 978949914, .p 3750040771, .p 0, .p 0, .p 0, .p 0, .p 0],
    [.p 207860152, .p 2478985140, .m 3625552486, .p 2239862712, .p 0, .p 0, .p 0, .p 0],
    [.p 3422873428, .m 2431441455, .p 2209662995, .m 820591674, .p 1493551474, .p 0, .p 0, .p 0],
    [.m 4205150972, .p 1762148472, .m 2868247454, .p 812095132, .m 501369970, .p 1498018768, .p 0, .p 0],
    [.p 2548034999, .m 2109020458, .m 2967557934, .p 654488215, .p 14156734, .p 119153531, .p 1609060256, .p 0],
    [.m 3097874961, .p 1000144211, .p 2775956984, .m 863482791, .p 2640468, .m 56187268, .m 544344292, .p 1452000920]
  ]
  mons := [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]

def b1 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 1462920974, .m 1432687738, .p 679350900, .m 789448124],
    [.m 1432687738, .p 1475043288, .m 682223610, .p 792808804],
    [.p 679350900, .m 682223610, .p 359918038, .m 375716328],
    [.m 789448124, .p 792808804, .m 375716328, .p 473491658]
  ]
  R := [
    [.p 2491040804, .p 0, .p 0, .p 0],
    [.m 2470191162, .p 394341037, .p 0, .p 0],
    [.p 1171313570, .m 93217953, .p 295394119, .p 0],
    [.m 1361139436, .p 108569175, .m 31306153, .p 300416098]
  ]
  mons := [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1]]

def b2 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 747611416, .m 101551142, .m 668599874, .p 340488714],
    [.m 101551142, .p 1092336112, .p 376732254, .m 695319232],
    [.m 668599874, .p 376732254, .p 740688928, .m 494681912],
    [.p 340488714, .m 695319232, .m 494681912, .p 600822326]
  ]
  R := [
    [.p 1770041229, .p 0, .p 0, .p 0],
    [.m 246411680, .p 2133754563, .p 0, .p 0],
    [.m 1622343336, .p 570959933, .p 381209849, .p 0],
    [.p 826188603, .m 1304175695, .m 104008307, .p 329107935]
  ]
  mons := [[0, 0, 0], [0, 0, 1], [1, 0, 0], [1, 0, 1]]

def b3 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 92907216, .m 12979078, .p 158197346, .m 58368990],
    [.m 12979078, .p 127067892, .p 2816910, .p 161639100],
    [.p 158197346, .p 2816910, .p 495593860, .m 97086178],
    [.m 58368990, .p 161639100, .m 97086178, .p 346752756]
  ]
  R := [
    [.p 566681927, .p 0, .p 0, .p 0],
    [.m 98370378, .p 676883048, .p 0, .p 0],
    [.p 1199001407, .p 192122936, .p 759038059, .p 0],
    [.m 442387328, .p 961343088, .m 93875381, .p 531683206]
  ]
  mons := [[0, 0, 0], [0, 1, 0], [1, 0, 0], [1, 1, 0]]

def b4 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 78246180, .m 22179030],
    [.m 22179030, .p 48003222]
  ]
  R := [
    [.p 508085916, .p 0],
    [.m 187484450, .p 305136632]
  ]
  mons := [[0, 0, 0], [0, 0, 1]]

def b5 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 68928638, .m 1722858],
    [.m 1722858, .p 36368828]
  ]
  R := [
    [.p 467054609, .p 0],
    [.m 15843155, .p 279366575]
  ]
  mons := [[0, 0, 0], [0, 1, 0]]

def b6 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 36277634, .p 598],
    [.p 598, .p 36279368]
  ]
  R := [
    [.p 279116509, .p 0],
    [.p 9202, .p 279129850]
  ]
  mons := [[0, 0, 0], [1, 0, 0]]

def bs : List (SOSBlock × PExpr) := [(b1, g_s2), (b2, g_s3), (b3, g_s4), (b4, g_s2_s3), (b5, g_s2_s4), (b6, g_s3_s4)]

lemma check_id : checkPutinarIdentity 3 3 576460752303423488 131072 F b0 bs = true := by
  decide +kernel

lemma check_b0 : b0.check = true := by decide +kernel
lemma check_b1 : b1.check = true := by decide +kernel
lemma check_b2 : b2.check = true := by decide +kernel
lemma check_b3 : b3.check = true := by decide +kernel
lemma check_b4 : b4.check = true := by decide +kernel
lemma check_b5 : b5.check = true := by decide +kernel
lemma check_b6 : b6.check = true := by decide +kernel

lemma check_blks : checkPutinarBlocks b0 bs = true := by
  simp only [checkPutinarBlocks, bs, List.all_cons, List.all_nil, Bool.and_true, check_b0, check_b1, check_b2, check_b3, check_b4, check_b5, check_b6]

theorem F_nonneg (x : Nat → ℝ) (hg : ∀ t ∈ bs, 0 ≤ t.2.eval x) : 0 ≤ F.eval x :=
  putinar_sound_fast (n := 3) (D := 3) (B := 576460752303423488) (S := 131072) check_id check_blks x hg

end SoundCIRIS.Cert.Cert8CamP5
