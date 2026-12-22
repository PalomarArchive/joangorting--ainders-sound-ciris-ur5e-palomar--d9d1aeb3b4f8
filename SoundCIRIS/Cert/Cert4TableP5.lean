/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import SoundCIRIS.KroneckerMV

@[expose] public section

namespace SoundCIRIS.Cert.Cert4TableP5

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
def F : PExpr := .add N_z5 (.mul (.const (.m 1500)) (.mul E_s2 (.mul E_s3 E_s4)))

def g_s2 : PExpr := (.mul (.add (.var 0) (.const (.p 1))) (.add (.const (.m 2)) (.mul (.const (.m 1)) (.mul (.const (.p 5)) (.var 0)))))
def g_s3 : PExpr := (.mul (.add (.mul (.const (.p 5)) (.var 1)) (.mul (.const (.m 1)) (.const (.p 2)))) (.add (.const (.p 1)) (.mul (.const (.m 1)) (.var 1))))
def g_s4 : PExpr := (.mul (.add (.mul (.const (.p 10)) (.var 2)) (.const (.p 11))) (.add (.const (.m 1)) (.mul (.const (.m 1)) (.mul (.const (.p 2)) (.var 2)))))
def g_s2_s3 : PExpr := .mul g_s2 g_s3
def g_s2_s4 : PExpr := .mul g_s2 g_s4
def g_s3_s4 : PExpr := .mul g_s3 g_s4
def g_coup : PExpr := (.add (.add (.const (.p 3)) (.mul (.const (.m 1)) (.mul (.const (.p 10)) (.var 0)))) (.mul (.const (.m 1)) (.mul (.const (.p 10)) (.var 1))))

def b0 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 329633942, .m 109192452, .p 147755300, .p 67361680, .p 625954348, .m 399065852, .p 172774883, .m 224813010],
    [.m 109192452, .p 350427990, .p 19566776, .p 129746198, .m 530696320, .p 225553203, .m 148037334, .m 69549729],
    [.p 147755300, .p 19566776, .p 157354908, .p 84386244, .p 248361604, .m 193139924, .p 68072340, .m 169475408],
    [.p 67361680, .p 129746198, .p 84386244, .p 167180368, .m 21708740, .m 55860564, .m 6953298, .m 152979015],
    [.p 625954348, .m 530696320, .p 248361604, .m 21708740, .p 1791452738, .m 981703324, .p 481295447, .m 333464000],
    [.m 399065852, .p 225553203, .m 193139924, .m 55860564, .m 981703324, .p 649855270, .m 271382344, .p 283269007],
    [.p 172774883, .m 148037334, .p 68072340, .m 6953298, .p 481295447, .m 271382344, .p 187372564, .m 91067182],
    [.m 224813010, .m 69549729, .m 169475408, .m 152979015, .m 333464000, .p 283269007, .m 91067182, .p 336825634]
  ]
  R := [
    [.p 1140054280, .p 0, .p 0, .p 0, .p 0, .p 0, .p 0, .p 0],
    [.m 411364633, .p 1104451292, .p 0, .p 0, .p 0, .p 0, .p 0, .p 0],
    [.p 556643830, .p 283418789, .p 411840237, .p 0, .p 0, .p 0, .p 0, .p 0],
    [.p 253774068, .p 599075177, .p 124769808, .p 403894941, .p 0, .p 0, .p 0, .p 0],
    [.p 2358180220, .m 1185431542, .p 218560646, .m 21764262, .p 750788486, .p 0, .p 0, .p 0],
    [.m 1503415068, .p 317163686, .m 200449289, .m 57902210, .m 336358420, .p 396918948, .p 0, .p 0],
    [.p 650901001, .m 333249514, .p 59483313, .m 6997345, .p 165171485, .m 35861803, .p 349046598, .p 0],
    [.m 846946099, .m 585917629, .m 219463619, .m 157753320, .m 113211576, .p 95601707, .m 2953553, .p 418304935]
  ]
  mons := [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]

def b1 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 303986490, .m 196481564, .p 45757334, .m 12823246],
    [.m 196481564, .p 130850466, .m 29923922, .p 8216028],
    [.p 45757334, .m 29923922, .p 10246368, .m 905102],
    [.m 12823246, .p 8216028, .m 905102, .p 5079436]
  ]
  R := [
    [.p 1140090760, .p 0, .p 0, .p 0],
    [.m 740188344, .p 91184399, .p 0, .p 0],
    [.p 172377726, .m 10202211, .p 91567227, .p 0],
    [.m 48307928, .m 5147740, .p 47913529, .p 106560112]
  ]
  mons := [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1]]

def b2 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 29253906, .p 37724236, .p 25238116, .m 31418146],
    [.p 37724236, .p 93955452, .m 8280404, .m 37122228],
    [.p 25238116, .m 8280404, .p 78427596, .m 38669898],
    [.m 31418146, .m 37122228, .m 38669898, .p 41386212]
  ]
  R := [
    [.p 346182420, .p 0, .p 0, .p 0],
    [.p 468031738, .p 422705079, .p 0, .p 0],
    [.p 313120703, .m 430831093, .p 217673270, .p 0],
    [.m 389794229, .p 54405108, .m 94609191, .p 89998720]
  ]
  mons := [[0, 0, 0], [0, 0, 1], [1, 0, 0], [1, 0, 1]]

def b3 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 34756358, .m 22433648, .p 2524118, .p 6370478],
    [.m 22433648, .p 24875936, .m 4951580, .p 5093522],
    [.p 2524118, .m 4951580, .p 25906786, .m 25221418],
    [.p 6370478, .p 5093522, .m 25221418, .p 38677828]
  ]
  R := [
    [.p 378781240, .p 0, .p 0, .p 0],
    [.m 254373169, .p 190613298, .p 0, .p 0],
    [.p 28620753, .m 73376426, .p 315060880, .p 0],
    [.p 72234292, .p 211165625, .m 301205235, .p 140657406]
  ]
  mons := [[0, 0, 0], [0, 1, 0], [1, 0, 0], [1, 1, 0]]

def b4 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 6959674, .m 2393658],
    [.m 2393658, .p 4050934]
  ]
  R := [
    [.p 155189603, .p 0],
    [.m 66245951, .p 84866624]
  ]
  mons := [[0, 0, 0], [0, 0, 1]]

def b5 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 2736718, .p 29380],
    [.p 29380, .p 2727754]
  ]
  R := [
    [.p 77139518, .p 0],
    [.p 1635817, .p 76872161]
  ]
  mons := [[0, 0, 0], [0, 1, 0]]

def b6 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 5463602, .m 2178094],
    [.m 2178094, .p 4420732]
  ]
  R := [
    [.p 132899811, .p 0],
    [.m 70390187, .p 90711018]
  ]
  mons := [[0, 0, 0], [1, 0, 0]]

def b7 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 132208756, .p 31647972],
    [.p 31647972, .p 199052418]
  ]
  R := [
    [.p 557663453, .p 0],
    [.p 243743792, .p 733940619]
  ]
  mons := [[0, 0, 0], [0, 0, 1]]

def bs : List (SOSBlock × PExpr) := [(b1, g_s2), (b2, g_s3), (b3, g_s4), (b4, g_s2_s3), (b5, g_s2_s4), (b6, g_s3_s4), (b7, g_coup)]

lemma check_id : checkPutinarIdentity 3 3 36028797018963968 131072 F b0 bs = true := by
  decide +kernel

lemma check_b0 : b0.check = true := by decide +kernel
lemma check_b1 : b1.check = true := by decide +kernel
lemma check_b2 : b2.check = true := by decide +kernel
lemma check_b3 : b3.check = true := by decide +kernel
lemma check_b4 : b4.check = true := by decide +kernel
lemma check_b5 : b5.check = true := by decide +kernel
lemma check_b6 : b6.check = true := by decide +kernel
lemma check_b7 : b7.check = true := by decide +kernel

lemma check_blks : checkPutinarBlocks b0 bs = true := by
  simp only [checkPutinarBlocks, bs, List.all_cons, List.all_nil, Bool.and_true, check_b0, check_b1, check_b2, check_b3, check_b4, check_b5, check_b6, check_b7]

theorem F_nonneg (x : Nat → ℝ) (hg : ∀ t ∈ bs, 0 ≤ t.2.eval x) : 0 ≤ F.eval x :=
  putinar_sound_fast (n := 3) (D := 3) (B := 36028797018963968) (S := 131072) check_id check_blks x hg

end SoundCIRIS.Cert.Cert4TableP5
