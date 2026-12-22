/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import SoundCIRIS.KroneckerMV

@[expose] public section

namespace SoundCIRIS.Cert.Cert1Shoulder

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
def F : PExpr := .add (.mul (.const (.m 1)) N_sh) (.mul (.const (.m 3300)) (.mul E_s2 (.mul E_s3 E_s4)))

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
    [.p 1222665246, .m 991832148, .m 5085678, .p 41383386, .p 688555352, .m 932392226, .p 644552904, .m 724353440],
    [.m 991832148, .p 1127425596, .p 2716708, .p 207211522, .m 869635034, .p 849448093, .m 648733570, .p 580862882],
    [.m 5085678, .p 2716708, .p 93453614, .m 136535098, .p 75973634, .m 123053826, .m 151074390, .p 142285668],
    [.p 41383386, .p 207211522, .m 136535098, .p 388119188, .m 326590398, .p 226240450, .p 149647234, .m 238305198],
    [.p 688555352, .m 869635034, .p 75973634, .m 326590398, .p 759042050, .m 723267348, .p 357976247, .m 282110674],
    [.m 932392226, .p 849448093, .m 123053826, .p 226240450, .m 723267348, .p 918071006, .m 320671604, .p 357094606],
    [.p 644552904, .m 648733570, .m 151074390, .p 149647234, .p 357976247, .m 320671604, .p 636661544, .m 608160014],
    [.m 724353440, .p 580862882, .p 142285668, .m 238305198, .m 282110674, .p 357094606, .m 608160014, .p 646701464]
  ]
  R := [
    [.p 2290301563, .p 0, .p 0, .p 0, .p 0, .p 0, .p 0, .p 0],
    [.m 1859967573, .p 1173435425, .p 0, .p 0, .p 0, .p 0, .p 0, .p 0],
    [.m 9537094, .m 5173283, .p 628837420, .p 0, .p 0, .p 0, .p 0, .p 0],
    [.p 77605627, .p 881438074, .m 924108047, .p 155569373, .p 0, .p 0, .p 0, .p 0],
    [.p 1291237262, .m 1136316978, .p 529135870, .m 79261058, .p 97251026, .p 0, .p 0, .p 0],
    [.m 1748500801, .p 337638510, .m 864199644, .p 71785028, .m 21049246, .p 116477247, .p 0, .p 0],
    [.p 1208720148, .m 458575885, .m 1017280793, .p 83919911, .p 6123898, .p 51323184, .p 112889069, .p 0],
    [.m 1358368865, .m 27044487, .p 950989034, .m 99256710, .p 5343526, .m 27354068, .m 47992577, .p 92337103]
  ]
  mons := [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]

def b1 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 299443532, .m 282858956, .p 127725422, .m 147687340],
    [.m 282858956, .p 267450094, .m 120706230, .p 139571430],
    [.p 127725422, .m 120706230, .p 54641530, .m 63023930],
    [.m 147687340, .p 139571430, .m 63023930, .p 73015176]
  ]
  R := [
    [.p 1133934921, .p 0, .p 0, .p 0],
    [.m 1071375388, .p 23503464, .p 0, .p 0],
    [.p 483781300, .m 5017646, .p 17952395, .p 0],
    [.m 559390388, .p 5855875, .m 1878646, .p 18724144]
  ]
  mons := [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1]]

def b2 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 54399980, .m 63054078, .m 84774840, .p 60846576],
    [.m 63054078, .p 81374020, .p 96047908, .m 68711396],
    [.m 84774840, .p 96047908, .p 133335838, .m 95673540],
    [.p 60846576, .m 68711396, .m 95673540, .p 68862300]
  ]
  R := [
    [.p 483067506, .p 0, .p 0, .p 0],
    [.m 560615647, .p 186860727, .p 0, .p 0],
    [.m 753735576, .m 53694185, .p 37158578, .p 0],
    [.p 540988683, .p 43741251, .m 21627792, .p 20483990]
  ]
  mons := [[0, 0, 0], [0, 0, 1], [1, 0, 0], [1, 0, 1]]

def b3 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 8719682, .p 2515098, .p 22049926, .p 8506532],
    [.p 2515098, .p 25168650, .p 30974516, .p 4682522],
    [.p 22049926, .p 30974516, .p 84757070, .p 15900480],
    [.p 8506532, .p 4682522, .p 15900480, .p 29266930]
  ]
  R := [
    [.p 192767754, .p 0, .p 0, .p 0],
    [.p 56037711, .p 323522737, .p 0, .p 0],
    [.p 491283989, .p 326110319, .p 126608070, .p 0],
    [.p 189530023, .p 29334724, .m 271604964, .p 121892382]
  ]
  mons := [[0, 0, 0], [0, 1, 0], [1, 0, 0], [1, 1, 0]]

def b4 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 2519496, .p 1049432],
    [.p 1049432, .p 598364]
  ]
  R := [
    [.p 102608676, .p 0],
    [.p 43926852, .p 18648669]
  ]
  mons := [[0, 0, 0], [0, 0, 1]]

def b5 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 7369600, .p 3070734],
    [.p 3070734, .p 1439266]
  ]
  R := [
    [.p 177089418, .p 0],
    [.p 74474818, .p 18535723]
  ]
  mons := [[0, 0, 0], [0, 1, 0]]

def b6 : SOSBlock where
  S2 := 4294967296
  DEN := 1
  W := [
    [.p 2150540, .p 20530],
    [.p 20530, .p 136096]
  ]
  R := [
    [.p 94576341, .p 0],
    [.p 932323, .p 17083442]
  ]
  mons := [[0, 0, 0], [1, 0, 0]]

def bs : List (SOSBlock × PExpr) := [(b1, g_s2), (b2, g_s3), (b3, g_s4), (b4, g_s2_s3), (b5, g_s2_s4), (b6, g_s3_s4)]

lemma check_id : checkPutinarIdentity 3 3 72057594037927936 131072 F b0 bs = true := by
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
  putinar_sound_fast (n := 3) (D := 3) (B := 72057594037927936) (S := 131072) check_id check_blks x hg

end SoundCIRIS.Cert.Cert1Shoulder
