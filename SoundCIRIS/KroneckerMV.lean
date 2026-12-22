/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import SoundCIRIS.CholeskyNat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Multivariate Kronecker substitution over exact `Nat` arithmetic

Two integer polynomial expressions `p q : PExpr` in the variables `x 0, …, x (n - 1)`, of degree
`< D` in each variable and with `p.l1 + q.l1 < B`, are equal as real functions as soon as they
agree at the single point `x i = B ^ (D ^ i)` (`kronecker_mv`). The point evaluation
`PExpr.evalSNat` uses only `Nat` arithmetic on sign-magnitude numbers.

The equality test `snatEq` and its real soundness lemma `snatEq_sound` already exist in
`SoundCIRIS.CholeskyNat` and are reused; the integer version `snatEq_sound_int` is added here.

The last part connects this with `choleskyNat_psd_of_checks` to check Putinar certificates.
-/

@[expose] public section

namespace SoundCIRIS

open scoped BigOperators

/-! ### Signed `Nat` arithmetic -/

/-- Pure `Nat` signed addition. -/
def snatAdd : SNat → SNat → SNat
  | .p a, .p b => .p (Nat.add a b)
  | .m a, .m b => .m (Nat.add a b)
  | .p a, .m b => if Nat.ble b a then .p (Nat.sub a b) else .m (Nat.sub b a)
  | .m a, .p b => if Nat.ble a b then .p (Nat.sub b a) else .m (Nat.sub a b)

/-- Pure `Nat` signed multiplication. -/
def snatMul : SNat → SNat → SNat
  | .p a, .p b => .p (Nat.mul a b)
  | .m a, .m b => .p (Nat.mul a b)
  | .p a, .m b => .m (Nat.mul a b)
  | .m a, .p b => .m (Nat.mul a b)

lemma snatAdd_toInt (x y : SNat) : (snatAdd x y).toInt = x.toInt + y.toInt := by
  cases x <;> cases y <;> simp only [snatAdd, Nat.ble_eq, Nat.add_eq, Nat.sub_eq]
  · simp only [SNat.toInt]; omega
  · split_ifs <;> simp only [SNat.toInt] <;> omega
  · split_ifs <;> simp only [SNat.toInt] <;> omega
  · simp only [SNat.toInt]; omega

lemma snatMul_toInt (x y : SNat) : (snatMul x y).toInt = x.toInt * y.toInt := by
  cases x <;> cases y <;> simp [snatMul, SNat.toInt]

lemma snatAdd_toReal (x y : SNat) : (snatAdd x y).toReal = x.toReal + y.toReal := by
  simp only [SNat.toReal_eq_intCast, snatAdd_toInt, Int.cast_add]

lemma snatMul_toReal (x y : SNat) : (snatMul x y).toReal = x.toReal * y.toReal := by
  simp only [SNat.toReal_eq_intCast, snatMul_toInt, Int.cast_mul]

lemma snatEq_sound_int {x y : SNat} (h : snatEq x y = true) : x.toInt = y.toInt := by
  have hr := snatEq_sound h
  rw [SNat.toReal_eq_intCast, SNat.toReal_eq_intCast] at hr
  exact_mod_cast hr

/-- Absolute value of a signed natural number. -/
def SNat.mag : SNat → Nat
  | .p a => a
  | .m a => a

lemma SNat.natAbs_toInt (z : SNat) : z.toInt.natAbs = z.mag := by
  cases z <;> simp [SNat.toInt, SNat.mag]

/-! ### Polynomial expressions -/

/-- Integer polynomial expressions in variables indexed by `Nat`. -/
inductive PExpr
  | const (z : SNat)
  | var (i : Nat)
  | add (a b : PExpr)
  | mul (a b : PExpr)

/-- Real evaluation. -/
def PExpr.eval (x : Nat → ℝ) : PExpr → ℝ
  | .const z => z.toReal
  | .var i => x i
  | .add a b => PExpr.eval x a + PExpr.eval x b
  | .mul a b => PExpr.eval x a * PExpr.eval x b

/-- Exact evaluation at a natural-number point, in pure `Nat` arithmetic. -/
def PExpr.evalSNat (x : Nat → Nat) : PExpr → SNat
  | .const z => z
  | .var i => .p (x i)
  | .add a b => snatAdd (PExpr.evalSNat x a) (PExpr.evalSNat x b)
  | .mul a b => snatMul (PExpr.evalSNat x a) (PExpr.evalSNat x b)

/-- All variables have index `< n`. -/
def PExpr.varsLt (n : Nat) : PExpr → Bool
  | .const _ => true
  | .var i => Nat.ble (Nat.add i 1) n
  | .add a b => PExpr.varsLt n a && PExpr.varsLt n b
  | .mul a b => PExpr.varsLt n a && PExpr.varsLt n b

/-- Upper bound for the degree in variable `i`. -/
def PExpr.deg (i : Nat) : PExpr → Nat
  | .const _ => 0
  | .var j => if Nat.beq i j then 1 else 0
  | .add a b =>
    if Nat.ble (PExpr.deg i a) (PExpr.deg i b) then PExpr.deg i b else PExpr.deg i a
  | .mul a b => Nat.add (PExpr.deg i a) (PExpr.deg i b)

/-- Upper bound for the sum of the absolute values of the coefficients. -/
def PExpr.l1 : PExpr → Nat
  | .const z => z.mag
  | .var _ => 1
  | .add a b => Nat.add (PExpr.l1 a) (PExpr.l1 b)
  | .mul a b => Nat.mul (PExpr.l1 a) (PExpr.l1 b)

lemma PExpr.evalSNat_toReal (x : Nat → Nat) (p : PExpr) :
    (p.evalSNat x).toReal = p.eval (fun i => (x i : ℝ)) := by
  induction p with
  | const z => rfl
  | var i => rfl
  | add a b iha ihb => simp only [PExpr.evalSNat, PExpr.eval, snatAdd_toReal, iha, ihb]
  | mul a b iha ihb => simp only [PExpr.evalSNat, PExpr.eval, snatMul_toReal, iha, ihb]

lemma PExpr.deg_add_left (i : Nat) (a b : PExpr) : a.deg i ≤ (PExpr.add a b).deg i := by
  simp only [PExpr.deg, Nat.ble_eq]
  split_ifs <;> omega

lemma PExpr.deg_add_right (i : Nat) (a b : PExpr) : b.deg i ≤ (PExpr.add a b).deg i := by
  simp only [PExpr.deg, Nat.ble_eq]
  split_ifs <;> omega

/-! ### Expansion into a list of terms (proof device only) -/

/-- Value of a list of terms `(coefficient, exponents)` in the first `n` variables. -/
def termsEval (n : Nat) (x : Nat → ℝ) (L : List (ℤ × (Nat → Nat))) : ℝ :=
  (L.map fun t => (t.1 : ℝ) * ∏ i : Fin n, x i.val ^ t.2 i.val).sum

/-- Sum of the absolute values of the coefficients of a list of terms. -/
def termsL1 (L : List (ℤ × (Nat → Nat))) : Nat :=
  (L.map fun t => t.1.natAbs).sum

/-- Product of one term with a list of terms. -/
def termMul (s : ℤ × (Nat → Nat)) (L : List (ℤ × (Nat → Nat))) : List (ℤ × (Nat → Nat)) :=
  L.map fun t => (s.1 * t.1, fun i => s.2 i + t.2 i)

/-- Product of two lists of terms. -/
def termsMul : List (ℤ × (Nat → Nat)) → List (ℤ × (Nat → Nat)) → List (ℤ × (Nat → Nat))
  | [], _ => []
  | s :: K, L => termMul s L ++ termsMul K L

lemma termsEval_append (n : Nat) (x : Nat → ℝ) (K L : List (ℤ × (Nat → Nat))) :
    termsEval n x (K ++ L) = termsEval n x K + termsEval n x L := by
  simp only [termsEval, List.map_append, List.sum_append]

lemma termsL1_append (K L : List (ℤ × (Nat → Nat))) :
    termsL1 (K ++ L) = termsL1 K + termsL1 L := by
  simp only [termsL1, List.map_append, List.sum_append]

lemma termMul_eval (n : Nat) (x : Nat → ℝ) (s : ℤ × (Nat → Nat))
    (L : List (ℤ × (Nat → Nat))) :
    termsEval n x (termMul s L) =
      ((s.1 : ℝ) * ∏ i : Fin n, x i.val ^ s.2 i.val) * termsEval n x L := by
  induction L with
  | nil => simp [termMul, termsEval]
  | cons t L ih =>
    simp only [termMul, termsEval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [pow_add, Finset.prod_mul_distrib, Int.cast_mul]
    ring

lemma termMul_l1 (s : ℤ × (Nat → Nat)) (L : List (ℤ × (Nat → Nat))) :
    termsL1 (termMul s L) = s.1.natAbs * termsL1 L := by
  induction L with
  | nil => simp [termMul, termsL1]
  | cons t L ih =>
    simp only [termMul, termsL1, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Int.natAbs_mul, Nat.mul_add]

lemma termsMul_eval (n : Nat) (x : Nat → ℝ) (K L : List (ℤ × (Nat → Nat))) :
    termsEval n x (termsMul K L) = termsEval n x K * termsEval n x L := by
  induction K with
  | nil => simp [termsMul, termsEval]
  | cons s K ih =>
    rw [termsMul, termsEval_append, termMul_eval, ih]
    simp only [termsEval, List.map_cons, List.sum_cons]
    ring

lemma termsMul_l1 (K L : List (ℤ × (Nat → Nat))) :
    termsL1 (termsMul K L) = termsL1 K * termsL1 L := by
  induction K with
  | nil => simp [termsMul, termsL1]
  | cons s K ih =>
    rw [termsMul, termsL1_append, termMul_l1, ih]
    simp only [termsL1, List.map_cons, List.sum_cons]
    ring

lemma mem_termsMul {K L : List (ℤ × (Nat → Nat))} {t : ℤ × (Nat → Nat)}
    (ht : t ∈ termsMul K L) :
    ∃ a ∈ K, ∃ b ∈ L, ∀ i, t.2 i = a.2 i + b.2 i := by
  induction K with
  | nil => simp [termsMul] at ht
  | cons s K ih =>
    rw [termsMul, List.mem_append] at ht
    rcases ht with ht | ht
    · rw [termMul, List.mem_map] at ht
      obtain ⟨b, hb, rfl⟩ := ht
      exact ⟨s, List.mem_cons_self, b, hb, fun _ => rfl⟩
    · obtain ⟨a, ha, b, hb, h⟩ := ih ht
      exact ⟨a, List.mem_cons_of_mem _ ha, b, hb, h⟩

/-- Full expansion of a polynomial expression. -/
def PExpr.terms : PExpr → List (ℤ × (Nat → Nat))
  | .const z => [(z.toInt, fun _ => 0)]
  | .var i => [(1, fun j => if j = i then 1 else 0)]
  | .add a b => PExpr.terms a ++ PExpr.terms b
  | .mul a b => termsMul (PExpr.terms a) (PExpr.terms b)

lemma PExpr.terms_eval {n : Nat} (x : Nat → ℝ) (p : PExpr) (h : p.varsLt n = true) :
    termsEval n x p.terms = p.eval x := by
  induction p with
  | const z => simp [PExpr.terms, termsEval, PExpr.eval, SNat.toReal_eq_intCast]
  | var i =>
    have hi : i < n := by
      simp only [PExpr.varsLt, Nat.ble_eq, Nat.add_eq] at h
      omega
    have hprod : (∏ j : Fin n, x j.val ^ (if j.val = i then 1 else 0 : Nat)) = x i := by
      rw [Finset.prod_eq_single (⟨i, hi⟩ : Fin n)]
      · simp
      · intro j _ hj
        have hne : j.val ≠ i := fun hji => hj (Fin.ext hji)
        simp [hne]
      · intro hni
        exact absurd (Finset.mem_univ _) hni
    simp only [PExpr.terms, termsEval, PExpr.eval, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Int.cast_one, one_mul, add_zero]
    exact hprod
  | add a b iha ihb =>
    simp only [PExpr.varsLt, Bool.and_eq_true] at h
    simp only [PExpr.terms, PExpr.eval, termsEval_append, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    simp only [PExpr.varsLt, Bool.and_eq_true] at h
    simp only [PExpr.terms, PExpr.eval, termsMul_eval, iha h.1, ihb h.2]

lemma PExpr.terms_l1 (p : PExpr) : termsL1 p.terms = p.l1 := by
  induction p with
  | const z => simp [PExpr.terms, termsL1, PExpr.l1, SNat.natAbs_toInt]
  | var i => simp [PExpr.terms, termsL1, PExpr.l1]
  | add a b iha ihb => simp only [PExpr.terms, termsL1_append, iha, ihb, PExpr.l1, Nat.add_eq]
  | mul a b iha ihb => simp only [PExpr.terms, termsMul_l1, iha, ihb, PExpr.l1, Nat.mul_eq]

lemma PExpr.terms_deg (p : PExpr) : ∀ t ∈ p.terms, ∀ i, t.2 i ≤ p.deg i := by
  induction p with
  | const z =>
    intro t ht i
    simp only [PExpr.terms, List.mem_singleton] at ht
    subst ht
    exact Nat.zero_le _
  | var j =>
    intro t ht i
    simp only [PExpr.terms, List.mem_singleton] at ht
    subst ht
    simp [PExpr.deg]
  | add a b iha ihb =>
    intro t ht i
    rw [PExpr.terms, List.mem_append] at ht
    rcases ht with ht | ht
    · exact le_trans (iha t ht i) (PExpr.deg_add_left i a b)
    · exact le_trans (ihb t ht i) (PExpr.deg_add_right i a b)
  | mul a b iha ihb =>
    intro t ht i
    rw [PExpr.terms] at ht
    obtain ⟨u, hu, v, hv, h⟩ := mem_termsMul ht
    rw [h i]
    exact Nat.add_le_add (iha u hu i) (ihb v hv i)

/-! ### Base-`D` encoding of exponent vectors -/

/-- The monomial whose exponents are the `n` base-`D` digits of `k`. -/
def monEval (n D : Nat) (x : Nat → ℝ) (k : Nat) : ℝ :=
  ∏ i : Fin n, x i.val ^ ((k / D ^ i.val) % D)

lemma exists_code {n D : Nat} (e : Nat → Nat) (he : ∀ i < n, e i < D) :
    ∃ k < D ^ n, ∀ i < n, (k / D ^ i) % D = e i := by
  let f : Fin n → Fin D := fun i => ⟨e i.val, he i.val i.isLt⟩
  refine ⟨(finFunctionFinEquiv f).val, (finFunctionFinEquiv f).isLt, fun i hi => ?_⟩
  have h := congrFun (finFunctionFinEquiv.symm_apply_apply f) ⟨i, hi⟩
  exact congrArg Fin.val h

lemma sum_digits {n D k : Nat} (hk : k < D ^ n) :
    ∑ i : Fin n, (k / D ^ i.val) % D * D ^ i.val = k := by
  have h := congrArg Fin.val
    ((finFunctionFinEquiv (m := D) (n := n)).apply_symm_apply ⟨k, hk⟩)
  rw [finFunctionFinEquiv_apply] at h
  exact h

/-- At the Kronecker point, the `k`-th monomial takes the value `B ^ k`. -/
lemma monEval_kronecker {n D k : Nat} (B : Nat) (hk : k < D ^ n) :
    monEval n D (fun i => ((B ^ (D ^ i) : Nat) : ℝ)) k = (B : ℝ) ^ k := by
  unfold monEval
  calc ∏ i : Fin n, ((B ^ (D ^ i.val) : Nat) : ℝ) ^ ((k / D ^ i.val) % D)
      = ∏ i : Fin n, (B : ℝ) ^ ((k / D ^ i.val) % D * D ^ i.val) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Nat.cast_pow, ← pow_mul, Nat.mul_comm]
    _ = (B : ℝ) ^ k := by rw [Finset.prod_pow_eq_pow_sum, sum_digits hk]

lemma terms_encode {n D : Nat} (L : List (ℤ × (Nat → Nat)))
    (hL : ∀ t ∈ L, ∀ i < n, t.2 i < D) :
    ∃ c : Nat → ℤ, (∑ k ∈ Finset.range (D ^ n), (c k).natAbs) ≤ termsL1 L ∧
      ∀ x : Nat → ℝ,
        termsEval n x L = ∑ k ∈ Finset.range (D ^ n), (c k : ℝ) * monEval n D x k := by
  induction L with
  | nil => exact ⟨fun _ => 0, by simp, fun x => by simp [termsEval]⟩
  | cons t L ih =>
    obtain ⟨c, hc, hev⟩ := ih fun s hs => hL s (List.mem_cons_of_mem _ hs)
    obtain ⟨k₀, hk₀, hdig⟩ := exists_code t.2 (hL t List.mem_cons_self)
    have hmem : k₀ ∈ Finset.range (D ^ n) := Finset.mem_range.mpr hk₀
    refine ⟨fun k => (if k = k₀ then t.1 else 0) + c k, ?_, fun x => ?_⟩
    · calc ∑ k ∈ Finset.range (D ^ n), ((if k = k₀ then t.1 else 0) + c k).natAbs
          ≤ ∑ k ∈ Finset.range (D ^ n),
              ((if k = k₀ then t.1.natAbs else 0) + (c k).natAbs) := by
            refine Finset.sum_le_sum fun k _ => ?_
            refine le_trans (Int.natAbs_add_le _ _) (le_of_eq ?_)
            split_ifs <;> simp
        _ = t.1.natAbs + ∑ k ∈ Finset.range (D ^ n), (c k).natAbs := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq_of_mem' _ _ _ hmem]
        _ ≤ termsL1 (t :: L) := by
            simp only [termsL1, List.map_cons, List.sum_cons] at hc ⊢
            exact Nat.add_le_add_left hc _
    · have hmon : monEval n D x k₀ = ∏ i : Fin n, x i.val ^ t.2 i.val := by
        unfold monEval
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hdig i.val i.isLt]
      have hsplit : termsEval n x (t :: L) =
          (t.1 : ℝ) * (∏ i : Fin n, x i.val ^ t.2 i.val) + termsEval n x L := by
        simp only [termsEval, List.map_cons, List.sum_cons]
      rw [hsplit, hev x, ← hmon]
      simp only [Int.cast_add, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro k _ hk
        simp [hk]
      · intro h
        exact absurd hmem h

/-- Every expression with variables `< n` and degrees `< D` is an integer combination of the
monomials `monEval n D x k`, `k < D ^ n`, with coefficient `ℓ¹` norm at most `p.l1`. -/
lemma PExpr.encode {n D : Nat} (p : PExpr) (hv : p.varsLt n = true)
    (hd : ∀ i < n, p.deg i < D) :
    ∃ c : Nat → ℤ, (∑ k ∈ Finset.range (D ^ n), (c k).natAbs) ≤ p.l1 ∧
      ∀ x : Nat → ℝ, p.eval x = ∑ k ∈ Finset.range (D ^ n), (c k : ℝ) * monEval n D x k := by
  obtain ⟨c, hc, hev⟩ := terms_encode (n := n) (D := D) p.terms
    fun t ht i hi => lt_of_le_of_lt (PExpr.terms_deg p t ht i) (hd i hi)
  exact ⟨c, le_trans hc (le_of_eq (PExpr.terms_l1 p)),
    fun x => (PExpr.terms_eval x p hv).symm.trans (hev x)⟩

/-! ### Uniqueness of signed base-`B` expansions -/

/-- If `∑ i < N, c i * B ^ i = 0` with `|c i| < B` for all `i < N`, then every `c i` is `0`. -/
lemma int_base_unique : ∀ (N B : Nat) (c : Nat → ℤ),
    (∀ i < N, (c i).natAbs < B) →
    (∑ i ∈ Finset.range N, c i * (B : ℤ) ^ i) = 0 →
    ∀ i < N, c i = 0
  | 0, _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | N + 1, B, c, hbd, hsum, i, hi => by
    have h0 : (c 0).natAbs < B := hbd 0 (Nat.succ_pos N)
    have hfactor : (∑ k ∈ Finset.range N, c (k + 1) * (B : ℤ) ^ (k + 1)) =
        (B : ℤ) * ∑ k ∈ Finset.range N, c (k + 1) * (B : ℤ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ']
      ring
    rw [Finset.sum_range_succ', hfactor, pow_zero, mul_one] at hsum
    have hdvd : (B : ℤ) ∣ c 0 := by
      refine ⟨-(∑ k ∈ Finset.range N, c (k + 1) * (B : ℤ) ^ k), ?_⟩
      linarith
    have hc0 : c 0 = 0 :=
      Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.mp hdvd) h0)
    have hBne : (B : ℤ) ≠ 0 := by omega
    rw [hc0, add_zero] at hsum
    have htail : (∑ k ∈ Finset.range N, c (k + 1) * (B : ℤ) ^ k) = 0 :=
      (mul_eq_zero.mp hsum).resolve_left hBne
    cases i with
    | zero => exact hc0
    | succ j =>
      exact int_base_unique N B (fun k => c (k + 1))
        (fun k hk => hbd (k + 1) (Nat.succ_lt_succ hk)) htail j (Nat.lt_of_succ_lt_succ hi)

/-! ### Multivariate Kronecker substitution -/

/-- Two expressions which agree at the Kronecker point `x i = B ^ (D ^ i)` agree everywhere. -/
theorem kronecker_mv {n D B : Nat} {p q : PExpr} (hD : 0 < D)
    (hvars : p.varsLt n = true ∧ q.varsLt n = true)
    (hdeg : ∀ i < n, p.deg i < D ∧ q.deg i < D)
    (hB : p.l1 + q.l1 < B)
    (heq : snatEq (p.evalSNat (fun i => B ^ (D ^ i))) (q.evalSNat (fun i => B ^ (D ^ i))) = true) :
    ∀ x : Nat → ℝ, p.eval x = q.eval x := by
  have _ := hD
  obtain ⟨c, hc, hp⟩ := PExpr.encode p hvars.1 fun i hi => (hdeg i hi).1
  obtain ⟨d, hd, hq⟩ := PExpr.encode q hvars.2 fun i hi => (hdeg i hi).2
  have hpt := snatEq_sound heq
  rw [PExpr.evalSNat_toReal, PExpr.evalSNat_toReal, hp, hq] at hpt
  have hdiff := sub_eq_zero.mpr hpt
  rw [← Finset.sum_sub_distrib] at hdiff
  have hsumR : ∑ k ∈ Finset.range (D ^ n), ((c k : ℝ) - (d k : ℝ)) * (B : ℝ) ^ k = 0 := by
    refine Eq.trans ?_ hdiff
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [monEval_kronecker B (Finset.mem_range.mp hk)]
    ring
  have hcast :
      ((∑ k ∈ Finset.range (D ^ n), (c k - d k) * (B : ℤ) ^ k : ℤ) : ℝ) = 0 := by
    push_cast
    exact hsumR
  have hsumZ : ∑ k ∈ Finset.range (D ^ n), (c k - d k) * (B : ℤ) ^ k = 0 :=
    Int.cast_eq_zero.mp hcast
  have hbd : ∀ k < D ^ n, (c k - d k).natAbs < B := by
    intro k hk
    have h1 : (c k).natAbs ≤ ∑ j ∈ Finset.range (D ^ n), (c j).natAbs :=
      Finset.single_le_sum (f := fun j => (c j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hk)
    have h2 : (d k).natAbs ≤ ∑ j ∈ Finset.range (D ^ n), (d j).natAbs :=
      Finset.single_le_sum (f := fun j => (d j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hk)
    have h3 := Int.natAbs_sub_le (c k) (d k)
    exact lt_of_le_of_lt
      (le_trans h3 (Nat.add_le_add (le_trans h1 hc) (le_trans h2 hd))) hB
  have hzero := int_base_unique (D ^ n) B (fun k => c k - d k) hbd hsumZ
  intro x
  rw [hp, hq]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : c k = d k := sub_eq_zero.mp (hzero k (Finset.mem_range.mp hk))
  rw [hk0]

/-! ### Monomials and quadratic forms -/

/-- `x i ^ e` as an expression. -/
def powVarPExpr (i : Nat) : Nat → PExpr
  | 0 => .const (.p 1)
  | e + 1 => .mul (.var i) (powVarPExpr i e)

/-- `∏ j, x (i + j) ^ exps[j]` as an expression. -/
def monPExprFrom (i : Nat) : List Nat → PExpr
  | [] => .const (.p 1)
  | e :: es => .mul (powVarPExpr i e) (monPExprFrom (Nat.add i 1) es)

/-- The monomial `∏ i, x i ^ exps[i]` as an expression. -/
def monPExpr (exps : List Nat) : PExpr := monPExprFrom 0 exps

lemma powVarPExpr_eval (x : Nat → ℝ) (i e : Nat) : (powVarPExpr i e).eval x = x i ^ e := by
  induction e with
  | zero => simp [powVarPExpr, PExpr.eval, SNat.toReal]
  | succ e ih => simp only [powVarPExpr, PExpr.eval, ih, pow_succ']

lemma monPExprFrom_eval (x : Nat → ℝ) (exps : List Nat) (i : Nat) :
    (monPExprFrom i exps).eval x =
      ∏ j ∈ Finset.range exps.length, x (i + j) ^ exps.getD j 0 := by
  induction exps generalizing i with
  | nil => simp [monPExprFrom, PExpr.eval, SNat.toReal]
  | cons e es ih =>
    have hs : ∀ j : Nat, i + 1 + j = i + (j + 1) := fun j => by omega
    rw [List.length_cons, Finset.prod_range_succ']
    simp only [monPExprFrom, PExpr.eval, powVarPExpr_eval, ih, List.getD_cons_zero,
      List.getD_cons_succ, Nat.add_eq, Nat.add_zero, hs]
    exact mul_comm _ _

lemma monPExpr_eval (x : Nat → ℝ) (exps : List Nat) :
    (monPExpr exps).eval x = ∏ j ∈ Finset.range exps.length, x j ^ exps.getD j 0 := by
  simp only [monPExpr, monPExprFrom_eval, Nat.zero_add]

/-- `∑ j, row[j] * mons[j]` as an expression. -/
def linFormPExpr : List SNat → List (List Nat) → PExpr
  | [], _ => .const (.p 0)
  | _ :: _, [] => .const (.p 0)
  | w :: ws, m :: ms => .add (.mul (.const w) (monPExpr m)) (linFormPExpr ws ms)

/-- `∑ i, ms[i] * ∑ j, W[i][j] * mons[j]` as an expression. -/
def quadFormGo (mons : List (List Nat)) : List (List SNat) → List (List Nat) → PExpr
  | [], _ => .const (.p 0)
  | _ :: _, [] => .const (.p 0)
  | row :: W, m :: ms =>
    .add (.mul (monPExpr m) (linFormPExpr row mons)) (quadFormGo mons W ms)

/-- The quadratic form `∑ i, ∑ j, W[i][j] * mons[i] * mons[j]` as an expression. -/
def quadFormPExpr (W : List (List SNat)) (mons : List (List Nat)) : PExpr :=
  quadFormGo mons W mons

lemma getSNatR_cons_zero (w : SNat) (ws : List SNat) : getSNatR (w :: ws) 0 = w.toReal := by
  simp only [getSNatR, List.getElem?_cons_zero]

lemma getSNatR_cons_succ (w : SNat) (ws : List SNat) (j : Nat) :
    getSNatR (w :: ws) (j + 1) = getSNatR ws j := by
  simp only [getSNatR, List.getElem?_cons_succ]

lemma matEntry_cons_zero (row : List SNat) (W : List (List SNat)) (j : Nat) :
    matEntry (row :: W) 0 j = getSNatR row j := by
  simp only [matEntry, List.getElem?_cons_zero]

lemma matEntry_cons_succ (row : List SNat) (W : List (List SNat)) (i j : Nat) :
    matEntry (row :: W) (i + 1) j = matEntry W i j := by
  simp only [matEntry, List.getElem?_cons_succ]

lemma linFormPExpr_eval (x : Nat → ℝ) : ∀ (row : List SNat) (ms : List (List Nat)),
    (linFormPExpr row ms).eval x =
      ∑ j ∈ Finset.range ms.length, getSNatR row j * (monPExpr (ms.getD j [])).eval x
  | [], ms => by simp [linFormPExpr, PExpr.eval, SNat.toReal, getSNatR]
  | _ :: _, [] => by simp [linFormPExpr, PExpr.eval, SNat.toReal]
  | w :: ws, m :: ms => by
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [linFormPExpr, PExpr.eval, linFormPExpr_eval x ws ms, getSNatR_cons_zero,
      getSNatR_cons_succ, List.getD_cons_zero, List.getD_cons_succ]
    exact add_comm _ _

lemma quadFormGo_eval (x : Nat → ℝ) (mons : List (List Nat)) :
    ∀ (W : List (List SNat)) (ms : List (List Nat)),
    (quadFormGo mons W ms).eval x =
      ∑ i ∈ Finset.range ms.length, (monPExpr (ms.getD i [])).eval x *
        ∑ j ∈ Finset.range mons.length,
          matEntry W i j * (monPExpr (mons.getD j [])).eval x
  | [], ms => by simp [quadFormGo, PExpr.eval, SNat.toReal, matEntry]
  | _ :: _, [] => by simp [quadFormGo, PExpr.eval, SNat.toReal]
  | row :: W, m :: ms => by
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [quadFormGo, PExpr.eval, quadFormGo_eval x mons W ms, linFormPExpr_eval,
      matEntry_cons_zero, matEntry_cons_succ, List.getD_cons_zero, List.getD_cons_succ]
    exact add_comm _ _

/-- `quadFormPExpr` evaluates to the quadratic form appearing in `choleskyNat_psd_of_checks`. -/
lemma quadFormPExpr_eval (x : Nat → ℝ) (W : List (List SNat)) (mons : List (List Nat)) :
    (quadFormPExpr W mons).eval x =
      ∑ i : Fin mons.length, ∑ j : Fin mons.length, matEntry W i.val j.val *
        (monPExpr (mons.getD i.val [])).eval x * (monPExpr (mons.getD j.val [])).eval x := by
  rw [quadFormPExpr, quadFormGo_eval, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A Gram matrix passing the Cholesky checks gives a nonnegative polynomial. -/
theorem quadFormPExpr_nonneg {S2 DEN : Nat} (hS2 : 0 < S2) (W R : List (List SNat))
    (mons : List (List Nat)) (hmeta : checkMatMeta mons.length W R = true)
    (hrows : ∀ i : Fin mons.length,
      checkRowNat S2 DEN (W.getD i.val []) (R.getD i.val []) R i.val = true)
    (x : Nat → ℝ) : 0 ≤ (quadFormPExpr W mons).eval x := by
  rw [quadFormPExpr_eval]
  exact choleskyNat_psd_of_checks hS2 W R hmeta hrows
    (fun i => (monPExpr (mons.getD i.val [])).eval x)

/-! ### Putinar certificates -/

/-- Putinar soundness: if `S * F = Q₀ + ∑ k, Q k * g k` with `0 < S` and all `Q₀`, `Q k`
nonnegative, then `F` is nonnegative wherever all the constraints `g k` are. -/
theorem putinar_sound {K : Nat} {S : ℝ} (hS : 0 < S) {F Q0 : (Nat → ℝ) → ℝ}
    {Q g : Fin K → (Nat → ℝ) → ℝ}
    (hid : ∀ x, S * F x = Q0 x + ∑ k : Fin K, Q k x * g k x)
    (hQ0 : ∀ x, 0 ≤ Q0 x) (hQ : ∀ k x, 0 ≤ Q k x)
    (x : Nat → ℝ) (hg : ∀ k, 0 ≤ g k x) : 0 ≤ F x := by
  have h : 0 ≤ S * F x := by
    rw [hid x]
    exact add_nonneg (hQ0 x) (Finset.sum_nonneg fun k _ => mul_nonneg (hQ k x) (hg k))
  exact nonneg_of_mul_nonneg_right h hS

/-- A sum-of-squares block: Gram matrix `W`, factor `R`, scales `S2`, `DEN`, monomials `mons`. -/
structure SOSBlock where
  S2 : Nat
  DEN : Nat
  W : List (List SNat)
  R : List (List SNat)
  mons : List (List Nat)

/-- The polynomial represented by a block. -/
def SOSBlock.toPExpr (b : SOSBlock) : PExpr := quadFormPExpr b.W b.mons

/-- Boolean check that the Gram matrix of a block is positive semidefinite. -/
def SOSBlock.check (b : SOSBlock) : Bool :=
  Nat.ble 1 b.S2 && checkMatMeta b.mons.length b.W b.R &&
    checkRowsRange b.S2 b.DEN 0 b.mons.length b.W b.R

lemma SOSBlock.nonneg {b : SOSBlock} (h : b.check = true) (x : Nat → ℝ) :
    0 ≤ b.toPExpr.eval x := by
  simp only [SOSBlock.check, Bool.and_eq_true, Nat.ble_eq] at h
  exact quadFormPExpr_nonneg h.1.1 b.W b.R b.mons h.1.2
    (fun i => checkRowsRange_sound _ _ _ _ _ _ h.2 i.val (Nat.zero_le _) i.isLt) x

/-- `Q₀ + ∑ k, Q k * g k` as an expression, from blocks paired with their constraints. -/
def putinarRhs (b0 : SOSBlock) : List (SOSBlock × PExpr) → PExpr
  | [] => b0.toPExpr
  | t :: bs => .add (.mul t.1.toPExpr t.2) (putinarRhs b0 bs)

lemma putinarRhs_nonneg {b0 : SOSBlock} (h0 : b0.check = true) (x : Nat → ℝ) :
    ∀ bs : List (SOSBlock × PExpr), (∀ t ∈ bs, t.1.check = true) →
      (∀ t ∈ bs, 0 ≤ t.2.eval x) → 0 ≤ (putinarRhs b0 bs).eval x
  | [], _, _ => by
    simp only [putinarRhs]
    exact SOSBlock.nonneg h0 x
  | t :: bs, hb, hg => by
    simp only [putinarRhs, PExpr.eval]
    exact add_nonneg
      (mul_nonneg (SOSBlock.nonneg (hb t List.mem_cons_self) x) (hg t List.mem_cons_self))
      (putinarRhs_nonneg h0 x bs (fun s hs => hb s (List.mem_cons_of_mem _ hs))
        (fun s hs => hg s (List.mem_cons_of_mem _ hs)))

/-- Fully checked Putinar certificate: the identity `S * F = Q₀ + ∑ k, Q k * g k` is verified by
Kronecker substitution and the blocks by the Cholesky checker. -/
theorem putinar_sound_of_checks {n D B S : Nat} (hS : 0 < S) {F : PExpr} {b0 : SOSBlock}
    {bs : List (SOSBlock × PExpr)} (hD : 0 < D)
    (hvars : (PExpr.mul (.const (.p S)) F).varsLt n = true ∧ (putinarRhs b0 bs).varsLt n = true)
    (hdeg : ∀ i < n, (PExpr.mul (.const (.p S)) F).deg i < D ∧ (putinarRhs b0 bs).deg i < D)
    (hB : (PExpr.mul (.const (.p S)) F).l1 + (putinarRhs b0 bs).l1 < B)
    (heq : snatEq ((PExpr.mul (.const (.p S)) F).evalSNat (fun i => B ^ (D ^ i)))
      ((putinarRhs b0 bs).evalSNat (fun i => B ^ (D ^ i))) = true)
    (h0 : b0.check = true) (hbs : ∀ t ∈ bs, t.1.check = true)
    (x : Nat → ℝ) (hg : ∀ t ∈ bs, 0 ≤ t.2.eval x) : 0 ≤ F.eval x := by
  have h := kronecker_mv hD hvars hdeg hB heq x
  have hr := putinarRhs_nonneg h0 x bs hbs hg
  rw [← h] at hr
  simp only [PExpr.eval, SNat.toReal] at hr
  exact nonneg_of_mul_nonneg_right hr (Nat.cast_pos.mpr hS)


/-! ### Fast One-Shot Boolean Putinar Checker (`decide +kernel`) -/

/-- Check `p.deg i < D` for all `i < n` using pure `Nat` arithmetic. -/
def checkDegLt (n D : Nat) (p : PExpr) : Bool :=
  (List.range n).all fun i => Nat.blt (p.deg i) D

lemma checkDegLt_sound {n D : Nat} {p : PExpr} (h : checkDegLt n D p = true) :
    ∀ i < n, p.deg i < D := by
  intro i hi
  simp only [checkDegLt, List.all_eq_true, List.mem_range, Nat.blt_eq] at h
  exact h i hi

/-- Precompute the `n` Kronecker evaluation points `[B^(D^0), B^(D^1), ..., B^(D^(n-1))]` once. -/
def kronPoints (n D B : Nat) : List Nat :=
  (List.range n).map fun i => Nat.pow B (Nat.pow D i)

lemma kronPoints_getD {n D B i : Nat} (hi : i < n) :
    (kronPoints n D B).getD i 0 = B ^ (D ^ i) := by
  simp only [kronPoints, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some, Nat.pow_eq]

lemma evalSNat_congr_varsLt {n : Nat} {f g : Nat → Nat} :
    ∀ (p : PExpr), p.varsLt n = true → (∀ i < n, f i = g i) → p.evalSNat f = p.evalSNat g
  | .const _, _, _ => rfl
  | .var i, hv, hfg => by
    simp only [PExpr.varsLt, Nat.ble_eq, Nat.add_eq] at hv
    simp only [PExpr.evalSNat, hfg i (by omega)]
  | .add a b, hv, hfg => by
    simp only [PExpr.varsLt, Bool.and_eq_true] at hv
    simp only [PExpr.evalSNat, evalSNat_congr_varsLt a hv.1 hfg, evalSNat_congr_varsLt b hv.2 hfg]
  | .mul a b, hv, hfg => by
    simp only [PExpr.varsLt, Bool.and_eq_true] at hv
    simp only [PExpr.evalSNat, evalSNat_congr_varsLt a hv.1 hfg, evalSNat_congr_varsLt b hv.2 hfg]

/-- Check only the Kronecker polynomial identity `S * F = putinarRhs b0 bs` (using precomputed
Kronecker points so `B ^ (D ^ i)` is computed once per variable). -/
def checkPutinarIdentity (n D B S : Nat) (F : PExpr) (b0 : SOSBlock)
    (bs : List (SOSBlock × PExpr)) : Bool :=
  let lhs := PExpr.mul (.const (.p S)) F
  let rhs := putinarRhs b0 bs
  let pts := kronPoints n D B
  Nat.ble 1 S && Nat.ble 1 D &&
  lhs.varsLt n && rhs.varsLt n &&
  checkDegLt n D lhs && checkDegLt n D rhs &&
  Nat.blt (Nat.add lhs.l1 rhs.l1) B &&
  snatEq (lhs.evalSNat (fun i => pts.getD i 0)) (rhs.evalSNat (fun i => pts.getD i 0))

/-- Check all SOS Gram blocks `b0` and `bs` via `CholeskyNat`. -/
def checkPutinarBlocks (b0 : SOSBlock) (bs : List (SOSBlock × PExpr)) : Bool :=
  b0.check && bs.all (fun t => t.1.check)

/-- One-shot Putinar certificate soundness from `checkPutinarIdentity` + `checkPutinarBlocks`. -/
theorem putinar_sound_fast {n D B S : Nat} {F : PExpr} {b0 : SOSBlock}
    {bs : List (SOSBlock × PExpr)}
    (hid : checkPutinarIdentity n D B S F b0 bs = true)
    (hblk : checkPutinarBlocks b0 bs = true)
    (x : Nat → ℝ) (hg : ∀ t ∈ bs, 0 ≤ t.2.eval x) : 0 ≤ F.eval x := by
  simp only [checkPutinarIdentity, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.add_eq] at hid
  rcases hid with ⟨⟨⟨⟨⟨⟨⟨hS, hD⟩, hvL⟩, hvR⟩, hdL⟩, hdR⟩, hB⟩, heq⟩
  simp only [checkPutinarBlocks, Bool.and_eq_true, List.all_eq_true] at hblk
  have hpts : ∀ i < n, (kronPoints n D B).getD i 0 = B ^ (D ^ i) := fun _ hi => kronPoints_getD hi
  have heqL := evalSNat_congr_varsLt (PExpr.mul (.const (.p S)) F) hvL hpts
  have heqR := evalSNat_congr_varsLt (putinarRhs b0 bs) hvR hpts
  rw [heqL, heqR] at heq
  exact putinar_sound_of_checks hS hD ⟨hvL, hvR⟩
    (fun i hi => ⟨checkDegLt_sound hdL i hi, checkDegLt_sound hdR i hi⟩)
    hB heq hblk.1 hblk.2 x hg

end SoundCIRIS
