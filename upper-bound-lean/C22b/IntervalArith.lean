module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus


@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b

def SCALE : Int := 281474976710656

noncomputable def scaleR : ℝ := (SCALE : ℝ)

lemma scaleR_pos : 0 < scaleR := by
  unfold scaleR SCALE; norm_num

structure Iv where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

def Iv.Mem (x : ℝ) (I : Iv) : Prop :=
  (I.lo : ℝ) / scaleR ≤ x ∧ x ≤ (I.hi : ℝ) / scaleR

def Iv.ofInt (n : Int) : Iv := ⟨n * SCALE, n * SCALE⟩

def Iv.ofRat (p : Int) (q : Nat) : Iv :=
  let num := p * SCALE
  let qI : Int := (q : Int)
  let lo := num / qI
  let hi := if num % qI = 0 then lo else lo + 1
  ⟨lo, hi⟩

def fdivScale (n : Int) : Int := n / SCALE

def cdivScale (n : Int) : Int := -((-n) / SCALE)

lemma fdivScale_le (n : Int) : ((fdivScale n : Int) : ℝ) ≤ (n : ℝ) / scaleR := by
  unfold fdivScale
  rw [le_div_iff₀ scaleR_pos]
  unfold scaleR
  have hS : (0 : Int) < SCALE := by decide
  have h1 : (n / SCALE) * SCALE ≤ n := by
    have hmod := Int.mul_ediv_add_emod n SCALE
    have hnn : 0 ≤ n % SCALE := Int.emod_nonneg n (by omega)
    nlinarith
  exact_mod_cast h1

lemma le_cdivScale (n : Int) : (n : ℝ) / scaleR ≤ ((cdivScale n : Int) : ℝ) := by
  unfold cdivScale
  rw [div_le_iff₀ scaleR_pos]
  unfold scaleR
  have hS : (0 : Int) < SCALE := by decide
  have h1 : ((-n) / SCALE) * SCALE ≤ -n := by
    have hmod := Int.mul_ediv_add_emod (-n) SCALE
    have hnn : 0 ≤ (-n) % SCALE := Int.emod_nonneg (-n) (by omega)
    nlinarith
  have h2 : n ≤ (-((-n) / SCALE)) * SCALE := by nlinarith
  exact_mod_cast h2

lemma Iv.mem_ofInt (n : Int) : Iv.Mem (n : ℝ) (Iv.ofInt n) := by
  unfold Iv.Mem Iv.ofInt scaleR
  have hs : (SCALE : ℝ) ≠ 0 := by unfold SCALE; norm_num
  constructor <;> (push_cast; rw [mul_div_cancel_right₀ _ hs])

lemma Iv.mem_ofRat (p : Int) {q : Nat} (hq : 0 < q) :
    Iv.Mem ((p : ℝ) / (q : ℝ)) (Iv.ofRat p q) := by
  unfold Iv.Mem Iv.ofRat
  dsimp only
  have hqI : (0 : Int) < (q : Int) := Int.natCast_pos.mpr hq
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hS : (0 : ℝ) < scaleR := scaleR_pos
  have hmod := Int.mul_ediv_add_emod (p * SCALE) (q : Int)
  have hnn : 0 ≤ (p * SCALE) % (q : Int) := Int.emod_nonneg _ (by omega)
  have hltm : (p * SCALE) % (q : Int) < (q : Int) := Int.emod_lt_of_pos _ hqI
  constructor
  · rw [div_le_div_iff₀ hS hqR]
    have hlo : (p * SCALE / (q : Int)) * (q : Int) ≤ p * SCALE := by nlinarith
    unfold scaleR; exact_mod_cast hlo
  · split_ifs with hrem
    · have heq : (p * SCALE / (q : Int)) * (q : Int) = p * SCALE := by nlinarith
      rw [div_le_div_iff₀ hqR hS]
      have heqR : (p : ℝ) * scaleR = ((p * SCALE / (q : Int) : Int) : ℝ) * (q : ℝ) := by
        unfold scaleR; exact_mod_cast heq.symm
      linarith
    · have hlt : p * SCALE ≤ ((p * SCALE / (q : Int)) + 1) * (q : Int) := by nlinarith
      rw [div_le_div_iff₀ hqR hS]
      have hltR : (p : ℝ) * scaleR ≤ (((p * SCALE / (q : Int)) + 1 : Int) : ℝ) * (q : ℝ) := by
        unfold scaleR; exact_mod_cast hlt
      exact hltR

def Iv.add (A B : Iv) : Iv := ⟨A.lo + B.lo, A.hi + B.hi⟩
def Iv.sub (A B : Iv) : Iv := ⟨A.lo - B.hi, A.hi - B.lo⟩
def Iv.neg (A : Iv) : Iv := ⟨-A.hi, -A.lo⟩

def Iv.mul (A B : Iv) : Iv :=
  let p1 := A.lo * B.lo
  let p2 := A.lo * B.hi
  let p3 := A.hi * B.lo
  let p4 := A.hi * B.hi
  let mn := min (min p1 p2) (min p3 p4)
  let mx := max (max p1 p2) (max p3 p4)
  ⟨fdivScale mn, cdivScale mx⟩

def Iv.sq (A : Iv) : Iv :=
  if 0 ≤ A.lo then ⟨fdivScale (A.lo * A.lo), cdivScale (A.hi * A.hi)⟩
  else if A.hi ≤ 0 then ⟨fdivScale (A.hi * A.hi), cdivScale (A.lo * A.lo)⟩
  else ⟨0, cdivScale (max (A.lo * A.lo) (A.hi * A.hi))⟩

def Iv.scaleInt (c : Int) (A : Iv) : Iv :=
  if 0 ≤ c then ⟨c * A.lo, c * A.hi⟩ else ⟨c * A.hi, c * A.lo⟩

def Iv.divNat (A : Iv) (q : Nat) : Iv :=
  let qI : Int := (q : Int)
  ⟨A.lo / qI, -((-A.hi) / qI)⟩

def Iv.divPos (A B : Iv) : Iv :=
  let p1 := A.lo * SCALE
  let p2 := A.hi * SCALE
  let lo := if 0 ≤ A.lo then p1 / B.hi else p1 / B.lo
  let hi := if 0 ≤ A.hi then -((-p2) / B.lo) else -((-p2) / B.hi)
  ⟨lo, hi⟩

def Iv.clampUnit (A : Iv) : Iv :=
  ⟨max (-SCALE) A.lo, min SCALE A.hi⟩

lemma Iv.mem_add {x y : ℝ} {A B : Iv} (hx : A.Mem x) (hy : B.Mem y) :
    (A.add B).Mem (x + y) := by
  unfold Iv.Mem Iv.add at *
  push_cast
  rw [add_div, add_div]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

lemma Iv.mem_sub {x y : ℝ} {A B : Iv} (hx : A.Mem x) (hy : B.Mem y) :
    (A.sub B).Mem (x - y) := by
  unfold Iv.Mem Iv.sub at *
  push_cast
  rw [sub_div, sub_div]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

lemma Iv.mem_neg {x : ℝ} {A : Iv} (hx : A.Mem x) :
    A.neg.Mem (-x) := by
  unfold Iv.Mem Iv.neg at *
  push_cast
  rw [neg_div, neg_div]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

lemma Iv.mem_scaleInt (c : Int) {x : ℝ} {A : Iv} (hx : A.Mem x) :
    (A.scaleInt c).Mem ((c : ℝ) * x) := by
  unfold Iv.Mem Iv.scaleInt at *
  split_ifs with hc
  · have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    push_cast; rw [mul_div_assoc, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hcR, mul_le_mul_of_nonneg_left hx.2 hcR⟩
  · have hcR : (c : ℝ) ≤ 0 := by
      have : c ≤ 0 := by omega
      exact_mod_cast this
    push_cast; rw [mul_div_assoc, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonpos_left hx.2 hcR, mul_le_mul_of_nonpos_left hx.1 hcR⟩

lemma Iv.mem_divNat {x : ℝ} {A : Iv} (hx : A.Mem x) {q : Nat} (hq : 0 < q) :
    (A.divNat q).Mem (x / (q : ℝ)) := by
  unfold Iv.Mem Iv.divNat at *
  dsimp only
  have hqI : (0 : Int) < (q : Int) := Int.natCast_pos.mpr hq
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hS : 0 < scaleR := scaleR_pos
  have hloI : (A.lo / (q : Int)) * (q : Int) ≤ A.lo := by
    have hm := Int.mul_ediv_add_emod A.lo (q : Int)
    have hnn := Int.emod_nonneg A.lo (by omega : (q : Int) ≠ 0)
    nlinarith
  have hhiI : A.hi ≤ (-((-A.hi) / (q : Int))) * (q : Int) := by
    have hm := Int.mul_ediv_add_emod (-A.hi) (q : Int)
    have hnn := Int.emod_nonneg (-A.hi) (by omega : (q : Int) ≠ 0)
    nlinarith
  have hloR : ((A.lo / (q : Int) : Int) : ℝ) / scaleR ≤ ((A.lo : ℝ) / scaleR) / (q : ℝ) := by
    rw [div_div, div_le_div_iff₀ hS (mul_pos hS hqR)]
    have h1 : ((A.lo / (q : Int) : Int) : ℝ) * (q : ℝ) ≤ (A.lo : ℝ) := by exact_mod_cast hloI
    nlinarith
  have hhiR : ((A.hi : ℝ) / scaleR) / (q : ℝ) ≤ ((-((-A.hi) / (q : Int)) : Int) : ℝ) / scaleR := by
    rw [div_div, div_le_div_iff₀ (mul_pos hS hqR) hS]
    have h1 : (A.hi : ℝ) ≤ ((-((-A.hi) / (q : Int)) : Int) : ℝ) * (q : ℝ) := by exact_mod_cast hhiI
    nlinarith
  exact ⟨hloR.trans (div_le_div_of_nonneg_right hx.1 hqR.le),
         (div_le_div_of_nonneg_right hx.2 hqR.le).trans hhiR⟩

private lemma mul_mem_corners {a1 a2 b1 b2 x y : ℝ}
    (hx1 : a1 ≤ x) (hx2 : x ≤ a2) (hy1 : b1 ≤ y) (hy2 : y ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ x * y ∧
    x * y ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  have hxb : min (a1 * y) (a2 * y) ≤ x * y ∧ x * y ≤ max (a1 * y) (a2 * y) := by
    rcases le_total 0 y with hy | hy
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx1 hy),
             (mul_le_mul_of_nonneg_right hx2 hy).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx2 hy),
             (mul_le_mul_of_nonpos_right hx1 hy).trans (le_max_left _ _)⟩
  have ha1 : min (a1 * b1) (a1 * b2) ≤ a1 * y ∧ a1 * y ≤ max (a1 * b1) (a1 * b2) := by
    rcases le_total 0 a1 with h | h
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 h),
             (mul_le_mul_of_nonneg_left hy2 h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 h),
             (mul_le_mul_of_nonpos_left hy1 h).trans (le_max_left _ _)⟩
  have ha2 : min (a2 * b1) (a2 * b2) ≤ a2 * y ∧ a2 * y ≤ max (a2 * b1) (a2 * b2) := by
    rcases le_total 0 a2 with h | h
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 h),
             (mul_le_mul_of_nonneg_left hy2 h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 h),
             (mul_le_mul_of_nonpos_left hy1 h).trans (le_max_left _ _)⟩
  constructor
  · exact (min_le_min ha1.1 ha2.1).trans hxb.1
  · exact hxb.2.trans (max_le_max ha1.2 ha2.2)

lemma Iv.mem_mul {x y : ℝ} {A B : Iv} (hx : A.Mem x) (hy : B.Mem y) :
    (A.mul B).Mem (x * y) := by
  unfold Iv.Mem Iv.mul at *
  dsimp only
  have hS : 0 < scaleR := scaleR_pos
  have hcor := mul_mem_corners hx.1 hx.2 hy.1 hy.2
  have hcast_min : ((min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi)) : Int) : ℝ) / (scaleR * scaleR) =
      min (min ((A.lo : ℝ) / scaleR * ((B.lo : ℝ) / scaleR)) ((A.lo : ℝ) / scaleR * ((B.hi : ℝ) / scaleR)))
          (min ((A.hi : ℝ) / scaleR * ((B.lo : ℝ) / scaleR)) ((A.hi : ℝ) / scaleR * ((B.hi : ℝ) / scaleR))) := by
    simp only [Int.cast_min, Int.cast_mul, div_eq_mul_inv, mul_inv]
    rw [min_mul_of_nonneg _ _ (by positivity), min_mul_of_nonneg _ _ (by positivity),
        min_mul_of_nonneg _ _ (by positivity)]
    congr 1 <;> congr 1 <;> ring
  have hcast_max : ((max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi)) : Int) : ℝ) / (scaleR * scaleR) =
      max (max ((A.lo : ℝ) / scaleR * ((B.lo : ℝ) / scaleR)) ((A.lo : ℝ) / scaleR * ((B.hi : ℝ) / scaleR)))
          (max ((A.hi : ℝ) / scaleR * ((B.lo : ℝ) / scaleR)) ((A.hi : ℝ) / scaleR * ((B.hi : ℝ) / scaleR))) := by
    simp only [Int.cast_max, Int.cast_mul, div_eq_mul_inv, mul_inv]
    rw [max_mul_of_nonneg _ _ (by positivity), max_mul_of_nonneg _ _ (by positivity),
        max_mul_of_nonneg _ _ (by positivity)]
    congr 1 <;> congr 1 <;> ring
  constructor
  · have h1 := fdivScale_le (min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi)))
    have h2 : ((fdivScale (min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi))) : Int) : ℝ) / scaleR ≤
        ((min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi)) : Int) : ℝ) / (scaleR * scaleR) := by
      rw [← div_div]; exact div_le_div_of_nonneg_right h1 hS.le
    rw [hcast_min] at h2
    exact h2.trans hcor.1
  · have h1 := le_cdivScale (max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi)))
    have h2 : ((max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi)) : Int) : ℝ) / (scaleR * scaleR) ≤
        ((cdivScale (max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi))) : Int) : ℝ) / scaleR := by
      rw [← div_div]; exact div_le_div_of_nonneg_right h1 hS.le
    rw [hcast_max] at h2
    exact hcor.2.trans h2

lemma Iv.mem_sq {x : ℝ} {A : Iv} (hx : A.Mem x) :
    A.sq.Mem (x * x) := by
  unfold Iv.Mem Iv.sq at *
  have hS : 0 < scaleR := scaleR_pos
  split_ifs with h1 h2
  · have hlo : (0 : ℝ) ≤ (A.lo : ℝ) / scaleR := div_nonneg (by exact_mod_cast h1) hS.le
    constructor
    · have hf := fdivScale_le (A.lo * A.lo)
      have hf' : (fdivScale (A.lo * A.lo) : ℝ) / scaleR ≤ ((A.lo : ℝ) / scaleR) * ((A.lo : ℝ) / scaleR) := by
        have := div_le_div_of_nonneg_right hf hS.le
        push_cast at this; rw [div_div] at this; convert this using 1; ring
      exact hf'.trans (mul_le_mul hx.1 hx.1 hlo (hlo.trans hx.1))
    · have hc := le_cdivScale (A.hi * A.hi)
      have hc' : ((A.hi : ℝ) / scaleR) * ((A.hi : ℝ) / scaleR) ≤ (cdivScale (A.hi * A.hi) : ℝ) / scaleR := by
        have := div_le_div_of_nonneg_right hc hS.le
        push_cast at this; rw [div_div] at this; convert this using 1; ring
      exact (mul_le_mul hx.2 hx.2 (hlo.trans hx.1) (hlo.trans (hx.1.trans hx.2))).trans hc'
  · have hhi : (A.hi : ℝ) / scaleR ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h2) hS.le
    constructor
    · have hf := fdivScale_le (A.hi * A.hi)
      have hf' : (fdivScale (A.hi * A.hi) : ℝ) / scaleR ≤ ((A.hi : ℝ) / scaleR) * ((A.hi : ℝ) / scaleR) := by
        have := div_le_div_of_nonneg_right hf hS.le
        push_cast at this; rw [div_div] at this; convert this using 1; ring
      have hsq : ((A.hi : ℝ) / scaleR) * ((A.hi : ℝ) / scaleR) ≤ x * x := by nlinarith [hx.2, hhi]
      exact hf'.trans hsq
    · have hc := le_cdivScale (A.lo * A.lo)
      have hc' : ((A.lo : ℝ) / scaleR) * ((A.lo : ℝ) / scaleR) ≤ (cdivScale (A.lo * A.lo) : ℝ) / scaleR := by
        have := div_le_div_of_nonneg_right hc hS.le
        push_cast at this; rw [div_div] at this; convert this using 1; ring
      have hsq : x * x ≤ ((A.lo : ℝ) / scaleR) * ((A.lo : ℝ) / scaleR) := by nlinarith [hx.1, hx.2, hhi]
      exact hsq.trans hc'
  · constructor
    · simp only [Int.cast_zero, zero_div]; exact mul_self_nonneg x
    · have hc := le_cdivScale (max (A.lo * A.lo) (A.hi * A.hi))
      have hc' : max (((A.lo : ℝ) / scaleR) * ((A.lo : ℝ) / scaleR)) (((A.hi : ℝ) / scaleR) * ((A.hi : ℝ) / scaleR)) ≤
          (cdivScale (max (A.lo * A.lo) (A.hi * A.hi)) : ℝ) / scaleR := by
        have := div_le_div_of_nonneg_right hc hS.le
        rw [div_div] at this
        have hm : ((max (A.lo * A.lo) (A.hi * A.hi) : Int) : ℝ) / (scaleR * scaleR) =
            max (((A.lo : ℝ) / scaleR) * ((A.lo : ℝ) / scaleR)) (((A.hi : ℝ) / scaleR) * ((A.hi : ℝ) / scaleR)) := by
          simp only [Int.cast_max, Int.cast_mul, div_eq_mul_inv, mul_inv]
          rw [max_mul_of_nonneg _ _ (by positivity)]
          congr 1 <;> ring
        rwa [hm] at this
      have hxsq : x * x ≤ max (((A.lo : ℝ) / scaleR) * ((A.lo : ℝ) / scaleR)) (((A.hi : ℝ) / scaleR) * ((A.hi : ℝ) / scaleR)) := by
        rcases le_total 0 x with hx0 | hx0
        · exact (mul_le_mul hx.2 hx.2 hx0 (hx0.trans hx.2)).trans (le_max_right _ _)
        · have hle : x * x ≤ ((A.lo : ℝ) / scaleR) * ((A.lo : ℝ) / scaleR) := by nlinarith [hx.1, hx0]
          exact hle.trans (le_max_left _ _)
      exact hxsq.trans hc'

lemma Iv.mem_divPos {x y : ℝ} {A B : Iv} (hx : A.Mem x) (hy : B.Mem y) (hB : 0 < B.lo) :
    (A.divPos B).Mem (x / y) := by
  unfold Iv.Mem Iv.divPos at *
  dsimp only
  have hS : 0 < scaleR := scaleR_pos
  have hBlo : (0 : ℝ) < (B.lo : ℝ) := by exact_mod_cast hB
  have hBhi_le : (B.lo : ℝ) ≤ (B.hi : ℝ) := by
    have : (B.lo : ℝ) / scaleR ≤ (B.hi : ℝ) / scaleR := hy.1.trans hy.2
    exact (div_le_div_iff_of_pos_right hS).mp this
  have hBhi_I : 0 < B.hi := by
    have : B.lo ≤ B.hi := Int.cast_le.mp hBhi_le; omega
  have hBhi : (0 : ℝ) < (B.hi : ℝ) := by exact_mod_cast hBhi_I
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hBlo hS) hy.1
  have hf_div : ∀ (p q : Int), 0 < q → ((p / q : Int) : ℝ) * (q : ℝ) ≤ (p : ℝ) := by
    intro p q hq
    have hm := Int.mul_ediv_add_emod p q
    have hnn := Int.emod_nonneg p (ne_of_gt hq)
    have h1 : (p / q) * q ≤ p := by nlinarith
    exact_mod_cast h1
  have hc_div : ∀ (p q : Int), 0 < q → (p : ℝ) ≤ ((-((-p) / q) : Int) : ℝ) * (q : ℝ) := by
    intro p q hq
    have hm := Int.mul_ediv_add_emod (-p) q
    have hnn := Int.emod_nonneg (-p) (ne_of_gt hq)
    have h1 : p ≤ (-((-p) / q)) * q := by nlinarith
    exact_mod_cast h1
  constructor
  · split_ifs with hA0
    · have hAlo : (0 : ℝ) ≤ (A.lo : ℝ) := by exact_mod_cast hA0
      have h1 := hf_div (A.lo * SCALE) B.hi hBhi_I
      have h1' : ((A.lo * SCALE / B.hi : Int) : ℝ) / scaleR ≤ (A.lo : ℝ) / (B.hi : ℝ) := by
        rw [div_le_div_iff₀ hS hBhi]; unfold scaleR at *; push_cast at h1; linarith
      have h2 : (A.lo : ℝ) / (B.hi : ℝ) ≤ x / y := by
        rw [div_le_div_iff₀ hBhi hy_pos]
        have h1a := (div_le_iff₀ hS).mp hx.1
        have h2a := (le_div_iff₀ hS).mp hy.2
        nlinarith [div_nonneg hAlo hS.le]
      exact h1'.trans h2
    · have hAlo : (A.lo : ℝ) ≤ 0 := by
        have hle : A.lo ≤ 0 := by omega
        exact_mod_cast hle
      have h1 := hf_div (A.lo * SCALE) B.lo hB
      have h1' : ((A.lo * SCALE / B.lo : Int) : ℝ) / scaleR ≤ (A.lo : ℝ) / (B.lo : ℝ) := by
        rw [div_le_div_iff₀ hS hBlo]; unfold scaleR at *; push_cast at h1; linarith
      have h2 : (A.lo : ℝ) / (B.lo : ℝ) ≤ x / y := by
        rw [div_le_div_iff₀ hBlo hy_pos]
        have h1a := (div_le_iff₀ hS).mp hx.1
        have h2a := (div_le_iff₀ hS).mp hy.1
        nlinarith
      exact h1'.trans h2
  · split_ifs with hA0
    · have hAhi : (0 : ℝ) ≤ (A.hi : ℝ) := by exact_mod_cast hA0
      have h1 := hc_div (A.hi * SCALE) B.lo hB
      have h1' : (A.hi : ℝ) / (B.lo : ℝ) ≤ ((-((- (A.hi * SCALE)) / B.lo) : Int) : ℝ) / scaleR := by
        rw [div_le_div_iff₀ hBlo hS]; unfold scaleR at *; push_cast at h1 ⊢; linarith
      have h2 : x / y ≤ (A.hi : ℝ) / (B.lo : ℝ) := by
        rw [div_le_div_iff₀ hy_pos hBlo]
        have h1a := (le_div_iff₀ hS).mp hx.2
        have h2a := (div_le_iff₀ hS).mp hy.1
        nlinarith
      exact h2.trans h1'
    · have hAhi : (A.hi : ℝ) ≤ 0 := by
        have hle : A.hi ≤ 0 := by omega
        exact_mod_cast hle
      have h1 := hc_div (A.hi * SCALE) B.hi hBhi_I
      have h1' : (A.hi : ℝ) / (B.hi : ℝ) ≤ ((-((- (A.hi * SCALE)) / B.hi) : Int) : ℝ) / scaleR := by
        rw [div_le_div_iff₀ hBhi hS]; unfold scaleR at *; push_cast at h1 ⊢; linarith
      have h2 : x / y ≤ (A.hi : ℝ) / (B.hi : ℝ) := by
        rw [div_le_div_iff₀ hy_pos hBhi]
        have h1a := (le_div_iff₀ hS).mp hx.2
        have h2a := (le_div_iff₀ hS).mp hy.2
        nlinarith
      exact h2.trans h1'

lemma Iv.mem_clampUnit {x : ℝ} {A : Iv} (hx : A.Mem x) (hlo : -1 ≤ x) (hhi : x ≤ 1) :
    A.clampUnit.Mem x := by
  unfold Iv.Mem Iv.clampUnit at *
  have hS : 0 < scaleR := scaleR_pos
  have hneg1 : ((-SCALE : Int) : ℝ) / scaleR = -1 := by
    unfold scaleR; push_cast; rw [neg_div, div_self (by unfold SCALE; norm_num)]
  have hpos1 : ((SCALE : Int) : ℝ) / scaleR = 1 := by
    unfold scaleR; rw [div_self (by unfold SCALE; norm_num)]
  constructor
  · rw [div_le_iff₀ hS, Int.cast_max, max_le_iff]
    refine ⟨?_, (div_le_iff₀ hS).mp hx.1⟩
    rw [← div_le_iff₀ hS, hneg1]; exact hlo
  · rw [le_div_iff₀ hS, Int.cast_min, le_min_iff]
    refine ⟨?_, (le_div_iff₀ hS).mp hx.2⟩
    rw [← le_div_iff₀ hS, hpos1]; exact hhi

lemma Iv.mem_sqrt_cert {x : ℝ} {A : Iv} (hx : A.Mem x) {lo hi : Int}
    (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (hlo_sq : lo * lo ≤ A.lo * SCALE)
    (hhi_sq : A.hi * SCALE ≤ hi * hi) :
    Iv.Mem (Real.sqrt x) ⟨lo, hi⟩ := by
  unfold Iv.Mem at *
  have hS : 0 < scaleR := scaleR_pos
  have hloR : (0 : ℝ) ≤ (lo : ℝ) / scaleR := div_nonneg (by exact_mod_cast hlo0) hS.le
  have hhiR : (0 : ℝ) ≤ (hi : ℝ) / scaleR := div_nonneg (by exact_mod_cast hhi0) hS.le
  have h1 : ((lo : ℝ) / scaleR) ^ 2 ≤ x := by
    have hsq : (lo : ℝ) * (lo : ℝ) ≤ (A.lo : ℝ) * scaleR := by unfold scaleR; exact_mod_cast hlo_sq
    have hdiv : ((lo : ℝ) / scaleR) ^ 2 ≤ (A.lo : ℝ) / scaleR := by
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hS) hS]; nlinarith
    exact hdiv.trans hx.1
  have h2 : x ≤ ((hi : ℝ) / scaleR) ^ 2 := by
    have hsq : (A.hi : ℝ) * scaleR ≤ (hi : ℝ) * (hi : ℝ) := by unfold scaleR; exact_mod_cast hhi_sq
    have hdiv : (A.hi : ℝ) / scaleR ≤ ((hi : ℝ) / scaleR) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hS (sq_pos_of_pos hS)]; nlinarith
    exact hx.2.trans hdiv
  constructor
  · rw [← Real.sqrt_sq hloR]; exact Real.sqrt_le_sqrt h1
  · rw [← Real.sqrt_sq hhiR]; exact Real.sqrt_le_sqrt h2

def Iv.sqrt (A : Iv) : Iv :=
  if A.lo < 0 then ⟨0, ((A.hi.toNat * SCALE.toNat).sqrt + 1 : Int)⟩
  else
    let lo := (A.lo.toNat * SCALE.toNat).sqrt
    let hi0 := (A.hi.toNat * SCALE.toNat).sqrt
    let hi := if hi0 * hi0 = A.hi.toNat * SCALE.toNat then hi0 else hi0 + 1
    ⟨(lo : Int), (hi : Int)⟩

lemma Iv.mem_sqrt {x : ℝ} {A : Iv} (hx : A.Mem x) (hA : 0 ≤ A.lo) :
    A.sqrt.Mem (Real.sqrt x) := by
  have hnot : ¬ A.lo < 0 := not_lt.mpr hA
  unfold Iv.sqrt
  rw [ite_eq_right (fun h => absurd h hnot)]
  dsimp only
  have hS_nn : (0 : Int) ≤ SCALE := by decide
  have hhi_nn : 0 ≤ A.hi := by
    have : (A.lo : ℝ) / scaleR ≤ (A.hi : ℝ) / scaleR := hx.1.trans hx.2
    have : (A.lo : ℝ) ≤ (A.hi : ℝ) := (div_le_div_iff_of_pos_right scaleR_pos).mp this
    have : A.lo ≤ A.hi := Int.cast_le.mp this
    omega
  apply Iv.mem_sqrt_cert hx (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  · have h1 := Nat.sqrt_le (A.lo.toNat * SCALE.toNat)
    have h2 : ((A.lo.toNat * SCALE.toNat : Nat) : Int) = A.lo * SCALE := by
      rw [Int.natCast_mul, Int.toNat_of_nonneg hA, Int.toNat_of_nonneg hS_nn]
    rw [← h2]; exact_mod_cast h1
  · have h2 : ((A.hi.toNat * SCALE.toNat : Nat) : Int) = A.hi * SCALE := by
      rw [Int.natCast_mul, Int.toNat_of_nonneg hhi_nn, Int.toNat_of_nonneg hS_nn]
    rw [← h2]
    split_ifs with heq
    · exact_mod_cast heq.ge
    · have hlt := Nat.lt_succ_sqrt (A.hi.toNat * SCALE.toNat)
      exact_mod_cast hlt.le

def piIv : Iv := ⟨884279719003555, 884279719003556⟩
def piHalfIv : Iv := ⟨442139859501777, 442139859501778⟩

lemma mem_piIv : piIv.Mem Real.pi := by
  unfold Iv.Mem piIv scaleR SCALE
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  constructor <;> norm_num at hlo hhi ⊢ <;> linarith

lemma mem_piHalfIv : piHalfIv.Mem (Real.pi / 2) := by
  unfold Iv.Mem piHalfIv scaleR SCALE
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  constructor <;> norm_num at hlo hhi ⊢ <;> linarith

private noncomputable def cosTail (d : ℕ) (a h : ℝ) : ℝ :=
  Real.cos (a + h) - ∑ m ∈ Finset.range (d + 1),
    Real.cos (a + (m : ℝ) * (Real.pi / 2)) * h ^ m / (m.factorial : ℝ)

private lemma cosTail_zero_eval (d : ℕ) (a : ℝ) : cosTail d a 0 = 0 := by
  unfold cosTail; rw [add_zero, Finset.sum_range_succ']; simp

private lemma hasDerivAt_cosTail_succ (d : ℕ) (a h : ℝ) :
    HasDerivAt (cosTail (d + 1) a) (cosTail d (a + Real.pi / 2) h) h := by
  unfold cosTail
  have hd_cos : HasDerivAt (fun x => Real.cos (a + x)) (-Real.sin (a + h)) h := by
    simpa [mul_one] using ((hasDerivAt_id h).const_add a).cos
  have hd_sum : HasDerivAt
      (fun x => ∑ m ∈ Finset.range (d + 2), Real.cos (a + (m : ℝ) * (Real.pi / 2)) * x ^ m / (m.factorial : ℝ))
      (∑ m ∈ Finset.range (d + 1), Real.cos (a + Real.pi / 2 + (m : ℝ) * (Real.pi / 2)) * h ^ m / (m.factorial : ℝ)) h := by
    have hsplit : (fun x => ∑ m ∈ Finset.range (d + 2), Real.cos (a + (m : ℝ) * (Real.pi / 2)) * x ^ m / (m.factorial : ℝ)) =
        fun x => Real.cos a + ∑ m ∈ Finset.range (d + 1),
          Real.cos (a + ((m + 1 : ℕ) : ℝ) * (Real.pi / 2)) * x ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ) := by
      ext x; rw [Finset.sum_range_succ']; simp [add_comm]
    rw [hsplit]
    have h0 : HasDerivAt (fun _ : ℝ => Real.cos a) 0 h := hasDerivAt_const h _
    have hs : HasDerivAt (∑ m ∈ Finset.range (d + 1), fun x : ℝ =>
        Real.cos (a + ((m + 1 : ℕ) : ℝ) * (Real.pi / 2)) * x ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ))
        (∑ m ∈ Finset.range (d + 1),
          Real.cos (a + Real.pi / 2 + (m : ℝ) * (Real.pi / 2)) * h ^ m / (m.factorial : ℝ)) h := by
      apply HasDerivAt.sum; intro m _
      have hp : HasDerivAt (fun x : ℝ => x ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * h ^ m) h := by
        simpa using hasDerivAt_pow (m + 1) h
      have hterm := (hp.const_mul (Real.cos (a + ((m + 1 : ℕ) : ℝ) * (Real.pi / 2)))).div_const (((m + 1).factorial : ℕ) : ℝ)
      convert hterm using 1
      have harg : a + Real.pi / 2 + (m : ℝ) * (Real.pi / 2) = a + ((m + 1 : ℕ) : ℝ) * (Real.pi / 2) := by
        push_cast; ring
      have hfac : (((m + 1).factorial : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      rw [harg, hfac]; field_simp
    have hfn : (∑ m ∈ Finset.range (d + 1), fun x : ℝ =>
        Real.cos (a + ((m + 1 : ℕ) : ℝ) * (Real.pi / 2)) * x ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ)) =
        fun x => ∑ m ∈ Finset.range (d + 1),
          Real.cos (a + ((m + 1 : ℕ) : ℝ) * (Real.pi / 2)) * x ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ) := by
      ext x; simp
    rw [hfn] at hs
    have hadd := h0.add hs; rwa [zero_add] at hadd
  have hsub := hd_cos.sub hd_sum
  convert hsub using 1
  have : a + Real.pi / 2 + h = (a + h) + Real.pi / 2 := by ring
  rw [this, Real.cos_add_pi_div_two]

private lemma abs_cosTail_le (d : ℕ) (a h : ℝ) :
    |cosTail d a h| ≤ |h| ^ (d + 1) / ((d + 1).factorial : ℝ) := by
  induction d generalizing a h with
  | zero =>
    unfold cosTail
    simp only [Nat.zero_add, Finset.sum_range_one, Nat.cast_zero, zero_mul, add_zero, pow_zero,
               mul_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
    have hftc : Real.cos (a + h) - Real.cos a = ∫ v in (0 : ℝ)..h, -Real.sin (a + v) := by
      have hd : ∀ v ∈ Set.uIcc (0 : ℝ) h, HasDerivAt (fun x => Real.cos (a + x)) (-Real.sin (a + v)) v := by
        intro v _; simpa [mul_one] using ((hasDerivAt_id v).const_add a).cos
      have hint : IntervalIntegrable (fun v => -Real.sin (a + v)) volume 0 h :=
        (Real.continuous_sin.comp (continuous_const.add continuous_id)).neg.intervalIntegrable _ _
      have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
      rw [add_zero] at h0; exact h0.symm
    rw [hftc]
    rcases le_total 0 h with hh | hh
    · rw [abs_of_nonneg hh]
      calc |∫ v in (0 : ℝ)..h, -Real.sin (a + v)|
          ≤ ∫ v in (0 : ℝ)..h, |-Real.sin (a + v)| := intervalIntegral.abs_integral_le_integral_abs hh
        _ ≤ ∫ _v in (0 : ℝ)..h, (1 : ℝ) := by
            apply intervalIntegral.integral_mono_on hh
            · exact ((Real.continuous_sin.comp (continuous_const.add continuous_id)).neg.abs).intervalIntegrable _ _
            · exact intervalIntegrable_const
            · intro v _; rw [abs_neg]; exact Real.abs_sin_le_one _
        _ = h := by simp
    · rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonpos hh]
      calc |∫ v in h..(0 : ℝ), -Real.sin (a + v)|
          ≤ ∫ v in h..(0 : ℝ), |-Real.sin (a + v)| := intervalIntegral.abs_integral_le_integral_abs hh
        _ ≤ ∫ _v in h..(0 : ℝ), (1 : ℝ) := by
            apply intervalIntegral.integral_mono_on hh
            · exact ((Real.continuous_sin.comp (continuous_const.add continuous_id)).neg.abs).intervalIntegrable _ _
            · exact intervalIntegrable_const
            · intro v _; rw [abs_neg]; exact Real.abs_sin_le_one _
        _ = -h := by simp
  | succ d ih =>
    have hcont_tail : Continuous (cosTail d (a + Real.pi / 2)) := by unfold cosTail; fun_prop
    have hftc : cosTail (d + 1) a h = ∫ v in (0 : ℝ)..h, cosTail d (a + Real.pi / 2) v := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun v _ => hasDerivAt_cosTail_succ d a v) (hcont_tail.intervalIntegrable 0 h)
      rw [cosTail_zero_eval, sub_zero] at h1; exact h1.symm
    rw [hftc]
    have hpow_int : ∀ x : ℝ, 0 ≤ x →
        ∫ v in (0 : ℝ)..x, v ^ (d + 1) / ((d + 1).factorial : ℝ) =
          x ^ (d + 2) / ((d + 2).factorial : ℝ) := by
      intro x _
      rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
      have hfac : (((d + 2).factorial : ℕ) : ℝ) = ((d + 2 : ℕ) : ℝ) * ((d + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hd2 : ((d + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hfac_ne : ((d + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hfac]; field_simp; push_cast; ring
    rcases le_total 0 h with hh | hh
    · rw [abs_of_nonneg hh]
      calc |∫ v in (0 : ℝ)..h, cosTail d (a + Real.pi / 2) v|
          ≤ ∫ v in (0 : ℝ)..h, |cosTail d (a + Real.pi / 2) v| := intervalIntegral.abs_integral_le_integral_abs hh
        _ ≤ ∫ v in (0 : ℝ)..h, v ^ (d + 1) / ((d + 1).factorial : ℝ) := by
            apply intervalIntegral.integral_mono_on hh
            · exact hcont_tail.abs.intervalIntegrable _ _
            · exact ((continuous_pow (d + 1)).div_const _).intervalIntegrable _ _
            · intro v hv; have := ih (a + Real.pi / 2) v; rwa [abs_of_nonneg hv.1] at this
        _ = h ^ (d + 2) / ((d + 2).factorial : ℝ) := hpow_int h hh
    · rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonpos hh]
      calc |∫ v in h..(0 : ℝ), cosTail d (a + Real.pi / 2) v|
          ≤ ∫ v in h..(0 : ℝ), |cosTail d (a + Real.pi / 2) v| := intervalIntegral.abs_integral_le_integral_abs hh
        _ ≤ ∫ v in h..(0 : ℝ), (-v) ^ (d + 1) / ((d + 1).factorial : ℝ) := by
            apply intervalIntegral.integral_mono_on hh
            · exact hcont_tail.abs.intervalIntegrable _ _
            · exact ((continuous_neg.pow (d + 1)).div_const _).intervalIntegrable _ _
            · intro v hv; have := ih (a + Real.pi / 2) v; rwa [abs_of_nonpos hv.2] at this
        _ = (-h) ^ (d + 2) / ((d + 2).factorial : ℝ) := by
            have hneg := intervalIntegral.integral_comp_neg (a := h) (b := 0)
              (fun u => u ^ (d + 1) / ((d + 1).factorial : ℝ))
            rw [neg_zero] at hneg
            have heq : (fun v => (-v) ^ (d + 1) / ((d + 1).factorial : ℝ)) =
                fun v => (fun u => u ^ (d + 1) / ((d + 1).factorial : ℝ)) (-v) := rfl
            rw [heq, hneg, hpow_int (-h) (by linarith)]

def cosSmallIv (Y : Iv) : Iv :=
  let Y2 := Y.sq
  let acc := Iv.ofRat (-1) 6402373705728000
  let acc := (Iv.ofRat 1 20922789888000).add (Y2.mul acc)
  let acc := (Iv.ofRat (-1) 87178291200).add (Y2.mul acc)
  let acc := (Iv.ofRat 1 479001600).add (Y2.mul acc)
  let acc := (Iv.ofRat (-1) 3628800).add (Y2.mul acc)
  let acc := (Iv.ofRat 1 40320).add (Y2.mul acc)
  let acc := (Iv.ofRat (-1) 720).add (Y2.mul acc)
  let acc := (Iv.ofRat 1 24).add (Y2.mul acc)
  let acc := (Iv.ofRat (-1) 2).add (Y2.mul acc)
  let acc := (Iv.ofInt 1).add (Y2.mul acc)
  Iv.clampUnit ⟨acc.lo - 1, acc.hi + 1⟩

def sinSmallIv (Y : Iv) : Iv :=
  let Y2 := Y.sq
  let acc := Iv.ofRat 1 355687428096000
  let acc := (Iv.ofRat (-1) 1307674368000).add (Y2.mul acc)
  let acc := (Iv.ofRat 1 6227020800).add (Y2.mul acc)
  let acc := (Iv.ofRat (-1) 39916800).add (Y2.mul acc)
  let acc := (Iv.ofRat 1 362880).add (Y2.mul acc)
  let acc := (Iv.ofRat (-1) 5040).add (Y2.mul acc)
  let acc := (Iv.ofRat 1 120).add (Y2.mul acc)
  let acc := (Iv.ofRat (-1) 6).add (Y2.mul acc)
  let acc := (Iv.ofInt 1).add (Y2.mul acc)
  let res := Y.mul acc
  Iv.clampUnit ⟨res.lo - 1, res.hi + 1⟩

def fiveFourthsScale : Int := 351843720888320

def cosSinIv (A : Iv) : Iv × Iv :=
  let mid2 := A.lo + A.hi
  let step2 := 2 * piHalfIv.lo
  let k := (mid2 + piHalfIv.lo) / step2
  let J := A.sub (piHalfIv.scaleInt k)
  if -fiveFourthsScale ≤ J.lo && J.hi ≤ fiveFourthsScale then
    let c := cosSmallIv J
    let s := sinSmallIv J
    match k % 4 with
    | 0 => (c, s)
    | 1 => (s.neg, c)
    | 2 => (c.neg, s.neg)
    | _ => (s, c.neg)
  else
    (⟨-SCALE, SCALE⟩, ⟨-SCALE, SCALE⟩)

def cosIv (A : Iv) : Iv := (cosSinIv A).1
def sinIv (A : Iv) : Iv := (cosSinIv A).2

private lemma mem_widen_one {x y : ℝ} {A : Iv} (hy : A.Mem y) (hxy : |x - y| ≤ 1 / scaleR) :
    Iv.Mem x ⟨A.lo - 1, A.hi + 1⟩ := by
  unfold Iv.Mem at *
  have h1 := abs_sub_le_iff.mp hxy
  push_cast
  rw [sub_div, add_div]
  constructor <;> linarith

private lemma cos_pi_div_two_mul_nat (m : ℕ) :
    Real.cos ((m : ℝ) * (Real.pi / 2)) =
      if m % 2 = 1 then 0 else if (m / 2) % 2 = 0 then 1 else -1 := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have h1 : (2 * k) % 2 ≠ 1 := by omega
    have h2 : (2 * k) / 2 = k := by omega
    simp only [h1, ite_false, h2]
    have harg : ((2 * k : ℕ) : ℝ) * (Real.pi / 2) = (k : ℝ) * Real.pi := by push_cast; ring
    rw [harg, Real.cos_nat_mul_pi]
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · have h3 : (2 * j) % 2 = 0 := by omega
      simp [h3, pow_mul]
    · have _ : (2 * j + 1) % 2 ≠ 0 := by omega
      simp [pow_succ, pow_mul]
  · have h1 : (2 * k + 1) % 2 = 1 := by omega
    simp only [h1, ite_true]
    have harg : ((2 * k + 1 : ℕ) : ℝ) * (Real.pi / 2) = (k : ℝ) * Real.pi + Real.pi / 2 := by push_cast; ring
    rw [harg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]

lemma mem_cosSmallIv {y : ℝ} {Y : Iv} (hY : Y.Mem y)
    (hlo : -fiveFourthsScale ≤ Y.lo) (hhi : Y.hi ≤ fiveFourthsScale) :
    (cosSmallIv Y).Mem (Real.cos y) := by
  have hy_abs : |y| ≤ 5 / 4 := by
    have h1 : (-fiveFourthsScale : ℝ) / scaleR = -(5 / 4 : ℝ) := by
      unfold fiveFourthsScale scaleR SCALE; norm_num
    have h2 : (fiveFourthsScale : ℝ) / scaleR = (5 / 4 : ℝ) := by
      unfold fiveFourthsScale scaleR SCALE; norm_num
    have hlo' : -(5 / 4 : ℝ) ≤ (Y.lo : ℝ) / scaleR := by
      rw [← h1]; exact div_le_div_of_nonneg_right (by exact_mod_cast hlo) scaleR_pos.le
    have hhi' : (Y.hi : ℝ) / scaleR ≤ 5 / 4 := by
      rw [← h2]; exact div_le_div_of_nonneg_right (by exact_mod_cast hhi) scaleR_pos.le
    rw [abs_le]; exact ⟨hlo'.trans hY.1, hY.2.trans hhi'⟩
  have htail := abs_cosTail_le 19 0 y
  unfold cosTail at htail
  rw [zero_add] at htail
  have hsum : ∑ m ∈ Finset.range 20, Real.cos (0 + (m : ℝ) * (Real.pi / 2)) * y ^ m / (m.factorial : ℝ) =
      1 + y * y * (-(1 : ℝ) / 2 + y * y * (1 / 24 + y * y * (-(1 : ℝ) / 720 + y * y * (1 / 40320 +
      y * y * (-(1 : ℝ) / 3628800 + y * y * (1 / 479001600 + y * y * (-(1 : ℝ) / 87178291200 +
      y * y * (1 / 20922789888000 + y * y * (-(1 : ℝ) / 6402373705728000))))))))) := by
    simp only [zero_add, cos_pi_div_two_mul_nat, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]; ring
  rw [hsum] at htail
  have hrem : |y| ^ 20 / ((20 : ℕ).factorial : ℝ) ≤ 1 / scaleR := by
    have hp : |y| ^ 20 ≤ (5 / 4 : ℝ) ^ 20 := pow_le_pow_left₀ (abs_nonneg _) hy_abs 20
    have hnum : (5 / 4 : ℝ) ^ 20 / ((20 : ℕ).factorial : ℝ) ≤ 1 / scaleR := by
      unfold scaleR SCALE; norm_num [Nat.factorial]
    exact (div_le_div_of_nonneg_right hp (by positivity)).trans hnum
  have hY2 : Y.sq.Mem (y * y) := Iv.mem_sq hY
  have hpoly :
      ((Iv.ofInt 1).add (Y.sq.mul ((Iv.ofRat (-1) 2).add (Y.sq.mul ((Iv.ofRat 1 24).add (Y.sq.mul
      ((Iv.ofRat (-1) 720).add (Y.sq.mul ((Iv.ofRat 1 40320).add (Y.sq.mul ((Iv.ofRat (-1) 3628800).add
      (Y.sq.mul ((Iv.ofRat 1 479001600).add (Y.sq.mul ((Iv.ofRat (-1) 87178291200).add (Y.sq.mul
      ((Iv.ofRat 1 20922789888000).add (Y.sq.mul (Iv.ofRat (-1) 6402373705728000))))))))))))))))))).Mem
      (1 + y * y * (-(1 : ℝ) / 2 + y * y * (1 / 24 + y * y * (-(1 : ℝ) / 720 + y * y * (1 / 40320 +
      y * y * (-(1 : ℝ) / 3628800 + y * y * (1 / 479001600 + y * y * (-(1 : ℝ) / 87178291200 +
      y * y * (1 / 20922789888000 + y * y * (-(1 : ℝ) / 6402373705728000)))))))))) := by
    have h0 := Iv.mem_ofRat (-1) (q := 6402373705728000) (by decide)
    have h1 := Iv.mem_add (Iv.mem_ofRat 1 (q := 20922789888000) (by decide)) (Iv.mem_mul hY2 h0)
    have h2 := Iv.mem_add (Iv.mem_ofRat (-1) (q := 87178291200) (by decide)) (Iv.mem_mul hY2 h1)
    have h3 := Iv.mem_add (Iv.mem_ofRat 1 (q := 479001600) (by decide)) (Iv.mem_mul hY2 h2)
    have h4 := Iv.mem_add (Iv.mem_ofRat (-1) (q := 3628800) (by decide)) (Iv.mem_mul hY2 h3)
    have h5 := Iv.mem_add (Iv.mem_ofRat 1 (q := 40320) (by decide)) (Iv.mem_mul hY2 h4)
    have h6 := Iv.mem_add (Iv.mem_ofRat (-1) (q := 720) (by decide)) (Iv.mem_mul hY2 h5)
    have h7 := Iv.mem_add (Iv.mem_ofRat 1 (q := 24) (by decide)) (Iv.mem_mul hY2 h6)
    have h8 := Iv.mem_add (Iv.mem_ofRat (-1) (q := 2) (by decide)) (Iv.mem_mul hY2 h7)
    convert Iv.mem_add (Iv.mem_ofInt 1) (Iv.mem_mul hY2 h8) using 1; norm_num
  unfold cosSmallIv
  exact Iv.mem_clampUnit (mem_widen_one hpoly (htail.trans hrem)) (Real.neg_one_le_cos y) (Real.cos_le_one y)

lemma mem_sinSmallIv {y : ℝ} {Y : Iv} (hY : Y.Mem y)
    (hlo : -fiveFourthsScale ≤ Y.lo) (hhi : Y.hi ≤ fiveFourthsScale) :
    (sinSmallIv Y).Mem (Real.sin y) := by
  have hy_abs : |y| ≤ 5 / 4 := by
    have h1 : (-fiveFourthsScale : ℝ) / scaleR = -(5 / 4 : ℝ) := by
      unfold fiveFourthsScale scaleR SCALE; norm_num
    have h2 : (fiveFourthsScale : ℝ) / scaleR = (5 / 4 : ℝ) := by
      unfold fiveFourthsScale scaleR SCALE; norm_num
    have hlo' : -(5 / 4 : ℝ) ≤ (Y.lo : ℝ) / scaleR := by
      rw [← h1]; exact div_le_div_of_nonneg_right (by exact_mod_cast hlo) scaleR_pos.le
    have hhi' : (Y.hi : ℝ) / scaleR ≤ 5 / 4 := by
      rw [← h2]; exact div_le_div_of_nonneg_right (by exact_mod_cast hhi) scaleR_pos.le
    rw [abs_le]; exact ⟨hlo'.trans hY.1, hY.2.trans hhi'⟩
  have htail := abs_cosTail_le 18 (-(Real.pi / 2)) y
  unfold cosTail at htail
  have hcos_sin : Real.cos (-(Real.pi / 2) + y) = Real.sin y := by
    have : -(Real.pi / 2) + y = y - Real.pi / 2 := by ring
    rw [this, Real.cos_sub_pi_div_two]
  rw [hcos_sin] at htail
  have hterm_shift : ∀ m : ℕ, Real.cos (-(Real.pi / 2) + (m : ℝ) * (Real.pi / 2)) =
      if m = 0 then 0 else Real.cos (((m - 1 : ℕ) : ℝ) * (Real.pi / 2)) := by
    intro m
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      have harg : -(Real.pi / 2) + ((k + 1 : ℕ) : ℝ) * (Real.pi / 2) = (k : ℝ) * (Real.pi / 2) := by push_cast; ring
      rw [harg]
  have hsum : ∑ m ∈ Finset.range 19, Real.cos (-(Real.pi / 2) + (m : ℝ) * (Real.pi / 2)) * y ^ m / (m.factorial : ℝ) =
      y * (1 + y * y * (-(1 : ℝ) / 6 + y * y * (1 / 120 + y * y * (-(1 : ℝ) / 5040 + y * y * (1 / 362880 +
      y * y * (-(1 : ℝ) / 39916800 + y * y * (1 / 6227020800 + y * y * (-(1 : ℝ) / 1307674368000 +
      y * y * (1 / 355687428096000))))))))) := by
    simp only [hterm_shift, cos_pi_div_two_mul_nat, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]; ring
  rw [hsum] at htail
  have hrem : |y| ^ 19 / ((19 : ℕ).factorial : ℝ) ≤ 1 / scaleR := by
    have hp : |y| ^ 19 ≤ (5 / 4 : ℝ) ^ 19 := pow_le_pow_left₀ (abs_nonneg _) hy_abs 19
    have hnum : (5 / 4 : ℝ) ^ 19 / ((19 : ℕ).factorial : ℝ) ≤ 1 / scaleR := by
      unfold scaleR SCALE; norm_num [Nat.factorial]
    exact (div_le_div_of_nonneg_right hp (by positivity)).trans hnum
  have hY2 : Y.sq.Mem (y * y) := Iv.mem_sq hY
  have hpoly :
      (Y.mul ((Iv.ofInt 1).add (Y.sq.mul ((Iv.ofRat (-1) 6).add (Y.sq.mul ((Iv.ofRat 1 120).add (Y.sq.mul
      ((Iv.ofRat (-1) 5040).add (Y.sq.mul ((Iv.ofRat 1 362880).add (Y.sq.mul ((Iv.ofRat (-1) 39916800).add
      (Y.sq.mul ((Iv.ofRat 1 6227020800).add (Y.sq.mul ((Iv.ofRat (-1) 1307674368000).add
      (Y.sq.mul (Iv.ofRat 1 355687428096000)))))))))))))))))).Mem
      (y * (1 + y * y * (-(1 : ℝ) / 6 + y * y * (1 / 120 + y * y * (-(1 : ℝ) / 5040 + y * y * (1 / 362880 +
      y * y * (-(1 : ℝ) / 39916800 + y * y * (1 / 6227020800 + y * y * (-(1 : ℝ) / 1307674368000 +
      y * y * (1 / 355687428096000)))))))))) := by
    have h0 := Iv.mem_ofRat 1 (q := 355687428096000) (by decide)
    have h1 := Iv.mem_add (Iv.mem_ofRat (-1) (q := 1307674368000) (by decide)) (Iv.mem_mul hY2 h0)
    have h2 := Iv.mem_add (Iv.mem_ofRat 1 (q := 6227020800) (by decide)) (Iv.mem_mul hY2 h1)
    have h3 := Iv.mem_add (Iv.mem_ofRat (-1) (q := 39916800) (by decide)) (Iv.mem_mul hY2 h2)
    have h4 := Iv.mem_add (Iv.mem_ofRat 1 (q := 362880) (by decide)) (Iv.mem_mul hY2 h3)
    have h5 := Iv.mem_add (Iv.mem_ofRat (-1) (q := 5040) (by decide)) (Iv.mem_mul hY2 h4)
    have h6 := Iv.mem_add (Iv.mem_ofRat 1 (q := 120) (by decide)) (Iv.mem_mul hY2 h5)
    have h7 := Iv.mem_add (Iv.mem_ofRat (-1) (q := 6) (by decide)) (Iv.mem_mul hY2 h6)
    have h8 := Iv.mem_add (Iv.mem_ofInt 1) (Iv.mem_mul hY2 h7)
    convert Iv.mem_mul hY h8 using 1; norm_num
  unfold sinSmallIv
  exact Iv.mem_clampUnit (mem_widen_one hpoly (htail.trans hrem)) (Real.neg_one_le_sin y) (Real.sin_le_one y)

private lemma cos_sin_add_int_mul_pi_div_two (y : ℝ) (k : Int) :
    (Real.cos (y + (k : ℝ) * (Real.pi / 2)) =
      match k % 4 with
      | 0 => Real.cos y
      | 1 => -Real.sin y
      | 2 => -Real.cos y
      | _ => Real.sin y) ∧
    (Real.sin (y + (k : ℝ) * (Real.pi / 2)) =
      match k % 4 with
      | 0 => Real.sin y
      | 1 => Real.cos y
      | 2 => -Real.sin y
      | _ => -Real.cos y) := by
  have hk_eq : k = 4 * (k / 4) + k % 4 := (Int.mul_ediv_add_emod k 4).symm
  have hmod_ge : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
  have hmod_lt : k % 4 < 4 := Int.emod_lt_of_pos k (by decide)
  have hper : ∀ z : ℝ, Real.cos (z + ((4 * (k / 4) : Int) : ℝ) * (Real.pi / 2)) = Real.cos z ∧
      Real.sin (z + ((4 * (k / 4) : Int) : ℝ) * (Real.pi / 2)) = Real.sin z := by
    intro z
    have harg : z + ((4 * (k / 4) : Int) : ℝ) * (Real.pi / 2) = z + ((k / 4 : Int) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg]
    exact ⟨Real.cos_add_int_mul_two_pi z (k / 4), Real.sin_add_int_mul_two_pi z (k / 4)⟩
  have hsplit : y + (k : ℝ) * (Real.pi / 2) =
      (y + ((k % 4 : Int) : ℝ) * (Real.pi / 2)) + ((4 * (k / 4) : Int) : ℝ) * (Real.pi / 2) := by
    have : (k : ℝ) = ((4 * (k / 4) : Int) : ℝ) + ((k % 4 : Int) : ℝ) := by exact_mod_cast hk_eq
    rw [this]; ring
  rw [hsplit, (hper _).1, (hper _).2]
  have hcases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · rw [h0]; simp
  · rw [h1]; simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  · rw [h2]; push_cast
    have ha : y + 2 * (Real.pi / 2) = y + Real.pi := by ring
    rw [ha, Real.cos_add_pi, Real.sin_add_pi]; exact ⟨rfl, rfl⟩
  · rw [h3]; push_cast
    have ha : y + 3 * (Real.pi / 2) = (y + Real.pi) + Real.pi / 2 := by ring
    rw [ha, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_add_pi, Real.cos_add_pi, neg_neg]
    exact ⟨rfl, rfl⟩

lemma mem_cosSinIv {x : ℝ} {A : Iv} (hA : A.Mem x) :
    (cosSinIv A).1.Mem (Real.cos x) ∧ (cosSinIv A).2.Mem (Real.sin x) := by
  unfold cosSinIv
  dsimp only
  set k : Int := (A.lo + A.hi + piHalfIv.lo) / (2 * piHalfIv.lo)
  set J : Iv := A.sub (piHalfIv.scaleInt k)
  split_ifs with hcond
  · have hJ_mem : J.Mem (x - (k : ℝ) * (Real.pi / 2)) :=
      Iv.mem_sub hA (Iv.mem_scaleInt k mem_piHalfIv)
    have hbounds : -fiveFourthsScale ≤ J.lo ∧ J.hi ≤ fiveFourthsScale := by
      simpa [Bool.and_eq_true, decide_eq_true_eq] using hcond
    have hc := mem_cosSmallIv hJ_mem hbounds.1 hbounds.2
    have hs := mem_sinSmallIv hJ_mem hbounds.1 hbounds.2
    have hx_eq : x = (x - (k : ℝ) * (Real.pi / 2)) + (k : ℝ) * (Real.pi / 2) := by ring
    have hrot := cos_sin_add_int_mul_pi_div_two (x - (k : ℝ) * (Real.pi / 2)) k
    rw [← hx_eq] at hrot
    have hmod_ge : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
    have hmod_lt : k % 4 < 4 := Int.emod_lt_of_pos k (by decide)
    have hcases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · rw [h0] at hrot ⊢; exact ⟨hrot.1.symm ▸ hc, hrot.2.symm ▸ hs⟩
    · rw [h1] at hrot ⊢; exact ⟨hrot.1.symm ▸ Iv.mem_neg hs, hrot.2.symm ▸ hc⟩
    · rw [h2] at hrot ⊢; exact ⟨hrot.1.symm ▸ Iv.mem_neg hc, hrot.2.symm ▸ Iv.mem_neg hs⟩
    · rw [h3] at hrot ⊢; exact ⟨hrot.1.symm ▸ hs, hrot.2.symm ▸ Iv.mem_neg hc⟩
  · have hneg1 : ((-SCALE : Int) : ℝ) / scaleR = -1 := by
      unfold scaleR; push_cast; rw [neg_div, div_self (by unfold SCALE; norm_num)]
    have hpos1 : ((SCALE : Int) : ℝ) / scaleR = 1 := by
      unfold scaleR; rw [div_self (by unfold SCALE; norm_num)]
    exact ⟨⟨by rw [hneg1]; exact Real.neg_one_le_cos x, by rw [hpos1]; exact Real.cos_le_one x⟩,
           ⟨by rw [hneg1]; exact Real.neg_one_le_sin x, by rw [hpos1]; exact Real.sin_le_one x⟩⟩

lemma mem_cosIv {x : ℝ} {A : Iv} (hA : A.Mem x) : (cosIv A).Mem (Real.cos x) :=
  (mem_cosSinIv hA).1

lemma mem_sinIv {x : ℝ} {A : Iv} (hA : A.Mem x) : (sinIv A).Mem (Real.sin x) :=
  (mem_cosSinIv hA).2

lemma Iv.mem_arccos_cert {x : ℝ} {A : Iv} (hA : A.Mem x) {lo hi : Int}
    (hlo0 : 0 ≤ lo) (hlo_le_hi : lo ≤ hi) (hhi_pi : hi ≤ piIv.lo)
    (hcos_lo : A.hi ≤ (cosIv ⟨lo, lo⟩).lo)
    (hcos_hi : (cosIv ⟨hi, hi⟩).hi ≤ A.lo) :
    Iv.Mem (Real.arccos x) ⟨lo, hi⟩ := by
  have hS : 0 < scaleR := scaleR_pos
  have hlo_nn : 0 ≤ (lo : ℝ) / scaleR := div_nonneg (by exact_mod_cast hlo0) hS.le
  have hlo_le_hi' : (lo : ℝ) / scaleR ≤ (hi : ℝ) / scaleR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlo_le_hi) hS.le
  have hhi_le_pi : (hi : ℝ) / scaleR ≤ Real.pi :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hhi_pi) hS.le).trans mem_piIv.1
  have hlo_le_pi : (lo : ℝ) / scaleR ≤ Real.pi := hlo_le_hi'.trans hhi_le_pi
  have hhi_nn : 0 ≤ (hi : ℝ) / scaleR := hlo_nn.trans hlo_le_hi'
  have hclo : x ≤ Real.cos ((lo : ℝ) / scaleR) := by
    have h1 := mem_cosIv (A := ⟨lo, lo⟩) (x := (lo : ℝ) / scaleR) ⟨le_rfl, le_rfl⟩
    have h2 : (A.hi : ℝ) / scaleR ≤ ((cosIv ⟨lo, lo⟩).lo : ℝ) / scaleR :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcos_lo) hS.le
    exact (hA.2.trans h2).trans h1.1
  have hchi : Real.cos ((hi : ℝ) / scaleR) ≤ x := by
    have h1 := mem_cosIv (A := ⟨hi, hi⟩) (x := (hi : ℝ) / scaleR) ⟨le_rfl, le_rfl⟩
    have h2 : ((cosIv ⟨hi, hi⟩).hi : ℝ) / scaleR ≤ (A.lo : ℝ) / scaleR :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcos_hi) hS.le
    exact (h1.2.trans h2).trans hA.1
  constructor
  · have h1 := Real.arccos_le_arccos hclo
    rwa [Real.arccos_cos hlo_nn hlo_le_pi] at h1
  · have h1 := Real.arccos_le_arccos hchi
    rwa [Real.arccos_cos hhi_nn hhi_le_pi] at h1


@[inline] def forceInt {α : Type} (x : Int) (k : Int → α) : α :=
  match x with
  | Int.ofNat n => k (Int.ofNat n)
  | Int.negSucc n => k (Int.negSucc n)

@[inline] def forceIv {α : Type} (A : Iv) (k : Iv → α) : α :=
  forceInt A.lo fun lo => forceInt A.hi fun hi => k ⟨lo, hi⟩

@[inline] def ile (a b : Int) : Bool :=
  match Int.sub b a with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

@[inline] def imin (a b : Int) : Int := if ile a b then a else b
@[inline] def imax (a b : Int) : Int := if ile a b then b else a

@[inline] def imin4 (a b c d : Int) : Int :=
  forceInt (imin a b) fun ab =>
  forceInt (imin c d) fun cd => imin ab cd

@[inline] def imax4 (a b c d : Int) : Int :=
  forceInt (imax a b) fun ab =>
  forceInt (imax c d) fun cd => imax ab cd

lemma forceInt_eq {α : Type} (x : Int) (k : Int → α) : forceInt x k = k x := by
  cases x <;> rfl

lemma forceIv_eq {α : Type} (A : Iv) (k : Iv → α) : forceIv A k = k A := by
  cases A with
  | mk lo hi => cases lo <;> cases hi <;> rfl

lemma ile_eq_true_iff (a b : Int) : ile a b = true ↔ a ≤ b := by
  unfold ile
  have hdef : Int.sub b a = b - a := rfl
  rw [hdef]
  cases h : b - a with
  | ofNat n =>
    simp only [true_iff]
    have : 0 ≤ b - a := by rw [h]; exact Int.natCast_nonneg n
    omega
  | negSucc n =>
    simp only [Bool.false_eq_true, false_iff]
    have : b - a < 0 := by rw [h]; exact Int.negSucc_lt_zero n
    omega

lemma ile_eq_decide (a b : Int) : ile a b = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · rw [(ile_eq_true_iff a b).mpr h, decide_eq_true h]
  · cases hc : ile a b
    · rw [decide_eq_false h]
    · exact absurd ((ile_eq_true_iff a b).mp hc) h

lemma imin_eq (a b : Int) : imin a b = min a b := by
  unfold imin; rw [ile_eq_decide]
  by_cases h : a ≤ b
  · simp [h]
  · simp [h, min_eq_right (by omega : b ≤ a)]

lemma imax_eq (a b : Int) : imax a b = max a b := by
  unfold imax; rw [ile_eq_decide]
  by_cases h : a ≤ b
  · simp [h]
  · simp [h, max_eq_left (by omega : b ≤ a)]

@[inline] def fadd (A B : Iv) : Iv :=
  match A, B with
  | ⟨alo, ahi⟩, ⟨blo, bhi⟩ =>
    ⟨Int.add alo blo, Int.add ahi bhi⟩

@[inline] def fsub (A B : Iv) : Iv :=
  match A, B with
  | ⟨alo, ahi⟩, ⟨blo, bhi⟩ =>
    ⟨Int.sub alo bhi, Int.sub ahi blo⟩

@[inline] def fneg (A : Iv) : Iv :=
  match A with
  | ⟨alo, ahi⟩ =>
    ⟨Int.neg ahi, Int.neg alo⟩

@[inline] def fscale (c : Int) (A : Iv) : Iv :=
  match A with
  | ⟨alo, ahi⟩ =>
    if ile 0 c then
      ⟨Int.mul c alo, Int.mul c ahi⟩
    else
      ⟨Int.mul c ahi, Int.mul c alo⟩

@[inline] def fdivNat (A : Iv) (q : Nat) : Iv :=
  match A with
  | ⟨alo, ahi⟩ =>
    let qI : Int := Int.ofNat q
    ⟨Int.ediv alo qI, Int.neg (Int.ediv (Int.neg ahi) qI)⟩

@[inline] def fdivScale48 (n : Int) : Int :=
  match n with
  | Int.ofNat k => Int.ofNat (Nat.shiftRight k 48)
  | Int.negSucc k => Int.negSucc (Nat.shiftRight k 48)

@[inline] def cdivScale48 (n : Int) : Int :=
  Int.neg (fdivScale48 (Int.neg n))

private lemma shiftRight48_eq (k : Nat) : Nat.shiftRight k 48 = k / 281474976710656 := by
  change k >>> 48 = k / 2 ^ 48
  exact Nat.shiftRight_eq_div_pow k 48

lemma fdivScale48_eq (n : Int) : fdivScale48 n = Int.ediv n SCALE := by
  cases n with
  | ofNat k => unfold fdivScale48 SCALE; dsimp only; rw [shiftRight48_eq]; rfl
  | negSucc k => unfold fdivScale48 SCALE; dsimp only; rw [shiftRight48_eq]; rfl

lemma cdivScale48_eq (n : Int) : cdivScale48 n = Int.neg (Int.ediv (Int.neg n) SCALE) := by
  unfold cdivScale48; rw [fdivScale48_eq]

@[inline] def fmul4 (alo ahi blo bhi : Int) : Iv :=
  let p1 := Int.mul alo blo
  let p2 := Int.mul alo bhi
  let p3 := Int.mul ahi blo
  let p4 := Int.mul ahi bhi
  ⟨fdivScale48 (imin (imin p1 p2) (imin p3 p4)),
   cdivScale48 (imax (imax p1 p2) (imax p3 p4))⟩

def fmulOrdered (alo ahi blo bhi : Int) : Iv :=
  if ile 0 alo then
    let mn := if ile 0 blo then Int.mul alo blo else Int.mul ahi blo
    let mx := if ile 0 bhi then Int.mul ahi bhi else Int.mul alo bhi
    ⟨fdivScale48 mn, cdivScale48 mx⟩
  else if ile ahi 0 then
    let mn := if ile 0 bhi then Int.mul alo bhi else Int.mul ahi bhi
    let mx := if ile 0 blo then Int.mul ahi blo else Int.mul alo blo
    ⟨fdivScale48 mn, cdivScale48 mx⟩
  else if ile 0 blo then
    ⟨fdivScale48 (Int.mul alo bhi), cdivScale48 (Int.mul ahi bhi)⟩
  else if ile bhi 0 then
    ⟨fdivScale48 (Int.mul ahi blo), cdivScale48 (Int.mul alo blo)⟩
  else
    ⟨fdivScale48 (imin (Int.mul alo bhi) (Int.mul ahi blo)),
     cdivScale48 (imax (Int.mul alo blo) (Int.mul ahi bhi))⟩

def fmul (A B : Iv) : Iv :=
  match A, B with
  | ⟨alo, ahi⟩, ⟨blo, bhi⟩ =>
    if ile alo ahi && ile blo bhi then fmulOrdered alo ahi blo bhi
    else fmul4 alo ahi blo bhi

def fmulSign (A B : Iv) : Iv :=
  match A, B with
  | ⟨alo, ahi⟩, ⟨blo, bhi⟩ => fmulOrdered alo ahi blo bhi

@[inline] def fsq (A : Iv) : Iv :=
  match A with
  | ⟨alo, ahi⟩ =>
    if ile 0 alo then
      ⟨fdivScale48 (Int.mul alo alo), cdivScale48 (Int.mul ahi ahi)⟩
    else if ile ahi 0 then
      ⟨fdivScale48 (Int.mul ahi ahi), cdivScale48 (Int.mul alo alo)⟩
    else
      ⟨0, cdivScale48 (imax (Int.mul alo alo) (Int.mul ahi ahi))⟩

@[inline] def fdivPos (A B : Iv) : Iv :=
  match A, B with
  | ⟨alo, ahi⟩, ⟨blo, bhi⟩ =>
    let p1 := Int.mul alo SCALE
    let p2 := Int.mul ahi SCALE
    let lo := if ile 0 alo then Int.ediv p1 bhi else Int.ediv p1 blo
    let hi := if ile 0 ahi then Int.neg (Int.ediv (Int.neg p2) blo)
              else Int.neg (Int.ediv (Int.neg p2) bhi)
    ⟨lo, hi⟩

@[inline] def fclampUnit (A : Iv) : Iv :=
  match A with
  | ⟨alo, ahi⟩ =>
    ⟨imax (-SCALE) alo, imin SCALE ahi⟩

lemma fadd_eq (A B : Iv) : fadd A B = A.add B := by
  cases A; cases B; rfl
lemma fsub_eq (A B : Iv) : fsub A B = A.sub B := by
  cases A; cases B; rfl
lemma fneg_eq (A : Iv) : fneg A = A.neg := by
  cases A; rfl
lemma fdivNat_eq (A : Iv) (q : Nat) : fdivNat A q = A.divNat q := by
  cases A; rfl

lemma fscale_eq (c : Int) (A : Iv) : fscale c A = A.scaleInt c := by
  cases A; unfold fscale Iv.scaleInt; dsimp only; rw [ile_eq_decide]
  by_cases h : 0 ≤ c
  · simp only [h, decide_true, ↓reduceIte]; rfl
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl

private lemma fmul4_eq (alo ahi blo bhi : Int) :
    fmul4 alo ahi blo bhi = Iv.mul ⟨alo, ahi⟩ ⟨blo, bhi⟩ := by
  simp only [fmul4, Iv.mul, fdivScale, cdivScale, fdivScale48_eq, cdivScale48_eq, imin_eq, imax_eq]; rfl

private lemma fmulOrdered_eq {alo ahi blo bhi : Int} (halo : alo ≤ ahi) (hblo : blo ≤ bhi) :
    fmulOrdered alo ahi blo bhi = Iv.mul ⟨alo, ahi⟩ ⟨blo, bhi⟩ := by
  have hmin_l : ∀ a b c d : Int, a ≤ b → a ≤ c → a ≤ d → a = min (min a b) (min c d) := fun a b c d h1 h2 h3 =>
    le_antisymm (le_min (le_min le_rfl h1) (le_min h2 h3)) ((min_le_left _ _).trans (min_le_left _ _))
  have hmin_c : ∀ a b c d : Int, c ≤ a → c ≤ b → c ≤ d → c = min (min a b) (min c d) := fun a b c d h1 h2 h3 =>
    le_antisymm (le_min (le_min h1 h2) (le_min le_rfl h3)) ((min_le_right _ _).trans (min_le_left _ _))
  have hmin_b : ∀ a b c d : Int, b ≤ a → b ≤ c → b ≤ d → b = min (min a b) (min c d) := fun a b c d h1 h2 h3 =>
    le_antisymm (le_min (le_min h1 le_rfl) (le_min h2 h3)) ((min_le_left _ _).trans (min_le_right _ _))
  have hmin_d : ∀ a b c d : Int, d ≤ a → d ≤ b → d ≤ c → d = min (min a b) (min c d) := fun a b c d h1 h2 h3 =>
    le_antisymm (le_min (le_min h1 h2) (le_min h3 le_rfl)) ((min_le_right _ _).trans (min_le_right _ _))
  have hmax_d : ∀ a b c d : Int, a ≤ d → b ≤ d → c ≤ d → d = max (max a b) (max c d) := fun a b c d h1 h2 h3 =>
    le_antisymm ((le_max_right _ _).trans (le_max_right _ _)) (max_le (max_le h1 h2) (max_le h3 le_rfl))
  have hmax_b : ∀ a b c d : Int, a ≤ b → c ≤ b → d ≤ b → b = max (max a b) (max c d) := fun a b c d h1 h2 h3 =>
    le_antisymm ((le_max_right _ _).trans (le_max_left _ _)) (max_le (max_le h1 le_rfl) (max_le h2 h3))
  have hmax_c : ∀ a b c d : Int, a ≤ c → b ≤ c → d ≤ c → c = max (max a b) (max c d) := fun a b c d h1 h2 h3 =>
    le_antisymm ((le_max_left _ _).trans (le_max_right _ _)) (max_le (max_le h1 h2) (max_le le_rfl h3))
  have hmax_a : ∀ a b c d : Int, b ≤ a → c ≤ a → d ≤ a → a = max (max a b) (max c d) := fun a b c d h1 h2 h3 =>
    le_antisymm ((le_max_left _ _).trans (le_max_left _ _)) (max_le (max_le le_rfl h1) (max_le h2 h3))
  unfold fmulOrdered Iv.mul fdivScale cdivScale
  dsimp only
  simp only [ile_eq_decide]
  by_cases ha0 : 0 ≤ alo
  · simp only [ha0, decide_true, ↓reduceIte, fdivScale48_eq, cdivScale48_eq]
    have hlo_eq : (if decide (0 ≤ blo) = true then Int.mul alo blo else Int.mul ahi blo) =
        min (min (alo * blo) (alo * bhi)) (min (ahi * blo) (ahi * bhi)) := by
      by_cases hb : 0 ≤ blo
      · simp only [hb, decide_true, ↓reduceIte]
        have h1 : alo * blo ≤ alo * bhi := Int.mul_le_mul_of_nonneg_left hblo ha0
        have h2 : alo * blo ≤ ahi * blo := Int.mul_le_mul_of_nonneg_right halo hb
        have h3 : alo * blo ≤ ahi * bhi := le_trans h1 (Int.mul_le_mul_of_nonneg_right halo (le_trans hb hblo))
        exact hmin_l _ _ _ _ h1 h2 h3
      · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hbn : blo ≤ 0 := by omega
        have h1 : ahi * blo ≤ alo * blo := Int.mul_le_mul_of_nonpos_right halo hbn
        have h2 : ahi * blo ≤ ahi * bhi := Int.mul_le_mul_of_nonneg_left hblo (le_trans ha0 halo)
        have h3 : ahi * blo ≤ alo * bhi := le_trans h1 (Int.mul_le_mul_of_nonneg_left hblo ha0)
        exact hmin_c _ _ _ _ h1 h3 h2
    have hhi_eq : (if decide (0 ≤ bhi) = true then Int.mul ahi bhi else Int.mul alo bhi) =
        max (max (alo * blo) (alo * bhi)) (max (ahi * blo) (ahi * bhi)) := by
      by_cases hb : 0 ≤ bhi
      · simp only [hb, decide_true, ↓reduceIte]
        have h1 : alo * bhi ≤ ahi * bhi := Int.mul_le_mul_of_nonneg_right halo hb
        have h2 : ahi * blo ≤ ahi * bhi := Int.mul_le_mul_of_nonneg_left hblo (le_trans ha0 halo)
        have h3 : alo * blo ≤ ahi * bhi := le_trans (Int.mul_le_mul_of_nonneg_left hblo ha0) h1
        exact hmax_d _ _ _ _ h3 h1 h2
      · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hbn : bhi ≤ 0 := by omega
        have h1 : ahi * bhi ≤ alo * bhi := Int.mul_le_mul_of_nonpos_right halo hbn
        have h2 : alo * blo ≤ alo * bhi := Int.mul_le_mul_of_nonneg_left hblo ha0
        have h3 : ahi * blo ≤ alo * bhi := le_trans (Int.mul_le_mul_of_nonneg_left hblo (le_trans ha0 halo)) h1
        exact hmax_b _ _ _ _ h2 h3 h1
    rw [hlo_eq, hhi_eq]; rfl
  · simp only [ha0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases ha1 : ahi ≤ 0
    · simp only [ha1, decide_true, ↓reduceIte, fdivScale48_eq, cdivScale48_eq]
      have hlo_eq : (if decide (0 ≤ bhi) = true then Int.mul alo bhi else Int.mul ahi bhi) =
          min (min (alo * blo) (alo * bhi)) (min (ahi * blo) (ahi * bhi)) := by
        by_cases hb : 0 ≤ bhi
        · simp only [hb, decide_true, ↓reduceIte]
          have h1 : alo * bhi ≤ ahi * bhi := mul_le_mul_of_nonneg_right halo hb
          have h2 : alo * bhi ≤ alo * blo := mul_le_mul_of_nonpos_left hblo (le_trans halo ha1)
          have h3 : alo * bhi ≤ ahi * blo := le_trans h1 (mul_le_mul_of_nonpos_left hblo ha1)
          exact hmin_b _ _ _ _ h2 h3 h1
        · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hbn : bhi ≤ 0 := by omega
          have h1 : ahi * bhi ≤ alo * bhi := mul_le_mul_of_nonpos_right halo hbn
          have h2 : ahi * bhi ≤ ahi * blo := mul_le_mul_of_nonpos_left hblo ha1
          have h3 : ahi * bhi ≤ alo * blo := le_trans h1 (mul_le_mul_of_nonpos_left hblo (le_trans halo ha1))
          exact hmin_d _ _ _ _ h3 h1 h2
      have hhi_eq : (if decide (0 ≤ blo) = true then Int.mul ahi blo else Int.mul alo blo) =
          max (max (alo * blo) (alo * bhi)) (max (ahi * blo) (ahi * bhi)) := by
        by_cases hb : 0 ≤ blo
        · simp only [hb, decide_true, ↓reduceIte]
          have h1 : alo * blo ≤ ahi * blo := mul_le_mul_of_nonneg_right halo hb
          have h2 : ahi * bhi ≤ ahi * blo := mul_le_mul_of_nonpos_left hblo ha1
          have h3 : alo * bhi ≤ ahi * blo := le_trans (mul_le_mul_of_nonpos_left hblo (le_trans halo ha1)) h1
          exact hmax_c _ _ _ _ h1 h3 h2
        · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hbn : blo ≤ 0 := by omega
          have h1 : ahi * blo ≤ alo * blo := mul_le_mul_of_nonpos_right halo hbn
          have h2 : alo * bhi ≤ alo * blo := mul_le_mul_of_nonpos_left hblo (le_trans halo ha1)
          have h3 : ahi * bhi ≤ alo * blo := le_trans (mul_le_mul_of_nonpos_left hblo ha1) h1
          exact hmax_a _ _ _ _ h2 h1 h3
      rw [hlo_eq, hhi_eq]; rfl
    · simp only [ha1, decide_false, Bool.false_eq_true, ↓reduceIte]
      have halo_n : alo ≤ 0 := by omega
      have hahi_p : 0 ≤ ahi := by omega
      by_cases hb0 : 0 ≤ blo
      · simp only [hb0, decide_true, ↓reduceIte, fdivScale48_eq, cdivScale48_eq]
        have hbhi_p : 0 ≤ bhi := le_trans hb0 hblo
        have hlo_eq : Int.mul alo bhi = min (min (alo * blo) (alo * bhi)) (min (ahi * blo) (ahi * bhi)) := by
          have h1 : alo * bhi ≤ alo * blo := mul_le_mul_of_nonpos_left hblo halo_n
          have h2 : alo * bhi ≤ ahi * blo := le_trans (mul_nonpos_of_nonpos_of_nonneg halo_n hbhi_p) (mul_nonneg hahi_p hb0)
          have h3 : alo * bhi ≤ ahi * bhi := mul_le_mul_of_nonneg_right halo hbhi_p
          exact hmin_b _ _ _ _ h1 h2 h3
        have hhi_eq : Int.mul ahi bhi = max (max (alo * blo) (alo * bhi)) (max (ahi * blo) (ahi * bhi)) := by
          have h1 : alo * blo ≤ ahi * bhi := le_trans (mul_nonpos_of_nonpos_of_nonneg halo_n hb0) (mul_nonneg hahi_p hbhi_p)
          have h2 : alo * bhi ≤ ahi * bhi := mul_le_mul_of_nonneg_right halo hbhi_p
          have h3 : ahi * blo ≤ ahi * bhi := mul_le_mul_of_nonneg_left hblo hahi_p
          exact hmax_d _ _ _ _ h1 h2 h3
        rw [hlo_eq, hhi_eq]; rfl
      · simp only [hb0, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hb1 : bhi ≤ 0
        · simp only [hb1, decide_true, ↓reduceIte, fdivScale48_eq, cdivScale48_eq]
          have hblo_n : blo ≤ 0 := le_trans hblo hb1
          have hlo_eq : Int.mul ahi blo = min (min (alo * blo) (alo * bhi)) (min (ahi * blo) (ahi * bhi)) := by
            have h1 : ahi * blo ≤ alo * blo := mul_le_mul_of_nonpos_right halo hblo_n
            have h2 : ahi * blo ≤ alo * bhi := le_trans (mul_nonpos_of_nonneg_of_nonpos hahi_p hblo_n) (mul_nonneg_of_nonpos_of_nonpos halo_n hb1)
            have h3 : ahi * blo ≤ ahi * bhi := mul_le_mul_of_nonneg_left hblo hahi_p
            exact hmin_c _ _ _ _ h1 h2 h3
          have hhi_eq : Int.mul alo blo = max (max (alo * blo) (alo * bhi)) (max (ahi * blo) (ahi * bhi)) := by
            have h1 : alo * bhi ≤ alo * blo := mul_le_mul_of_nonpos_left hblo halo_n
            have h2 : ahi * blo ≤ alo * blo := mul_le_mul_of_nonpos_right halo hblo_n
            have h3 : ahi * bhi ≤ alo * blo := le_trans (mul_nonpos_of_nonneg_of_nonpos hahi_p hb1) (mul_nonneg_of_nonpos_of_nonpos halo_n hblo_n)
            exact hmax_a _ _ _ _ h1 h2 h3
          rw [hlo_eq, hhi_eq]; rfl
        · simp only [hb1, decide_false, Bool.false_eq_true, ↓reduceIte, fdivScale48_eq, cdivScale48_eq, imin_eq, imax_eq]
          have hblo_n : blo ≤ 0 := by omega
          have hbhi_p : 0 ≤ bhi := by omega
          have h1 : alo * bhi ≤ alo * blo := le_trans (mul_nonpos_of_nonpos_of_nonneg halo_n hbhi_p) (mul_nonneg_of_nonpos_of_nonpos halo_n hblo_n)
          have h2 : alo * bhi ≤ ahi * bhi := mul_le_mul_of_nonneg_right halo hbhi_p
          have h3 : ahi * blo ≤ alo * blo := mul_le_mul_of_nonpos_right halo hblo_n
          have h4 : ahi * blo ≤ ahi * bhi := le_trans (mul_nonpos_of_nonneg_of_nonpos hahi_p hblo_n) (mul_nonneg hahi_p hbhi_p)
          have hlo_eq : min (Int.mul alo bhi) (Int.mul ahi blo) =
              min (min (alo * blo) (alo * bhi)) (min (ahi * blo) (ahi * bhi)) := by
            change min (alo * bhi) (ahi * blo) = _
            rw [min_eq_right h1, min_eq_left h4]
          have hhi_eq : max (Int.mul alo blo) (Int.mul ahi bhi) =
              max (max (alo * blo) (alo * bhi)) (max (ahi * blo) (ahi * bhi)) := by
            change max (alo * blo) (ahi * bhi) = _
            rw [max_eq_left h1, max_eq_right h4]
          rw [hlo_eq, hhi_eq]; rfl

lemma fmul_eq (A B : Iv) : fmul A B = A.mul B := by
  cases A with | mk alo ahi =>
  cases B with | mk blo bhi =>
  unfold fmul; dsimp only
  simp only [ile_eq_decide]
  by_cases ha : alo ≤ ahi
  · by_cases hb : blo ≤ bhi
    · simp only [ha, hb, decide_true, Bool.and_self, ↓reduceIte]
      exact fmulOrdered_eq ha hb
    · simp only [ha, hb, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact fmul4_eq alo ahi blo bhi
  · simp only [ha, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact fmul4_eq alo ahi blo bhi

lemma mem_fmulSign {x y : ℝ} {A B : Iv} (hx : A.Mem x) (hy : B.Mem y) :
    (fmulSign A B).Mem (x * y) := by
  cases A with | mk alo ahi =>
  cases B with | mk blo bhi =>
  have hS : 0 < scaleR := scaleR_pos
  have halo : alo ≤ ahi := Int.cast_le.mp ((div_le_div_iff_of_pos_right hS).mp (hx.1.trans hx.2))
  have hblo : blo ≤ bhi := Int.cast_le.mp ((div_le_div_iff_of_pos_right hS).mp (hy.1.trans hy.2))
  unfold fmulSign; dsimp only
  rw [fmulOrdered_eq halo hblo]
  exact Iv.mem_mul hx hy

lemma fsq_eq (A : Iv) : fsq A = A.sq := by
  cases A with | mk alo ahi =>
  unfold fsq Iv.sq fdivScale cdivScale; dsimp only
  rw [ile_eq_decide, ile_eq_decide]
  by_cases h1 : 0 ≤ alo
  · simp only [h1, decide_true, ↓reduceIte, fdivScale48_eq, cdivScale48_eq]; rfl
  · by_cases h2 : ahi ≤ 0
    · simp only [h1, h2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, fdivScale48_eq, cdivScale48_eq]; rfl
    · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte, cdivScale48_eq, imax_eq]; rfl

lemma fdivPos_eq (A B : Iv) : fdivPos A B = A.divPos B := by
  cases A with | mk alo ahi =>
  cases B with | mk blo bhi =>
  unfold fdivPos Iv.divPos; dsimp only
  simp only [ile_eq_decide]
  by_cases h1 : 0 ≤ alo <;> by_cases h2 : 0 ≤ ahi
  · simp only [h1, h2, decide_true, ↓reduceIte]; rfl
  · simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl

lemma fclampUnit_eq (A : Iv) : fclampUnit A = A.clampUnit := by
  cases A; simp only [fclampUnit, Iv.clampUnit, imax_eq, imin_eq]

def cCos0 : Iv := ⟨-1, 0⟩
def cCos1 : Iv := ⟨13, 14⟩
def cCos2 : Iv := ⟨-3229, -3228⟩
def cCos3 : Iv := ⟨587628, 587629⟩
def cCos4 : Iv := ⟨-77566958, -77566957⟩
def cCos5 : Iv := ⟨6981026208, 6981026209⟩
def cCos6 : Iv := ⟨-390937467654, -390937467653⟩
def cCos7 : Iv := ⟨11728124029610, 11728124029611⟩
def cCos8 : Iv := ⟨-140737488355328, -140737488355328⟩
def ivOneLit : Iv := ⟨281474976710656, 281474976710656⟩

def cSin0 : Iv := ⟨0, 1⟩
def cSin1 : Iv := ⟨-216, -215⟩
def cSin2 : Iv := ⟨45202, 45203⟩
def cSin3 : Iv := ⟨-7051542, -7051541⟩
def cSin4 : Iv := ⟨775669578, 775669579⟩
def cSin5 : Iv := ⟨-55848209665, -55848209664⟩
def cSin6 : Iv := ⟨2345624805922, 2345624805923⟩
def cSin7 : Iv := ⟨-46912496118443, -46912496118442⟩

private lemma cCos_lit_eq :
    cCos0 = Iv.ofRat (-1) 6402373705728000 ∧ cCos1 = Iv.ofRat 1 20922789888000 ∧
    cCos2 = Iv.ofRat (-1) 87178291200 ∧ cCos3 = Iv.ofRat 1 479001600 ∧
    cCos4 = Iv.ofRat (-1) 3628800 ∧ cCos5 = Iv.ofRat 1 40320 ∧
    cCos6 = Iv.ofRat (-1) 720 ∧ cCos7 = Iv.ofRat 1 24 ∧
    cCos8 = Iv.ofRat (-1) 2 ∧ ivOneLit = Iv.ofInt 1 := by decide

private lemma cSin_lit_eq :
    cSin0 = Iv.ofRat 1 355687428096000 ∧ cSin1 = Iv.ofRat (-1) 1307674368000 ∧
    cSin2 = Iv.ofRat 1 6227020800 ∧ cSin3 = Iv.ofRat (-1) 39916800 ∧
    cSin4 = Iv.ofRat 1 362880 ∧ cSin5 = Iv.ofRat (-1) 5040 ∧
    cSin6 = Iv.ofRat 1 120 ∧ cSin7 = Iv.ofRat (-1) 6 := by decide

def fhorner (Y2 : Iv) : List Iv → Iv → Iv
  | [], acc => acc
  | c :: cs, ⟨alo, ahi⟩ =>
    match fadd c (fmul Y2 ⟨alo, ahi⟩) with
    | ⟨lo, hi⟩ => fhorner Y2 cs ⟨lo, hi⟩

def fcosSmallIv (Y : Iv) : Iv :=
  match fsq Y with
  | ⟨y2lo, y2hi⟩ =>
    match fhorner ⟨y2lo, y2hi⟩ [cCos1, cCos2, cCos3, cCos4, cCos5, cCos6, cCos7, cCos8, ivOneLit] cCos0 with
    | ⟨alo, ahi⟩ => fclampUnit ⟨Int.sub alo 1, Int.add ahi 1⟩

def fsinSmallIv (Y : Iv) : Iv :=
  match fsq Y with
  | ⟨y2lo, y2hi⟩ =>
    match fhorner ⟨y2lo, y2hi⟩ [cSin1, cSin2, cSin3, cSin4, cSin5, cSin6, cSin7, ivOneLit] cSin0 with
    | ⟨alo, ahi⟩ =>
      match fmul Y ⟨alo, ahi⟩ with
      | ⟨rlo, rhi⟩ => fclampUnit ⟨Int.sub rlo 1, Int.add rhi 1⟩

def fcosSinIv (A : Iv) : Iv × Iv :=
  match A with
  | ⟨alo, ahi⟩ =>
    forceInt (Int.ediv (Int.add (Int.add alo ahi) piHalfIv.lo) (Int.mul 2 piHalfIv.lo)) fun k =>
    match fsub ⟨alo, ahi⟩ (fscale k piHalfIv) with
    | ⟨jlo, jhi⟩ =>
      if ile (-fiveFourthsScale) jlo && ile jhi fiveFourthsScale then
        match fsq ⟨jlo, jhi⟩ with
        | ⟨y2lo, y2hi⟩ =>
          let y2 : Iv := ⟨y2lo, y2hi⟩
          match fhorner y2 [cCos1, cCos2, cCos3, cCos4, cCos5, cCos6, cCos7, cCos8, ivOneLit] cCos0,
                fhorner y2 [cSin1, cSin2, cSin3, cSin4, cSin5, cSin6, cSin7, ivOneLit] cSin0 with
          | ⟨clo, chi⟩, ⟨slo, shi⟩ =>
            match fclampUnit ⟨Int.sub clo 1, Int.add chi 1⟩,
                  fmul ⟨jlo, jhi⟩ ⟨slo, shi⟩ with
            | ⟨c1, c2⟩, ⟨sr1, sr2⟩ =>
              match fclampUnit ⟨Int.sub sr1 1, Int.add sr2 1⟩ with
              | ⟨s1, s2⟩ =>
                let c : Iv := ⟨c1, c2⟩
                let s : Iv := ⟨s1, s2⟩
                match Int.emod k 4 with
                | 0 => (c, s)
                | 1 => (fneg s, c)
                | 2 => (fneg c, fneg s)
                | _ => (s, fneg c)
      else
        (⟨-SCALE, SCALE⟩, ⟨-SCALE, SCALE⟩)

private lemma fhorner_nil (Y2 acc : Iv) : fhorner Y2 [] acc = acc := rfl

private lemma fhorner_cons (Y2 c : Iv) (cs : List Iv) (acc : Iv) :
    fhorner Y2 (c :: cs) acc = fhorner Y2 cs (c.add (Y2.mul acc)) := by
  cases acc with
  | mk alo ahi =>
    conv_lhs => unfold fhorner
    rw [fmul_eq, fadd_eq]

lemma fcosSmallIv_eq (Y : Iv) : fcosSmallIv Y = cosSmallIv Y := by
  unfold fcosSmallIv cosSmallIv
  rw [fsq_eq]
  cases Y.sq with
  | mk y2lo y2hi =>
    dsimp only
    simp only [fhorner_cons, fhorner_nil, fclampUnit_eq,
      cCos_lit_eq.1, cCos_lit_eq.2.1, cCos_lit_eq.2.2.1, cCos_lit_eq.2.2.2.1,
      cCos_lit_eq.2.2.2.2.1, cCos_lit_eq.2.2.2.2.2.1, cCos_lit_eq.2.2.2.2.2.2.1,
      cCos_lit_eq.2.2.2.2.2.2.2.1, cCos_lit_eq.2.2.2.2.2.2.2.2.1, cCos_lit_eq.2.2.2.2.2.2.2.2.2]
    cases Iv.add (Iv.ofInt 1) _
    rfl

lemma fsinSmallIv_eq (Y : Iv) : fsinSmallIv Y = sinSmallIv Y := by
  unfold fsinSmallIv sinSmallIv
  rw [fsq_eq]
  cases Y.sq with
  | mk y2lo y2hi =>
    dsimp only
    simp only [fhorner_cons, fhorner_nil, fmul_eq, fclampUnit_eq,
      cSin_lit_eq.1, cSin_lit_eq.2.1, cSin_lit_eq.2.2.1, cSin_lit_eq.2.2.2.1,
      cSin_lit_eq.2.2.2.2.1, cSin_lit_eq.2.2.2.2.2.1, cSin_lit_eq.2.2.2.2.2.2.1,
      cSin_lit_eq.2.2.2.2.2.2.2, cCos_lit_eq.2.2.2.2.2.2.2.2.2]
    cases Iv.add (Iv.ofInt 1) _; dsimp only
    cases Y.mul _
    rfl

lemma fcosSinIv_eq (A : Iv) : fcosSinIv A = cosSinIv A := by
  cases A with | mk alo ahi =>
  unfold fcosSinIv cosSinIv
  simp only [forceInt_eq, fsub_eq, fscale_eq]
  cases Iv.sub ⟨alo, ahi⟩ (piHalfIv.scaleInt ((alo + ahi + piHalfIv.lo) / (2 * piHalfIv.lo))) with
  | mk jlo jhi =>
    dsimp only
    rw [ile_eq_decide, ile_eq_decide]
    split_ifs
    · rw [fsq_eq]
      unfold cosSmallIv sinSmallIv
      cases Iv.sq ⟨jlo, jhi⟩ with | mk y2lo y2hi =>
      dsimp only
      simp only [fhorner_cons, fhorner_nil, fmul_eq, fclampUnit_eq, fneg_eq,
        cCos_lit_eq.1, cCos_lit_eq.2.1, cCos_lit_eq.2.2.1, cCos_lit_eq.2.2.2.1,
        cCos_lit_eq.2.2.2.2.1, cCos_lit_eq.2.2.2.2.2.1, cCos_lit_eq.2.2.2.2.2.2.1,
        cCos_lit_eq.2.2.2.2.2.2.2.1, cCos_lit_eq.2.2.2.2.2.2.2.2.1, cCos_lit_eq.2.2.2.2.2.2.2.2.2,
        cSin_lit_eq.1, cSin_lit_eq.2.1, cSin_lit_eq.2.2.1, cSin_lit_eq.2.2.2.1,
        cSin_lit_eq.2.2.2.2.1, cSin_lit_eq.2.2.2.2.2.1, cSin_lit_eq.2.2.2.2.2.2.1,
        cSin_lit_eq.2.2.2.2.2.2.2]
      cases Iv.add (Iv.ofInt 1) _; dsimp only
      cases Iv.add (Iv.ofInt 1) _; dsimp only
      cases Iv.clampUnit _; dsimp only
      cases Iv.mul ⟨jlo, jhi⟩ _; dsimp only
      cases Iv.clampUnit _; dsimp only
      rfl
    · rfl


def csMul (a b : Iv × Iv) : Iv × Iv :=
  match a, b with
  | (c1, s1), (c2, s2) =>
    (fclampUnit (fsub (fmulSign c1 c2) (fmulSign s1 s2)),
     fclampUnit (fadd (fmulSign s1 c2) (fmulSign c1 s2)))

def csDouble (a : Iv × Iv) : Iv × Iv :=
  match a with
  | (c1, s1) =>
    (fclampUnit (fsub (fscale 2 (fsq c1)) ivOneLit),
     fclampUnit (fscale 2 (fmulSign c1 s1)))

lemma mem_csMul {x y : ℝ} {a b : Iv × Iv}
    (ha : a.1.Mem (Real.cos x) ∧ a.2.Mem (Real.sin x))
    (hb : b.1.Mem (Real.cos y) ∧ b.2.Mem (Real.sin y)) :
    (csMul a b).1.Mem (Real.cos (x + y)) ∧ (csMul a b).2.Mem (Real.sin (x + y)) := by
  rcases a with ⟨c1, s1⟩; rcases b with ⟨c2, s2⟩
  dsimp only [csMul]
  simp only [fclampUnit_eq, fsub_eq, fadd_eq]
  constructor
  · rw [Real.cos_add]
    exact Iv.mem_clampUnit (Iv.mem_sub (mem_fmulSign ha.1 hb.1) (mem_fmulSign ha.2 hb.2))
      (by rw [← Real.cos_add]; exact Real.neg_one_le_cos _)
      (by rw [← Real.cos_add]; exact Real.cos_le_one _)
  · rw [Real.sin_add]
    exact Iv.mem_clampUnit (Iv.mem_add (mem_fmulSign ha.2 hb.1) (mem_fmulSign ha.1 hb.2))
      (by rw [← Real.sin_add]; exact Real.neg_one_le_sin _)
      (by rw [← Real.sin_add]; exact Real.sin_le_one _)

lemma mem_csDouble {x : ℝ} {a : Iv × Iv}
    (ha : a.1.Mem (Real.cos x) ∧ a.2.Mem (Real.sin x)) :
    (csDouble a).1.Mem (Real.cos (2 * x)) ∧ (csDouble a).2.Mem (Real.sin (2 * x)) := by
  rcases a with ⟨c1, s1⟩
  dsimp only [csDouble]
  simp only [fclampUnit_eq, fsub_eq, fscale_eq, fsq_eq, cCos_lit_eq.2.2.2.2.2.2.2.2.2]
  constructor
  · have hcos : Real.cos (2 * x) = ((2 : Int) : ℝ) * (Real.cos x * Real.cos x) - ((1 : Int) : ℝ) := by
      rw [Real.cos_two_mul, sq]; push_cast; ring
    rw [hcos]
    exact Iv.mem_clampUnit
      (Iv.mem_sub (Iv.mem_scaleInt 2 (Iv.mem_sq ha.1)) (Iv.mem_ofInt 1))
      (by rw [← hcos]; exact Real.neg_one_le_cos _)
      (by rw [← hcos]; exact Real.cos_le_one _)
  · have hsin : Real.sin (2 * x) = ((2 : Int) : ℝ) * (Real.cos x * Real.sin x) := by
      rw [Real.sin_two_mul]; push_cast; ring
    rw [hsin]
    exact Iv.mem_clampUnit
      (Iv.mem_scaleInt 2 (mem_fmulSign ha.1 ha.2))
      (by rw [← hsin]; exact Real.neg_one_le_sin _)
      (by rw [← hsin]; exact Real.sin_le_one _)

def evalCosSin24 (U : Iv) : List (Iv × Iv) :=
  match fcosSinIv U with
  | (⟨c1a, c1b⟩, ⟨s1a, s1b⟩) =>
    let p1 : Iv × Iv := (⟨c1a, c1b⟩, ⟨s1a, s1b⟩)
    match csDouble p1 with
    | (⟨c2a, c2b⟩, ⟨s2a, s2b⟩) =>
      let p2 : Iv × Iv := (⟨c2a, c2b⟩, ⟨s2a, s2b⟩)
      match csMul p2 p1 with
      | (⟨c3a, c3b⟩, ⟨s3a, s3b⟩) =>
        let p3 : Iv × Iv := (⟨c3a, c3b⟩, ⟨s3a, s3b⟩)
        match csDouble p2 with
        | (⟨c4a, c4b⟩, ⟨s4a, s4b⟩) =>
          let p4 : Iv × Iv := (⟨c4a, c4b⟩, ⟨s4a, s4b⟩)
          match csMul p4 p1 with
          | (⟨c5a, c5b⟩, ⟨s5a, s5b⟩) =>
            let p5 : Iv × Iv := (⟨c5a, c5b⟩, ⟨s5a, s5b⟩)
            match csDouble p3 with
            | (⟨c6a, c6b⟩, ⟨s6a, s6b⟩) =>
              let p6 : Iv × Iv := (⟨c6a, c6b⟩, ⟨s6a, s6b⟩)
              match csMul p4 p3 with
              | (⟨c7a, c7b⟩, ⟨s7a, s7b⟩) =>
                let p7 : Iv × Iv := (⟨c7a, c7b⟩, ⟨s7a, s7b⟩)
                match fcosSinIv (fscale 8 U) with
                | (⟨c8a, c8b⟩, ⟨s8a, s8b⟩) =>
                  let p8 : Iv × Iv := (⟨c8a, c8b⟩, ⟨s8a, s8b⟩)
                  match csDouble p8 with
                  | (⟨c16a, c16b⟩, ⟨s16a, s16b⟩) =>
                    let p16 : Iv × Iv := (⟨c16a, c16b⟩, ⟨s16a, s16b⟩)
                    [p1, p2, p3, p4, p5, p6, p7, p8,
                     csMul p8 p1, csMul p8 p2, csMul p8 p3, csMul p8 p4,
                     csMul p8 p5, csMul p8 p6, csMul p8 p7, p16,
                     csMul p16 p1, csMul p16 p2, csMul p16 p3, csMul p16 p4,
                     csMul p16 p5, csMul p16 p6, csMul p16 p7, csMul p16 p8]

lemma mem_evalCosSin24 {u : ℝ} {U : Iv} (hU : U.Mem u) :
    (evalCosSin24 U).length = 24 ∧
    ∀ j, j < 24 →
      let p := (evalCosSin24 U).getD j (⟨0, 0⟩, ⟨0, 0⟩)
      p.1.Mem (Real.cos (((j + 1 : ℕ) : ℝ) * u)) ∧
      p.2.Mem (Real.sin (((j + 1 : ℕ) : ℝ) * u)) := by
  have hp1_raw : (fcosSinIv U).1.Mem (Real.cos (1 * u)) ∧ (fcosSinIv U).2.Mem (Real.sin (1 * u)) := by
    rw [fcosSinIv_eq, one_mul]; exact mem_cosSinIv hU
  have hp8_raw : (fcosSinIv (fscale 8 U)).1.Mem (Real.cos (8 * u)) ∧
      (fcosSinIv (fscale 8 U)).2.Mem (Real.sin (8 * u)) := by
    rw [fcosSinIv_eq, fscale_eq]
    simpa using mem_cosSinIv (Iv.mem_scaleInt 8 hU)
  unfold evalCosSin24
  cases hc1 : fcosSinIv U with | mk c1 s1 =>
  cases c1 with | mk c1a c1b => cases s1 with | mk s1a s1b =>
  have hp1 : ((⟨c1a, c1b⟩, ⟨s1a, s1b⟩) : Iv × Iv).1.Mem (Real.cos (1 * u)) ∧
      ((⟨c1a, c1b⟩, ⟨s1a, s1b⟩) : Iv × Iv).2.Mem (Real.sin (1 * u)) := by rwa [hc1] at hp1_raw
  dsimp only
  cases hc2 : csDouble (⟨c1a, c1b⟩, ⟨s1a, s1b⟩) with | mk c2 s2 =>
  cases c2 with | mk c2a c2b => cases s2 with | mk s2a s2b =>
  have hp2 : ((⟨c2a, c2b⟩, ⟨s2a, s2b⟩) : Iv × Iv).1.Mem (Real.cos (2 * u)) ∧
      ((⟨c2a, c2b⟩, ⟨s2a, s2b⟩) : Iv × Iv).2.Mem (Real.sin (2 * u)) := by
    have h := mem_csDouble hp1; rw [hc2, show 2 * (1 * u) = 2 * u by ring] at h; exact h
  dsimp only
  cases hc3 : csMul (⟨c2a, c2b⟩, ⟨s2a, s2b⟩) (⟨c1a, c1b⟩, ⟨s1a, s1b⟩) with | mk c3 s3 =>
  cases c3 with | mk c3a c3b => cases s3 with | mk s3a s3b =>
  have hp3 : ((⟨c3a, c3b⟩, ⟨s3a, s3b⟩) : Iv × Iv).1.Mem (Real.cos (3 * u)) ∧
      ((⟨c3a, c3b⟩, ⟨s3a, s3b⟩) : Iv × Iv).2.Mem (Real.sin (3 * u)) := by
    have h := mem_csMul hp2 hp1; rw [hc3, show 2 * u + 1 * u = 3 * u by ring] at h; exact h
  dsimp only
  cases hc4 : csDouble (⟨c2a, c2b⟩, ⟨s2a, s2b⟩) with | mk c4 s4 =>
  cases c4 with | mk c4a c4b => cases s4 with | mk s4a s4b =>
  have hp4 : ((⟨c4a, c4b⟩, ⟨s4a, s4b⟩) : Iv × Iv).1.Mem (Real.cos (4 * u)) ∧
      ((⟨c4a, c4b⟩, ⟨s4a, s4b⟩) : Iv × Iv).2.Mem (Real.sin (4 * u)) := by
    have h := mem_csDouble hp2; rw [hc4, show 2 * (2 * u) = 4 * u by ring] at h; exact h
  dsimp only
  cases hc5 : csMul (⟨c4a, c4b⟩, ⟨s4a, s4b⟩) (⟨c1a, c1b⟩, ⟨s1a, s1b⟩) with | mk c5 s5 =>
  cases c5 with | mk c5a c5b => cases s5 with | mk s5a s5b =>
  have hp5 : ((⟨c5a, c5b⟩, ⟨s5a, s5b⟩) : Iv × Iv).1.Mem (Real.cos (5 * u)) ∧
      ((⟨c5a, c5b⟩, ⟨s5a, s5b⟩) : Iv × Iv).2.Mem (Real.sin (5 * u)) := by
    have h := mem_csMul hp4 hp1; rw [hc5, show 4 * u + 1 * u = 5 * u by ring] at h; exact h
  dsimp only
  cases hc6 : csDouble (⟨c3a, c3b⟩, ⟨s3a, s3b⟩) with | mk c6 s6 =>
  cases c6 with | mk c6a c6b => cases s6 with | mk s6a s6b =>
  have hp6 : ((⟨c6a, c6b⟩, ⟨s6a, s6b⟩) : Iv × Iv).1.Mem (Real.cos (6 * u)) ∧
      ((⟨c6a, c6b⟩, ⟨s6a, s6b⟩) : Iv × Iv).2.Mem (Real.sin (6 * u)) := by
    have h := mem_csDouble hp3; rw [hc6, show 2 * (3 * u) = 6 * u by ring] at h; exact h
  dsimp only
  cases hc7 : csMul (⟨c4a, c4b⟩, ⟨s4a, s4b⟩) (⟨c3a, c3b⟩, ⟨s3a, s3b⟩) with | mk c7 s7 =>
  cases c7 with | mk c7a c7b => cases s7 with | mk s7a s7b =>
  have hp7 : ((⟨c7a, c7b⟩, ⟨s7a, s7b⟩) : Iv × Iv).1.Mem (Real.cos (7 * u)) ∧
      ((⟨c7a, c7b⟩, ⟨s7a, s7b⟩) : Iv × Iv).2.Mem (Real.sin (7 * u)) := by
    have h := mem_csMul hp4 hp3; rw [hc7, show 4 * u + 3 * u = 7 * u by ring] at h; exact h
  dsimp only
  cases hc8 : fcosSinIv (fscale 8 U) with | mk c8 s8 =>
  cases c8 with | mk c8a c8b => cases s8 with | mk s8a s8b =>
  have h8 : ((⟨c8a, c8b⟩, ⟨s8a, s8b⟩) : Iv × Iv).1.Mem (Real.cos (8 * u)) ∧
      ((⟨c8a, c8b⟩, ⟨s8a, s8b⟩) : Iv × Iv).2.Mem (Real.sin (8 * u)) := by rwa [hc8] at hp8_raw
  dsimp only
  cases hc16 : csDouble (⟨c8a, c8b⟩, ⟨s8a, s8b⟩) with | mk c16 s16 =>
  cases c16 with | mk c16a c16b => cases s16 with | mk s16a s16b =>
  have hp16 : ((⟨c16a, c16b⟩, ⟨s16a, s16b⟩) : Iv × Iv).1.Mem (Real.cos (16 * u)) ∧
      ((⟨c16a, c16b⟩, ⟨s16a, s16b⟩) : Iv × Iv).2.Mem (Real.sin (16 * u)) := by
    have h := mem_csDouble h8; rw [hc16, show 2 * (8 * u) = 16 * u by ring] at h; exact h
  dsimp only
  refine ⟨rfl, fun j hj => ?_⟩
  have hcomb : ∀ {a b : ℕ} {pa pb : Iv × Iv},
      (pa.1.Mem (Real.cos ((a : ℝ) * u)) ∧ pa.2.Mem (Real.sin ((a : ℝ) * u))) →
      (pb.1.Mem (Real.cos ((b : ℝ) * u)) ∧ pb.2.Mem (Real.sin ((b : ℝ) * u))) →
      (csMul pa pb).1.Mem (Real.cos (((a + b : ℕ) : ℝ) * u)) ∧
      (csMul pa pb).2.Mem (Real.sin (((a + b : ℕ) : ℝ) * u)) := by
    intro a b pa pb hpa hpb
    have h := mem_csMul hpa hpb
    have harg : (a : ℝ) * u + (b : ℝ) * u = ((a + b : ℕ) : ℝ) * u := by push_cast; ring
    rwa [harg] at h
  match j with
  | 0 => simpa using hp1
  | 1 => simpa using hp2
  | 2 => simpa using hp3
  | 3 => simpa using hp4
  | 4 => simpa using hp5
  | 5 => simpa using hp6
  | 6 => simpa using hp7
  | 7 => simpa using h8
  | 8 => simpa using hcomb (a := 8) (b := 1) (by simpa using h8) (by simpa using hp1)
  | 9 => simpa using hcomb (a := 8) (b := 2) (by simpa using h8) (by simpa using hp2)
  | 10 => simpa using hcomb (a := 8) (b := 3) (by simpa using h8) (by simpa using hp3)
  | 11 => simpa using hcomb (a := 8) (b := 4) (by simpa using h8) (by simpa using hp4)
  | 12 => simpa using hcomb (a := 8) (b := 5) (by simpa using h8) (by simpa using hp5)
  | 13 => simpa using hcomb (a := 8) (b := 6) (by simpa using h8) (by simpa using hp6)
  | 14 => simpa using hcomb (a := 8) (b := 7) (by simpa using h8) (by simpa using hp7)
  | 15 => simpa using hp16
  | 16 => simpa using hcomb (a := 16) (b := 1) (by simpa using hp16) (by simpa using hp1)
  | 17 => simpa using hcomb (a := 16) (b := 2) (by simpa using hp16) (by simpa using hp2)
  | 18 => simpa using hcomb (a := 16) (b := 3) (by simpa using hp16) (by simpa using hp3)
  | 19 => simpa using hcomb (a := 16) (b := 4) (by simpa using hp16) (by simpa using hp4)
  | 20 => simpa using hcomb (a := 16) (b := 5) (by simpa using hp16) (by simpa using hp5)
  | 21 => simpa using hcomb (a := 16) (b := 6) (by simpa using hp16) (by simpa using hp6)
  | 22 => simpa using hcomb (a := 16) (b := 7) (by simpa using hp16) (by simpa using hp7)
  | 23 => simpa using hcomb (a := 16) (b := 8) (by simpa using hp16) (by simpa using h8)
  | j + 24 => omega

end TightKnotC22b
