module

public import C22b.SuperhelixBase
import C22b.IsotopyPwlCore

@[expose] public section

open Real MeasureTheory Finset

namespace TightKnotC22b

def twoPiIv : Iv := fscale 2 piIv
def halfStepIv : Iv := fdivNat piIv 512
def stepIv : Iv := fdivNat twoPiIv 512
def halfStepHi : Int := halfStepIv.hi
def stepLo : Int := stepIv.lo
def stepHi : Int := stepIv.hi

def octantAngleIv (r : Nat) : Iv :=
  fdivNat (fscale (Int.ofNat r) piIv) 512

def uCenterIv (j : Nat) : Iv :=
  fdivNat (fscale (Int.ofNat (2 * j + 1)) piIv) 512

lemma mem_twoPiIv : twoPiIv.Mem (2 * Real.pi) := by
  unfold twoPiIv; rw [fscale_eq]
  simpa using Iv.mem_scaleInt 2 mem_piIv

lemma mem_halfStepIv : halfStepIv.Mem (Real.pi / 512) := by
  unfold halfStepIv; rw [fdivNat_eq]
  simpa using Iv.mem_divNat mem_piIv (by decide : 0 < 512)

lemma mem_stepIv : stepIv.Mem (2 * Real.pi / 512) := by
  unfold stepIv; rw [fdivNat_eq]
  simpa using Iv.mem_divNat mem_twoPiIv (by decide : 0 < 512)

lemma mem_octantAngleIv (r : Nat) :
    (octantAngleIv r).Mem ((r : ℝ) * (Real.pi / 512)) := by
  unfold octantAngleIv; rw [fdivNat_eq, fscale_eq]
  have h1 := Iv.mem_scaleInt (Int.ofNat r) mem_piIv
  have h2 := Iv.mem_divNat h1 (by decide : 0 < 512)
  have heq : ((Int.ofNat r : Int) : ℝ) * Real.pi / (512 : ℕ) = (r : ℝ) * (Real.pi / 512) := by
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_ofNat]; ring
  exact heq ▸ h2

lemma mem_uCenterIv (j : Nat) :
    (uCenterIv j).Mem (((2 * j + 1 : ℕ) : ℝ) * Real.pi / 512) := by
  unfold uCenterIv; rw [fdivNat_eq, fscale_eq]
  have h1 := Iv.mem_scaleInt (Int.ofNat (2 * j + 1)) mem_piIv
  have h2 := Iv.mem_divNat h1 (by decide : 0 < 512)
  simpa using h2

@[inline] def ivHull2 (A B : Iv) : Iv :=
  match A, B with
  | ⟨alo, ahi⟩, ⟨blo, bhi⟩ =>
    forceInt (imin alo blo) fun lo =>
    forceInt (imax ahi bhi) fun hi => ⟨lo, hi⟩

@[inline] def harmHull (X Y : HarmAcc) : HarmAcc :=
  match X, Y with
  | ⟨xA, xdA, xddA, xB, xdB, xddB, xT, xdT, xddT⟩,
    ⟨yA, ydA, yddA, yB, ydB, yddB, yT, ydT, yddT⟩ =>
    match ivHull2 xA yA, ivHull2 xdA ydA, ivHull2 xddA yddA,
          ivHull2 xB yB, ivHull2 xdB ydB, ivHull2 xddB yddB,
          ivHull2 xT yT, ivHull2 xdT ydT, ivHull2 xddT yddT with
    | ⟨a1, a2⟩, ⟨da1, da2⟩, ⟨dda1, dda2⟩,
      ⟨b1, b2⟩, ⟨db1, db2⟩, ⟨ddb1, ddb2⟩,
      ⟨t1, t2⟩, ⟨dt1, dt2⟩, ⟨ddt1, ddt2⟩ =>
      ⟨⟨a1, a2⟩, ⟨da1, da2⟩, ⟨dda1, dda2⟩,
       ⟨b1, b2⟩, ⟨db1, db2⟩, ⟨ddb1, ddb2⟩,
       ⟨t1, t2⟩, ⟨dt1, dt2⟩, ⟨ddt1, ddt2⟩⟩

@[inline] def ivSub (A B : Iv) : Bool :=
  ile B.lo A.lo && ile A.hi B.hi

@[inline] def harmSub (A B : HarmAcc) : Bool :=
  ivSub A.A B.A && ivSub A.dA B.dA && ivSub A.ddA B.ddA &&
  ivSub A.B B.B && ivSub A.dB B.dB && ivSub A.ddB B.ddB &&
  ivSub A.T B.T && ivSub A.dT B.dT && ivSub A.ddT B.ddT

lemma mem_ivHull2_left {x : ℝ} {A B : Iv} (h : A.Mem x) : (ivHull2 A B).Mem x := by
  rcases A with ⟨alo, ahi⟩; rcases B with ⟨blo, bhi⟩
  unfold ivHull2 Iv.Mem at *; simp only [forceInt_eq, imin_eq, imax_eq]
  have hS := scaleR_pos.le
  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast min_le_left alo blo) hS).trans h.1,
         h.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left ahi bhi) hS)⟩

lemma mem_ivHull2_right {x : ℝ} {A B : Iv} (h : B.Mem x) : (ivHull2 A B).Mem x := by
  rcases A with ⟨alo, ahi⟩; rcases B with ⟨blo, bhi⟩
  unfold ivHull2 Iv.Mem at *; simp only [forceInt_eq, imin_eq, imax_eq]
  have hS := scaleR_pos.le
  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast min_le_right alo blo) hS).trans h.1,
         h.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right ahi bhi) hS)⟩

lemma mem_of_ivSub {x : ℝ} {A B : Iv} (hsub : ivSub A B = true) (hA : A.Mem x) : B.Mem x := by
  unfold ivSub at hsub
  simp only [Bool.and_eq_true, ile_eq_true_iff] at hsub
  have hS := scaleR_pos.le
  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hsub.1) hS).trans hA.1,
         hA.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hsub.2) hS)⟩

@[inline] def forceIvPairH {α : Type} (p : Iv × Iv) (k : Iv → Iv → α) : α :=
  match p with | (a, b) => k a b

private lemma forceIvPairH_eq {α : Type} (p : Iv × Iv) (k : Iv → Iv → α) :
    forceIvPairH p k = k p.1 p.2 := by
  cases p; rfl

def checkOctantOne (fn : Nat → Iv × Iv) (r : Nat) : Bool :=
  forceIvPairH (fcosSinIv (octantAngleIv r)) fun c0 s0 =>
  forceIvPairH (fn r) fun c1 s1 =>
    ivSub c0 c1 && ivSub s0 s1

def checkOctantRange (fn : Nat → Iv × Iv) : Nat → Nat → Bool
  | _, 0 => true
  | r, n + 1 => checkOctantOne fn r && checkOctantRange fn (r + 1) n

lemma checkOctantRange_sound {fn : Nat → Iv × Iv} :
    ∀ {lo n : Nat}, checkOctantRange fn lo n = true →
      ∀ r, lo ≤ r → r < lo + n →
        (fn r).1.Mem (Real.cos ((r : ℝ) * (Real.pi / 512))) ∧
        (fn r).2.Mem (Real.sin ((r : ℝ) * (Real.pi / 512)))
  | _, 0, _, _, h1, h2 => by omega
  | lo, n + 1, h, r, h1, h2 => by
    unfold checkOctantRange at h
    simp only [Bool.and_eq_true] at h
    by_cases hr : r = lo
    · subst hr
      have h1' := h.1
      unfold checkOctantOne at h1'
      simp only [forceIvPairH_eq, Bool.and_eq_true, fcosSinIv_eq] at h1'
      have hm := mem_cosSinIv (mem_octantAngleIv r)
      exact ⟨mem_of_ivSub h1'.1 hm.1, mem_of_ivSub h1'.2 hm.2⟩
    · exact checkOctantRange_sound h.2 r (by omega) (by omega)

def quad0CosSinWith (oct : Nat → Iv × Iv) (r : Nat) : Iv × Iv :=
  if Nat.ble r 128 then oct r
  else match oct (Nat.sub 256 r) with | (c, s) => (s, c)

def gridCosSinWith (oct : Nat → Iv × Iv) (m : Nat) : Iv × Iv :=
  let m' := Nat.mod m 1024
  let q := Nat.div m' 256
  let r := Nat.mod m' 256
  match quad0CosSinWith oct r with
  | (c, s) =>
    if Nat.ble q 1 then
      if Nat.ble q 0 then (c, s) else (fneg s, c)
    else
      if Nat.ble q 2 then (fneg c, fneg s) else (s, fneg c)

lemma mem_gridCosSinWith {oct : Nat → Iv × Iv}
    (hoct : ∀ r ≤ 128, (oct r).1.Mem (Real.cos ((r : ℝ) * (Real.pi / 512))) ∧
                       (oct r).2.Mem (Real.sin ((r : ℝ) * (Real.pi / 512))))
    (m : Nat) :
    (gridCosSinWith oct m).1.Mem (Real.cos ((m : ℝ) * (Real.pi / 512))) ∧
    (gridCosSinWith oct m).2.Mem (Real.sin ((m : ℝ) * (Real.pi / 512))) := by
  set q2 := m / 1024
  set m' := m % 1024
  have hmod : m = 1024 * q2 + m' := (Nat.div_add_mod m 1024).symm
  have hm'_lt : m' < 1024 := Nat.mod_lt m (by decide)
  have hred : (m : ℝ) * (Real.pi / 512) =
      (m' : ℝ) * (Real.pi / 512) + ((q2 : Int) : ℝ) * (2 * Real.pi) := by
    have hcast : (m : ℝ) = 1024 * (q2 : ℝ) + (m' : ℝ) := by exact_mod_cast hmod
    rw [hcast, Int.cast_natCast]; ring
  rw [hred, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  set q := m' / 256
  set r := m' % 256
  have hr_lt : r < 256 := Nat.mod_lt m' (by decide)
  have hq_lt : q < 4 := by omega
  have hm'_eq : (m' : ℝ) * (Real.pi / 512) = (r : ℝ) * (Real.pi / 512) + (q : ℝ) * (Real.pi / 2) := by
    have h1 : m' = 256 * q + r := (Nat.div_add_mod m' 256).symm
    have h2 : (m' : ℝ) = 256 * (q : ℝ) + (r : ℝ) := by exact_mod_cast h1
    rw [h2]; ring
  have hq0 : (quad0CosSinWith oct r).1.Mem (Real.cos ((r : ℝ) * (Real.pi / 512))) ∧
      (quad0CosSinWith oct r).2.Mem (Real.sin ((r : ℝ) * (Real.pi / 512))) := by
    unfold quad0CosSinWith
    by_cases hr128 : r ≤ 128
    · simp only [Nat.ble_eq, hr128, ↓reduceIte]; exact hoct r hr128
    · simp only [Nat.ble_eq, hr128, ↓reduceIte]
      have hsub_le : 256 - r ≤ 128 := by omega
      have h := hoct (256 - r) hsub_le
      have hang : (r : ℝ) * (Real.pi / 512) = Real.pi / 2 - ((256 - r : ℕ) : ℝ) * (Real.pi / 512) := by
        have h1 : (256 - r : ℕ) + r = 256 := by omega
        have h2 : ((256 - r : ℕ) : ℝ) + (r : ℝ) = 256 := by exact_mod_cast h1
        linear_combination (Real.pi / 512) * h2
      cases ho : oct (Nat.sub 256 r) with | mk c s =>
      have ho' : oct (256 - r) = (c, s) := ho
      rw [ho'] at h; dsimp only at h ⊢
      rw [hang, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
      exact ⟨h.2, h.1⟩
  have hgrid_eq : gridCosSinWith oct m =
      match quad0CosSinWith oct r with
      | (c, s) =>
        if Nat.ble q 1 then (if Nat.ble q 0 then (c, s) else (fneg s, c))
        else (if Nat.ble q 2 then (fneg c, fneg s) else (s, fneg c)) := rfl
  rw [hgrid_eq]
  cases hqs : quad0CosSinWith oct r with | mk c s =>
  rw [hqs] at hq0; dsimp only at hq0 ⊢
  rw [hm'_eq]
  have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases hq_cases with hq | hq | hq | hq
  · rw [hq]; simp only [Nat.ble_eq, Nat.reduceLeDiff, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero]
    exact hq0
  · rw [hq]; simp only [Nat.ble_eq, le_refl, ↓reduceIte, show ¬(1 ≤ 0) by omega,
      Nat.cast_one, one_mul, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, fneg_eq]
    exact ⟨Iv.mem_neg hq0.2, hq0.1⟩
  · rw [hq]
    have h2 : (r : ℝ) * (Real.pi / 512) + ((2 : ℕ) : ℝ) * (Real.pi / 2) = (r : ℝ) * (Real.pi / 512) + Real.pi := by
      push_cast; ring
    rw [h2, Real.cos_add_pi, Real.sin_add_pi]
    simp only [Nat.ble_eq, show ¬(2 ≤ 1) by omega, le_refl, ↓reduceIte, fneg_eq]
    exact ⟨Iv.mem_neg hq0.1, Iv.mem_neg hq0.2⟩
  · rw [hq]
    have h3 : (r : ℝ) * (Real.pi / 512) + ((3 : ℕ) : ℝ) * (Real.pi / 2) =
        ((r : ℝ) * (Real.pi / 512) + Real.pi / 2) + Real.pi := by push_cast; ring
    rw [h3, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_neg]
    simp only [Nat.ble_eq, show ¬(3 ≤ 1) by omega, show ¬(3 ≤ 2) by omega, ↓reduceIte, fneg_eq]
    exact ⟨hq0.2, Iv.mem_neg hq0.1⟩

def evalCosSin24Grid (oct : Nat → Iv × Iv) (j : Nat) : List (Iv × Iv) :=
  let m0 := Nat.add (Nat.mul 2 j) 1
  let rec go : Nat → Nat → List (Iv × Iv)
    | 0, _ => []
    | n + 1, acc => gridCosSinWith oct acc :: go n (Nat.add acc m0)
  go 24 m0

private lemma mem_evalCosSin24Grid_go {oct : Nat → Iv × Iv}
    (hoct : ∀ r ≤ 128, (oct r).1.Mem (Real.cos ((r : ℝ) * (Real.pi / 512))) ∧
                       (oct r).2.Mem (Real.sin ((r : ℝ) * (Real.pi / 512))))
    (m0 : Nat) :
    ∀ (n k : Nat),
      (evalCosSin24Grid.go oct m0 n (k * m0)).length = n ∧
      ∀ i < n,
        ((evalCosSin24Grid.go oct m0 n (k * m0)).getD i (⟨0, 0⟩, ⟨0, 0⟩)).1.Mem
          (Real.cos (((k + i : ℕ) : ℝ) * ((m0 : ℝ) * (Real.pi / 512)))) ∧
        ((evalCosSin24Grid.go oct m0 n (k * m0)).getD i (⟨0, 0⟩, ⟨0, 0⟩)).2.Mem
          (Real.sin (((k + i : ℕ) : ℝ) * ((m0 : ℝ) * (Real.pi / 512))))
  | 0, _ => ⟨rfl, fun _ hi => by omega⟩
  | n + 1, k => by
    have hadd : Nat.add (k * m0) m0 = (k + 1) * m0 := by change k * m0 + m0 = _; ring
    have ih := mem_evalCosSin24Grid_go hoct m0 n (k + 1)
    unfold evalCosSin24Grid.go
    rw [hadd]
    refine ⟨by simp [ih.1], fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [List.getD_cons_zero, Nat.add_zero]
      have h := mem_gridCosSinWith hoct (k * m0)
      have heq : ((k * m0 : ℕ) : ℝ) * (Real.pi / 512) = (k : ℝ) * ((m0 : ℝ) * (Real.pi / 512)) := by
        push_cast; ring
      exact heq ▸ h
    | succ i' =>
      simp only [List.getD_cons_succ]
      have h := ih.2 i' (by omega)
      have heq : ((k + 1 + i' : ℕ) : ℝ) = ((k + (i' + 1) : ℕ) : ℝ) := by push_cast; ring
      exact heq ▸ h

def HarmMem (isOuter : Bool) (u : ℝ) (h : HarmAcc) : Prop :=
  h.A.Mem (fourierCos (strandA0 isOuter) (strandAs isOuter) u) ∧
  h.dA.Mem (fourierCosDeriv (strandAs isOuter) u) ∧
  h.ddA.Mem (fourierCosDeriv2 (strandAs isOuter) u) ∧
  h.B.Mem (fourierSin (strandBs isOuter) u) ∧
  h.dB.Mem (fourierSinDeriv (strandBs isOuter) u) ∧
  h.ddB.Mem (fourierSinDeriv2 (strandBs isOuter) u) ∧
  h.T.Mem (fourierSin (strandTs isOuter) u) ∧
  h.dT.Mem (fourierSinDeriv (strandTs isOuter) u) ∧
  h.ddT.Mem (fourierSinDeriv2 (strandTs isOuter) u)

def evalHarmGrid (oct : Nat → Iv × Iv) (isOuter : Bool) (j : Nat) : HarmAcc :=
  let z0 : Iv := ⟨0, 0⟩
  let a0Iv := if isOuter then aOut0_iv_lit else aIn0_iv_lit
  fevalHarmFast 1 (evalCosSin24Grid oct j)
    (if isOuter then aOutIvLit else aInIvLit)
    (if isOuter then bOutIvLit else bInIvLit)
    (if isOuter then tOutIvLit else tInIvLit)
    a0Iv z0 z0 z0 z0 z0 z0 z0 z0

lemma mem_evalHarmGrid {oct : Nat → Iv × Iv}
    (hoct : ∀ r ≤ 128, (oct r).1.Mem (Real.cos ((r : ℝ) * (Real.pi / 512))) ∧
                       (oct r).2.Mem (Real.sin ((r : ℝ) * (Real.pi / 512))))
    (isOuter : Bool) (j : Nat) :
    HarmMem isOuter (((2 * j + 1 : ℕ) : ℝ) * Real.pi / 512) (evalHarmGrid oct isOuter j) := by
  unfold evalHarmGrid HarmMem
  have hD : 0 < D11 := by decide
  have hz0 : (⟨0, 0⟩ : Iv).Mem (0 : ℝ) := ⟨by simp, by simp⟩
  have ha0_eq : (if isOuter then aOut0_iv_lit else aIn0_iv_lit) = Iv.ofRat (strandA0 isOuter) D11 := by
    rw [scalar_iv_lit_eq.2.2.2.2.2.2.2.1, scalar_iv_lit_eq.2.2.2.2.2.2.2.2]; cases isOuter <;> rfl
  have ha0 : (Iv.ofRat (strandA0 isOuter) D11).Mem ((strandA0 isOuter : ℝ) / (D11 : ℝ)) :=
    Iv.mem_ofRat (strandA0 isOuter) hD
  have hmapA : (if isOuter then aOutIvLit else aInIvLit) = (strandAs isOuter).map (fun p => Iv.ofRat p D11) := by
    rw [list_iv_lit_eq.1, list_iv_lit_eq.2.2.2.1]; cases isOuter <;> rfl
  have hmapB : (if isOuter then bOutIvLit else bInIvLit) = (strandBs isOuter).map (fun p => Iv.ofRat p D11) := by
    rw [list_iv_lit_eq.2.1, list_iv_lit_eq.2.2.2.2.1]; cases isOuter <;> rfl
  have hmapT : (if isOuter then tOutIvLit else tInIvLit) = (strandTs isOuter).map (fun p => Iv.ofRat p D11) := by
    rw [list_iv_lit_eq.2.2.1, list_iv_lit_eq.2.2.2.2.2]; cases isOuter <;> rfl
  rw [ha0_eq, hmapA, hmapB, hmapT]
  set m0 := 2 * j + 1
  have hcs24 := mem_evalCosSin24Grid_go hoct m0 24 1
  have hgo : evalCosSin24Grid oct j = evalCosSin24Grid.go oct m0 24 (1 * m0) := by
    unfold evalCosSin24Grid; simp [m0]
  have hlenA : (strandAs isOuter).length = 24 := by cases isOuter <;> decide
  have hlen1 : (strandAs isOuter).length = (strandBs isOuter).length := by cases isOuter <;> decide
  have hlen2 : (strandAs isOuter).length = (strandTs isOuter).length := by cases isOuter <;> decide
  have hcs_len : (evalCosSin24Grid oct j).length = 24 := by
    rw [hgo]; exact hcs24.1
  have hcs_m : ∀ i < (evalCosSin24Grid oct j).length,
      ((evalCosSin24Grid oct j).getD i (⟨0, 0⟩, ⟨0, 0⟩)).1.Mem
        (Real.cos (((1 + i : ℕ) : ℝ) * (((2 * j + 1 : ℕ) : ℝ) * Real.pi / 512))) ∧
      ((evalCosSin24Grid oct j).getD i (⟨0, 0⟩, ⟨0, 0⟩)).2.Mem
        (Real.sin (((1 + i : ℕ) : ℝ) * (((2 * j + 1 : ℕ) : ℝ) * Real.pi / 512))) := by
    intro i hi
    rw [hcs_len] at hi
    have h := hcs24.2 i hi
    have heq : ((1 + i : ℕ) : ℝ) * ((m0 : ℝ) * (Real.pi / 512)) =
        ((1 + i : ℕ) : ℝ) * (((2 * j + 1 : ℕ) : ℝ) * Real.pi / 512) := by
      dsimp only [m0]; ring
    rw [hgo]; exact heq ▸ h
  have hharm := mem_fevalHarmFast 1 (evalCosSin24Grid oct j) (strandAs isOuter) (strandBs isOuter) (strandTs isOuter)
    (Iv.ofRat (strandA0 isOuter) D11) ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩
    ((strandA0 isOuter : ℝ) / (D11 : ℝ)) 0 0 0 0 0 0 0 0
    (hcs_len.trans hlenA.symm) hlen1 hlen2 hcs_m ha0 hz0 hz0 hz0 hz0 hz0 hz0 hz0 hz0
  rcases hharm with ⟨hA, hdA, hddA, hB, hdB, hddB, hT, hdT, hddT⟩
  set u := ((2 * j + 1 : ℕ) : ℝ) * Real.pi / 512
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have he : fourierCos (strandA0 isOuter) (strandAs isOuter) u =
        (strandA0 isOuter : ℝ) / (D11 : ℝ) + ∑ i ∈ Finset.range (strandAs isOuter).length,
          ((strandAs isOuter).getD i 0 : ℝ) / (D11 : ℝ) * Real.cos (((1 + i : ℕ) : ℝ) * u) := by
      unfold fourierCos; congr 1; apply Finset.sum_congr rfl; intro i _
      rw [show ((1 + i : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hA
  · have he : fourierCosDeriv (strandAs isOuter) u =
        0 - ∑ i ∈ Finset.range (strandAs isOuter).length,
          ((1 + i : ℕ) : ℝ) * (((strandAs isOuter).getD i 0 : ℝ) / (D11 : ℝ)) * Real.sin (((1 + i : ℕ) : ℝ) * u) := by
      unfold fourierCosDeriv; rw [zero_sub]; congr 1; apply Finset.sum_congr rfl; intro i _
      rw [show ((1 + i : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hdA
  · have he : fourierCosDeriv2 (strandAs isOuter) u =
        0 - ∑ i ∈ Finset.range (strandAs isOuter).length,
          ((1 + i : ℕ) : ℝ) ^ 2 * (((strandAs isOuter).getD i 0 : ℝ) / (D11 : ℝ)) * Real.cos (((1 + i : ℕ) : ℝ) * u) := by
      unfold fourierCosDeriv2; rw [zero_sub]; congr 1; apply Finset.sum_congr rfl; intro i _
      rw [show ((1 + i : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hddA
  · have he : fourierSin (strandBs isOuter) u =
        0 + ∑ i ∈ Finset.range (strandBs isOuter).length,
          ((strandBs isOuter).getD i 0 : ℝ) / (D11 : ℝ) * Real.sin (((1 + i : ℕ) : ℝ) * u) := by
      unfold fourierSin; rw [zero_add]; apply Finset.sum_congr rfl; intro i _
      rw [show ((1 + i : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hB
  · have he : fourierSinDeriv (strandBs isOuter) u =
        0 + ∑ i ∈ Finset.range (strandBs isOuter).length,
          ((1 + i : ℕ) : ℝ) * (((strandBs isOuter).getD i 0 : ℝ) / (D11 : ℝ)) * Real.cos (((1 + i : ℕ) : ℝ) * u) := by
      unfold fourierSinDeriv; rw [zero_add]; apply Finset.sum_congr rfl; intro i _
      rw [show ((1 + i : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hdB
  · have he : fourierSinDeriv2 (strandBs isOuter) u =
        0 - ∑ i ∈ Finset.range (strandBs isOuter).length,
          ((1 + i : ℕ) : ℝ) ^ 2 * (((strandBs isOuter).getD i 0 : ℝ) / (D11 : ℝ)) * Real.sin (((1 + i : ℕ) : ℝ) * u) := by
      unfold fourierSinDeriv2; rw [zero_sub]; congr 1; apply Finset.sum_congr rfl; intro i _
      rw [show ((1 + i : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hddB
  · have he : fourierSin (strandTs isOuter) u =
        0 + ∑ i ∈ Finset.range (strandTs isOuter).length,
          ((strandTs isOuter).getD i 0 : ℝ) / (D11 : ℝ) * Real.sin (((1 + i : ℕ) : ℝ) * u) := by
      unfold fourierSin; rw [zero_add]; apply Finset.sum_congr rfl; intro i _
      rw [show ((1 + i : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hT
  · have he : fourierSinDeriv (strandTs isOuter) u =
        0 + ∑ i ∈ Finset.range (strandTs isOuter).length,
          ((1 + i : ℕ) : ℝ) * (((strandTs isOuter).getD i 0 : ℝ) / (D11 : ℝ)) * Real.cos (((1 + i : ℕ) : ℝ) * u) := by
      unfold fourierSinDeriv; rw [zero_add]; apply Finset.sum_congr rfl; intro i _
      rw [show ((1 + i : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hdT
  · have he : fourierSinDeriv2 (strandTs isOuter) u =
        0 - ∑ i ∈ Finset.range (strandTs isOuter).length,
          ((1 + i : ℕ) : ℝ) ^ 2 * (((strandTs isOuter).getD i 0 : ℝ) / (D11 : ℝ)) * Real.sin (((1 + i : ℕ) : ℝ) * u) := by
      unfold fourierSinDeriv2; rw [zero_sub]; congr 1; apply Finset.sum_congr rfl; intro i _
      rw [show ((1 + i : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hddT

lemma HarmMem.of_sub {isOuter : Bool} {u : ℝ} {A B : HarmAcc}
    (hsub : harmSub A B = true) (hA : HarmMem isOuter u A) : HarmMem isOuter u B := by
  unfold harmSub at hsub
  simp only [Bool.and_eq_true, and_assoc] at hsub
  rcases hsub with ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩
  rcases hA with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  exact ⟨mem_of_ivSub s1 a1, mem_of_ivSub s2 a2, mem_of_ivSub s3 a3,
         mem_of_ivSub s4 a4, mem_of_ivSub s5 a5, mem_of_ivSub s6 a6,
         mem_of_ivSub s7 a7, mem_of_ivSub s8 a8, mem_of_ivSub s9 a9⟩

lemma HarmMem.hull_left {isOuter : Bool} {u : ℝ} {X Y : HarmAcc}
    (hX : HarmMem isOuter u X) : HarmMem isOuter u (harmHull X Y) := by
  rcases X with ⟨xA, xdA, xddA, xB, xdB, xddB, xT, xdT, xddT⟩
  rcases Y with ⟨yA, ydA, yddA, yB, ydB, yddB, yT, ydT, yddT⟩
  rcases hX with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  unfold harmHull
  exact ⟨mem_ivHull2_left a1, mem_ivHull2_left a2, mem_ivHull2_left a3,
         mem_ivHull2_left a4, mem_ivHull2_left a5, mem_ivHull2_left a6,
         mem_ivHull2_left a7, mem_ivHull2_left a8, mem_ivHull2_left a9⟩

lemma HarmMem.hull_right {isOuter : Bool} {u : ℝ} {X Y : HarmAcc}
    (hY : HarmMem isOuter u Y) : HarmMem isOuter u (harmHull X Y) := by
  rcases X with ⟨xA, xdA, xddA, xB, xdB, xddB, xT, xdT, xddT⟩
  rcases Y with ⟨yA, ydA, yddA, yB, ydB, yddB, yT, ydT, yddT⟩
  rcases hY with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  unfold harmHull
  exact ⟨mem_ivHull2_right a1, mem_ivHull2_right a2, mem_ivHull2_right a3,
         mem_ivHull2_right a4, mem_ivHull2_right a5, mem_ivHull2_right a6,
         mem_ivHull2_right a7, mem_ivHull2_right a8, mem_ivHull2_right a9⟩

private lemma fcd_add_two_pi (as : List Int) (u : ℝ) (k : Int) :
    fourierCosDeriv as (u + (k : ℝ) * (2 * Real.pi)) = fourierCosDeriv as u := by
  unfold fourierCosDeriv; congr 1; apply Finset.sum_congr rfl; intro j _
  have harg : ((j + 1 : ℕ) : ℝ) * (u + (k : ℝ) * (2 * Real.pi)) =
      ((j + 1 : ℕ) : ℝ) * u + (((((j + 1 : ℕ) : Int) * k : Int) : ℝ)) * (2 * Real.pi) := by
    push_cast; ring
  rw [harg, Real.sin_add_int_mul_two_pi]

private lemma fcd2_add_two_pi (as : List Int) (u : ℝ) (k : Int) :
    fourierCosDeriv2 as (u + (k : ℝ) * (2 * Real.pi)) = fourierCosDeriv2 as u := by
  unfold fourierCosDeriv2; congr 1; apply Finset.sum_congr rfl; intro j _
  have harg : ((j + 1 : ℕ) : ℝ) * (u + (k : ℝ) * (2 * Real.pi)) =
      ((j + 1 : ℕ) : ℝ) * u + (((((j + 1 : ℕ) : Int) * k : Int) : ℝ)) * (2 * Real.pi) := by
    push_cast; ring
  rw [harg, Real.cos_add_int_mul_two_pi]

private lemma fsd_add_two_pi (bs : List Int) (u : ℝ) (k : Int) :
    fourierSinDeriv bs (u + (k : ℝ) * (2 * Real.pi)) = fourierSinDeriv bs u := by
  unfold fourierSinDeriv; apply Finset.sum_congr rfl; intro j _
  have harg : ((j + 1 : ℕ) : ℝ) * (u + (k : ℝ) * (2 * Real.pi)) =
      ((j + 1 : ℕ) : ℝ) * u + (((((j + 1 : ℕ) : Int) * k : Int) : ℝ)) * (2 * Real.pi) := by
    push_cast; ring
  rw [harg, Real.cos_add_int_mul_two_pi]

private lemma fsd2_add_two_pi (bs : List Int) (u : ℝ) (k : Int) :
    fourierSinDeriv2 bs (u + (k : ℝ) * (2 * Real.pi)) = fourierSinDeriv2 bs u := by
  unfold fourierSinDeriv2; congr 1; apply Finset.sum_congr rfl; intro j _
  have harg : ((j + 1 : ℕ) : ℝ) * (u + (k : ℝ) * (2 * Real.pi)) =
      ((j + 1 : ℕ) : ℝ) * u + (((((j + 1 : ℕ) : Int) * k : Int) : ℝ)) * (2 * Real.pi) := by
    push_cast; ring
  rw [harg, Real.sin_add_int_mul_two_pi]

lemma HarmMem.shift_two_pi {isOuter : Bool} {u : ℝ} {h : HarmAcc} (k : Int)
    (hm : HarmMem isOuter (u + (k : ℝ) * (2 * Real.pi)) h) : HarmMem isOuter u h := by
  unfold HarmMem at hm ⊢
  rw [fourierCos_add_int_two_pi, fcd_add_two_pi, fcd2_add_two_pi,
      fourierSin_add_int_two_pi, fsd_add_two_pi, fsd2_add_two_pi,
      fourierSin_add_int_two_pi, fsd_add_two_pi, fsd2_add_two_pi] at hm
  exact hm

end TightKnotC22b
