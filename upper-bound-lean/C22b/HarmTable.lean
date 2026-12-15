module

public import C22b.HarmTableData0
public import C22b.HarmTableData1
public import C22b.HarmTableData2
public import C22b.HarmTableData3
public import C22b.HarmTableData4
public import C22b.HarmTableData5
public import C22b.HarmTableData6
public import C22b.HarmTableData7
public import C22b.HarmTableSegOut
public import C22b.HarmTableSegIn

@[expose] public section

open Real

namespace TightKnotC22b

def ptEntry (isOuter : Bool) (j : Nat) : HarmAcc :=
  if isOuter then ptAllOut j else ptAllIn j

lemma mem_ptEntry (isOuter : Bool) (j : Nat) (hj : j < 512) :
    HarmMem isOuter (((2 * j + 1 : ℕ) : ℝ) * Real.pi / 512) (ptEntry isOuter j) := by
  cases isOuter
  · unfold ptEntry ptAllIn
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h255 : j ≤ 255
    · simp only [Nat.ble_eq, h255, ↓reduceIte]
      by_cases h127 : j ≤ 127
      · simp only [h127, ↓reduceIte]
        by_cases h63 : j ≤ 63
        · simp only [h63, ↓reduceIte]; exact mem_ptShard0 false j (by omega) (by omega)
        · simp only [h63, ↓reduceIte]; exact mem_ptShard1 false j (by omega) (by omega)
      · simp only [h127, ↓reduceIte]
        by_cases h191 : j ≤ 191
        · simp only [h191, ↓reduceIte]; exact mem_ptShard2 false j (by omega) (by omega)
        · simp only [h191, ↓reduceIte]; exact mem_ptShard3 false j (by omega) (by omega)
    · simp only [Nat.ble_eq, h255, ↓reduceIte]
      by_cases h383 : j ≤ 383
      · simp only [h383, ↓reduceIte]
        by_cases h319 : j ≤ 319
        · simp only [h319, ↓reduceIte]; exact mem_ptShard4 false j (by omega) (by omega)
        · simp only [h319, ↓reduceIte]; exact mem_ptShard5 false j (by omega) (by omega)
      · simp only [h383, ↓reduceIte]
        by_cases h447 : j ≤ 447
        · simp only [h447, ↓reduceIte]; exact mem_ptShard6 false j (by omega) (by omega)
        · simp only [h447, ↓reduceIte]; exact mem_ptShard7 false j (by omega) (by omega)
  · unfold ptEntry ptAllOut
    simp only [↓reduceIte]
    by_cases h255 : j ≤ 255
    · simp only [Nat.ble_eq, h255, ↓reduceIte]
      by_cases h127 : j ≤ 127
      · simp only [h127, ↓reduceIte]
        by_cases h63 : j ≤ 63
        · simp only [h63, ↓reduceIte]; exact mem_ptShard0 true j (by omega) (by omega)
        · simp only [h63, ↓reduceIte]; exact mem_ptShard1 true j (by omega) (by omega)
      · simp only [h127, ↓reduceIte]
        by_cases h191 : j ≤ 191
        · simp only [h191, ↓reduceIte]; exact mem_ptShard2 true j (by omega) (by omega)
        · simp only [h191, ↓reduceIte]; exact mem_ptShard3 true j (by omega) (by omega)
    · simp only [Nat.ble_eq, h255, ↓reduceIte]
      by_cases h383 : j ≤ 383
      · simp only [h383, ↓reduceIte]
        by_cases h319 : j ≤ 319
        · simp only [h319, ↓reduceIte]; exact mem_ptShard4 true j (by omega) (by omega)
        · simp only [h319, ↓reduceIte]; exact mem_ptShard5 true j (by omega) (by omega)
      · simp only [h383, ↓reduceIte]
        by_cases h447 : j ≤ 447
        · simp only [h447, ↓reduceIte]; exact mem_ptShard6 true j (by omega) (by omega)
        · simp only [h447, ↓reduceIte]; exact mem_ptShard7 true j (by omega) (by omega)

def segNode (isOuter : Bool) (idx : Nat) : HarmAcc :=
  if isOuter then segOutNode idx else segInNode idx

private lemma seg_leaf_ok (isOuter : Bool) (j : Nat) (hj : j < 512) :
    harmSub (binTaylor isOuter (ptEntry isOuter j)) (segNode isOuter (512 + j)) = true := by
  cases isOuter
  · exact segIn_leaves_sound j hj
  · exact segOut_leaves_sound j hj

private lemma seg_internal_ok (isOuter : Bool) (i : Nat) (h1 : 1 ≤ i) (h2 : i < 512) :
    harmSub (harmHull (segNode isOuter (2 * i)) (segNode isOuter (2 * i + 1))) (segNode isOuter i) = true := by
  cases isOuter
  · exact segIn_internal_sound i h1 h2
  · exact segOut_internal_sound i h1 h2

lemma mem_segNode (isOuter : Bool) :
    ∀ (k : Nat), k ≤ 9 → ∀ (idx : Nat), 2 ^ (9 - k) ≤ idx → idx < 2 ^ (10 - k) →
      let lo := idx * 2 ^ k - 512
      let hi := lo + 2 ^ k - 1
      ∀ (u : ℝ), (lo : ℝ) * (2 * Real.pi / 512) ≤ u → u ≤ ((hi + 1 : ℕ) : ℝ) * (2 * Real.pi / 512) →
        HarmMem isOuter u (segNode isOuter idx)
  | 0, _, idx, hlo, hhi, u, hu1, hu2 => by
    have hj_lt : idx - 512 < 512 := by omega
    have hidx : idx = 512 + (idx - 512) := by omega
    have hhi_eq : idx * 2 ^ 0 - 512 + 2 ^ 0 - 1 = idx - 512 := by norm_num
    rw [hhi_eq] at hu2
    have hlo_eq : idx * 2 ^ 0 - 512 = idx - 512 := by norm_num
    rw [hlo_eq] at hu1
    have hbin := binTaylor_mem (mem_ptEntry isOuter (idx - 512) hj_lt) hu1 hu2
    have hsub := seg_leaf_ok isOuter (idx - 512) hj_lt
    rw [← hidx] at hsub
    exact hbin.of_sub hsub
  | k + 1, hk, idx, hlo, hhi, u, hu1, hu2 => by
    have hpow_ge : 2 ^ (9 - k) ≤ 2 * idx := by
      have : 2 ^ (9 - k) = 2 * 2 ^ (9 - (k + 1)) := by
        rw [show 9 - k = (9 - (k + 1)) + 1 by omega, pow_succ]; ring
      omega
    have hpow_lt : 2 * idx + 1 < 2 ^ (10 - k) := by
      have : 2 ^ (10 - k) = 2 * 2 ^ (10 - (k + 1)) := by
        rw [show 10 - k = (10 - (k + 1)) + 1 by omega, pow_succ]; ring
      omega
    have hidx1 : 1 ≤ idx := by
      have : 1 ≤ 2 ^ (9 - (k + 1)) := Nat.one_le_two_pow
      omega
    have hidx512 : idx < 512 := by
      have h1 : 2 ^ (10 - (k + 1)) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hsub := seg_internal_ok isOuter idx hidx1 hidx512
    have hge512 : 512 ≤ (2 * idx) * 2 ^ k := by
      have h512 : 2 ^ (9 - k) * 2 ^ k = 512 := by
        rw [← pow_add, show 9 - k + k = 9 by omega]; norm_num
      rw [← h512]; exact Nat.mul_le_mul_right (2 ^ k) hpow_ge
    have hlo_L : (2 * idx) * 2 ^ k - 512 = idx * 2 ^ (k + 1) - 512 := by
      congr 1; rw [pow_succ]; ring
    have hhi_R : (2 * idx + 1) * 2 ^ k - 512 + 2 ^ k - 1 = idx * 2 ^ (k + 1) - 512 + 2 ^ (k + 1) - 1 := by
      have h1 : idx * 2 ^ (k + 1) = (2 * idx) * 2 ^ k := by rw [pow_succ]; ring
      have h2 : (2 * idx + 1) * 2 ^ k = (2 * idx) * 2 ^ k + 2 ^ k := by ring
      have h3 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    set m : Nat := (2 * idx + 1) * 2 ^ k - 512
    rcases le_total u ((m : ℝ) * (2 * Real.pi / 512)) with hL | hR
    · have hmL : (2 * idx) * 2 ^ k - 512 + 2 ^ k - 1 + 1 = m := by
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have h2 : (2 * idx + 1) * 2 ^ k = (2 * idx) * 2 ^ k + 2 ^ k := by ring
        omega
      have ihL := mem_segNode isOuter k (by omega) (2 * idx) hpow_ge (by omega) u
        (by rwa [hlo_L]) (by rwa [hmL])
      exact ihL.hull_left.of_sub hsub
    · have ihR := mem_segNode isOuter k (by omega) (2 * idx + 1) (by omega) hpow_lt u
        hR (by rwa [hhi_R])
      exact ihR.hull_right.of_sub hsub

lemma mem_segLeaf (isOuter : Bool) (j : Nat) (hj : j < 512) {u : ℝ}
    (hu1 : (j : ℝ) * (2 * Real.pi / 512) ≤ u)
    (hu2 : u ≤ ((j + 1 : ℕ) : ℝ) * (2 * Real.pi / 512)) :
    HarmMem isOuter u (segNode isOuter (512 + j)) := by
  have h := mem_segNode isOuter 0 (by omega) (512 + j) (by omega) (by norm_num; omega) u
  have hlo : (512 + j) * 2 ^ 0 - 512 = j := by norm_num
  rw [hlo] at h
  have hhi : j + 2 ^ 0 - 1 = j := by norm_num
  rw [hhi] at h
  exact h hu1 hu2

lemma mem_segRoot (isOuter : Bool) (u : ℝ) : HarmMem isOuter u (segNode isOuter 1) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let k : Int := Int.floor (u / (2 * Real.pi))
  let ur : ℝ := u + ((-k : Int) : ℝ) * (2 * Real.pi)
  have hk_le : (k : ℝ) ≤ u / (2 * Real.pi) := Int.floor_le (u / (2 * Real.pi))
  have hk_lt : u / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one (u / (2 * Real.pi))
  have hur_lo : (0 : ℝ) ≤ ur := by
    dsimp only [ur]; push_cast
    have := (le_div_iff₀ h2pi).mp hk_le
    linarith
  have hur_hi : ur ≤ 2 * Real.pi := by
    dsimp only [ur]; push_cast
    have := (div_lt_iff₀ h2pi).mp hk_lt
    linarith
  have hroot := mem_segNode isOuter 9 le_rfl 1 (by decide) (by decide) ur
    (by simpa using hur_lo) (by norm_num; linarith)
  exact hroot.shift_two_pi (-k)

def querySeg (isOuter : Bool) : Nat → Nat → Nat → Nat → Nat → Nat → HarmAcc
  | 0, idx, _, _, _, _ => segNode isOuter idx
  | k + 1, idx, lo, hi, l, r =>
    if Nat.ble l lo && Nat.ble hi r then segNode isOuter idx
    else
      let mid := Nat.div (Nat.add lo hi) 2
      if Nat.ble r mid then querySeg isOuter k (Nat.mul 2 idx) lo mid l r
      else if Nat.ble (Nat.add mid 1) l then querySeg isOuter k (Nat.add (Nat.mul 2 idx) 1) (Nat.add mid 1) hi l r
      else harmHull
        (querySeg isOuter k (Nat.mul 2 idx) lo mid l mid)
        (querySeg isOuter k (Nat.add (Nat.mul 2 idx) 1) (Nat.add mid 1) hi (Nat.add mid 1) r)

lemma mem_querySeg (isOuter : Bool) :
    ∀ (k : Nat), k ≤ 9 → ∀ (idx l r : Nat),
      2 ^ (9 - k) ≤ idx → idx < 2 ^ (10 - k) →
      let lo := idx * 2 ^ k - 512
      let hi := lo + 2 ^ k - 1
      lo ≤ l → l ≤ r → r ≤ hi →
      ∀ (u : ℝ), (l : ℝ) * (2 * Real.pi / 512) ≤ u → u ≤ ((r + 1 : ℕ) : ℝ) * (2 * Real.pi / 512) →
        HarmMem isOuter u (querySeg isOuter k idx lo hi l r)
  | 0, _, idx, l, r, hlo, hhi, hl, hlr, hr, u, hu1, hu2 => by
    unfold querySeg
    have hle1 : ((idx * 2 ^ 0 - 512 : ℕ) : ℝ) * (2 * Real.pi / 512) ≤ (l : ℝ) * (2 * Real.pi / 512) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by positivity)
    have hle2 : ((r + 1 : ℕ) : ℝ) * (2 * Real.pi / 512) ≤ ((idx * 2 ^ 0 - 512 + 2 ^ 0 - 1 + 1 : ℕ) : ℝ) * (2 * Real.pi / 512) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by norm_num at hr ⊢; omega : r + 1 ≤ idx * 2 ^ 0 - 512 + 2 ^ 0 - 1 + 1)) (by positivity)
    exact mem_segNode isOuter 0 (by omega) idx hlo hhi u (hle1.trans hu1) (hu2.trans hle2)
  | k + 1, hk, idx, l, r, hlo, hhi, hl, hlr, hr, u, hu1, hu2 => by
    unfold querySeg
    by_cases hcov : l ≤ idx * 2 ^ (k + 1) - 512 ∧ idx * 2 ^ (k + 1) - 512 + 2 ^ (k + 1) - 1 ≤ r
    · simp only [Bool.and_eq_true, Nat.ble_eq, hcov.1, hcov.2, and_self, ↓reduceIte]
      have h1 : ((idx * 2 ^ (k + 1) - 512 : ℕ) : ℝ) * (2 * Real.pi / 512) ≤ (l : ℝ) * (2 * Real.pi / 512) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by positivity)
      have h2 : ((r + 1 : ℕ) : ℝ) * (2 * Real.pi / 512) ≤ ((idx * 2 ^ (k + 1) - 512 + 2 ^ (k + 1) - 1 + 1 : ℕ) : ℝ) * (2 * Real.pi / 512) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r + 1 ≤ idx * 2 ^ (k + 1) - 512 + 2 ^ (k + 1) - 1 + 1)) (by positivity)
      exact mem_segNode isOuter (k + 1) hk idx hlo hhi u (h1.trans hu1) (hu2.trans h2)
    · have hcovF : (Nat.ble l (idx * 2 ^ (k + 1) - 512) && Nat.ble (idx * 2 ^ (k + 1) - 512 + 2 ^ (k + 1) - 1) r) = false := by
        cases hb : (Nat.ble l (idx * 2 ^ (k + 1) - 512) && Nat.ble (idx * 2 ^ (k + 1) - 512 + 2 ^ (k + 1) - 1) r)
        · rfl
        · simp only [Bool.and_eq_true, Nat.ble_eq] at hb; exact absurd hb hcov
      rw [hcovF]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hpow_ge : 2 ^ (9 - k) ≤ 2 * idx := by
        have : 2 ^ (9 - k) = 2 * 2 ^ (9 - (k + 1)) := by
          rw [show 9 - k = (9 - (k + 1)) + 1 by omega, pow_succ]; ring
        omega
      have hpow_lt : 2 * idx + 1 < 2 ^ (10 - k) := by
        have : 2 ^ (10 - k) = 2 * 2 ^ (10 - (k + 1)) := by
          rw [show 10 - k = (10 - (k + 1)) + 1 by omega, pow_succ]; ring
        omega
      have hge512 : 512 ≤ (2 * idx) * 2 ^ k := by
        have h512 : 2 ^ (9 - k) * 2 ^ k = 512 := by
          rw [← pow_add, show 9 - k + k = 9 by omega]; norm_num
        rw [← h512]; exact Nat.mul_le_mul_right (2 ^ k) hpow_ge
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hloL : (2 * idx) * 2 ^ k - 512 = idx * 2 ^ (k + 1) - 512 := by congr 1; rw [pow_succ]; ring
      have hmid : Nat.div (Nat.add (idx * 2 ^ (k + 1) - 512) (idx * 2 ^ (k + 1) - 512 + 2 ^ (k + 1) - 1)) 2 =
          (2 * idx) * 2 ^ k - 512 + 2 ^ k - 1 := by
        have h1 : idx * 2 ^ (k + 1) = (2 * idx) * 2 ^ k := by rw [pow_succ]; ring
        have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
        change ((idx * 2 ^ (k + 1) - 512) + (idx * 2 ^ (k + 1) - 512 + 2 ^ (k + 1) - 1)) / 2 = _
        omega
      have hloR : (2 * idx) * 2 ^ k - 512 + 2 ^ k - 1 + 1 = (2 * idx + 1) * 2 ^ k - 512 := by
        have h2 : (2 * idx + 1) * 2 ^ k = (2 * idx) * 2 ^ k + 2 ^ k := by ring
        omega
      have hhiR : (2 * idx + 1) * 2 ^ k - 512 + 2 ^ k - 1 = idx * 2 ^ (k + 1) - 512 + 2 ^ (k + 1) - 1 := by
        have h1 : idx * 2 ^ (k + 1) = (2 * idx) * 2 ^ k := by rw [pow_succ]; ring
        have h2 : (2 * idx + 1) * 2 ^ k = (2 * idx) * 2 ^ k + 2 ^ k := by ring
        have h3 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
        omega
      rw [hmid]
      set mid : Nat := (2 * idx) * 2 ^ k - 512 + 2 ^ k - 1
      have hlL : (2 * idx) * 2 ^ k - 512 ≤ l := hloL.symm ▸ hl
      have hrR : r ≤ (2 * idx + 1) * 2 ^ k - 512 + 2 ^ k - 1 := hhiR.symm ▸ hr
      by_cases hr_le : r ≤ mid
      · simp only [Nat.ble_eq, hr_le, ↓reduceIte]
        have ih := mem_querySeg isOuter k (by omega) (2 * idx) l r hpow_ge (by omega)
          hlL hlr hr_le u hu1 hu2
        exact (hloL ▸ ih)
      · simp only [Nat.ble_eq, hr_le, ↓reduceIte]
        by_cases hl_ge : mid + 1 ≤ l
        · simp only [show Nat.add mid 1 = mid + 1 from rfl, hl_ge, ↓reduceIte]
          have hlR : (2 * idx + 1) * 2 ^ k - 512 ≤ l := hloR ▸ hl_ge
          have ih := mem_querySeg isOuter k (by omega) (2 * idx + 1) l r (by omega) hpow_lt
            hlR hlr hrR u hu1 hu2
          rw [hloR, ← hhiR]; exact ih
        · simp only [show Nat.add mid 1 = mid + 1 from rfl, hl_ge, ↓reduceIte]
          have hl_mid : l ≤ mid := by omega
          have hmid1_r : mid + 1 ≤ r := by omega
          rcases le_total u (((mid + 1 : ℕ) : ℝ) * (2 * Real.pi / 512)) with huL | huR
          · have ihL := mem_querySeg isOuter k (by omega) (2 * idx) l mid hpow_ge (by omega)
              hlL hl_mid le_rfl u hu1 huL
            exact HarmMem.hull_left (by rw [← hloL]; exact ihL)
          · have ihR := mem_querySeg isOuter k (by omega) (2 * idx + 1) ((2 * idx + 1) * 2 ^ k - 512) r (by omega) hpow_lt
              le_rfl (hloR ▸ hmid1_r) hrR u (hloR ▸ huR) hu2
            exact HarmMem.hull_right (by rw [hloR, ← hhiR]; exact ihR)

def evalHarmTable (isOuter : Bool) (U : Iv) : HarmAcc :=
  match U with
  | ⟨ulo, uhi⟩ =>
    forceInt (Int.sub uhi ulo) fun w =>
    if ile twoPiIv.lo w then
      segNode isOuter 1
    else if ile w stepHi then
      forceInt (Int.ediv (Int.add ulo uhi) (Int.mul 2 twoPiIv.lo)) fun q0 =>
      match fsub ⟨ulo, uhi⟩ (fscale q0 twoPiIv) with
      | ⟨rlo, rhi⟩ =>
        forceInt (Int.add rlo rhi) fun mid2 =>
        forceInt (if ile (Int.mul 2 twoPiIv.lo) mid2 then Int.add q0 1
                  else if ile mid2 (-1) then Int.sub q0 1
                  else q0) fun q =>
        match fsub ⟨ulo, uhi⟩ (fscale q twoPiIv) with
        | ⟨ulo', uhi'⟩ =>
          let jc := match Int.ediv (Int.add ulo' uhi') (Int.mul 2 stepLo) with
            | Int.negSucc _ => 0
            | Int.ofNat n => if Nat.ble n 511 then n else 511
          evalHarmTaylorAt isOuter (ptEntry isOuter jc) (fsub ⟨ulo', uhi'⟩ (uCenterIv jc))
    else
      forceInt (Int.ediv ulo twoPiIv.lo) fun q0 =>
      match fsub ⟨ulo, uhi⟩ (fscale q0 twoPiIv) with
      | ⟨r0lo, _⟩ =>
        forceInt (if ile r0lo (-1) then Int.sub q0 1
                  else if ile twoPiIv.lo r0lo then Int.add q0 1
                  else q0) fun q =>
        match fsub ⟨ulo, uhi⟩ (fscale q twoPiIv) with
        | ⟨rlo, rhi⟩ =>
          if ile 0 rlo then
            match Int.ediv rlo stepHi, Int.ediv rhi stepLo with
            | Int.ofNat j0, Int.ofNat j1 =>
              if Nat.ble j0 511 then
                if Nat.ble j1 511 then
                  if Nat.ble j0 j1 then querySeg isOuter 9 1 0 511 j0 j1 else segNode isOuter 1
                else if Nat.ble j1 1023 then
                  harmHull (querySeg isOuter 9 1 0 511 j0 511) (querySeg isOuter 9 1 0 511 0 (Nat.sub j1 512))
                else segNode isOuter 1
              else segNode isOuter 1
            | _, _ => segNode isOuter 1
          else segNode isOuter 1

private lemma stepHi_pos : (0 : Int) < stepHi := by decide +kernel
private lemma stepLo_pos : (0 : Int) < stepLo := by decide +kernel

lemma mem_evalHarmTable (isOuter : Bool) {u : ℝ} {U : Iv} (hU : U.Mem u) :
    HarmMem isOuter u (evalHarmTable isOuter U) := by
  rcases U with ⟨ulo, uhi⟩
  unfold evalHarmTable; simp only [forceInt_eq]
  by_cases hw1 : ile twoPiIv.lo (Int.sub uhi ulo) = true
  · rw [hw1]; simp only [↓reduceIte]; exact mem_segRoot isOuter u
  · rw [Bool.eq_false_iff.mpr hw1]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hw2 : ile (Int.sub uhi ulo) stepHi = true
    · rw [hw2]; simp only [↓reduceIte]
      set q0 := Int.ediv (Int.add ulo uhi) (Int.mul 2 twoPiIv.lo)
      cases fsub ⟨ulo, uhi⟩ (fscale q0 twoPiIv) with | mk rlo rhi =>
      dsimp only
      set q := if ile (Int.mul 2 twoPiIv.lo) (Int.add rlo rhi) then Int.add q0 1
               else if ile (Int.add rlo rhi) (-1) then Int.sub q0 1
               else q0
      have hred : (fsub ⟨ulo, uhi⟩ (fscale q twoPiIv)).Mem (u + ((-q : Int) : ℝ) * (2 * Real.pi)) := by
        rw [fsub_eq, fscale_eq]
        have h := Iv.mem_sub hU (Iv.mem_scaleInt q mem_twoPiIv)
        have heq : u - (q : ℝ) * (2 * Real.pi) = u + ((-q : Int) : ℝ) * (2 * Real.pi) := by push_cast; ring
        exact heq ▸ h
      cases hf : fsub ⟨ulo, uhi⟩ (fscale q twoPiIv) with | mk ulo' uhi' =>
      rw [hf] at hred; dsimp only
      set jc := match Int.ediv (Int.add ulo' uhi') (Int.mul 2 stepLo) with
        | Int.negSucc _ => 0
        | Int.ofNat n => if Nat.ble n 511 then n else 511
      have hjc : jc < 512 := by
        dsimp only [jc]
        cases Int.ediv (Int.add ulo' uhi') (Int.mul 2 stepLo) with
        | negSucc _ => dsimp only; omega
        | ofNat n =>
          by_cases hn : n ≤ 511
          · simp only [Nat.ble_eq, hn, ↓reduceIte]; omega
          · simp only [Nat.ble_eq, hn, ↓reduceIte]; omega
      have hdu : (fsub ⟨ulo', uhi'⟩ (uCenterIv jc)).Mem
          ((u + ((-q : Int) : ℝ) * (2 * Real.pi)) - ((2 * jc + 1 : ℕ) : ℝ) * Real.pi / 512) := by
        rw [fsub_eq]; exact Iv.mem_sub hred (mem_uCenterIv jc)
      exact (mem_evalHarmTaylorAt (mem_ptEntry isOuter jc hjc) hdu).shift_two_pi (-q)
    · rw [Bool.eq_false_iff.mpr hw2]; simp only [Bool.false_eq_true, ↓reduceIte]
      set q0 := Int.ediv ulo twoPiIv.lo
      cases fsub ⟨ulo, uhi⟩ (fscale q0 twoPiIv) with | mk r0lo r0hi =>
      dsimp only
      set q := if ile r0lo (-1) then Int.sub q0 1
               else if ile twoPiIv.lo r0lo then Int.add q0 1
               else q0
      have hred : (fsub ⟨ulo, uhi⟩ (fscale q twoPiIv)).Mem (u + ((-q : Int) : ℝ) * (2 * Real.pi)) := by
        rw [fsub_eq, fscale_eq]
        have h := Iv.mem_sub hU (Iv.mem_scaleInt q mem_twoPiIv)
        have heq : u - (q : ℝ) * (2 * Real.pi) = u + ((-q : Int) : ℝ) * (2 * Real.pi) := by push_cast; ring
        exact heq ▸ h
      cases hf : fsub ⟨ulo, uhi⟩ (fscale q twoPiIv) with | mk rlo rhi =>
      rw [hf] at hred; dsimp only
      by_cases hrlo_nn : 0 ≤ rlo
      · have hrlo_ble : ile 0 rlo = true := by rw [ile_eq_decide]; exact decide_eq_true hrlo_nn
        rw [hrlo_ble]; simp only [↓reduceIte]
        cases hj0 : Int.ediv rlo stepHi with
        | negSucc _ => exact mem_segRoot isOuter u
        | ofNat j0 =>
          cases hj1 : Int.ediv rhi stepLo with
          | negSucc _ => exact mem_segRoot isOuter u
          | ofNat j1 =>
            dsimp only
            have hS : 0 < scaleR := scaleR_pos
            have hstepHi : 2 * Real.pi / 512 ≤ (stepHi : ℝ) / scaleR := mem_stepIv.2
            have hstepLo : (stepLo : ℝ) / scaleR ≤ 2 * Real.pi / 512 := mem_stepIv.1
            have hj0_le : (j0 : ℝ) * (2 * Real.pi / 512) ≤ u + ((-q : Int) : ℝ) * (2 * Real.pi) := by
              have hmul_le : (j0 : Int) * stepHi ≤ rlo := by
                have hdiv := Int.mul_ediv_add_emod rlo stepHi
                have hmod := Int.emod_nonneg rlo (ne_of_gt stepHi_pos)
                have hj0' : rlo / stepHi = (j0 : Int) := hj0
                rw [hj0'] at hdiv; linarith
              have h1 : (j0 : ℝ) * (2 * Real.pi / 512) ≤ (j0 : ℝ) * ((stepHi : ℝ) / scaleR) :=
                mul_le_mul_of_nonneg_left hstepHi (Nat.cast_nonneg j0)
              have h2 : (j0 : ℝ) * ((stepHi : ℝ) / scaleR) ≤ (rlo : ℝ) / scaleR := by
                rw [← mul_div_assoc]
                exact div_le_div_of_nonneg_right (by exact_mod_cast hmul_le) hS.le
              exact h1.trans (h2.trans hred.1)
            have hj1_ge : u + ((-q : Int) : ℝ) * (2 * Real.pi) ≤ ((j1 + 1 : ℕ) : ℝ) * (2 * Real.pi / 512) := by
              have hlt : rhi < ((j1 + 1 : ℕ) : Int) * stepLo := by
                have hdiv := Int.mul_ediv_add_emod rhi stepLo
                have hmod := Int.emod_lt_of_pos rhi stepLo_pos
                have hj1' : rhi / stepLo = (j1 : Int) := hj1
                rw [hj1'] at hdiv; push_cast; linarith
              have h1 : (rhi : ℝ) / scaleR ≤ ((j1 + 1 : ℕ) : ℝ) * ((stepLo : ℝ) / scaleR) := by
                rw [← mul_div_assoc]
                exact div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) hS.le
              have h2 : ((j1 + 1 : ℕ) : ℝ) * ((stepLo : ℝ) / scaleR) ≤ ((j1 + 1 : ℕ) : ℝ) * (2 * Real.pi / 512) :=
                mul_le_mul_of_nonneg_left hstepLo (Nat.cast_nonneg _)
              exact hred.2.trans (h1.trans h2)
            by_cases h0_511 : j0 ≤ 511
            · simp only [Nat.ble_eq, h0_511, ↓reduceIte]
              by_cases h1_511 : j1 ≤ 511
              · simp only [h1_511, ↓reduceIte]
                by_cases h01 : j0 ≤ j1
                · simp only [h01, ↓reduceIte]
                  have hq := mem_querySeg isOuter 9 le_rfl 1 j0 j1 (by decide) (by decide)
                    (by omega) h01 (by omega) _ hj0_le hj1_ge
                  exact hq.shift_two_pi (-q)
                · simp only [h01, ↓reduceIte]
                  exact mem_segRoot isOuter u
              · simp only [h1_511, ↓reduceIte]
                by_cases h1_1023 : j1 ≤ 1023
                · simp only [h1_1023, ↓reduceIte]
                  set ur := u + ((-q : Int) : ℝ) * (2 * Real.pi)
                  rcases le_total ur (2 * Real.pi) with hur1 | hur2
                  · have h512 : ((511 + 1 : ℕ) : ℝ) * (2 * Real.pi / 512) = 2 * Real.pi := by push_cast; ring
                    have hqL := mem_querySeg isOuter 9 le_rfl 1 j0 511 (by decide) (by decide)
                      (by omega) h0_511 (by decide) ur hj0_le (by rwa [h512])
                    exact hqL.hull_left.shift_two_pi (-q)
                  · set ur2 := ur + ((-1 : Int) : ℝ) * (2 * Real.pi)
                    have hur2_lo : ((0 : ℕ) : ℝ) * (2 * Real.pi / 512) ≤ ur2 := by
                      dsimp only [ur2]; push_cast; linarith
                    have hur2_hi : ur2 ≤ (((j1 - 512) + 1 : ℕ) : ℝ) * (2 * Real.pi / 512) := by
                      dsimp only [ur2]
                      have hsub : (((j1 - 512) + 1 : ℕ) : ℝ) * (2 * Real.pi / 512) =
                          ((j1 + 1 : ℕ) : ℝ) * (2 * Real.pi / 512) - 2 * Real.pi := by
                        have hcast : ((j1 - 512 + 1 : ℕ) : ℝ) = ((j1 + 1 : ℕ) : ℝ) - 512 := by
                          have : j1 - 512 + 1 + 512 = j1 + 1 := by omega
                          have hR : ((j1 - 512 + 1 + 512 : ℕ) : ℝ) = ((j1 + 1 : ℕ) : ℝ) := by exact_mod_cast this
                          push_cast at hR ⊢; linarith
                        rw [hcast]; ring
                      rw [hsub]; push_cast at hj1_ge ⊢; linarith
                    have hqR := mem_querySeg isOuter 9 le_rfl 1 0 (j1 - 512) (by decide) (by decide)
                      (by omega) (by omega) (by omega) ur2 hur2_lo hur2_hi
                    have hshift1 : HarmMem isOuter ur (querySeg isOuter 9 1 0 511 0 (j1 - 512)) :=
                      hqR.shift_two_pi (-1)
                    exact hshift1.hull_right.shift_two_pi (-q)
                · simp only [h1_1023, ↓reduceIte]
                  exact mem_segRoot isOuter u
            · simp only [Nat.ble_eq, h0_511, ↓reduceIte]
              exact mem_segRoot isOuter u
      · have hrlo_ble : ile 0 rlo = false := by
          rw [ile_eq_decide]; exact decide_eq_false hrlo_nn
        rw [hrlo_ble]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact mem_segRoot isOuter u

end TightKnotC22b
