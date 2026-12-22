module

public import C22b.SuperhelixDef
public import C22b.FlatCover


@[expose] public section

open Real Finset

namespace TightKnotC22b


def checkLeaf2D (o1 : Bool) (c1 : Int) (o2 : Bool) (c2 : Int) (uLo uHi lLo lHi : Int) : Bool :=
  forceInt ((uLo + uHi) / 2) fun um =>
  forceInt ((lLo + lHi) / 2) fun lm =>
  let duIv : Iv := ⟨uLo - um, uHi - um⟩
  let dlIv : Iv := ⟨lLo - lm, lHi - lm⟩
  fcheckBox2DFast o1 c1 o2 c2 ⟨uLo, uHi⟩ ⟨uLo + lLo, uHi + lHi⟩ ⟨um, um⟩ ⟨um + lm, um + lm⟩
    duIv dlIv (fsq duIv) (fsq dlIv)

def checkHelixCell (o1 : Bool) (c1 : Int) (o2 : Bool) (c2 : Int) (c : RectCell) : Bool :=
  checkLeaf2D o1 c1 o2 c2 c.xLo c.xHi c.yLo c.yHi

private lemma int_le_of_iv_mem {lo hi : Int} {x : ℝ} (hx : (⟨lo, hi⟩ : Iv).Mem x) :
    lo ≤ hi := by
  have hle : (lo : ℝ) / scaleR ≤ (hi : ℝ) / scaleR := hx.1.trans hx.2
  have hle' : (lo : ℝ) ≤ (hi : ℝ) := (div_le_div_iff_of_pos_right scaleR_pos).mp hle
  exact Int.cast_le.mp hle'

lemma dist_sq_gt_four_of_checkLeaf2D
    {o1 o2 : Bool} {c1 c2 uLo uHi lLo lHi : Int} {u L : ℝ}
    (hcheck : checkLeaf2D o1 c1 o2 c2 uLo uHi lLo lHi = true)
    (hu : (⟨uLo, uHi⟩ : Iv).Mem u) (hl : (⟨lLo, lHi⟩ : Iv).Mem L) :
    4 < ‖strandPos o1 c1 u - strandPos o2 c2 (u + L)‖ ^ 2 := by
  have hS : 0 < scaleR := scaleR_pos
  have hu_ord : uLo ≤ uHi := int_le_of_iv_mem hu
  have hl_ord : lLo ≤ lHi := int_le_of_iv_mem hl
  set um : Int := (uLo + uHi) / 2
  set lm : Int := (lLo + lHi) / 2
  have hum_lo : uLo ≤ um := by omega
  have hum_hi : um ≤ uHi := by omega
  have hlm_lo : lLo ≤ lm := by omega
  have hlm_hi : lm ≤ lHi := by omega
  set umR : ℝ := (um : ℝ) / scaleR
  set lmR : ℝ := (lm : ℝ) / scaleR
  have humR_lo : (uLo : ℝ) / scaleR ≤ umR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hum_lo) hS.le
  have humR_hi : umR ≤ (uHi : ℝ) / scaleR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hum_hi) hS.le
  have hlmR_lo : (lLo : ℝ) / scaleR ≤ lmR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlm_lo) hS.le
  have hlmR_hi : lmR ≤ (lHi : ℝ) / scaleR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlm_hi) hS.le
  have hum_mem : (⟨um, um⟩ : Iv).Mem umR := ⟨le_rfl, le_rfl⟩
  have hvm_mem : (⟨um + lm, um + lm⟩ : Iv).Mem (umR + lmR) := by
    unfold Iv.Mem; dsimp only [umR, lmR]; push_cast; rw [add_div]; exact ⟨le_rfl, le_rfl⟩
  have hu_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (⟨uLo, uHi⟩ : Iv).Mem (umR + t * (u - umR)) := by
    intro t ht; unfold Iv.Mem at hu ⊢; dsimp only at hu ⊢
    constructor <;> nlinarith [ht.1, ht.2, hu.1, hu.2, humR_lo, humR_hi]
  have hv_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (⟨uLo + lLo, uHi + lHi⟩ : Iv).Mem ((umR + lmR) + t * ((u - umR) + (L - lmR))) := by
    intro t ht; unfold Iv.Mem at hu hl ⊢; dsimp only at hu hl ⊢
    push_cast; rw [add_div, add_div]
    constructor <;> nlinarith [ht.1, ht.2, hu.1, hu.2, hl.1, hl.2, humR_lo, humR_hi, hlmR_lo, hlmR_hi]
  have hdu : (⟨uLo - um, uHi - um⟩ : Iv).Mem (u - umR) := by
    unfold Iv.Mem at hu ⊢; dsimp only [umR] at hu ⊢
    push_cast; rw [sub_div, sub_div]
    exact ⟨sub_le_sub_right hu.1 _, sub_le_sub_right hu.2 _⟩
  have hdl : (⟨lLo - lm, lHi - lm⟩ : Iv).Mem (L - lmR) := by
    unfold Iv.Mem at hl ⊢; dsimp only [lmR] at hl ⊢
    push_cast; rw [sub_div, sub_div]
    exact ⟨sub_le_sub_right hl.1 _, sub_le_sub_right hl.2 _⟩
  have hcheck' : fcheckBox2DFast o1 c1 o2 c2 ⟨uLo, uHi⟩ ⟨uLo + lLo, uHi + lHi⟩ ⟨um, um⟩ ⟨um + lm, um + lm⟩ ⟨uLo - um, uHi - um⟩ ⟨lLo - lm, lHi - lm⟩ (⟨uLo - um, uHi - um⟩ : Iv).sq (⟨lLo - lm, lHi - lm⟩ : Iv).sq = true := by
    simpa only [checkLeaf2D, forceInt_eq, fsq_eq] using hcheck
  exact dist_sq_gt_four_of_fcheckBox2DFast hcheck' hum_mem hvm_mem hu_seg hv_seg hdu hdl
    (Iv.mem_sq hdu) (Iv.mem_sq hdl)

lemma dist_sq_gt_four_of_helixCover
    {o1 o2 : Bool} {c1 c2 uLo uHi lLo lHi : Int}
    {xSlabs : List (Int × Int)} {cells : List RectCell}
    (hcheck : checkRectCover (checkHelixCell o1 c1 o2 c2) uLo uHi lLo lHi xSlabs cells = true) :
    ∀ u L : ℝ, (⟨uLo, uHi⟩ : Iv).Mem u → (⟨lLo, lHi⟩ : Iv).Mem L →
      4 < ‖strandPos o1 c1 u - strandPos o2 c2 (u + L)‖ ^ 2 := by
  intro u L hu hl
  obtain ⟨c, _, hPc, huc, hlc⟩ := rectCover_sound hcheck hu hl
  exact dist_sq_gt_four_of_checkLeaf2D hPc huc hlc


def listAbsSum : List Int → Int
  | [] => 0
  | x :: xs => (x.natAbs : Int) + listAbsSum xs

private lemma abs_fourierSin_aux (u : ℝ) :
    ∀ (k : ℕ) (bs : List Int),
      |∑ j ∈ Finset.range bs.length, ((bs.getD j 0 : Int) : ℝ) / (D11 : ℝ) *
        Real.sin (((k + j : ℕ) : ℝ) * u)| ≤ (listAbsSum bs : ℝ) / (D11 : ℝ)
  | _, [] => by simp [listAbsSum]
  | k, b :: bs => by
      have hD : (0 : ℝ) < (D11 : ℝ) := D11_pos
      rw [List.length_cons, Finset.sum_range_succ', add_comm]
      simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ, listAbsSum]
      have htail_eq :
          ∑ j ∈ Finset.range bs.length, ((bs.getD j 0 : Int) : ℝ) / (D11 : ℝ) *
            Real.sin (((k + (j + 1) : ℕ) : ℝ) * u) =
          ∑ j ∈ Finset.range bs.length, ((bs.getD j 0 : Int) : ℝ) / (D11 : ℝ) *
            Real.sin ((((k + 1) + j : ℕ) : ℝ) * u) := by
        apply Finset.sum_congr rfl; intro j _
        rw [show k + (j + 1) = k + 1 + j by omega]
      rw [htail_eq]
      have hhead : |((b : Int) : ℝ) / (D11 : ℝ) * Real.sin ((k : ℝ) * u)| ≤
          |((b : Int) : ℝ)| / (D11 : ℝ) := by
        rw [abs_mul, abs_div, abs_of_pos hD]
        exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hD.le) (Real.abs_sin_le_one _)
      have hih := abs_fourierSin_aux u (k + 1) bs
      have hcast : (((b.natAbs : Int) + listAbsSum bs : Int) : ℝ) / (D11 : ℝ) =
          |((b : Int) : ℝ)| / (D11 : ℝ) + (listAbsSum bs : ℝ) / (D11 : ℝ) := by
        push_cast; rw [add_div]
      rw [hcast]
      exact (abs_add_le _ _).trans (add_le_add hhead hih)

lemma abs_fourierSin_le (bs : List Int) (u : ℝ) :
    |fourierSin bs u| ≤ (listAbsSum bs : ℝ) / (D11 : ℝ) := by
  have heq : fourierSin bs u =
      ∑ j ∈ Finset.range bs.length, ((bs.getD j 0 : Int) : ℝ) / (D11 : ℝ) *
        Real.sin (((1 + j : ℕ) : ℝ) * u) := by
    unfold fourierSin; apply Finset.sum_congr rfl; intro j _
    rw [show ((1 + j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
  rw [heq]; exact abs_fourierSin_aux u 1 bs

def zDevBoundIv (isOuter : Bool) : Iv :=
  lam_iv.mul
    ((Rs_iv.mul (Iv.ofRat (listAbsSum (strandBs isOuter)) D11)).add
     (hs_iv.mul (Iv.ofRat (listAbsSum (strandTs isOuter)) D11)))

def zSlopeIv : Iv := (lam_iv.mul h_iv).mul invN_iv

def zTailL (o1 o2 : Bool) : Int :=
  match o1, o2 with
  | true, true => 13
  | true, false => 10
  | false, true => 10
  | false, false => 7

private lemma zTail_cert (o1 o2 : Bool) :
    2 * SCALE < ((zSlopeIv.scaleInt (zTailL o1 o2)).sub
      ((zDevBoundIv o1).add (zDevBoundIv o2))).lo := by
  cases o1 <;> cases o2 <;> decide

private lemma zSlope_pos : 0 < zSlopeIv.lo := by decide +kernel
private lemma Rs_pos : 0 < Rs_iv.lo := by decide +kernel
private lemma hs_pos : 0 < hs_iv.lo := by decide +kernel
private lemma lam_pos : 0 < lam_iv.lo := by decide +kernel

lemma abs_strandZ_dev_le (o : Bool) (u : ℝ) :
    |strandZ o u - clam * ch * cinvN * u| ≤ ((zDevBoundIv o).hi : ℝ) / scaleR := by
  have hS : 0 < scaleR := scaleR_pos
  have hlam : 0 < clam := lt_of_lt_of_le (div_pos (by exact_mod_cast lam_pos) hS) mem_lam_iv.1
  have hRs : 0 < cRs := lt_of_lt_of_le (div_pos (by exact_mod_cast Rs_pos) hS) mem_Rs_iv.1
  have hhs : 0 < chs := lt_of_lt_of_le (div_pos (by exact_mod_cast hs_pos) hS) mem_hs_iv.1
  have hdiff : strandZ o u - clam * ch * cinvN * u =
      clam * (cRs * fourierSin (strandBs o) u + chs * fourierSin (strandTs o) u) := by
    unfold strandZ; ring
  rw [hdiff, abs_mul, abs_of_pos hlam]
  have htri : |cRs * fourierSin (strandBs o) u + chs * fourierSin (strandTs o) u| ≤
      cRs * ((listAbsSum (strandBs o) : ℝ) / (D11 : ℝ)) +
      chs * ((listAbsSum (strandTs o) : ℝ) / (D11 : ℝ)) := by
    have h1 := abs_add_le (cRs * fourierSin (strandBs o) u) (chs * fourierSin (strandTs o) u)
    rw [abs_mul, abs_mul, abs_of_pos hRs, abs_of_pos hhs] at h1
    exact h1.trans (add_le_add
      (mul_le_mul_of_nonneg_left (abs_fourierSin_le _ u) hRs.le)
      (mul_le_mul_of_nonneg_left (abs_fourierSin_le _ u) hhs.le))
  have hD : 0 < D11 := by decide +kernel
  have hmem : (zDevBoundIv o).Mem
      (clam * (cRs * ((listAbsSum (strandBs o) : ℝ) / (D11 : ℝ)) +
               chs * ((listAbsSum (strandTs o) : ℝ) / (D11 : ℝ)))) :=
    Iv.mem_mul mem_lam_iv
      (Iv.mem_add (Iv.mem_mul mem_Rs_iv (Iv.mem_ofRat _ hD))
                  (Iv.mem_mul mem_hs_iv (Iv.mem_ofRat _ hD)))
  exact (mul_le_mul_of_nonneg_left htri hlam.le).trans hmem.2

lemma dist_sq_gt_four_of_z_tail (o1 o2 : Bool) (c1 c2 : Int) (u L : ℝ)
    (hL : (zTailL o1 o2 : ℝ) ≤ |L + (if c2 = 1 then 0 else Real.pi) - (if c1 = 1 then 0 else Real.pi)|) :
    4 < ‖strandPos o1 c1 u - strandPos o2 c2 (u + L)‖ ^ 2 := by
  have hS : 0 < scaleR := scaleR_pos
  have hsl_mem : zSlopeIv.Mem (clam * ch * cinvN) := by
    have h := Iv.mem_mul (Iv.mem_mul mem_lam_iv mem_h_iv) mem_invN_iv
    exact h
  have hsl_pos : 0 < clam * ch * cinvN :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast zSlope_pos) hS) hsl_mem.1
  have hd1 := abs_strandZ_dev_le o1 u
  have hd2 := abs_strandZ_dev_le o2 (u + L)
  set dev1 : ℝ := strandZ o1 u - clam * ch * cinvN * u
  set dev2 : ℝ := strandZ o2 (u + L) - clam * ch * cinvN * (u + L)
  set Leff : ℝ := L + (if c2 = 1 then 0 else Real.pi) - (if c1 = 1 then 0 else Real.pi)
  have hzeq : strandZOf o2 c2 (u + L) - strandZOf o1 c1 u = clam * ch * cinvN * Leff + (dev2 - dev1) := by
    unfold strandZOf z2Off; dsimp only [dev1, dev2, Leff]; split_ifs <;> ring
  have htri : clam * ch * cinvN * |Leff| - (|dev1| + |dev2|) ≤ |strandZOf o1 c1 u - strandZOf o2 c2 (u + L)| := by
    rw [show |strandZOf o1 c1 u - strandZOf o2 c2 (u + L)| = |strandZOf o2 c2 (u + L) - strandZOf o1 c1 u| from abs_sub_comm _ _, hzeq]
    have h1 := abs_sub_abs_le_abs_add (clam * ch * cinvN * Leff) (dev2 - dev1)
    have h2 : |clam * ch * cinvN * Leff| = clam * ch * cinvN * |Leff| := by
      rw [abs_mul, abs_of_pos hsl_pos]
    have h3 : |dev2 - dev1| ≤ |dev1| + |dev2| := by
      have := abs_sub dev2 dev1; linarith
    linarith [h1, h2, h3]
  have hslope_mul : (zTailL o1 o2 : ℝ) * (clam * ch * cinvN) ≤ clam * ch * cinvN * |Leff| := by
    nlinarith [mul_le_mul_of_nonneg_left hL hsl_pos.le]
  have hcert_mem : ((zSlopeIv.scaleInt (zTailL o1 o2)).sub
      ((zDevBoundIv o1).add (zDevBoundIv o2))).lo / scaleR ≤
      (zTailL o1 o2 : ℝ) * (clam * ch * cinvN) -
        (((zDevBoundIv o1).hi : ℝ) / scaleR + ((zDevBoundIv o2).hi : ℝ) / scaleR) := by
    have h1 := Iv.mem_scaleInt (zTailL o1 o2) hsl_mem
    unfold Iv.sub Iv.add; dsimp only
    push_cast; rw [sub_div, add_div]
    linarith [h1.1]
  have h2lt : (2 : ℝ) < (((zSlopeIv.scaleInt (zTailL o1 o2)).sub
      ((zDevBoundIv o1).add (zDevBoundIv o2))).lo : ℝ) / scaleR := by
    rw [lt_div_iff₀ hS]; unfold scaleR; exact_mod_cast zTail_cert o1 o2
  have hz_gt2 : 2 < |strandZOf o1 c1 u - strandZOf o2 c2 (u + L)| := by linarith
  have hnorm_ge : (strandZOf o1 c1 u - strandZOf o2 c2 (u + L)) ^ 2 ≤
      ‖strandPos o1 c1 u - strandPos o2 c2 (u + L)‖ ^ 2 := by
    rw [norm_sq_R3]
    simp only [PiLp.sub_apply, strandPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [sq_nonneg (strandX o1 c1 u - strandX o2 c2 (u + L)),
               sq_nonneg (strandY o1 c1 u - strandY o2 c2 (u + L))]
  have hsq_gt4 : 4 < (strandZOf o1 c1 u - strandZOf o2 c2 (u + L)) ^ 2 := by
    rw [← sq_abs]; nlinarith
  exact lt_of_lt_of_le hsq_gt4 hnorm_ge

end TightKnotC22b
