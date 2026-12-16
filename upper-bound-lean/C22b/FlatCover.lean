module

public import C22b.IntervalArith
import C22b.IsotopyElem


@[expose] public section

open Real

namespace TightKnotC22b

private lemma iv_div_le {a b : Int} (h : a ≤ b) :
    (a : ℝ) / scaleR ≤ (b : ℝ) / scaleR :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) scaleR_pos.le

def checkChain1D (P : Int → Int → Bool) : Int → Int → List (Int × Int) → Bool
  | _, _, [] => false
  | cur, target, [(a, b)] => decide (a ≤ cur) && decide (target ≤ b) && P a b
  | cur, target, (a, b) :: rest =>
      decide (a ≤ cur) && P a b && checkChain1D P b target rest

lemma chain1D_sound {P : Int → Int → Bool} :
    ∀ (segs : List (Int × Int)) (cur target : Int) {x : ℝ},
      checkChain1D P cur target segs = true →
      (cur : ℝ) / scaleR ≤ x → x ≤ (target : ℝ) / scaleR →
      ∃ a b : Int, P a b = true ∧ (⟨a, b⟩ : Iv).Mem x
  | [], _, _, _, hchk, _, _ => by simp [checkChain1D] at hchk
  | [(a, b)], cur, target, x, hchk, hlo, hhi => by
      simp only [checkChain1D, Bool.and_eq_true, decide_eq_true_eq] at hchk
      exact ⟨a, b, hchk.2, (iv_div_le hchk.1.1).trans hlo, hhi.trans (iv_div_le hchk.1.2)⟩
  | (a, b) :: s2 :: rest, cur, target, x, hchk, hlo, hhi => by
      simp only [checkChain1D, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases le_total x ((b : ℝ) / scaleR) with hxb | hbx
      · exact ⟨a, b, hchk.1.2, (iv_div_le hchk.1.1).trans hlo, hxb⟩
      · exact chain1D_sound (s2 :: rest) b target hchk.2 hbx hhi

structure RectCell where
  xLo : Int
  xHi : Int
  yLo : Int
  yHi : Int
  flag : Bool := false
  deriving Repr, DecidableEq

def checkYCover (y1 : Int) : Int → List RectCell → Bool
  | _, [] => false
  | cur, [c] => decide (c.yLo ≤ cur) && decide (y1 ≤ c.yHi)
  | cur, c :: rest =>
      decide (c.yLo ≤ cur) &&
        (decide (y1 ≤ c.yHi) || checkYCover y1 (if cur < c.yHi then c.yHi else cur) rest)

lemma yCover_sound {y1 : Int} :
    ∀ (cells : List RectCell) (cur : Int) {y : ℝ},
      checkYCover y1 cur cells = true →
      (cur : ℝ) / scaleR ≤ y → y ≤ (y1 : ℝ) / scaleR →
      ∃ c ∈ cells, (⟨c.yLo, c.yHi⟩ : Iv).Mem y
  | [], _, _, hchk, _, _ => by simp [checkYCover] at hchk
  | [c], cur, y, hchk, hlo, hhi => by
      simp only [checkYCover, Bool.and_eq_true, decide_eq_true_eq] at hchk
      exact ⟨c, List.mem_singleton_self c, (iv_div_le hchk.1).trans hlo, hhi.trans (iv_div_le hchk.2)⟩
  | c :: c2 :: rest, cur, y, hchk, hlo, hhi => by
      simp only [checkYCover, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
      rcases hchk.2 with hdone | hnext
      · exact ⟨c, List.mem_cons_self, (iv_div_le hchk.1).trans hlo, hhi.trans (iv_div_le hdone)⟩
      · rcases le_total y ((c.yHi : ℝ) / scaleR) with hyc | hcy
        · exact ⟨c, List.mem_cons_self, (iv_div_le hchk.1).trans hlo, hyc⟩
        · have hnext_lo : ((if cur < c.yHi then c.yHi else cur : Int) : ℝ) / scaleR ≤ y := by
            split_ifs
            · exact hcy
            · exact hlo
          obtain ⟨c', hc'mem, hc'y⟩ := yCover_sound (c2 :: rest) _ hnext hnext_lo hhi
          exact ⟨c', List.mem_cons_of_mem c hc'mem, hc'y⟩

def checkSlabY (y0 y1 a b : Int) (cells : List RectCell) : Bool :=
  checkYCover y1 y0 (cells.filter (fun c => decide (c.xLo ≤ a) && decide (b ≤ c.xHi)))

def checkRectCover (P : RectCell → Bool) (x0 x1 y0 y1 : Int)
    (xSlabs : List (Int × Int)) (cells : List RectCell) : Bool :=
  cells.all P && checkChain1D (fun a b => checkSlabY y0 y1 a b cells) x0 x1 xSlabs

lemma rectCover_sound {P : RectCell → Bool} {x0 x1 y0 y1 : Int}
    {xSlabs : List (Int × Int)} {cells : List RectCell} {x y : ℝ}
    (hcov : checkRectCover P x0 x1 y0 y1 xSlabs cells = true)
    (hx : (⟨x0, x1⟩ : Iv).Mem x) (hy : (⟨y0, y1⟩ : Iv).Mem y) :
    ∃ c ∈ cells, P c = true ∧ (⟨c.xLo, c.xHi⟩ : Iv).Mem x ∧ (⟨c.yLo, c.yHi⟩ : Iv).Mem y := by
  simp only [checkRectCover, Bool.and_eq_true] at hcov
  obtain ⟨a, b, hslab, hxab⟩ := chain1D_sound xSlabs x0 x1 hcov.2 hx.1 hx.2
  obtain ⟨c, hcmem, hcy⟩ := yCover_sound _ y0 hslab hy.1 hy.2
  rw [List.mem_filter] at hcmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcmem
  have hPc : P c = true := List.all_eq_true.mp hcov.1 c hcmem.1
  exact ⟨c, hcmem.1, hPc, ⟨(iv_div_le hcmem.2.1).trans hxab.1, hxab.2.trans (iv_div_le hcmem.2.2)⟩, hcy⟩

lemma cover1D_join {P : ℝ → Prop} {a mid b : Int}
    (hL : ∀ x, (⟨a, mid⟩ : Iv).Mem x → P x)
    (hR : ∀ x, (⟨mid, b⟩ : Iv).Mem x → P x) :
    ∀ x, (⟨a, b⟩ : Iv).Mem x → P x := by
  intro x hx
  rcases le_total x ((mid : ℝ) / scaleR) with h | h
  · exact hL x ⟨hx.1, h⟩
  · exact hR x ⟨h, hx.2⟩

lemma cover2D_joinX {P : ℝ → ℝ → Prop} {x0 xMid x1 y0 y1 : Int}
    (hL : ∀ x y, (⟨x0, xMid⟩ : Iv).Mem x → (⟨y0, y1⟩ : Iv).Mem y → P x y)
    (hR : ∀ x y, (⟨xMid, x1⟩ : Iv).Mem x → (⟨y0, y1⟩ : Iv).Mem y → P x y) :
    ∀ x y, (⟨x0, x1⟩ : Iv).Mem x → (⟨y0, y1⟩ : Iv).Mem y → P x y := by
  intro x y hx hy
  rcases le_total x ((xMid : ℝ) / scaleR) with h | h
  · exact hL x y ⟨hx.1, h⟩ hy
  · exact hR x y ⟨h, hx.2⟩ hy

lemma cover2D_joinY {P : ℝ → ℝ → Prop} {x0 x1 y0 yMid y1 : Int}
    (hL : ∀ x y, (⟨x0, x1⟩ : Iv).Mem x → (⟨y0, yMid⟩ : Iv).Mem y → P x y)
    (hR : ∀ x y, (⟨x0, x1⟩ : Iv).Mem x → (⟨yMid, y1⟩ : Iv).Mem y → P x y) :
    ∀ x y, (⟨x0, x1⟩ : Iv).Mem x → (⟨y0, y1⟩ : Iv).Mem y → P x y := by
  intro x y hx hy
  rcases le_total y ((yMid : ℝ) / scaleR) with h | h
  · exact hL x y hx ⟨hy.1, h⟩
  · exact hR x y hx ⟨h, hy.2⟩

end TightKnotC22b
