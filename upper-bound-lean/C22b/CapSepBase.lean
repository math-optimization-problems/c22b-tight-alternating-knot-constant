module

public import C22b.CapDefs
public import C22b.FlatCover


@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b


def capSinθ_iv (o : Bool) : Iv := if o then capPy_iv true else (capPy_iv false).neg

private lemma mem_capSinθ (o : Bool) : (capSinθ_iv o).Mem (Real.sin (capΘ o)) := by
  rw [sin_capΘ]
  cases o
  · simpa [capSinθ_iv, capSgnPy] using Iv.mem_neg (mem_capPy false)
  · simpa [capSinθ_iv, capSgnPy] using mem_capPy true

def evCapPhiFast (xbf qbf czbf sinbf : Iv) (o : Bool) (Φ : Iv) :
    Iv × Iv × Iv × Iv × Iv × Iv :=
  match fcosSinTab Φ with
  | (cIv, sIv) =>
    let py := if o then fmul qbf (fsub czbf cIv) else fneg (fmul qbf (fsub czbf cIv))
    let pz := fneg (fmul qbf (fsub sinbf sIv))
    let vy := if o then fmul qbf sIv else fneg (fmul qbf sIv)
    let vz := fmul qbf cIv
    (xbf, py, pz, ⟨0, 0⟩, vy, vz)

private lemma mem_evCapPhiFast (o : Bool) {φ : ℝ} {Φ : Iv} (hΦ : Φ.Mem φ) :
    let e := evCapPhiFast (evCap0 o).px (capQ_iv o) (capCz_iv o) (capSinθ_iv o) o Φ
    e.1.Mem (bfPos o 1 φ 0) ∧ e.2.1.Mem (bfPos o 1 φ 1) ∧ e.2.2.1.Mem (bfPos o 1 φ 2) ∧
    e.2.2.2.1.Mem (capQ o * bfUnitVel o 1 φ 0) ∧
    e.2.2.2.2.1.Mem (capQ o * bfUnitVel o 1 φ 1) ∧
    e.2.2.2.2.2.Mem (capQ o * bfUnitVel o 1 φ 2) := by
  have hcst := mem_fcosSinTab hΦ
  unfold evCapPhiFast
  cases hcs : fcosSinTab Φ with | mk cIv sIv =>
  rw [hcs] at hcst
  dsimp only
  have hx := mem_capX o
  have hq := mem_capQ o
  have hcz := mem_capCz o
  have hsin := mem_capSinθ o
  rw [bfPos_one, bfUnitVel_one]
  cases o
  · refine ⟨hx, ?_, ?_, ⟨by simp [bfUnitVel1], by simp [bfUnitVel1]⟩, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, fneg_eq, fmul_eq, fsub_eq]
      have hm := Iv.mem_neg (Iv.mem_mul hq (Iv.mem_sub hcz hcst.1))
      rwa [show -(capQ false * (capCz false - Real.cos φ)) = bfPos1 false φ 1 by
        simp [bfPos1, capSgnPy]] at hm
    · simp only [fneg_eq, fmul_eq, fsub_eq]
      have hm := Iv.mem_neg (Iv.mem_mul hq (Iv.mem_sub hsin hcst.2))
      rwa [show -(capQ false * (Real.sin (capΘ false) - Real.sin φ)) = bfPos1 false φ 2 by
        simp [bfPos1]] at hm
    · simp only [Bool.false_eq_true, ↓reduceIte, fneg_eq, fmul_eq]
      have hm := Iv.mem_neg (Iv.mem_mul hq hcst.2)
      rwa [show -(capQ false * Real.sin φ) = capQ false * bfUnitVel1 false φ 1 by
        simp [bfUnitVel1, capSgnPy]] at hm
    · simp only [fmul_eq]
      have hm := Iv.mem_mul hq hcst.1
      rwa [show capQ false * Real.cos φ = capQ false * bfUnitVel1 false φ 2 by
        simp [bfUnitVel1]] at hm
  · refine ⟨hx, ?_, ?_, ⟨by simp [bfUnitVel1], by simp [bfUnitVel1]⟩, ?_, ?_⟩
    · simp only [↓reduceIte, fmul_eq, fsub_eq]
      have hm := Iv.mem_mul hq (Iv.mem_sub hcz hcst.1)
      rwa [show capQ true * (capCz true - Real.cos φ) = bfPos1 true φ 1 by
        simp [bfPos1, capSgnPy]] at hm
    · simp only [fneg_eq, fmul_eq, fsub_eq]
      have hm := Iv.mem_neg (Iv.mem_mul hq (Iv.mem_sub hsin hcst.2))
      rwa [show -(capQ true * (Real.sin (capΘ true) - Real.sin φ)) = bfPos1 true φ 2 by
        simp [bfPos1]] at hm
    · simp only [↓reduceIte, fmul_eq]
      have hm := Iv.mem_mul hq hcst.2
      rwa [show capQ true * Real.sin φ = capQ true * bfUnitVel1 true φ 1 by
        simp [bfUnitVel1, capSgnPy]] at hm
    · simp only [fmul_eq]
      have hm := Iv.mem_mul hq hcst.1
      rwa [show capQ true * Real.cos φ = capQ true * bfUnitVel1 true φ 2 by
        simp [bfUnitVel1]] at hm

lemma mvt1_lower_bound {f f' : ℝ → ℝ} {m : ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc 0 1))
    (hm : ∀ t ∈ Set.Icc (0 : ℝ) 1, m ≤ f' t) :
    f 0 + m ≤ f 1 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hf t (by rwa [Set.uIcc_of_le zero_le_one] at ht))
    (hf'_cont.intervalIntegrable_of_Icc zero_le_one)
  have hmono : ∫ _t in (0 : ℝ)..1, m ≤ ∫ t in (0 : ℝ)..1, f' t := by
    apply intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (hf'_cont.intervalIntegrable_of_Icc zero_le_one) hm
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hmono
  linarith

def iltCap (a b : Int) : Bool := ile (a + 1) b

def checkArcLtPi (qbf : Iv) (pMaxInt pLo uHi : Int) (vMaxIv : Iv) : Bool :=
  let arcP := fmul qbf ⟨0, pMaxInt - pLo⟩
  let arcU := fmul vMaxIv ⟨uHi, uHi⟩
  let tot := fadd arcP arcU
  iltCap tot.hi piIv.lo

def checkCapLeaf2DWith (ev : Bool → Int → Iv → StrandIv)
    (xbf qbf czbf sinbf : Iv) (o_bf o_st : Bool) (cs_st : Int)
    (pLo pHi uLo uHi : Int) : Bool :=
  let e1 := evCapPhiFast xbf qbf czbf sinbf o_bf ⟨pLo, pHi⟩
  let e2 := ev o_st cs_st ⟨uLo, uHi⟩
  let dx := fsub e1.1 e2.px
  let dy := fsub e1.2.1 e2.py
  let dz := fsub e1.2.2.1 e2.pz
  let d2 := fdot3Iv dx dy dz dx dy dz
  if 4 * SCALE < d2.lo then true
  else
    let pm := (pLo + pHi) / 2
    let um := (uLo + uHi) / 2
    let m1 := evCapPhiFast xbf qbf czbf sinbf o_bf ⟨pm, pm⟩
    let m2 := ev o_st cs_st ⟨um, um⟩
    let dmx := fsub m1.1 m2.px
    let dmy := fsub m1.2.1 m2.py
    let dmz := fsub m1.2.2.1 m2.pz
    let f0 := fdot3Iv dmx dmy dmz dmx dmy dmz
    let dfp := fscale 2 (fdot3Iv dx dy dz e1.2.2.2.1 e1.2.2.2.2.1 e1.2.2.2.2.2)
    let dfu := fscale (-2) (fdot3Iv dx dy dz e2.vx e2.vy e2.vz)
    let d2mv := fadd f0 (fadd (fmul dfp ⟨pLo - pm, pHi - pm⟩) (fmul dfu ⟨uLo - um, uHi - um⟩))
    iltCap (4 * SCALE) d2mv.lo

def checkCapLeaf2DStrictWith (ev : Bool → Int → Iv → StrandIv)
    (xbf qbf czbf sinbf : Iv) (o_bf o_st : Bool) (cs_st : Int)
    (pLo pHi uLo uHi : Int) : Bool :=
  match evCapPhiFast xbf qbf czbf sinbf o_bf ⟨pLo, pHi⟩ with
  | (e1x, e1y, e1z, e1vx, e1vy, e1vz) =>
    match ev o_st cs_st ⟨uLo, uHi⟩ with
    | ⟨e2px, e2py, e2pz, e2vx, e2vy, e2vz, _, _, _, _⟩ =>
      match fsub e1x e2px with
      | ⟨dxlo, dxhi⟩ =>
        match fsub e1y e2py with
        | ⟨dylo, dyhi⟩ =>
          match fsub e1z e2pz with
          | ⟨dzlo, dzhi⟩ =>
            let dx : Iv := ⟨dxlo, dxhi⟩
            let dy : Iv := ⟨dylo, dyhi⟩
            let dz : Iv := ⟨dzlo, dzhi⟩
            let d2 := fdot3Iv dx dy dz dx dy dz
            if iltCap (4 * SCALE) d2.lo then true
            else
              let pm := (pLo + pHi) / 2
              let um := (uLo + uHi) / 2
              match evCapPhiFast xbf qbf czbf sinbf o_bf ⟨pm, pm⟩ with
              | (m1x, m1y, m1z, _, _, _) =>
                match ev o_st cs_st ⟨um, um⟩ with
                | ⟨m2px, m2py, m2pz, _, _, _, _, _, _, _⟩ =>
                  match fsub m1x m2px with
                  | ⟨dmxlo, dmxhi⟩ =>
                    match fsub m1y m2py with
                    | ⟨dmylo, dmyhi⟩ =>
                      match fsub m1z m2pz with
                      | ⟨dmzlo, dmzhi⟩ =>
                        let dmx : Iv := ⟨dmxlo, dmxhi⟩
                        let dmy : Iv := ⟨dmylo, dmyhi⟩
                        let dmz : Iv := ⟨dmzlo, dmzhi⟩
                        let f0 := fdot3Iv dmx dmy dmz dmx dmy dmz
                        let dfp := fscale 2 (fdot3Iv dx dy dz e1vx e1vy e1vz)
                        let dfu := fscale (-2) (fdot3Iv dx dy dz e2vx e2vy e2vz)
                        let d2mv := fadd f0 (fadd (fmul dfp ⟨pLo - pm, pHi - pm⟩) (fmul dfu ⟨uLo - um, uHi - um⟩))
                        iltCap (4 * SCALE) d2mv.lo

private lemma checkCapLeaf2DStrictWith_eq (ev : Bool → Int → Iv → StrandIv)
    (xbf qbf czbf sinbf : Iv) (o_bf o_st : Bool) (cs_st : Int)
    (pLo pHi uLo uHi : Int) :
    checkCapLeaf2DStrictWith ev xbf qbf czbf sinbf o_bf o_st cs_st pLo pHi uLo uHi =
    checkCapLeaf2DWith ev xbf qbf czbf sinbf o_bf o_st cs_st pLo pHi uLo uHi := by
  unfold checkCapLeaf2DStrictWith checkCapLeaf2DWith
  have hilt : ∀ x : Int, iltCap (4 * SCALE) x = decide (4 * SCALE < x) := fun x => by
    unfold iltCap; rw [ile_eq_decide]
    by_cases h : 4 * SCALE < x
    · rw [decide_eq_true (by omega), decide_eq_true h]
    · rw [decide_eq_false (by omega), decide_eq_false h]
  rcases evCapPhiFast xbf qbf czbf sinbf o_bf ⟨pLo, pHi⟩ with ⟨e1x, e1y, e1z, e1vx, e1vy, e1vz⟩
  rcases ev o_st cs_st ⟨uLo, uHi⟩ with ⟨e2px, e2py, e2pz, e2vx, e2vy, e2vz, _, _, _, _⟩
  dsimp only
  rcases fsub e1x e2px with ⟨dxlo, dxhi⟩
  rcases fsub e1y e2py with ⟨dylo, dyhi⟩
  rcases fsub e1z e2pz with ⟨dzlo, dzhi⟩
  dsimp only
  rw [hilt]
  by_cases h : 4 * SCALE < (fdot3Iv ⟨dxlo, dxhi⟩ ⟨dylo, dyhi⟩ ⟨dzlo, dzhi⟩ ⟨dxlo, dxhi⟩ ⟨dylo, dyhi⟩ ⟨dzlo, dzhi⟩).lo
  · simp only [h, decide_true, ↓reduceIte]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]

def checkCapCell (xbf qbf czbf sinbf : Iv) (o_bf o_st : Bool) (cs_st : Int)
    (pMaxInt : Int) (vMaxIv : Iv) (skipArc : Bool) (c : RectCell) : Bool :=
  if c.flag then skipArc && checkArcLtPi qbf pMaxInt c.xLo c.yHi vMaxIv
  else checkCapLeaf2DStrictWith fevalStrandFast xbf qbf czbf sinbf o_bf o_st cs_st c.xLo c.xHi c.yLo c.yHi ||
       checkCapLeaf2DStrictWith fevalStrandFastExact xbf qbf czbf sinbf o_bf o_st cs_st c.xLo c.xHi c.yLo c.yHi

noncomputable def vMaxReal (o : Bool) : ℝ := if o then (190 : ℝ) / 100 else (46 : ℝ) / 100

private lemma mem_vMaxReal (o : Bool) :
    (if o then Iv.ofRat 190 100 else Iv.ofRat 46 100).Mem (vMaxReal o) := by
  cases o
  · exact Iv.mem_ofRat _ (by decide)
  · exact Iv.mem_ofRat _ (by decide)

private lemma iv_gt4 {val : ℝ} {A : Iv} (hA : A.Mem val) (hlt : 4 * SCALE < A.lo) : 4 < val := by
  have h4 : (4 : ℝ) < (A.lo : ℝ) / scaleR := by
    rw [lt_div_iff₀ scaleR_pos]; unfold scaleR; exact_mod_cast hlt
  exact lt_of_lt_of_le h4 hA.1

private lemma dot3Iv_mem {x1 x2 x3 y1 y2 y3 : ℝ} {A1 A2 A3 B1 B2 B3 : Iv}
    (h1 : A1.Mem x1) (h2 : A2.Mem x2) (h3 : A3.Mem x3)
    (g1 : B1.Mem y1) (g2 : B2.Mem y2) (g3 : B3.Mem y3) :
    (fdot3Iv A1 A2 A3 B1 B2 B3).Mem (x1 * y1 + x2 * y2 + x3 * y3) := by
  rw [fdot3Iv_eq]
  exact Iv.mem_add (Iv.mem_add (Iv.mem_mul h1 g1) (Iv.mem_mul h2 g2)) (Iv.mem_mul h3 g3)

private lemma ilt_eq_true_iff' (a b : Int) : iltCap a b = true ↔ a < b := by
  unfold iltCap; rw [ile_eq_true_iff]; omega

private lemma seg_mem_Icc (a b x y t : ℝ) (h1 : a ≤ x) (h2 : x ≤ b) (h3 : a ≤ y) (h4 : y ≤ b)
    (ht1 : 0 ≤ t) (ht2 : t ≤ 1) :
    a ≤ x + t * (y - x) ∧ x + t * (y - x) ≤ b :=
  ⟨by nlinarith, by nlinarith⟩

private lemma fadd_fmul_lo (a b1 b2 c1 c2 : Iv) :
    (fadd a (fadd (fmul b1 b2) (fmul c1 c2))).lo = a.lo + ((b1.mul b2).add (c1.mul c2)).lo := by
  rw [fadd_eq, fadd_eq, fmul_eq, fmul_eq]; rfl

private lemma capStrandDistSq_hasDeriv_and_cont (o_bf o_st : Bool) (cs_st : Int)
    (pmR dφ umR du : ℝ) :
    let φt : ℝ → ℝ := fun t => pmR + t * dφ
    let ut : ℝ → ℝ := fun t => umR + t * du
    let Dx : ℝ → ℝ := fun t => bfPos o_bf 1 (φt t) 0 - strandX o_st cs_st (ut t)
    let Dy : ℝ → ℝ := fun t => bfPos o_bf 1 (φt t) 1 - strandY o_st cs_st (ut t)
    let Dz : ℝ → ℝ := fun t => bfPos o_bf 1 (φt t) 2 - strandZOf o_st cs_st (ut t)
    let Dx' : ℝ → ℝ := fun t =>
      dφ * (capQ o_bf * bfUnitVel o_bf 1 (φt t) 0) - du * strandVX o_st cs_st (ut t)
    let Dy' : ℝ → ℝ := fun t =>
      dφ * (capQ o_bf * bfUnitVel o_bf 1 (φt t) 1) - du * strandVY o_st cs_st (ut t)
    let Dz' : ℝ → ℝ := fun t =>
      dφ * (capQ o_bf * bfUnitVel o_bf 1 (φt t) 2) - du * strandVZ o_st (ut t)
    let f : ℝ → ℝ := fun t => Dx t * Dx t + Dy t * Dy t + Dz t * Dz t
    let f' : ℝ → ℝ := fun t => 2 * (Dx t * Dx' t + Dy t * Dy' t + Dz t * Dz' t)
    (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t) ∧ ContinuousOn f' (Set.Icc 0 1) := by
  intro φt ut Dx Dy Dz Dx' Dy' Dz' f f'
  constructor
  · intro t _
    have hd_φt : HasDerivAt φt dφ t := by
      rw [show dφ = 1 * dφ by ring]
      exact ((hasDerivAt_id t).mul_const dφ).const_add pmR
    have hd_ut : HasDerivAt ut du t := by
      rw [show du = 1 * du by ring]
      exact ((hasDerivAt_id t).mul_const du).const_add umR
    have hbf := (hasDerivAt_bfPos o_bf 1 (φt t)).scomp t hd_φt
    have hbf0 : HasDerivAt (fun s => bfPos o_bf 1 (φt s) 0)
        (dφ * (capQ o_bf * bfUnitVel o_bf 1 (φt t) 0)) t := by
      have hcomp := (EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hbf
      have hv : EuclideanSpace.proj (0 : Fin 3) (dφ • (capQ o_bf • bfUnitVel o_bf 1 (φt t))) =
          dφ * (capQ o_bf * bfUnitVel o_bf 1 (φt t) 0) := by simp [EuclideanSpace.proj, smul_eq_mul]
      exact hv ▸ hcomp
    have hbf1 : HasDerivAt (fun s => bfPos o_bf 1 (φt s) 1)
        (dφ * (capQ o_bf * bfUnitVel o_bf 1 (φt t) 1)) t := by
      have hcomp := (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hbf
      have hv : EuclideanSpace.proj (1 : Fin 3) (dφ • (capQ o_bf • bfUnitVel o_bf 1 (φt t))) =
          dφ * (capQ o_bf * bfUnitVel o_bf 1 (φt t) 1) := by simp [EuclideanSpace.proj, smul_eq_mul]
      exact hv ▸ hcomp
    have hbf2 : HasDerivAt (fun s => bfPos o_bf 1 (φt s) 2)
        (dφ * (capQ o_bf * bfUnitVel o_bf 1 (φt t) 2)) t := by
      have hcomp := (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hbf
      have hv : EuclideanSpace.proj (2 : Fin 3) (dφ • (capQ o_bf • bfUnitVel o_bf 1 (φt t))) =
          dφ * (capQ o_bf * bfUnitVel o_bf 1 (φt t) 2) := by simp [EuclideanSpace.proj, smul_eq_mul]
      exact hv ▸ hcomp
    have hdx : HasDerivAt Dx (Dx' t) t := by
      have h := hbf0.sub ((hasDerivAt_strandX o_st cs_st (ut t)).comp t hd_ut)
      have hv : dφ * (capQ o_bf * bfUnitVel o_bf 1 (φt t) 0) - strandVX o_st cs_st (ut t) * du = Dx' t := by
        dsimp only [Dx']; ring
      exact hv ▸ h
    have hdy : HasDerivAt Dy (Dy' t) t := by
      have h := hbf1.sub ((hasDerivAt_strandY o_st cs_st (ut t)).comp t hd_ut)
      have hv : dφ * (capQ o_bf * bfUnitVel o_bf 1 (φt t) 1) - strandVY o_st cs_st (ut t) * du = Dy' t := by
        dsimp only [Dy']; ring
      exact hv ▸ h
    have hdz : HasDerivAt Dz (Dz' t) t := by
      have h := hbf2.sub ((hasDerivAt_strandZOf o_st cs_st (ut t)).comp t hd_ut)
      have hv : dφ * (capQ o_bf * bfUnitVel o_bf 1 (φt t) 2) - strandVZ o_st (ut t) * du = Dz' t := by
        dsimp only [Dz']; ring
      exact hv ▸ h
    convert ((hdx.mul hdx).add (hdy.mul hdy)).add (hdz.mul hdz) using 1
    dsimp only [f']; ring
  · have hφ_c : Continuous φt := continuous_const.add (continuous_id.mul continuous_const)
    have hu_c : Continuous ut := continuous_const.add (continuous_id.mul continuous_const)
    have hv1x : Continuous (fun t => bfUnitVel o_bf 1 (φt t) 0) := by simp [bfUnitVel, bfUnitVel1]; exact continuous_const
    have hv1y : Continuous (fun t => bfUnitVel o_bf 1 (φt t) 1) := by
      simp [bfUnitVel, bfUnitVel1]; exact continuous_const.mul (Real.continuous_sin.comp hφ_c)
    have hv1z : Continuous (fun t => bfUnitVel o_bf 1 (φt t) 2) := by
      simp [bfUnitVel, bfUnitVel1]; exact Real.continuous_cos.comp hφ_c
    have hp1 : Continuous (fun t => bfPos o_bf 1 (φt t)) :=
      (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_bfPos o_bf 1 s).continuousAt).comp hφ_c
    have hv2x : Continuous (fun t => strandVX o_st cs_st (ut t)) :=
      (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_strandVX o_st cs_st s).continuousAt).comp hu_c
    have hv2y : Continuous (fun t => strandVY o_st cs_st (ut t)) :=
      (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_strandVY o_st cs_st s).continuousAt).comp hu_c
    have hv2z : Continuous (fun t => strandVZ o_st (ut t)) :=
      (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_strandVZ o_st s).continuousAt).comp hu_c
    have hx2 : Continuous (fun t => strandX o_st cs_st (ut t)) :=
      (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_strandX o_st cs_st s).continuousAt).comp hu_c
    have hy2 : Continuous (fun t => strandY o_st cs_st (ut t)) :=
      (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_strandY o_st cs_st s).continuousAt).comp hu_c
    have hz2 : Continuous (fun t => strandZOf o_st cs_st (ut t)) :=
      (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_strandZOf o_st cs_st s).continuousAt).comp hu_c
    have hDx_c : Continuous Dx := ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp hp1).sub hx2
    have hDy_c : Continuous Dy := ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp hp1).sub hy2
    have hDz_c : Continuous Dz := ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp hp1).sub hz2
    have hDx'_c : Continuous Dx' :=
      (continuous_const.mul (continuous_const.mul hv1x)).sub (continuous_const.mul hv2x)
    have hDy'_c : Continuous Dy' :=
      (continuous_const.mul (continuous_const.mul hv1y)).sub (continuous_const.mul hv2y)
    have hDz'_c : Continuous Dz' :=
      (continuous_const.mul (continuous_const.mul hv1z)).sub (continuous_const.mul hv2z)
    exact (continuous_const.mul (((hDx_c.mul hDx'_c).add (hDy_c.mul hDy'_c)).add (hDz_c.mul hDz'_c))).continuousOn

private lemma dist_sq_gt_four_of_checkCapLeaf2DWith {ev : Bool → Int → Iv → StrandIv}
    (hev : ∀ (o : Bool) (c : Int) {u : ℝ} {U : Iv}, U.Mem u → (ev o c U).Mem u o c)
    {o_bf o_st : Bool} {cs_st pLo pHi uLo uHi : Int} {φ u : ℝ}
    (hcheck : checkCapLeaf2DWith ev (evCap0 o_bf).px (capQ_iv o_bf) (capCz_iv o_bf) (capSinθ_iv o_bf)
      o_bf o_st cs_st pLo pHi uLo uHi = true)
    (hφ : (⟨pLo, pHi⟩ : Iv).Mem φ) (hu : (⟨uLo, uHi⟩ : Iv).Mem u) :
    4 < ‖bfPos o_bf 1 φ - strandPos o_st cs_st u‖ ^ 2 := by
  have hS : 0 < scaleR := scaleR_pos
  unfold checkCapLeaf2DWith at hcheck
  dsimp only at hcheck
  split_ifs at hcheck with hfast
  · have e1 := mem_evCapPhiFast o_bf hφ
    have e2 := hev o_st cs_st hu
    rw [fsub_eq, fsub_eq, fsub_eq] at hfast
    have dx := Iv.mem_sub e1.1 e2.1
    have dy := Iv.mem_sub e1.2.1 e2.2.1
    have dz := Iv.mem_sub e1.2.2.1 e2.2.2.1
    have hd2 := dot3Iv_mem dx dy dz dx dy dz
    have hnorm : ‖bfPos o_bf 1 φ - strandPos o_st cs_st u‖ ^ 2 =
        (bfPos o_bf 1 φ 0 - strandX o_st cs_st u) * (bfPos o_bf 1 φ 0 - strandX o_st cs_st u) +
        (bfPos o_bf 1 φ 1 - strandY o_st cs_st u) * (bfPos o_bf 1 φ 1 - strandY o_st cs_st u) +
        (bfPos o_bf 1 φ 2 - strandZOf o_st cs_st u) * (bfPos o_bf 1 φ 2 - strandZOf o_st cs_st u) := by
      rw [norm_sq_R3]
      simp only [PiLp.sub_apply, strandPos, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hnorm]; exact iv_gt4 hd2 hfast
  · rw [ilt_eq_true_iff'] at hcheck
    have hp_ord : pLo ≤ pHi := by
      have := hφ.1.trans hφ.2
      exact Int.cast_le.mp ((div_le_div_iff_of_pos_right hS).mp this)
    have hu_ord : uLo ≤ uHi := by
      have := hu.1.trans hu.2
      exact Int.cast_le.mp ((div_le_div_iff_of_pos_right hS).mp this)
    set pm : Int := (pLo + pHi) / 2
    set um : Int := (uLo + uHi) / 2
    have hpm_lo : pLo ≤ pm := by omega
    have hpm_hi : pm ≤ pHi := by omega
    have hum_lo : uLo ≤ um := by omega
    have hum_hi : um ≤ uHi := by omega
    set pmR : ℝ := (pm : ℝ) / scaleR
    set umR : ℝ := (um : ℝ) / scaleR
    have hpmR_lo : (pLo : ℝ) / scaleR ≤ pmR := div_le_div_of_nonneg_right (by exact_mod_cast hpm_lo) hS.le
    have hpmR_hi : pmR ≤ (pHi : ℝ) / scaleR := div_le_div_of_nonneg_right (by exact_mod_cast hpm_hi) hS.le
    have humR_lo : (uLo : ℝ) / scaleR ≤ umR := div_le_div_of_nonneg_right (by exact_mod_cast hum_lo) hS.le
    have humR_hi : umR ≤ (uHi : ℝ) / scaleR := div_le_div_of_nonneg_right (by exact_mod_cast hum_hi) hS.le
    have hpm_mem : (⟨pm, pm⟩ : Iv).Mem pmR := ⟨le_rfl, le_rfl⟩
    have hum_mem : (⟨um, um⟩ : Iv).Mem umR := ⟨le_rfl, le_rfl⟩
    let dφ : ℝ := φ - pmR
    let du : ℝ := u - umR
    let φt : ℝ → ℝ := fun t => pmR + t * dφ
    let ut : ℝ → ℝ := fun t => umR + t * du
    have hφ_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (⟨pLo, pHi⟩ : Iv).Mem (φt t) := fun t ht =>
      seg_mem_Icc _ _ pmR φ t hpmR_lo hpmR_hi hφ.1 hφ.2 ht.1 ht.2
    have hu_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (⟨uLo, uHi⟩ : Iv).Mem (ut t) := fun t ht =>
      seg_mem_Icc _ _ umR u t humR_lo humR_hi hu.1 hu.2 ht.1 ht.2
    have hdφ_mem : (⟨pLo - pm, pHi - pm⟩ : Iv).Mem dφ := by
      unfold Iv.Mem at hφ ⊢; dsimp only [pmR] at hφ ⊢
      push_cast; rw [sub_div, sub_div]
      exact ⟨sub_le_sub_right hφ.1 _, sub_le_sub_right hφ.2 _⟩
    have hdu_mem : (⟨uLo - um, uHi - um⟩ : Iv).Mem du := by
      unfold Iv.Mem at hu ⊢; dsimp only [umR] at hu ⊢
      push_cast; rw [sub_div, sub_div]
      exact ⟨sub_le_sub_right hu.1 _, sub_le_sub_right hu.2 _⟩
    let Dx : ℝ → ℝ := fun t => bfPos o_bf 1 (φt t) 0 - strandX o_st cs_st (ut t)
    let Dy : ℝ → ℝ := fun t => bfPos o_bf 1 (φt t) 1 - strandY o_st cs_st (ut t)
    let Dz : ℝ → ℝ := fun t => bfPos o_bf 1 (φt t) 2 - strandZOf o_st cs_st (ut t)
    let Dx' : ℝ → ℝ := fun t =>
      dφ * (capQ o_bf * bfUnitVel o_bf 1 (φt t) 0) - du * strandVX o_st cs_st (ut t)
    let Dy' : ℝ → ℝ := fun t =>
      dφ * (capQ o_bf * bfUnitVel o_bf 1 (φt t) 1) - du * strandVY o_st cs_st (ut t)
    let Dz' : ℝ → ℝ := fun t =>
      dφ * (capQ o_bf * bfUnitVel o_bf 1 (φt t) 2) - du * strandVZ o_st (ut t)
    let f : ℝ → ℝ := fun t => Dx t * Dx t + Dy t * Dy t + Dz t * Dz t
    let f' : ℝ → ℝ := fun t => 2 * (Dx t * Dx' t + Dy t * Dy' t + Dz t * Dz' t)
    obtain ⟨hf, hf'_cont⟩ := capStrandDistSq_hasDeriv_and_cont o_bf o_st cs_st pmR dφ umR du
    have hm1 := mem_evCapPhiFast o_bf hpm_mem
    have hm2 := hev o_st cs_st hum_mem
    repeat rw [fsub_eq] at hcheck
    rw [fadd_fmul_lo] at hcheck
    have hf0_m := dot3Iv_mem (Iv.mem_sub hm1.1 hm2.1) (Iv.mem_sub hm1.2.1 hm2.2.1)
      (Iv.mem_sub hm1.2.2.1 hm2.2.2.1) (Iv.mem_sub hm1.1 hm2.1)
      (Iv.mem_sub hm1.2.1 hm2.2.1) (Iv.mem_sub hm1.2.2.1 hm2.2.2.1)
    let dfpIv := fscale 2 (fdot3Iv
      ((evCapPhiFast (evCap0 o_bf).px (capQ_iv o_bf) (capCz_iv o_bf) (capSinθ_iv o_bf) o_bf ⟨pLo, pHi⟩).1.sub
       (ev o_st cs_st ⟨uLo, uHi⟩).px)
      ((evCapPhiFast (evCap0 o_bf).px (capQ_iv o_bf) (capCz_iv o_bf) (capSinθ_iv o_bf) o_bf ⟨pLo, pHi⟩).2.1.sub
       (ev o_st cs_st ⟨uLo, uHi⟩).py)
      ((evCapPhiFast (evCap0 o_bf).px (capQ_iv o_bf) (capCz_iv o_bf) (capSinθ_iv o_bf) o_bf ⟨pLo, pHi⟩).2.2.1.sub
       (ev o_st cs_st ⟨uLo, uHi⟩).pz)
      (evCapPhiFast (evCap0 o_bf).px (capQ_iv o_bf) (capCz_iv o_bf) (capSinθ_iv o_bf) o_bf ⟨pLo, pHi⟩).2.2.2.1
      (evCapPhiFast (evCap0 o_bf).px (capQ_iv o_bf) (capCz_iv o_bf) (capSinθ_iv o_bf) o_bf ⟨pLo, pHi⟩).2.2.2.2.1
      (evCapPhiFast (evCap0 o_bf).px (capQ_iv o_bf) (capCz_iv o_bf) (capSinθ_iv o_bf) o_bf ⟨pLo, pHi⟩).2.2.2.2.2)
    let dfuIv := fscale (-2) (fdot3Iv
      ((evCapPhiFast (evCap0 o_bf).px (capQ_iv o_bf) (capCz_iv o_bf) (capSinθ_iv o_bf) o_bf ⟨pLo, pHi⟩).1.sub
       (ev o_st cs_st ⟨uLo, uHi⟩).px)
      ((evCapPhiFast (evCap0 o_bf).px (capQ_iv o_bf) (capCz_iv o_bf) (capSinθ_iv o_bf) o_bf ⟨pLo, pHi⟩).2.1.sub
       (ev o_st cs_st ⟨uLo, uHi⟩).py)
      ((evCapPhiFast (evCap0 o_bf).px (capQ_iv o_bf) (capCz_iv o_bf) (capSinθ_iv o_bf) o_bf ⟨pLo, pHi⟩).2.2.1.sub
       (ev o_st cs_st ⟨uLo, uHi⟩).pz)
      (ev o_st cs_st ⟨uLo, uHi⟩).vx
      (ev o_st cs_st ⟨uLo, uHi⟩).vy
      (ev o_st cs_st ⟨uLo, uHi⟩).vz)
    let tailIv := (dfpIv.mul ⟨pLo - pm, pHi - pm⟩).add (dfuIv.mul ⟨uLo - um, uHi - um⟩)
    have htail_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, tailIv.Mem (f' t) := by
      intro t ht
      have he1 := mem_evCapPhiFast o_bf (hφ_seg t ht)
      have he2 := hev o_st cs_st (hu_seg t ht)
      have hdx := Iv.mem_sub he1.1 he2.1
      have hdy := Iv.mem_sub he1.2.1 he2.2.1
      have hdz := Iv.mem_sub he1.2.2.1 he2.2.2.1
      have hdp : dfpIv.Mem (((2 : ℤ) : ℝ) * (Dx t * (capQ o_bf * bfUnitVel o_bf 1 (φt t) 0) +
          Dy t * (capQ o_bf * bfUnitVel o_bf 1 (φt t) 1) +
          Dz t * (capQ o_bf * bfUnitVel o_bf 1 (φt t) 2))) := by
        dsimp only [dfpIv]; rw [fscale_eq]
        exact Iv.mem_scaleInt 2 (dot3Iv_mem hdx hdy hdz he1.2.2.2.1 he1.2.2.2.2.1 he1.2.2.2.2.2)
      have hdu : dfuIv.Mem (((-2 : ℤ) : ℝ) * (Dx t * strandVX o_st cs_st (ut t) +
          Dy t * strandVY o_st cs_st (ut t) +
          Dz t * strandVZ o_st (ut t))) := by
        dsimp only [dfuIv]; rw [fscale_eq]
        exact Iv.mem_scaleInt (-2) (dot3Iv_mem hdx hdy hdz he2.2.2.2.1 he2.2.2.2.2.1 he2.2.2.2.2.2.1)
      have hsum := Iv.mem_add (Iv.mem_mul hdp hdφ_mem) (Iv.mem_mul hdu hdu_mem)
      convert hsum using 1
      dsimp only [f', Dx, Dy, Dz, Dx', Dy', Dz']
      push_cast; ring
    have hm_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((tailIv.lo : ℝ) / scaleR) ≤ f' t :=
      fun t ht => (htail_mem t ht).1
    have hmvt := mvt1_lower_bound hf hf'_cont hm_le
    have htot_lo : (4 : ℝ) < f 0 + (tailIv.lo : ℝ) / scaleR := by
      let m1Iv := evCapPhiFast (evCap0 o_bf).px (capQ_iv o_bf) (capCz_iv o_bf) (capSinθ_iv o_bf) o_bf ⟨pm, pm⟩
      let m2Iv := ev o_st cs_st ⟨um, um⟩
      let f0Iv := fdot3Iv (m1Iv.1.sub m2Iv.px) (m1Iv.2.1.sub m2Iv.py) (m1Iv.2.2.1.sub m2Iv.pz)
        (m1Iv.1.sub m2Iv.px) (m1Iv.2.1.sub m2Iv.py) (m1Iv.2.2.1.sub m2Iv.pz)
      have hf0_lo : (f0Iv.lo : ℝ) / scaleR ≤ f 0 := by
        have h1 := hf0_m.1
        have heq : f 0 = (bfPos o_bf 1 pmR 0 - strandX o_st cs_st umR) * (bfPos o_bf 1 pmR 0 - strandX o_st cs_st umR) +
            (bfPos o_bf 1 pmR 1 - strandY o_st cs_st umR) * (bfPos o_bf 1 pmR 1 - strandY o_st cs_st umR) +
            (bfPos o_bf 1 pmR 2 - strandZOf o_st cs_st umR) * (bfPos o_bf 1 pmR 2 - strandZOf o_st cs_st umR) := by
          dsimp only [f, Dx, Dy, Dz, φt, ut]; rw [zero_mul, add_zero, zero_mul, add_zero]
        rw [heq]; exact h1
      have hlt : 4 * SCALE < f0Iv.lo + tailIv.lo := hcheck
      have hcast : (4 : ℝ) * scaleR < ((f0Iv.lo + tailIv.lo : Int) : ℝ) := by
        unfold scaleR; exact_mod_cast hlt
      rw [Int.cast_add] at hcast
      have hdiv : (4 : ℝ) < (f0Iv.lo : ℝ) / scaleR + (tailIv.lo : ℝ) / scaleR := by
        rw [← add_div, lt_div_iff₀ hS]; exact hcast
      linarith only [hf0_lo, hdiv]
    have hf1_eq : ‖bfPos o_bf 1 φ - strandPos o_st cs_st u‖ ^ 2 = f 1 := by
      rw [norm_sq_R3]
      simp only [PiLp.sub_apply, strandPos, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      dsimp only [f, Dx, Dy, Dz, φt, ut, dφ, du]
      rw [show pmR + 1 * (φ - pmR) = φ by ring, show umR + 1 * (u - umR) = u by ring]
      ring
    linarith


lemma dist_sq_gt_four_of_capCover
    {o_bf o_st : Bool} {cs_st pLo pHi uLo uHi : Int} {skipArc : Bool}
    {xSlabs : List (Int × Int)} {cells : List RectCell}
    (hcheck : checkRectCover
      (checkCapCell (evCap0 o_bf).px (capQ_iv o_bf) (capCz_iv o_bf) (capSinθ_iv o_bf)
        o_bf o_st cs_st (capθ_iv o_bf).hi (if o_bf then Iv.ofRat 190 100 else Iv.ofRat 46 100)
        skipArc)
      pLo pHi uLo uHi xSlabs cells = true) :
    ∀ φ u : ℝ, (⟨pLo, pHi⟩ : Iv).Mem φ → (⟨uLo, uHi⟩ : Iv).Mem u →
      (skipArc = true → Real.pi ≤ capQ o_bf * (capΘ o_bf - φ) + vMaxReal o_bf * u) →
      φ ≤ capΘ o_bf →
      4 < ‖bfPos o_bf 1 φ - strandPos o_st cs_st u‖ ^ 2 := by
  intro φ u hφ hu hArc hφ_ub
  obtain ⟨c, _, hPc, hφc, huc⟩ := rectCover_sound hcheck hφ hu
  unfold checkCapCell at hPc
  cases hcflag : c.flag
  · simp only [hcflag, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, checkCapLeaf2DStrictWith_eq] at hPc
    rcases hPc with h1 | h2
    · exact dist_sq_gt_four_of_checkCapLeaf2DWith (fun o c _ _ h => mem_fevalStrandFast o c h) h1 hφc huc
    · exact dist_sq_gt_four_of_checkCapLeaf2DWith (fun o c _ _ h => mem_fevalStrandFastExact o c h) h2 hφc huc
  · simp only [hcflag, ↓reduceIte] at hPc
    unfold checkArcLtPi at hPc
    simp only [Bool.and_eq_true, ilt_eq_true_iff'] at hPc
    have hdiff : (⟨0, (capθ_iv o_bf).hi - c.xLo⟩ : Iv).Mem (capΘ o_bf - φ) := by
      refine ⟨?_, ?_⟩
      · simp; linarith
      · have h1 := (mem_capθ o_bf).2; have h2 := hφc.1
        unfold scaleR at *; push_cast; rw [sub_div]; linarith
    have hu_le : u ≤ (c.yHi : ℝ) / scaleR := huc.2
    have hu_pt : (⟨c.yHi, c.yHi⟩ : Iv).Mem ((c.yHi : ℝ) / scaleR) := ⟨le_rfl, le_rfl⟩
    have htot := Iv.mem_add
      (Iv.mem_mul (mem_capQ o_bf) hdiff)
      (Iv.mem_mul (mem_vMaxReal o_bf) hu_pt)
    have hlt_pi : ((fadd (fmul (capQ_iv o_bf) ⟨0, (capθ_iv o_bf).hi - c.xLo⟩)
        (fmul (if o_bf then Iv.ofRat 190 100 else Iv.ofRat 46 100) ⟨c.yHi, c.yHi⟩)).hi : ℝ) / scaleR <
        Real.pi := by
      have h1 : (((fadd (fmul (capQ_iv o_bf) ⟨0, (capθ_iv o_bf).hi - c.xLo⟩)
          (fmul (if o_bf then Iv.ofRat 190 100 else Iv.ofRat 46 100) ⟨c.yHi, c.yHi⟩)).hi : ℝ) / scaleR) <
          ((piIv.lo : ℝ) / scaleR) := by
        rw [div_lt_div_iff_of_pos_right scaleR_pos]
        exact_mod_cast hPc.2
      exact h1.trans_le mem_piIv.1
    rw [fadd_eq, fmul_eq, fmul_eq] at hlt_pi
    have hv_nn : 0 ≤ vMaxReal o_bf := by
      cases o_bf <;> simp [vMaxReal] <;> norm_num
    have harc_le : capQ o_bf * (capΘ o_bf - φ) + vMaxReal o_bf * u ≤
        capQ o_bf * (capΘ o_bf - φ) + vMaxReal o_bf * ((c.yHi : ℝ) / scaleR) := by
      linarith [mul_le_mul_of_nonneg_left hu_le hv_nn]
    have hcontra : capQ o_bf * (capΘ o_bf - φ) + vMaxReal o_bf * u < Real.pi :=
      lt_of_le_of_lt (harc_le.trans htot.2) hlt_pi
    exact False.elim (not_lt_of_ge (hArc hPc.1) hcontra)

end TightKnotC22b
