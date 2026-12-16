module

public import C22b.IsotopyCapBodyD
public import C22b.IsotopyGraph
public import C22b.IsotopyTopModel
import C22b.IsotopyBotWarps


@[expose] public section

open Real

namespace TightKnotC22b


noncomputable def phiXPosInv (y : ℝ) : ℝ :=
  if y ≤ 1 then y * capX true
  else if y ≤ 3 then capX true + (y - 1) / 2 * (capX false - capX true)
  else capX false + (y - 3)

noncomputable def phiXInv (y : ℝ) : ℝ :=
  if 0 ≤ y then phiXPosInv y else -phiXPosInv (-y)

lemma phiXPosInv_zero : phiXPosInv 0 = 0 := by unfold phiXPosInv; simp

lemma continuous_phiXPosInv : Continuous phiXPosInv := by
  have htail : Continuous (fun y : ℝ => if y ≤ 3 then capX true + (y - 1) / 2 * (capX false - capX true) else capX false + (y - 3)) :=
    Continuous.if_le (continuous_const.add (((continuous_id.sub continuous_const).div_const 2).mul continuous_const))
      (continuous_const.add (continuous_id.sub continuous_const)) continuous_id continuous_const fun y hy => by rw [hy]; ring
  exact Continuous.if_le (continuous_id.mul continuous_const) htail continuous_id continuous_const fun y hy => by rw [hy]; norm_num

lemma continuous_phiXInv : Continuous phiXInv :=
  Continuous.if_le continuous_phiXPosInv (continuous_phiXPosInv.comp continuous_neg).neg
    continuous_const continuous_id fun y hy => by simp [← hy, phiXPosInv_zero]

lemma phiX_phiXInv (y : ℝ) : phiX (phiXInv y) = y := by
  have h1 : 0 < capX true := by linarith [capX_out_gt_one]
  have h2 : 0 < capX false - capX true := by linarith [capX_sep_gt_two]
  have hpos : ∀ z : ℝ, 0 ≤ z → 0 ≤ phiXPosInv z ∧ phiXPos (phiXPosInv z) = z := fun z hz => by
    unfold phiXPosInv; split_ifs with h1z h3z
    · exact ⟨mul_nonneg hz h1.le, by unfold phiXPos; simp [show z * capX true ≤ capX true by nlinarith, mul_div_cancel_right₀ _ h1.ne']⟩
    · set x := capX true + (z - 1) / 2 * (capX false - capX true)
      have hgt : capX true < x := by dsimp [x]; nlinarith [not_le.mp h1z]
      have hle : x ≤ capX false := by dsimp [x]; nlinarith
      exact ⟨by linarith, by unfold phiXPos; simp only [not_le.mpr hgt, hle, ↓reduceIte]; dsimp [x]; field_simp [h2.ne']; ring⟩
    · set x := capX false + (z - 3)
      have hgt : capX false < x := by dsimp [x]; linarith [not_le.mp h3z]
      exact ⟨by linarith, by unfold phiXPos; simp only [show ¬ x ≤ capX true by linarith, not_le.mpr hgt, ↓reduceIte]; dsimp [x]; ring⟩
  unfold phiXInv; split_ifs with hy
  · have hp := hpos y hy; unfold phiX; simp [hp.1, hp.2]
  · have hp := hpos (-y) (by linarith)
    have hpx : 0 < phiXPosInv (-y) := by unfold phiXPosInv; split_ifs <;> nlinarith
    unfold phiX; simp [show ¬ 0 ≤ -phiXPosInv (-y) by linarith, hp.2]

lemma phiXInv_phiX (x : ℝ) : phiXInv (phiX x) = x :=
  strictMono_phiX.injective (phiX_phiXInv (phiX x))

lemma monotone_phiXInv : Monotone phiXInv := fun _ _ hab => by
  by_contra hlt; push Not at hlt
  have h := strictMono_phiX hlt; rw [phiX_phiXInv, phiX_phiXInv] at h; linarith

noncomputable def lamY (y : ℝ) : ℝ := 1 - (1 / 2 : ℝ) * min 1 (max 0 ((y - 1) / capZstar))

lemma continuous_lamY : Continuous lamY :=
  continuous_const.sub (continuous_const.mul (continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const _))))

lemma lamY_bounds (y : ℝ) : (1 : ℝ) / 2 ≤ lamY y ∧ lamY y ≤ 1 := by
  have h1 : 0 ≤ min 1 (max 0 ((y - 1) / capZstar)) := le_min zero_le_one (le_max_left _ _)
  have h2 : min 1 (max 0 ((y - 1) / capZstar)) ≤ 1 := min_le_left _ _
  unfold lamY; exact ⟨by linarith, by linarith⟩

lemma lamY_le_one {y : ℝ} (hy : y ≤ 1) : lamY y = 1 := by
  unfold lamY; rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [capZstar_gt_nine])), min_eq_right zero_le_one]; ring

lemma lamY_ge_top {y : ℝ} (hy : 1 + capZstar ≤ y) : lamY y = (1 : ℝ) / 2 := by
  have hge : 1 ≤ (y - 1) / capZstar := (one_le_div (by linarith [capZstar_gt_nine])).mpr (by linarith)
  unfold lamY; rw [max_eq_right (zero_le_one.trans hge), min_eq_left hge]; ring

lemma lamY_mid {y : ℝ} (h1 : 1 ≤ y) (h2 : y ≤ 1 + capZstar) : lamY y = 1 - (y - 1) / (2 * capZstar) := by
  have hcz : 0 < capZstar := by linarith [capZstar_gt_nine]
  unfold lamY; rw [max_eq_right (div_nonneg (by linarith) hcz.le), min_eq_right ((div_le_one hcz).mpr (by linarith))]; ring

noncomputable def shrinkTopMap (p : R3) : R3 := mkPt (lamY (p 1) * p 0) (p 1) (p 2)

lemma ambientIsotopic_shrinkTop (S : Set R3) : AmbientIsotopic S (shrinkTopMap '' S) := by
  let sc : ℝ → ℝ → ℝ := fun s y => (1 - s) + s * lamY y
  let H : ℝ → R3 → R3 := fun s p => mkPt (sc s (p 1) * p 0) (p 1) (p 2)
  let G : ℝ → R3 → R3 := fun s p => mkPt (p 0 / sc s (p 1)) (p 1) (p 2)
  have hpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y, 0 < sc s y := fun s hs y => by
    have hl := lamY_bounds y; dsimp [sc]; nlinarith [hs.1, hs.2]
  have hHc : Continuous (Function.uncurry H) :=
    continuous_toLp3
      (((continuous_const.sub continuous_fst).add (continuous_fst.mul (continuous_lamY.comp ((continuous_proj3 1).comp continuous_snd)))).mul
        ((continuous_proj3 0).comp continuous_snd))
      ((continuous_proj3 1).comp continuous_snd) ((continuous_proj3 2).comp continuous_snd)
  have hGc : ∀ s ∈ Set.Icc (0 : ℝ) 1, Continuous (G s) := fun s hs =>
    continuous_toLp3
      ((continuous_proj3 0).div (continuous_const.add (continuous_const.mul (continuous_lamY.comp (continuous_proj3 1))))
        fun p => (hpos s hs (p 1)).ne')
      (continuous_proj3 1) (continuous_proj3 2)
  have h1 : H 1 = shrinkTopMap := by ext p i; fin_cases i <;> simp [H, shrinkTopMap, sc]
  exact h1 ▸ ambientIsotopic_of_family H G hHc hGc
    (fun p => by ext i; fin_cases i <;> simp [H, sc])
    (fun s hs p => by ext i; fin_cases i <;> simp [H, G, mul_div_cancel_left₀ _ (hpos s hs (p 1)).ne'])
    (fun s hs p => by ext i; fin_cases i <;> simp [H, G, mul_div_cancel₀ _ (hpos s hs (p 1)).ne']) S


lemma capZ_lt_capZstar_top (o : Bool) : capZ o < capZstar := by
  have hcl : (0 : ℝ) < cClear := by unfold cClear clear_num clear_den; norm_num
  unfold capZstar; cases o <;> linarith [capVertSep_gt_two, capD_pos false]

lemma capNormUp_lt_fifty_top : capNormUp < 50 := by
  have hlen := capTotalLen_le; have hpi := Real.pi_gt_three
  have hq1 : 0 < cQout := by unfold cQout Qout_num Qout_den; norm_num
  have hq2 : 0 < cQin := by unfold cQin Qin_num; norm_num
  have ht1 : 0 < 4 * (cQout * capΘ true + cQin * capΘ false) := by have := capΘ_pos true; have := capΘ_pos false; positivity
  have ht2 : 0 < 4 * capZstar - 2 * (capZ true + capZ false) := by linarith [capZ_lt_capZstar_top true, capZ_lt_capZstar_top false]
  have hd1 := capD_pos true; have hd2 := capD_pos false
  have hprod : Real.pi * capNormUp < 136 := by unfold capTotalLen c22bCapOverhead at hlen; nlinarith
  nlinarith [capNormUp_pos]

lemma capY_out_gt_neg_eight_top : -8 < capY true := by
  unfold capY capSgnPy capQ cQout Qout_num Qout_den; have := capCz_pos true; norm_num; linarith

noncomputable def xB1 : ℝ := -3 * (1 - capZ false / (2 * capZstar))
noncomputable def xB4 : ℝ := 1 - capZ true / (2 * capZstar)

lemma xB_order_top : (-3 : ℝ) < xB1 ∧ xB1 < -((3 : ℝ) / 2) ∧ (1 : ℝ) / 2 < xB4 ∧ xB4 < 1 := by
  have hzs : 0 < capZstar := by linarith [capZstar_gt_nine]
  have hzi0 : 0 < capZ false := by linarith [capZ_in_gt_two]
  have hzo0 : 0 < capZ true := capZ_out_pos
  have hzi1 : capZ false / (2 * capZstar) < 1 / 2 := (div_lt_div_iff₀ (by linarith) zero_lt_two).mpr (by linarith [capZ_lt_capZstar_top false])
  have hzo1 : capZ true / (2 * capZstar) < 1 / 2 := (div_lt_div_iff₀ (by linarith) zero_lt_two).mpr (by linarith [capZ_lt_capZstar_top true])
  have hzip : 0 < capZ false / (2 * capZstar) := div_pos hzi0 (by linarith)
  have hzop : 0 < capZ true / (2 * capZstar) := div_pos hzo0 (by linarith)
  unfold xB1 xB4; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

noncomputable def cTsOfX (x : ℝ) : ℝ :=
  (phiXInv (2 * x) - (capX true - capX false) / 2) / ((capX true + capX false) / 2)

noncomputable def yTopSrc (x : ℝ) : ℝ :=
  if x ≤ -((3 : ℝ) / 2) then 1 + 2 * capZstar * (1 + x / 3)
  else if x ≤ (1 : ℝ) / 2 then 1 + capZstar + (capNormUp / 2) * Real.sqrt (max 0 (1 - cTsOfX x ^ 2))
  else 1 + 2 * capZstar * (1 - x)

noncomputable def zTopSrc (x : ℝ) : ℝ :=
  if x ≤ xB1 then
    let s := (capZ false - 2 * capZstar * (1 + x / 3)) / capQ false
    capQ false * (capCz false - Real.sqrt (max 0 (1 - s ^ 2))) / cRad
  else if x ≤ -((3 : ℝ) / 2) then -capY false / cRad
  else if x ≤ (1 : ℝ) / 2 then
    ((capY true - capY false) / 2 + cTsOfX x * ((capY true + capY false) / 2)) / cRad
  else if x ≤ xB4 then capY true / cRad
  else
    let s := (capZ true - 2 * capZstar * (1 - x)) / capQ true
    capQ true * (capCz true - Real.sqrt (max 0 (1 - s ^ 2))) / cRad

lemma cTsOfX_endpoints_top : cTsOfX (-((3 : ℝ) / 2)) = -1 ∧ cTsOfX ((1 : ℝ) / 2) = 1 := by
  have hsum : capX true + capX false ≠ 0 := by linarith [capX_out_gt_one, capX_in_gt_two]
  have hm3 : phiXInv (-3) = -capX false := by rw [← phiX_capX_false, ← phiX_neg, phiXInv_phiX]
  have h1 : phiXInv 1 = capX true := by rw [← phiX_capX_true, phiXInv_phiX]
  unfold cTsOfX; rw [show 2 * (-((3 : ℝ) / 2)) = -3 by norm_num, show 2 * ((1 : ℝ) / 2) = 1 by norm_num, hm3, h1]
  exact ⟨by field_simp [hsum]; ring, by field_simp [hsum]; ring⟩

lemma continuous_yTopSrc_top : Continuous yTopSrc := by
  unfold yTopSrc
  have hcTs : Continuous cTsOfX := ((continuous_phiXInv.comp (continuous_const.mul continuous_id)).sub continuous_const).div_const _
  have htail : Continuous (fun x : ℝ => if x ≤ (1 : ℝ) / 2 then
      1 + capZstar + (capNormUp / 2) * Real.sqrt (max 0 (1 - cTsOfX x ^ 2))
      else 1 + 2 * capZstar * (1 - x)) :=
    Continuous.if_le
      (continuous_const.add (continuous_const.mul (continuous_const.max (continuous_const.sub (hcTs.pow 2))).sqrt))
      (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id)))
      continuous_id continuous_const fun x hx => by rw [hx, cTsOfX_endpoints_top.2]; norm_num; ring
  exact Continuous.if_le (continuous_const.add (continuous_const.mul (continuous_const.add (continuous_id.div_const 3))))
    htail continuous_id continuous_const fun x hx => by
      rw [hx]; simp only [show -((3 : ℝ) / 2) ≤ (1 : ℝ) / 2 by norm_num, ↓reduceIte, cTsOfX_endpoints_top.1]; norm_num; ring

lemma continuous_zTopSrc_top : Continuous zTopSrc := by
  unfold zTopSrc
  have hcTs : Continuous cTsOfX := ((continuous_phiXInv.comp (continuous_const.mul continuous_id)).sub continuous_const).div_const _
  have hord := xB_order_top; have hzs : capZstar ≠ 0 := by linarith [capZstar_gt_nine]
  have hqf : Continuous (fun x => capQ false * (capCz false - Real.sqrt (max 0 (1 - ((capZ false - 2 * capZstar * (1 + x / 3)) / capQ false) ^ 2))) / cRad) :=
    (continuous_const.mul (continuous_const.sub (continuous_const.max (continuous_const.sub
      (((continuous_const.sub (continuous_const.mul (continuous_const.add (continuous_id.div_const 3)))).div_const _).pow 2))).sqrt)).div_const _
  have hqt : Continuous (fun x => capQ true * (capCz true - Real.sqrt (max 0 (1 - ((capZ true - 2 * capZstar * (1 - x)) / capQ true) ^ 2))) / cRad) :=
    (continuous_const.mul (continuous_const.sub (continuous_const.max (continuous_const.sub
      (((continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id))).div_const _).pow 2))).sqrt)).div_const _
  have hts : Continuous (fun x => ((capY true - capY false) / 2 + cTsOfX x * ((capY true + capY false) / 2)) / cRad) :=
    (continuous_const.add (hcTs.mul continuous_const)).div_const _
  have h4 : Continuous (fun x : ℝ => if x ≤ xB4 then capY true / cRad else
      capQ true * (capCz true - Real.sqrt (max 0 (1 - ((capZ true - 2 * capZstar * (1 - x)) / capQ true) ^ 2))) / cRad) :=
    Continuous.if_le continuous_const hqt continuous_id continuous_const fun x hx => by
      rw [hx, show capZ true - 2 * capZstar * (1 - xB4) = 0 by unfold xB4; field_simp [hzs]; ring, zero_div]
      norm_num; unfold capY capSgnPy; simp; ring
  have h3 : Continuous (fun x : ℝ => if x ≤ (1 : ℝ) / 2 then
      ((capY true - capY false) / 2 + cTsOfX x * ((capY true + capY false) / 2)) / cRad
      else if x ≤ xB4 then capY true / cRad else
      capQ true * (capCz true - Real.sqrt (max 0 (1 - ((capZ true - 2 * capZstar * (1 - x)) / capQ true) ^ 2))) / cRad) :=
    Continuous.if_le hts h4 continuous_id continuous_const fun x hx => by
      rw [hx, cTsOfX_endpoints_top.2]; simp only [hord.2.2.1.le, ↓reduceIte]; ring
  have h2 : Continuous (fun x : ℝ => if x ≤ -((3 : ℝ) / 2) then -capY false / cRad else
      if x ≤ (1 : ℝ) / 2 then ((capY true - capY false) / 2 + cTsOfX x * ((capY true + capY false) / 2)) / cRad
      else if x ≤ xB4 then capY true / cRad else
      capQ true * (capCz true - Real.sqrt (max 0 (1 - ((capZ true - 2 * capZstar * (1 - x)) / capQ true) ^ 2))) / cRad) :=
    Continuous.if_le continuous_const h3 continuous_id continuous_const fun x hx => by
      rw [hx]; simp only [show -((3 : ℝ) / 2) ≤ (1 : ℝ) / 2 by norm_num, ↓reduceIte, cTsOfX_endpoints_top.1]; ring
  exact Continuous.if_le hqf h2 continuous_id continuous_const fun x hx => by
    rw [hx]; simp only [hord.2.1.le, ↓reduceIte]
    rw [show capZ false - 2 * capZstar * (1 + xB1 / 3) = 0 by unfold xB1; field_simp [hzs]; ring, zero_div]
    norm_num; unfold capY capSgnPy; simp; ring

private lemma toLp3_eq_top {a b c a' b' c' : ℝ} (h1 : a = a') (h2 : b = b') (h3 : c = c') :
    mkPt a b c = mkPt a' b' c' := by subst h1; subst h2; subst h3; rfl

private lemma shrinkTop_preFanTop1_sub :
    ∀ p ∈ rawTop1Set 0, ∃ x ∈ Set.Icc (-3 : ℝ) 1, shrinkTopMap (step6TopMap p) = mkPt x (yTopSrc x) (zTopSrc x) := by
  have hord := xB_order_top; have hzs : 0 < capZstar := by linarith [capZstar_gt_nine]
  have hsum : capX true + capX false ≠ 0 := by linarith [capX_out_gt_one, capX_in_gt_two]
  have hxB1_eq : 2 * capZstar * (1 + xB1 / 3) = capZ false := by unfold xB1; field_simp [hzs.ne']; ring
  have hphi_t : phiX (capX true) = 1 := phiX_capX_true
  have hphi_f : phiX (-capX false) = -3 := by rw [phiX_neg, phiX_capX_false]
  have hpz0 : paramZ 0 = 0 := by unfold paramZ; simp
  have hfil_trig : ∀ (o : Bool) {φ : ℝ}, φ ∈ Set.Icc 0 (capΘ o) →
      Real.sin φ ≤ Real.sin (capΘ o) ∧ 0 ≤ Real.sin φ ∧ Real.sqrt (max 0 (1 - Real.sin φ ^ 2)) = Real.cos φ := fun o φ hφ => by
    have hnn := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, capΘ_lt_pi_half o, Real.pi_pos])
    have hcn : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, capΘ_lt_pi_half o]⟩
    refine ⟨Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, capΘ_lt_pi_half o]⟩
        ⟨by linarith [capΘ_pos o, Real.pi_pos], (capΘ_lt_pi_half o).le⟩ hφ.2, hnn, ?_⟩
    rw [show 1 - Real.sin φ ^ 2 = Real.cos φ ^ 2 by linear_combination -Real.cos_sq_add_sin_sq φ,
      max_eq_right (sq_nonneg _), Real.sqrt_sq hcn]
  intro p hp
  rcases hp with ((((⟨φ, hφ, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨α, hα, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨φ, hφ, rfl⟩)
  · have htr := hfil_trig true hφ; have hq := capQ_pos true
    set y := 1 + capQ true * (Real.sin (capΘ true) - Real.sin φ); set x := 1 - (y - 1) / (2 * capZstar)
    have hy1 : 1 ≤ y := by dsimp [y]; nlinarith [htr.1]
    have hy2 : y ≤ 1 + capZ true := by dsimp [y]; rw [capZ_eq_mul_sin]; nlinarith [htr.2.1]
    have hx_ge : xB4 ≤ x := by dsimp [x]; unfold xB4; rw [sub_le_sub_iff_left]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hx_le : x ≤ 1 := by dsimp [x]; linarith [div_nonneg (show 0 ≤ y - 1 by linarith) (show 0 ≤ 2 * capZstar by linarith)]
    refine ⟨x, ⟨by linarith, hx_le⟩, ?_⟩
    have hy_eq : 1 + 2 * capZstar * (1 - x) = y := by dsimp [x]; field_simp [hzs.ne']; ring
    have hs_eq : (capZ true - 2 * capZstar * (1 - x)) / capQ true = Real.sin φ := by
      rw [show 2 * capZstar * (1 - x) = y - 1 by linarith, capZ_eq_mul_sin]; dsimp [y]; field_simp [hq.ne']; ring
    simp only [shrinkTopMap, step6TopMap, tfPos, tauTop, bfPos, hpz0, Int.cast_one, one_mul, neg_mul, zero_sub, neg_neg,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine toLp3_eq_top ?_ ?_ ?_
    · rw [show capQ true * (Real.sin (capΘ true) - Real.sin φ) + 1 = y by dsimp [y]; ring,
        lamY_mid hy1 (by linarith [capZ_lt_capZstar_top true]), hphi_t, mul_one]
    · unfold yTopSrc; simp only [show ¬ x ≤ -((3 : ℝ) / 2) by linarith, show ¬ x ≤ (1 : ℝ) / 2 by linarith, ↓reduceIte, hy_eq]; dsimp [y]; ring
    · simp only [capSgnPy, ↓reduceIte]; unfold zTopSrc
      rcases eq_or_lt_of_le hx_ge with heq | hgt
      · rw [← heq]
        simp only [show ¬ xB4 ≤ xB1 by linarith, show ¬ xB4 ≤ -((3 : ℝ) / 2) by linarith, show ¬ xB4 ≤ (1 : ℝ) / 2 by linarith, le_rfl, ↓reduceIte]
        have hs0 : Real.sin φ = 0 := by rw [← hs_eq, ← heq]; unfold xB4; field_simp [hzs.ne', hq.ne']; ring
        have hc1 : Real.cos φ = 1 := by rw [← htr.2.2, hs0]; norm_num
        rw [hc1]; unfold capY capSgnPy; simp; ring
      · simp only [show ¬ x ≤ xB1 by linarith, show ¬ x ≤ -((3 : ℝ) / 2) by linarith, show ¬ x ≤ (1 : ℝ) / 2 by linarith,
          not_le.mpr hgt, ↓reduceIte, hs_eq, htr.2.2]; ring
  · set y := 1 + capZ true + s; set x := 1 - (y - 1) / (2 * capZstar)
    have hx_ge : (1 : ℝ) / 2 ≤ x := by
      dsimp [x, y]; rw [show 1 + capZ true + s - 1 = capZ true + s by ring]
      have hdiv : (capZ true + s) / (2 * capZstar) ≤ (1 : ℝ) / 2 :=
        (div_le_div_iff₀ (by linarith) zero_lt_two).mpr (by linarith [hs.2])
      linarith
    have hx_le : x ≤ xB4 := by
      dsimp [x, y]; unfold xB4; rw [show 1 + capZ true + s - 1 = capZ true + s by ring, sub_le_sub_iff_left]
      exact div_le_div_of_nonneg_right (by linarith [hs.1]) (by linarith)
    refine ⟨x, ⟨by linarith, by linarith⟩, ?_⟩
    have hy_eq : 1 + 2 * capZstar * (1 - x) = y := by dsimp [x]; field_simp [hzs.ne']; ring
    simp only [shrinkTopMap, step6TopMap, tvPos, hpz0, Int.cast_one, one_mul, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine toLp3_eq_top ?_ ?_ ?_
    · rw [show capZ true + s + 1 = y by dsimp [y]; ring,
        lamY_mid (by dsimp [y]; linarith [hs.1, capZ_out_pos]) (by dsimp [y]; linarith [hs.2]), hphi_t, mul_one]
    · unfold yTopSrc; rcases eq_or_lt_of_le hx_ge with heq | hgt
      · rw [← heq]; simp only [show ¬ (1 : ℝ) / 2 ≤ -((3 : ℝ) / 2) by norm_num, le_rfl, ↓reduceIte, cTsOfX_endpoints_top.2]
        rw [← heq] at hy_eq; norm_num; linarith [hy_eq]
      · simp only [show ¬ x ≤ -((3 : ℝ) / 2) by linarith, not_le.mpr hgt, ↓reduceIte, hy_eq]; dsimp [y]; ring
    · unfold zTopSrc; rcases eq_or_lt_of_le hx_ge with heq | hgt
      · rw [← heq]; simp only [show ¬ (1 : ℝ) / 2 ≤ xB1 by linarith, show ¬ (1 : ℝ) / 2 ≤ -((3 : ℝ) / 2) by norm_num, le_rfl, ↓reduceIte, cTsOfX_endpoints_top.2]; ring
      · simp only [show ¬ x ≤ xB1 by linarith, show ¬ x ≤ -((3 : ℝ) / 2) by linarith, not_le.mpr hgt, hx_le, ↓reduceIte]
  · set xr := (capX true - capX false) / 2 + Real.cos α * ((capX true + capX false) / 2); set x := phiX xr / 2
    have hx_lo : -((3 : ℝ) / 2) ≤ x := by dsimp [x]; have := strictMono_phiX.monotone (show -capX false ≤ xr by dsimp [xr]; nlinarith [Real.neg_one_le_cos α, capX_out_gt_one, capX_in_gt_two]); rw [hphi_f] at this; linarith
    have hx_hi : x ≤ (1 : ℝ) / 2 := by dsimp [x]; have := strictMono_phiX.monotone (show xr ≤ capX true by dsimp [xr]; nlinarith [Real.cos_le_one α, capX_out_gt_one, capX_in_gt_two]); rw [hphi_t] at this; linarith
    refine ⟨x, ⟨by linarith, by linarith⟩, ?_⟩
    have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2
    have hcts : cTsOfX x = Real.cos α := by
      unfold cTsOfX; dsimp [x]; rw [show 2 * (phiX xr / 2) = phiX xr by ring, phiXInv_phiX]; dsimp [xr]; field_simp [hsum]; ring
    have hsin_eq : Real.sqrt (max 0 (1 - Real.cos α ^ 2)) = Real.sin α := by
      rw [show 1 - Real.cos α ^ 2 = Real.sin α ^ 2 by linear_combination -Real.cos_sq_add_sin_sq α, max_eq_right (sq_nonneg _), Real.sqrt_sq hsn]
    simp only [shrinkTopMap, step6TopMap, tsPos, Bool.false_eq_true, ↓reduceIte, hpz0, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine toLp3_eq_top ?_ ?_ ?_
    · rw [lamY_ge_top (by nlinarith [capNormUp_pos, hsn])]; dsimp [x, xr]; ring
    · unfold yTopSrc; rcases eq_or_lt_of_le hx_lo with heq | hgt
      · rw [← heq]; simp only [le_rfl, ↓reduceIte]
        have hs0 : Real.sin α = 0 := by rw [← hsin_eq, show Real.cos α = -1 by rw [← hcts, ← heq, cTsOfX_endpoints_top.1]]; norm_num
        rw [hs0]; ring
      · simp only [not_le.mpr hgt, hx_hi, ↓reduceIte, hcts, hsin_eq]; ring
    · unfold zTopSrc; rcases eq_or_lt_of_le hx_lo with heq | hgt
      · rw [← heq]; simp only [show ¬ -((3 : ℝ) / 2) ≤ xB1 by linarith, le_rfl, ↓reduceIte]
        rw [show Real.cos α = -1 by rw [← hcts, ← heq, cTsOfX_endpoints_top.1]]; ring
      · simp only [show ¬ x ≤ xB1 by linarith, not_le.mpr hgt, hx_hi, ↓reduceIte, hcts]
  · set y := 1 + capZ false + s; set x := -3 * (1 - (y - 1) / (2 * capZstar))
    have hx_ge : xB1 ≤ x := by
      dsimp [x, y]; unfold xB1; rw [show 1 + capZ false + s - 1 = capZ false + s by ring]
      linarith [div_le_div_of_nonneg_right (show capZ false ≤ capZ false + s by linarith [hs.1]) (show 0 ≤ 2 * capZstar by linarith)]
    have hx_le : x ≤ -((3 : ℝ) / 2) := by
      dsimp [x, y]; rw [show 1 + capZ false + s - 1 = capZ false + s by ring]
      have hdiv : (capZ false + s) / (2 * capZstar) ≤ (1 : ℝ) / 2 :=
        (div_le_div_iff₀ (by linarith) zero_lt_two).mpr (by linarith [hs.2])
      linarith
    refine ⟨x, ⟨by linarith, by linarith⟩, ?_⟩
    have hy_eq : 1 + 2 * capZstar * (1 + x / 3) = y := by dsimp [x]; field_simp [hzs.ne']; ring
    simp only [shrinkTopMap, step6TopMap, tvPos, hpz0, Int.cast_neg, Int.cast_one, neg_mul, one_mul, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine toLp3_eq_top ?_ ?_ ?_
    · rw [show capZ false + s + 1 = y by dsimp [y]; ring,
        lamY_mid (by dsimp [y]; linarith [hs.1, capZ_in_gt_two]) (by dsimp [y]; linarith [hs.2]), hphi_f]; dsimp [x]; ring
    · unfold yTopSrc; simp only [hx_le, ↓reduceIte, hy_eq]; dsimp [y]; ring
    · unfold zTopSrc; rcases eq_or_lt_of_le hx_ge with heq | hgt
      · rw [← heq]; simp only [le_rfl, ↓reduceIte, show capZ false - 2 * capZstar * (1 + xB1 / 3) = 0 by linarith [hxB1_eq], zero_div]
        norm_num; unfold capY capSgnPy; simp; ring
      · simp only [not_le.mpr hgt, hx_le, ↓reduceIte]
  · have htr := hfil_trig false hφ; have hq := capQ_pos false
    set y := 1 + capQ false * (Real.sin (capΘ false) - Real.sin φ); set x := -3 * (1 - (y - 1) / (2 * capZstar))
    have hy1 : 1 ≤ y := by dsimp [y]; nlinarith [htr.1]
    have hy2 : y ≤ 1 + capZ false := by dsimp [y]; rw [capZ_eq_mul_sin]; nlinarith [htr.2.1]
    have hx_ge : -3 ≤ x := by dsimp [x]; linarith [div_nonneg (show 0 ≤ y - 1 by linarith) (show 0 ≤ 2 * capZstar by linarith)]
    have hx_le : x ≤ xB1 := by dsimp [x]; unfold xB1; nlinarith [div_le_div_of_nonneg_right (show y - 1 ≤ capZ false by linarith) (show 0 ≤ 2 * capZstar by linarith)]
    refine ⟨x, ⟨hx_ge, by linarith⟩, ?_⟩
    have hy_eq : 1 + 2 * capZstar * (1 + x / 3) = y := by dsimp [x]; field_simp [hzs.ne']; ring
    have hs_eq : (capZ false - 2 * capZstar * (1 + x / 3)) / capQ false = Real.sin φ := by
      rw [show 2 * capZstar * (1 + x / 3) = y - 1 by linarith, capZ_eq_mul_sin]; dsimp [y]; field_simp [hq.ne']; ring
    simp only [shrinkTopMap, step6TopMap, tfPos, tauTop, bfPos, hpz0, Int.cast_neg, Int.cast_one, neg_mul, one_mul, zero_sub, neg_neg,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine toLp3_eq_top ?_ ?_ ?_
    · rw [show capQ false * (Real.sin (capΘ false) - Real.sin φ) + 1 = y by dsimp [y]; ring,
        lamY_mid hy1 (by linarith [capZ_lt_capZstar_top false]), hphi_f]; dsimp [x]; ring
    · unfold yTopSrc; simp only [show x ≤ -((3 : ℝ) / 2) by linarith, ↓reduceIte, hy_eq]; dsimp [y]; ring
    · simp only [capSgnPy, Bool.false_eq_true, ↓reduceIte]; unfold zTopSrc; simp only [hx_le, ↓reduceIte, hs_eq, htr.2.2]; ring

lemma shrinkTop_preFanTop1_eq_top :
    shrinkTopMap '' preFanTop1Set =
      {q | ∃ x ∈ Set.Icc (-3 : ℝ) 1, q = mkPt x (yTopSrc x) (zTopSrc x)} := by
  have hzs : 0 < capZstar := by linarith [capZstar_gt_nine]
  have hxpos : 0 < (capX true + capX false) / 2 := by linarith [capX_out_gt_one, capX_in_gt_two]
  have hsum : capX true + capX false ≠ 0 := by linarith
  have hxB1_eq : 2 * capZstar * (1 + xB1 / 3) = capZ false := by unfold xB1; field_simp [hzs.ne']; ring
  have hxB4_eq : 2 * capZstar * (1 - xB4) = capZ true := by unfold xB4; field_simp [hzs.ne']; ring
  have hphi_t : phiX (capX true) = 1 := phiX_capX_true
  have hphi_f : phiX (-capX false) = -3 := by rw [phiX_neg, phiX_capX_false]
  have hpz0 : paramZ 0 = 0 := by unfold paramZ; simp
  have hmatch : ∀ {x : ℝ} {p : R3}, p ∈ rawTop1Set 0 → shrinkTopMap (step6TopMap p) 0 = x →
      shrinkTopMap (step6TopMap p) = mkPt x (yTopSrc x) (zTopSrc x) := by
    intro x p hp hx0
    rcases shrinkTop_preFanTop1_sub p hp with ⟨x', _, hx'⟩
    have hxeq : x' = x := by rw [← hx0, hx']; rfl
    rwa [hxeq] at hx'
  ext q; refine ⟨by rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact shrinkTop_preFanTop1_sub p hp, ?_⟩
  rintro ⟨x, hx, rfl⟩
  suffices ∃ p ∈ rawTop1Set 0, shrinkTopMap (step6TopMap p) = mkPt x (yTopSrc x) (zTopSrc x) by
    rcases this with ⟨p, hp, heq⟩; exact ⟨step6TopMap p, ⟨p, hp, rfl⟩, heq⟩
  by_cases h1 : x ≤ xB1
  · set s := (capZ false - 2 * capZstar * (1 + x / 3)) / capQ false; set φ := Real.arcsin s
    have hs0 : 0 ≤ s := div_nonneg (by nlinarith [hxB1_eq, h1, hzs]) (capQ_pos false).le
    have hs_le : s ≤ Real.sin (capΘ false) := (div_le_iff₀ (capQ_pos false)).mpr (by
      rw [mul_comm (Real.sin (capΘ false)), ← capZ_eq_mul_sin]; nlinarith [hx.1, hzs])
    have hφ : φ ∈ Set.Icc 0 (capΘ false) := ⟨Real.arcsin_nonneg.mpr hs0,
      (Real.arcsin_sin (by linarith [capΘ_pos false, Real.pi_pos]) (capΘ_lt_pi_half false).le) ▸ Real.arcsin_le_arcsin hs_le⟩
    refine ⟨tfPos 0 false (-1) φ, Or.inr ⟨φ, hφ, rfl⟩, hmatch (Or.inr ⟨φ, hφ, rfl⟩) ?_⟩
    simp only [shrinkTopMap, step6TopMap, tfPos, tauTop, bfPos, hpz0, Int.cast_neg, Int.cast_one, neg_mul, one_mul, zero_sub, neg_neg,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have hsinφ : Real.sin φ = s := Real.sin_arcsin (by linarith) (hs_le.trans (Real.sin_le_one _))
    rw [show capQ false * (Real.sin (capΘ false) - Real.sin φ) + 1 = 1 + 2 * capZstar * (1 + x / 3) by
        rw [hsinφ]; dsimp [s]; rw [capZ_eq_mul_sin]; field_simp [(capQ_pos false).ne']; ring,
      lamY_mid (by nlinarith [hx.1, hzs]) (by nlinarith [hxB1_eq, h1, hzs, capZ_lt_capZstar_top false]), hphi_f]
    field_simp [hzs.ne']; ring
  · by_cases h2 : x ≤ -((3 : ℝ) / 2)
    · set s := 2 * capZstar * (1 + x / 3) - capZ false
      have hs : s ∈ Set.Icc 0 (capZstar - capZ false) := ⟨by dsimp [s]; nlinarith [hxB1_eq, not_le.mp h1, hzs], by dsimp [s]; nlinarith [h2, hzs]⟩
      refine ⟨tvPos 0 false (-1) s, Or.inl (Or.inr ⟨s, hs, rfl⟩), hmatch (Or.inl (Or.inr ⟨s, hs, rfl⟩)) ?_⟩
      simp only [shrinkTopMap, step6TopMap, tvPos, hpz0, Int.cast_neg, Int.cast_one, neg_mul, one_mul, zero_add,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [show capZ false + s + 1 = 1 + 2 * capZstar * (1 + x / 3) by dsimp [s]; ring,
        lamY_mid (by nlinarith [hx.1, hzs]) (by nlinarith [h2, hzs]), hphi_f]; field_simp [hzs.ne']; ring
    · by_cases h3 : x ≤ (1 : ℝ) / 2
      · set c := cTsOfX x; set α := Real.arccos c
        have hc1 : -1 ≤ c := by
          dsimp [c]; unfold cTsOfX; rw [le_div_iff₀ hxpos]
          have h := monotone_phiXInv (show (-3 : ℝ) ≤ 2 * x by linarith)
          rw [show phiXInv (-3) = -capX false by rw [← phiX_capX_false, ← phiX_neg, phiXInv_phiX]] at h; linarith
        have hc2 : c ≤ 1 := by
          dsimp [c]; unfold cTsOfX; rw [div_le_iff₀ hxpos]
          have h := monotone_phiXInv (show 2 * x ≤ 1 by linarith)
          rw [show phiXInv 1 = capX true by rw [← phiX_capX_true, phiXInv_phiX]] at h; linarith
        have hα : α ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
        refine ⟨tsPos false 0 α, Or.inl (Or.inl (Or.inr ⟨α, hα, rfl⟩)), hmatch (Or.inl (Or.inl (Or.inr ⟨α, hα, rfl⟩))) ?_⟩
        simp only [shrinkTopMap, step6TopMap, tsPos, Bool.false_eq_true, ↓reduceIte, hpz0, zero_add,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        rw [lamY_ge_top (by nlinarith [capNormUp_pos, Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2]),
          show (capX true - capX false) / 2 + Real.cos α * ((capX true + capX false) / 2) = phiXInv (2 * x) by
            rw [Real.cos_arccos hc1 hc2]; dsimp [c]; unfold cTsOfX; field_simp [hsum]; ring, phiX_phiXInv]; ring
      · by_cases h4 : x ≤ xB4
        · set s := 2 * capZstar * (1 - x) - capZ true
          have hs : s ∈ Set.Icc 0 (capZstar - capZ true) := ⟨by dsimp [s]; nlinarith [hxB4_eq, h4, hzs], by dsimp [s]; nlinarith [not_le.mp h3, hzs]⟩
          refine ⟨tvPos 0 true 1 s, Or.inl (Or.inl (Or.inl (Or.inr ⟨s, hs, rfl⟩))), hmatch (Or.inl (Or.inl (Or.inl (Or.inr ⟨s, hs, rfl⟩)))) ?_⟩
          simp only [shrinkTopMap, step6TopMap, tvPos, hpz0, Int.cast_one, one_mul, zero_add,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          rw [show capZ true + s + 1 = 1 + 2 * capZstar * (1 - x) by dsimp [s]; ring,
            lamY_mid (by nlinarith [hx.2, hzs]) (by nlinarith [not_le.mp h3, hzs]), hphi_t]; field_simp [hzs.ne']; ring
        · set s := (capZ true - 2 * capZstar * (1 - x)) / capQ true; set φ := Real.arcsin s
          have hs0 : 0 ≤ s := div_nonneg (by nlinarith [hxB4_eq, not_le.mp h4, hzs]) (capQ_pos true).le
          have hs_le : s ≤ Real.sin (capΘ true) := (div_le_iff₀ (capQ_pos true)).mpr (by
            rw [mul_comm (Real.sin (capΘ true)), ← capZ_eq_mul_sin]; nlinarith [hx.2, hzs])
          have hφ : φ ∈ Set.Icc 0 (capΘ true) := ⟨Real.arcsin_nonneg.mpr hs0,
            (Real.arcsin_sin (by linarith [capΘ_pos true, Real.pi_pos]) (capΘ_lt_pi_half true).le) ▸ Real.arcsin_le_arcsin hs_le⟩
          refine ⟨tfPos 0 true 1 φ, Or.inl (Or.inl (Or.inl (Or.inl ⟨φ, hφ, rfl⟩))), hmatch (Or.inl (Or.inl (Or.inl (Or.inl ⟨φ, hφ, rfl⟩)))) ?_⟩
          simp only [shrinkTopMap, step6TopMap, tfPos, tauTop, bfPos, hpz0, Int.cast_one, one_mul, neg_mul, zero_sub, neg_neg,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          have hsinφ : Real.sin φ = s := Real.sin_arcsin (by linarith) (hs_le.trans (Real.sin_le_one _))
          rw [show capQ true * (Real.sin (capΘ true) - Real.sin φ) + 1 = 1 + 2 * capZstar * (1 - x) by
              rw [hsinφ]; dsimp [s]; rw [capZ_eq_mul_sin]; field_simp [(capQ_pos true).ne']; ring,
            lamY_mid (by nlinarith [hx.2, hzs]) (by nlinarith [hxB4_eq, not_le.mp h4, hzs, capZ_lt_capZstar_top true]), hphi_t]
          field_simp [hzs.ne']; ring

end TightKnotC22b
