module

public import C22b.IsotopyCapBodyD
public import Mathlib.Analysis.Calculus.MeanValue
import C22b.IsotopyBotWarps


@[expose] public section

open Real

namespace TightKnotC22b

private lemma bot_cap_cert :
    (274 * SCALE < (evCap0 false).px.lo * 100) ∧ ((evCap0 false).px.hi * 100 < 275 * SCALE) ∧
    (475 * SCALE < (evCap0 true).px.lo * 100) ∧ ((evCap0 true).px.hi * 100 < 476 * SCALE) ∧
    (-(92 : Int) * SCALE < (capY_iv false).lo * 100) ∧ ((capY_iv false).hi * 100 < -(91 : Int) * SCALE) ∧
    (472 * SCALE < (capY_iv true).lo * 100) ∧ ((capY_iv true).hi * 100 < 473 * SCALE) ∧
    (215 * SCALE < (capZ_iv false).lo * 100) ∧ ((capZ_iv false).hi * 100 < 216 * SCALE) ∧
    (1092 * SCALE < (capZ_iv true).lo * 100) ∧ ((capZ_iv true).hi * 100 < 1093 * SCALE) ∧
    (68 * SCALE < (capCz_iv true).lo * 100) ∧ ((capPy_iv true).hi * 100 < 73 * SCALE) ∧
    (99 * SCALE < z2Off_iv.lo * 100) ∧
    (504 * SCALE < (fmul lam_iv_lit h_iv_lit).lo * 100) ∧
    (98 * SCALE < capCosDelta_iv.lo * 100) ∧ (capSinDelta_iv.hi * 100 < 20 * SCALE) ∧
    (-(288 : Int) * SCALE < (capX2Bot_iv false).lo * 100) ∧ ((capX2Bot_iv false).hi * 100 < -(287 : Int) * SCALE) ∧
    (-(36 : Int) * SCALE < (capY2Bot_iv false).lo * 100) ∧ ((capY2Bot_iv false).hi * 100 < -(35 : Int) * SCALE) ∧
    (-(375 : Int) * SCALE < (capX2Bot_iv true).lo * 100) ∧ ((capX2Bot_iv true).hi * 100 < -(374 : Int) * SCALE) ∧
    (555 * SCALE < (capY2Bot_iv true).lo * 100) ∧ ((capY2Bot_iv true).hi * 100 < 556 * SCALE) ∧
    (287 * SCALE < (capD_iv false).lo * 100) ∧ ((capD_iv false).hi * 100 < 288 * SCALE) ∧
    (666 * SCALE < (capD_iv true).lo * 100) ∧ ((capD_iv true).hi * 100 < 667 * SCALE) := by
  decide +kernel

private lemma iv_gt_rat {x : ℝ} {I : Iv} {p q : Int} (hq : (0 : ℝ) < (q : ℝ))
    (hm : I.Mem x) (h : p * SCALE < I.lo * q) : (p : ℝ) / (q : ℝ) < x := by
  have hr : (p : ℝ) * scaleR < (I.lo : ℝ) * (q : ℝ) := by unfold scaleR; exact_mod_cast h
  exact ((div_lt_div_iff₀ hq scaleR_pos).mpr hr).trans_le hm.1

private lemma iv_lt_rat {x : ℝ} {I : Iv} {p q : Int} (hq : (0 : ℝ) < (q : ℝ))
    (hm : I.Mem x) (h : I.hi * q < p * SCALE) : x < (p : ℝ) / (q : ℝ) := by
  have hr : (I.hi : ℝ) * (q : ℝ) < (p : ℝ) * scaleR := by unfold scaleR; exact_mod_cast h
  exact hm.2.trans_lt ((div_lt_div_iff₀ scaleR_pos hq).mpr hr)

private lemma bot_cap_bounds :
    ((274 : ℝ) / 100 < capX false ∧ capX false < 275 / 100) ∧
    ((475 : ℝ) / 100 < capX true ∧ capX true < 476 / 100) ∧
    (-(92 : ℝ) / 100 < capY false ∧ capY false < -(91 : ℝ) / 100) ∧
    ((472 : ℝ) / 100 < capY true ∧ capY true < 473 / 100) ∧
    ((215 : ℝ) / 100 < capZ false ∧ capZ false < 216 / 100) ∧
    ((1092 : ℝ) / 100 < capZ true ∧ capZ true < 1093 / 100) ∧
    ((68 : ℝ) / 100 < capCz true ∧ Real.sin (capΘ true) < 73 / 100) ∧
    ((99 : ℝ) / 100 < z2Off ∧ z2Off < 1) ∧
    (0 < cAlpha ∧ cAlpha < 100 / 504) ∧
    ((98 : ℝ) / 100 < Real.cos capDelta ∧ Real.sin capDelta < 20 / 100) ∧
    (-(288 : ℝ) / 100 < capX2Bot false ∧ capX2Bot false < -(287 : ℝ) / 100) ∧
    (-(36 : ℝ) / 100 < capY2Bot false ∧ capY2Bot false < -(35 : ℝ) / 100) ∧
    (-(375 : ℝ) / 100 < capX2Bot true ∧ capX2Bot true < -(374 : ℝ) / 100) ∧
    ((555 : ℝ) / 100 < capY2Bot true ∧ capY2Bot true < 556 / 100) ∧
    ((287 : ℝ) / 100 < capD false ∧ capD false < 288 / 100) ∧
    ((666 : ℝ) / 100 < capD true ∧ capD true < 667 / 100) := by
  have hc := bot_cap_cert
  have h100 : (0 : ℝ) < ((100 : Int) : ℝ) := by norm_num
  have hlamh : (504 : ℝ) / 100 < clam * ch := by
    have hm : (fmul lam_iv_lit h_iv_lit).Mem (clam * ch) := by
      rw [fmul_eq]
      exact Iv.mem_mul (by rw [scalar_iv_lit_eq.2.1]; exact mem_lam_iv)
        (by rw [scalar_iv_lit_eq.2.2.1]; exact mem_h_iv)
    simpa using iv_gt_rat h100 hm hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hca_pos : 0 < cAlpha := by unfold cAlpha; positivity
  have hca_lt : cAlpha < 100 / 504 := by
    unfold cAlpha; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hst : Real.sin (capΘ true) = capPy true := by rw [sin_capΘ]; simp [capSgnPy]
  refine ⟨⟨by simpa using iv_gt_rat h100 (mem_capX false) hc.1,
           by simpa using iv_lt_rat h100 (mem_capX false) hc.2.1⟩,
          ⟨by simpa using iv_gt_rat h100 (mem_capX true) hc.2.2.1,
           by simpa using iv_lt_rat h100 (mem_capX true) hc.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat h100 (mem_capY false) hc.2.2.2.2.1,
           by simpa using iv_lt_rat h100 (mem_capY false) hc.2.2.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat h100 (mem_capY true) hc.2.2.2.2.2.2.1,
           by simpa using iv_lt_rat h100 (mem_capY true) hc.2.2.2.2.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat h100 (mem_capZ false) hc.2.2.2.2.2.2.2.2.1,
           by simpa using iv_lt_rat h100 (mem_capZ false) hc.2.2.2.2.2.2.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat h100 (mem_capZ true) hc.2.2.2.2.2.2.2.2.2.2.1,
           by simpa using iv_lt_rat h100 (mem_capZ true) hc.2.2.2.2.2.2.2.2.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat h100 (mem_capCz true) hc.2.2.2.2.2.2.2.2.2.2.2.2.1,
           by rw [hst]; simpa using iv_lt_rat h100 (mem_capPy true) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat h100 mem_z2Off hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, z2Off_lt_one⟩,
          ⟨hca_pos, hca_lt⟩,
          ⟨by simpa using iv_gt_rat h100 mem_capCosSinDelta.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           by simpa using iv_lt_rat h100 mem_capCosSinDelta.2 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat h100 (mem_capX2Bot false) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           by simpa using iv_lt_rat h100 (mem_capX2Bot false) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat h100 (mem_capY2Bot false) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           by simpa using iv_lt_rat h100 (mem_capY2Bot false) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat h100 (mem_capX2Bot true) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           by simpa using iv_lt_rat h100 (mem_capX2Bot true) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat h100 (mem_capY2Bot true) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           by simpa using iv_lt_rat h100 (mem_capY2Bot true) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat h100 (mem_capD false) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           by simpa using iv_lt_rat h100 (mem_capD false) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat h100 (mem_capD true) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           by simpa using iv_lt_rat h100 (mem_capD true) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

private lemma hbXf_bd : ((274 : ℝ) / 100 < capX false ∧ capX false < 275 / 100) := bot_cap_bounds.1
private lemma hbXt_bd : ((475 : ℝ) / 100 < capX true ∧ capX true < 476 / 100) := bot_cap_bounds.2.1
private lemma hbYf_bd : (-(92 : ℝ) / 100 < capY false ∧ capY false < -(91 : ℝ) / 100) := bot_cap_bounds.2.2.1
private lemma hbYt_bd : ((472 : ℝ) / 100 < capY true ∧ capY true < 473 / 100) := bot_cap_bounds.2.2.2.1
private lemma hbZf_bd : ((215 : ℝ) / 100 < capZ false ∧ capZ false < 216 / 100) := bot_cap_bounds.2.2.2.2.1
private lemma hbZt_bd : ((1092 : ℝ) / 100 < capZ true ∧ capZ true < 1093 / 100) := bot_cap_bounds.2.2.2.2.2.1
private lemma hbCzt_bd : ((68 : ℝ) / 100 < capCz true ∧ Real.sin (capΘ true) < 73 / 100) := bot_cap_bounds.2.2.2.2.2.2.1
private lemma hbZ2_bd : ((99 : ℝ) / 100 < z2Off ∧ z2Off < 1) := bot_cap_bounds.2.2.2.2.2.2.2.1
private lemma hbAlp_bd : (0 < cAlpha ∧ cAlpha < 100 / 504) := bot_cap_bounds.2.2.2.2.2.2.2.2.1
private lemma hbDel_bd : ((98 : ℝ) / 100 < Real.cos capDelta ∧ Real.sin capDelta < 20 / 100) := bot_cap_bounds.2.2.2.2.2.2.2.2.2.1
private lemma hbX2f_bd : (-(288 : ℝ) / 100 < capX2Bot false ∧ capX2Bot false < -(287 : ℝ) / 100) := bot_cap_bounds.2.2.2.2.2.2.2.2.2.2.1
private lemma hbY2f_bd : (-(36 : ℝ) / 100 < capY2Bot false ∧ capY2Bot false < -(35 : ℝ) / 100) := bot_cap_bounds.2.2.2.2.2.2.2.2.2.2.2.1
private lemma hbX2t_bd : (-(375 : ℝ) / 100 < capX2Bot true ∧ capX2Bot true < -(374 : ℝ) / 100) := bot_cap_bounds.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma hbY2t_bd : ((555 : ℝ) / 100 < capY2Bot true ∧ capY2Bot true < 556 / 100) := bot_cap_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma hbDf_bd : ((287 : ℝ) / 100 < capD false ∧ capD false < 288 / 100) := bot_cap_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma hbDt_bd : ((666 : ℝ) / 100 < capD true ∧ capD true < 667 / 100) := bot_cap_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private lemma cScale_eq_half_abs' {x : ℝ} (h1 : (2 : ℝ) / 5 ≤ |x|) (h2 : |x| ≤ 4) :
    cScale x = |x| / 2 := by
  unfold cScale; rw [max_eq_right h1, min_eq_right h2]

private lemma cScale_ge_fifth (x : ℝ) : (1 : ℝ) / 5 ≤ cScale x := by
  unfold cScale; linarith [le_min (show (2 : ℝ) / 5 ≤ 4 by norm_num) (le_max_left ((2 : ℝ) / 5) |x|)]

private lemma abs_le_two_cScale {x : ℝ} (hx : |x| ≤ 4) : |x| ≤ 2 * cScale x := by
  unfold cScale; rw [min_eq_right (max_le (by norm_num) hx)]; linarith [le_max_right ((2 : ℝ) / 5) |x|]

private lemma phiX_small_band {x : ℝ} (hx : |x| ≤ capX false) : phiX x = x / capX false := by
  have h0 : 0 < capX false := by linarith [capX_in_gt_two]
  rcases abs_le.mp hx with ⟨hlo, hhi⟩
  unfold phiX
  by_cases hp : 0 ≤ x
  · simp only [hp, ↓reduceIte]; unfold phiXPos; simp [hhi]
  · simp only [hp, ↓reduceIte]; unfold phiXPos; simp only [show -x ≤ capX false by linarith, ↓reduceIte]; ring

private lemma phiX_abs_lt_of_abs {x : ℝ} (hx : |x| < 5) : |phiX x| < 4 := by
  have hmono := strictMono_phiX
  have hp4 : phiX (capX true + 1) = 4 := by
    unfold phiX phiXPos
    simp only [show (0 : ℝ) ≤ capX true + 1 by linarith [hbXt_bd.1],
      show ¬ capX true + 1 ≤ capX false by linarith [hbXf_bd.2, hbXt_bd.1],
      show ¬ capX true + 1 ≤ capX true by linarith, ↓reduceIte]; ring
  have h1 : x < capX true + 1 := by linarith [(abs_lt.mp hx).2, hbXt_bd.1]
  have h2 : -(capX true + 1) < x := by linarith [(abs_lt.mp hx).1, hbXt_bd.1]
  rw [abs_lt]
  exact ⟨by have := hmono h2; rwa [phiX_neg, hp4] at this, hp4 ▸ hmono h1⟩

private lemma phiX_neg_band {x : ℝ} (hlo : -5 < x) (hhi : x ≤ -(2 : ℝ) / 5 * capX false) :
    -4 < phiX x ∧ phiX x ≤ -(2 : ℝ) / 5 := by
  have hmono := strictMono_phiX
  have h1 : |phiX x| < 4 := phiX_abs_lt_of_abs (abs_lt.mpr ⟨hlo, by linarith [hbXf_bd.1]⟩)
  have hval : phiX (-(2 : ℝ) / 5 * capX false) = -(2 : ℝ) / 5 := by
    rw [phiX_small_band (by rw [abs_mul, abs_of_neg (by norm_num : -(2 : ℝ) / 5 < 0), abs_of_pos (by linarith [hbXf_bd.1])]; nlinarith [hbXf_bd.1])]
    field_simp [(by linarith [hbXf_bd.1] : capX false ≠ 0)]
  exact ⟨(abs_lt.mp h1).1, hval ▸ hmono.monotone hhi⟩

private lemma phiX_pos_band {x : ℝ} (hlo : (2 : ℝ) / 5 * capX false ≤ x) (hhi : x < 5) :
    (2 : ℝ) / 5 ≤ phiX x ∧ phiX x < 4 := by
  have hmono := strictMono_phiX
  have h1 : |phiX x| < 4 := phiX_abs_lt_of_abs (abs_lt.mpr ⟨by linarith [hbXf_bd.1], hhi⟩)
  have hval : phiX ((2 : ℝ) / 5 * capX false) = (2 : ℝ) / 5 := by
    rw [phiX_small_band (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5), abs_of_pos (by linarith [hbXf_bd.1])]; nlinarith [hbXf_bd.1])]
    field_simp [(by linarith [hbXf_bd.1] : capX false ≠ 0)]
  exact ⟨hval ▸ hmono.monotone hlo, (abs_lt.mp h1).2⟩

private lemma strictMonoOn_union_Icc {f : ℝ → ℝ} {a b c : ℝ}
    (h1 : StrictMonoOn f (Set.Icc a b)) (h2 : StrictMonoOn f (Set.Icc b c)) :
    StrictMonoOn f (Set.Icc a c) := by
  intro x hx y hy hxy
  by_cases hxb : x ≤ b
  · by_cases hyb : y ≤ b
    · exact h1 ⟨hx.1, hxb⟩ ⟨hy.1, hyb⟩ hxy
    · push Not at hyb
      rcases eq_or_lt_of_le hxb with rfl | hxlt
      · exact h2 ⟨le_rfl, hyb.le.trans hy.2⟩ ⟨hyb.le, hy.2⟩ hxy
      · exact (h1 ⟨hx.1, hxb⟩ ⟨hx.1.trans hxb, le_rfl⟩ hxlt).trans
          (h2 ⟨le_rfl, hyb.le.trans hy.2⟩ ⟨hyb.le, hy.2⟩ hyb)
  · push Not at hxb
    exact h2 ⟨hxb.le, hx.2⟩ ⟨(hxb.trans hxy).le, hy.2⟩ hxy

private lemma continuous_preBodyMap0 : Continuous (preBodyMap 0) := by
  have hθ : Continuous (fun p : R3 => -min (paramZ 0 + z2Off) (max 0 (p 2)) * cAlpha) :=
    ((continuous_const.min (continuous_const.max (continuous_proj3 2))).neg).mul continuous_const
  have hrot : Continuous (rotUnwind 0) :=
    continuous_toLp3
      (((Real.continuous_cos.comp hθ).mul (continuous_proj3 0)).sub ((Real.continuous_sin.comp hθ).mul (continuous_proj3 1)))
      (((Real.continuous_sin.comp hθ).mul (continuous_proj3 0)).add ((Real.continuous_cos.comp hθ).mul (continuous_proj3 1)))
      (continuous_proj3 2)
  have hsh : Continuous shiftZ2 :=
    continuous_toLp3 (continuous_proj3 0) (continuous_proj3 1)
      ((continuous_proj3 2).sub ((continuous_const.min (continuous_const.max (continuous_const.mul (continuous_proj3 0)))).mul continuous_const))
  have hph : Continuous phiShear :=
    continuous_toLp3 (continuous_proj3 0) (continuous_proj3 1)
      ((continuous_proj3 2).add ((continuous_const.mul (continuous_const.min (continuous_const.max (continuous_const.mul (continuous_proj3 0))))).mul (continuous_proj3 1)))
  exact hph.comp (hsh.comp hrot)

lemma continuous_step6BotMap : Continuous step6BotMap := by
  have href : Continuous reflectY :=
    continuous_toLp3 (continuous_proj3 0) (continuous_proj3 1).neg (continuous_proj3 2)
  have hpb := continuous_preBodyMap0.comp href
  exact continuous_toLp3 (continuous_phiX.comp ((continuous_proj3 0).comp hpb))
    (((continuous_proj3 2).comp hpb).sub continuous_const)
    (((continuous_proj3 1).comp hpb).neg.div_const _)

noncomputable def botPreCurve (o : Bool) (s : ℝ) : R3 :=
  if s ≤ 1 then step6BotMap (bfPos o (-1) ((1 - s) * capΘ o))
  else if s ≤ 2 then step6BotMap (brPos o ((s - 1) * z2Off))
  else if s ≤ 3 then step6BotMap (bsPos o ((s - 2) * Real.pi))
  else step6BotMap (bfPos o 1 ((s - 3) * capΘ o))

lemma continuous_botPreCurve (o : Bool) : Continuous (botPreCurve o) := by
  have hbf1 : Continuous (bfPos1 o) :=
    continuous_toLp3 continuous_const
      (continuous_const.mul (continuous_const.sub Real.continuous_cos))
      (continuous_const.mul (continuous_const.sub Real.continuous_sin))
  have hsp : Continuous screwPi :=
    continuous_toLp3
      ((((continuous_proj3 0).mul continuous_const).add ((continuous_proj3 1).mul continuous_const)).neg)
      (((continuous_proj3 0).mul continuous_const).sub ((continuous_proj3 1).mul continuous_const))
      ((continuous_proj3 2).add continuous_const)
  have hbfm : Continuous (bfPos o (-1)) := by
    have : bfPos o (-1) = screwPi ∘ bfPos1 o := funext (bfPos_neg o)
    rw [this]; exact hsp.comp hbf1
  have hbr : Continuous (brPos o) :=
    continuous_toLp3 continuous_const continuous_const (continuous_const.sub continuous_id)
  have hbs : Continuous (bsPos o) :=
    continuous_toLp3 (continuous_const.add (Real.continuous_cos.mul continuous_const))
      (continuous_const.add (Real.continuous_cos.mul continuous_const))
      (continuous_const.sub (continuous_const.mul Real.continuous_sin))
  have hbfp : Continuous (bfPos o 1) := hbf1
  have hs6 := continuous_step6BotMap
  unfold botPreCurve
  have h3 : Continuous (fun s : ℝ => if s ≤ 3 then step6BotMap (bsPos o ((s - 2) * Real.pi))
      else step6BotMap (bfPos o 1 ((s - 3) * capΘ o))) :=
    Continuous.if_le
      (hs6.comp (hbs.comp ((continuous_id.sub continuous_const).mul continuous_const)))
      (hs6.comp (hbfp.comp ((continuous_id.sub continuous_const).mul continuous_const)))
      continuous_id continuous_const fun s hs => by
        subst hs; congr 1
        rw [show (3 - 2 : ℝ) * Real.pi = Real.pi by ring, show (3 - 3 : ℝ) * capΘ o = 0 by ring, bsPos_pi]
  have h2 : Continuous (fun s : ℝ => if s ≤ 2 then step6BotMap (brPos o ((s - 1) * z2Off))
      else if s ≤ 3 then step6BotMap (bsPos o ((s - 2) * Real.pi))
      else step6BotMap (bfPos o 1 ((s - 3) * capΘ o))) :=
    Continuous.if_le
      (hs6.comp (hbr.comp ((continuous_id.sub continuous_const).mul continuous_const)))
      h3 continuous_id continuous_const fun s hs => by
        subst hs; simp only [show (2 : ℝ) ≤ 3 by norm_num, ↓reduceIte]; congr 1
        rw [show (2 - 1 : ℝ) * z2Off = z2Off by ring, show (2 - 2 : ℝ) * Real.pi = 0 by ring, bsPos_zero]
  exact Continuous.if_le
    (hs6.comp (hbfm.comp ((continuous_const.sub continuous_id).mul continuous_const)))
    h2 continuous_id continuous_const fun s hs => by
      subst hs; simp only [show (1 : ℝ) ≤ 2 by norm_num, ↓reduceIte]; congr 1
      rw [show (1 - 1 : ℝ) * capΘ o = 0 by ring, show (1 - 1 : ℝ) * z2Off = 0 by ring, brPos_zero]

lemma botPreCurve_image (o : Bool) :
    botPreCurve o '' Set.Icc (0 : ℝ) 4 = if o then preFanBotOutSet else preFanBotInSet := by
  have hθ := capΘ_pos o; have hz := z2Off_pos
  have hseg1 : botPreCurve o '' Set.Icc (0 : ℝ) 1 = step6BotMap '' (bfPos o (-1) '' Set.Icc 0 (capΘ o)) := by
    ext q; refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, ⟨(1 - s) * capΘ o, ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩, rfl⟩, by simp [botPreCurve, hs.2]⟩
    · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
      have hs1 : 1 - φ / capΘ o ≤ 1 := by linarith [div_nonneg hφ.1 hθ.le]
      refine ⟨1 - φ / capΘ o, ⟨by linarith [(div_le_one hθ).mpr hφ.2], hs1⟩, ?_⟩
      unfold botPreCurve; simp only [hs1, ↓reduceIte]; congr 2; field_simp [hθ.ne']; ring
  have hseg2 : botPreCurve o '' Set.Icc (1 : ℝ) 2 = step6BotMap '' (brPos o '' Set.Icc 0 z2Off) := by
    ext q; refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨_, ⟨(s - 1) * z2Off, ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, rfl⟩, ?_⟩
      unfold botPreCurve; by_cases h1 : s ≤ 1
      · have hs1 : s = 1 := le_antisymm h1 hs.1; subst hs1
        simp only [le_rfl, ↓reduceIte, sub_self, zero_mul, brPos_zero]
      · simp [h1, hs.2]
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      have hs2 : 1 + r / z2Off ≤ 2 := by linarith [(div_le_one hz).mpr hr.2]
      refine ⟨1 + r / z2Off, ⟨by linarith [div_nonneg hr.1 hz.le], hs2⟩, ?_⟩
      unfold botPreCurve; rcases eq_or_lt_of_le hr.1 with rfl | hpos
      · simp only [zero_div, add_zero, le_rfl, ↓reduceIte, sub_self, zero_mul, brPos_zero]
      · have hgt : 1 < 1 + r / z2Off := by linarith [div_pos hpos hz]
        simp only [not_le.mpr hgt, hs2, ↓reduceIte]; congr 2; field_simp [hz.ne']; ring
  have hseg3 : botPreCurve o '' Set.Icc (2 : ℝ) 3 = step6BotMap '' (bsPos o '' Set.Icc 0 Real.pi) := by
    ext q; refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨_, ⟨(s - 2) * Real.pi, ⟨by nlinarith [hs.1, Real.pi_pos], by nlinarith [hs.2, Real.pi_pos]⟩, rfl⟩, ?_⟩
      unfold botPreCurve; by_cases h2 : s ≤ 2
      · have hs2 : s = 2 := le_antisymm h2 hs.1; subst hs2
        simp only [show ¬ (2 : ℝ) ≤ 1 by norm_num, le_rfl, ↓reduceIte,
          show (2 - 1 : ℝ) * z2Off = z2Off by ring, sub_self, zero_mul, bsPos_zero]
      · simp [show ¬ s ≤ 1 by linarith, h2, hs.2]
    · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
      have hs3 : 2 + α / Real.pi ≤ 3 := by linarith [(div_le_one Real.pi_pos).mpr hα.2]
      refine ⟨2 + α / Real.pi, ⟨by linarith [div_nonneg hα.1 Real.pi_pos.le], hs3⟩, ?_⟩
      unfold botPreCurve; rcases eq_or_lt_of_le hα.1 with rfl | hpos
      · simp only [zero_div, add_zero, show ¬ (2 : ℝ) ≤ 1 by norm_num, le_rfl, ↓reduceIte,
          show (2 - 1 : ℝ) * z2Off = z2Off by ring, bsPos_zero]
      · have hgt : 2 < 2 + α / Real.pi := by linarith [div_pos hpos Real.pi_pos]
        simp only [show ¬ 2 + α / Real.pi ≤ 1 by linarith, not_le.mpr hgt, hs3, ↓reduceIte]
        congr 2; field_simp [Real.pi_ne_zero]; ring
  have hseg4 : botPreCurve o '' Set.Icc (3 : ℝ) 4 = step6BotMap '' (bfPos o 1 '' Set.Icc 0 (capΘ o)) := by
    ext q; refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨_, ⟨(s - 3) * capΘ o, ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, rfl⟩, ?_⟩
      unfold botPreCurve; by_cases h3 : s ≤ 3
      · have hs3 : s = 3 := le_antisymm h3 hs.1; subst hs3
        simp only [show ¬ (3 : ℝ) ≤ 1 by norm_num, show ¬ (3 : ℝ) ≤ 2 by norm_num, le_rfl, ↓reduceIte,
          show (3 - 2 : ℝ) * Real.pi = Real.pi by ring, sub_self, zero_mul, bsPos_pi]
      · simp [show ¬ s ≤ 1 by linarith, show ¬ s ≤ 2 by linarith, h3]
    · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
      refine ⟨3 + φ / capΘ o, ⟨by linarith [div_nonneg hφ.1 hθ.le], by linarith [(div_le_one hθ).mpr hφ.2]⟩, ?_⟩
      unfold botPreCurve; rcases eq_or_lt_of_le hφ.1 with rfl | hpos
      · simp only [zero_div, add_zero, show ¬ (3 : ℝ) ≤ 1 by norm_num, show ¬ (3 : ℝ) ≤ 2 by norm_num,
          le_rfl, ↓reduceIte, show (3 - 2 : ℝ) * Real.pi = Real.pi by ring, bsPos_pi]
      · have hgt : 3 < 3 + φ / capΘ o := by linarith [div_pos hpos hθ]
        simp only [show ¬ 3 + φ / capΘ o ≤ 1 by linarith, show ¬ 3 + φ / capΘ o ≤ 2 by linarith,
          not_le.mpr hgt, ↓reduceIte]
        congr 2; field_simp [hθ.ne']; ring
  have hun : Set.Icc (0 : ℝ) 4 = ((Set.Icc 0 1 ∪ Set.Icc 1 2) ∪ Set.Icc 2 3) ∪ Set.Icc 3 4 := by
    rw [Set.Icc_union_Icc_eq_Icc zero_le_one (by norm_num),
        Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
        Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  rw [hun, Set.image_union, Set.image_union, Set.image_union, hseg1, hseg2, hseg3, hseg4,
      ← Set.image_union, ← Set.image_union, ← Set.image_union]
  cases o <;> rfl

lemma botPreCurve_ends (o : Bool) :
    botPreCurve o 0 = mkPt (if o then -3 else -1) (-1) 0 ∧
    botPreCurve o 4 = mkPt (if o then 3 else 1) (-1) 0 := by
  have hp0 : (0 : ℝ) ∈ Set.Icc 0 (paramU 0) := by unfold paramU; simp
  have hneg := preBodyMap_strand o (-1) (Or.inr rfl) hp0
  have hpos := preBodyMap_strand o 1 (Or.inl rfl) hp0
  rw [unwoundX_zero, unwoundY_zero, shearZ_zero] at hneg hpos
  constructor
  · unfold botPreCurve; simp only [zero_le_one, ↓reduceIte, sub_zero, one_mul, bfPos_theta o (-1) (Or.inr rfl)]
    unfold step6BotMap; rw [hneg]; push_cast
    ext i; fin_cases i
    · change phiX (-1 * capX o) = if o then -3 else -1
      rw [neg_one_mul, phiX_neg]; cases o <;> simp [phiX_capX_false, phiX_capX_true]
    · simp
    · simp
  · unfold botPreCurve
    simp only [show ¬ (4 : ℝ) ≤ 1 by norm_num, show ¬ (4 : ℝ) ≤ 2 by norm_num,
      show ¬ (4 : ℝ) ≤ 3 by norm_num, ↓reduceIte, show (4 - 3 : ℝ) * capΘ o = capΘ o by ring,
      bfPos_theta o 1 (Or.inl rfl)]
    unfold step6BotMap; rw [hpos]; push_cast
    ext i; fin_cases i
    · change phiX (1 * capX o) = if o then 3 else 1
      rw [one_mul]; cases o <;> simp [phiX_capX_false, phiX_capX_true]
    · simp
    · simp

private lemma bf_sin_cos_bounds (o : Bool) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (capΘ o)) :
    0 ≤ Real.sin φ ∧ Real.sin φ ≤ Real.sin (capΘ o) ∧
    capCz o ≤ Real.cos φ ∧ Real.cos φ ≤ 1 := by
  have hθ0 := capΘ_pos o; have hθ1 := capΘ_lt_pi_half o
  have hcz : capCz o = Real.cos (capΘ o) :=
    (Real.cos_arccos (by linarith [capCz_pos o]) (by linarith [capCz_lt_one o])).symm
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, Real.pi_pos]),
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩
      ⟨by linarith [Real.pi_pos], hθ1.le⟩ hφ.2,
    hcz ▸ Real.strictAntiOn_cos.antitoneOn ⟨hφ.1, by linarith [hφ.2, Real.pi_pos]⟩
      ⟨hθ0.le, by linarith [Real.pi_pos]⟩ hφ.2,
    Real.cos_le_one φ⟩

private lemma bf_y0_bounds (o : Bool) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (capΘ o)) :
    let y0 := capSgnPy o * capQ o * (capCz o - Real.cos φ)
    (o = false → 0 ≤ y0 ∧ y0 ≤ -capY false) ∧
    (o = true → -capY true ≤ y0 ∧ y0 ≤ 0) := by
  have hsc := bf_sin_cos_bounds o hφ
  cases o
  · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    change 0 ≤ (-1) * capQ false * (capCz false - Real.cos φ) ∧
      (-1) * capQ false * (capCz false - Real.cos φ) ≤ -capY false
    have hy : -capY false = capQ false * (1 - capCz false) := by unfold capY capSgnPy; simp
    rw [hy]; constructor <;> nlinarith [capQ_pos false]
  · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    change -capY true ≤ 1 * capQ true * (capCz true - Real.cos φ) ∧
      1 * capQ true * (capCz true - Real.cos φ) ≤ 0
    have hy : capY true = capQ true * (1 - capCz true) := by unfold capY capSgnPy; simp
    rw [hy]; constructor <;> nlinarith [capQ_pos true]

private lemma preBody_bf_pos_eq (o : Bool) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (capΘ o)) :
    let y0 := capSgnPy o * capQ o * (capCz o - Real.cos φ)
    let d := capQ o * (Real.sin (capΘ o) - Real.sin φ)
    preBodyMap 0 (reflectY (bfPos o 1 φ)) =
      mkPt (capX o) (-y0) (-d - (11 : ℝ) / 25 * y0) := by
  have hsc := bf_sin_cos_bounds o hφ
  have hd_nn : 0 ≤ capQ o * (Real.sin (capΘ o) - Real.sin φ) := mul_nonneg (capQ_pos o).le (by linarith)
  have hx0 : (1 : ℝ) / 2 < capX o := by cases o <;> linarith [capX_in_gt_two, capX_out_gt_four]
  have hpz0 : paramZ 0 = 0 := by unfold paramZ; simp
  have hθ : -min (paramZ 0 + z2Off) (max 0 (-capQ o * (Real.sin (capΘ o) - Real.sin φ))) * cAlpha = 0 := by
    rw [hpz0, zero_add, max_eq_left (by linarith), min_eq_right z2Off_pos.le]; ring
  have hrot : rotUnwind 0 (reflectY (bfPos o 1 φ)) =
      mkPt (capX o) (-(capSgnPy o * capQ o * (capCz o - Real.cos φ))) (-capQ o * (Real.sin (capΘ o) - Real.sin φ)) := by
    ext i; fin_cases i
    · change Real.cos (-min (paramZ 0 + z2Off) (max 0 (-capQ o * (Real.sin (capΘ o) - Real.sin φ))) * cAlpha) * capX o -
          Real.sin (-min (paramZ 0 + z2Off) (max 0 (-capQ o * (Real.sin (capΘ o) - Real.sin φ))) * cAlpha) *
            (-(capSgnPy o * capQ o * (capCz o - Real.cos φ))) = capX o
      rw [hθ, Real.cos_zero, Real.sin_zero]; ring
    · change Real.sin (-min (paramZ 0 + z2Off) (max 0 (-capQ o * (Real.sin (capΘ o) - Real.sin φ))) * cAlpha) * capX o +
          Real.cos (-min (paramZ 0 + z2Off) (max 0 (-capQ o * (Real.sin (capΘ o) - Real.sin φ))) * cAlpha) *
            (-(capSgnPy o * capQ o * (capCz o - Real.cos φ))) = -(capSgnPy o * capQ o * (capCz o - Real.cos φ))
      rw [hθ, Real.cos_zero, Real.sin_zero]; ring
    · rfl
  unfold preBodyMap; rw [hrot]
  have hsh : shiftZ2 (mkPt (capX o) (-(capSgnPy o * capQ o * (capCz o - Real.cos φ))) (-capQ o * (Real.sin (capΘ o) - Real.sin φ))) =
      mkPt (capX o) (-(capSgnPy o * capQ o * (capCz o - Real.cos φ))) (-capQ o * (Real.sin (capΘ o) - Real.sin φ)) := by
    ext i; fin_cases i <;> [rfl; rfl; skip]
    change -capQ o * (Real.sin (capΘ o) - Real.sin φ) - min 1 (max 0 (-2 * capX o)) * z2Off =
      -capQ o * (Real.sin (capΘ o) - Real.sin φ)
    rw [max_eq_left (by linarith), min_eq_right zero_le_one]; ring
  rw [hsh]
  ext i; fin_cases i
  · rfl
  · rfl
  · change -capQ o * (Real.sin (capΘ o) - Real.sin φ) +
        (11 : ℝ) / 25 * min 1 (max (-1) (2 * capX o)) * (-(capSgnPy o * capQ o * (capCz o - Real.cos φ))) =
        -(capQ o * (Real.sin (capΘ o) - Real.sin φ)) - (11 : ℝ) / 25 * (capSgnPy o * capQ o * (capCz o - Real.cos φ))
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring

private lemma preBody_bf_neg_eq (o : Bool) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (capΘ o)) :
    let y0 := capSgnPy o * capQ o * (capCz o - Real.cos φ)
    let d := capQ o * (Real.sin (capΘ o) - Real.sin φ)
    let α := capDelta - min z2Off (max 0 (-d + z2Off)) * cAlpha
    preBodyMap 0 (reflectY (bfPos o (-1) φ)) =
      mkPt (-(capX o * Real.cos α + y0 * Real.sin α))
           (-(capX o * Real.sin α - y0 * Real.cos α))
           (-d + (11 : ℝ) / 25 * (capX o * Real.sin α - y0 * Real.cos α)) ∧
    0 ≤ α ∧ α ≤ capDelta ∧
    (98 : ℝ) / 100 < Real.cos α ∧ 0 ≤ Real.sin α ∧ Real.sin α < 20 / 100 ∧
    -5 < -(capX o * Real.cos α + y0 * Real.sin α) ∧
    -(capX o * Real.cos α + y0 * Real.sin α) < -2 := by
  have hb := bot_cap_bounds; have hsc := bf_sin_cos_bounds o hφ; have hyb := bf_y0_bounds o hφ
  set y0 := capSgnPy o * capQ o * (capCz o - Real.cos φ)
  set d := capQ o * (Real.sin (capΘ o) - Real.sin φ)
  set α := capDelta - min z2Off (max 0 (-d + z2Off)) * cAlpha
  have hd_nn : 0 ≤ d := mul_nonneg (capQ_pos o).le (by linarith)
  have hpz0 : paramZ 0 = 0 := by unfold paramZ; simp
  have hα_bd : 0 ≤ α ∧ α ≤ capDelta := by
    dsimp [α]
    rcases le_total 0 (-d + z2Off) with hnn | hnp
    · rw [max_eq_right hnn, min_eq_right (by linarith), ← z2Off_mul_cAlpha]
      exact ⟨by nlinarith [hbAlp_bd.1], by nlinarith [hbAlp_bd.1]⟩
    · rw [max_eq_left hnp, min_eq_right z2Off_pos.le, zero_mul, sub_zero]
      exact ⟨by rw [← z2Off_mul_cAlpha]; exact mul_nonneg z2Off_pos.le hbAlp_bd.1.le, le_rfl⟩
  have hΔ_lt : capDelta < Real.pi / 2 := by
    have hz1 := hbZ2_bd.2
    have hca1 := hbAlp_bd.1
    have hca2 := hbAlp_bd.2
    rw [← z2Off_mul_cAlpha]
    nlinarith only [z2Off_pos, hz1, hca1, hca2, Real.pi_gt_three]
  have hcos_gt : (98 : ℝ) / 100 < Real.cos α :=
    hbDel_bd.1.trans_le
      (Real.strictAntiOn_cos.antitoneOn ⟨hα_bd.1, by linarith [Real.pi_pos]⟩
        ⟨hα_bd.1.trans hα_bd.2, by linarith [Real.pi_pos]⟩ hα_bd.2)
  have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα_bd.1 (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin α < 20 / 100 :=
    (Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], hΔ_lt.le⟩ hα_bd.2).trans_lt hbDel_bd.2
  have hx1_bd : -5 < -(capX o * Real.cos α + y0 * Real.sin α) ∧
      -(capX o * Real.cos α + y0 * Real.sin α) < -2 := by
    have hcos_le := Real.cos_le_one α
    cases o
    · have hy := hyb.1 rfl
      have hX1 := hbXf_bd.1; have hX2 := hbXf_bd.2; have hY1 := hbYf_bd.1
      have hy0_nn : 0 ≤ y0 := hy.1
      have hy0_le : y0 ≤ -capY false := hy.2
      exact ⟨by nlinarith only [hX1, hX2, hY1, hy0_nn, hy0_le, hcos_le, hcos_gt, hsin_nn, hsin_lt],
             by nlinarith only [hX1, hy0_nn, hcos_gt, hsin_nn]⟩
    · have hy := hyb.2 rfl
      have hX1 := hbXt_bd.1; have hX2 := hbXt_bd.2; have hY2 := hbYt_bd.2
      have hy0_ge : -capY true ≤ y0 := hy.1
      have hy0_np : y0 ≤ 0 := hy.2
      exact ⟨by nlinarith only [hX1, hX2, hy0_np, hcos_le, hcos_gt, hsin_nn],
             by nlinarith only [hX1, hY2, hy0_ge, hy0_np, hcos_gt, hsin_nn, hsin_lt]⟩
  have hrot : rotUnwind 0 (reflectY (bfPos o (-1) φ)) =
      mkPt (-(capX o * Real.cos α + y0 * Real.sin α)) (-(capX o * Real.sin α - y0 * Real.cos α)) (-d + z2Off) := by
    have hθ : -min (paramZ 0 + z2Off) (max 0 (-d + z2Off)) * cAlpha = α - capDelta := by
      rw [hpz0, zero_add]; dsimp [α]; ring
    have hx2 : (reflectY (bfPos o (-1) φ)) 0 = -(capX o * Real.cos capDelta + y0 * Real.sin capDelta) := by
      simp [reflectY, bfPos, bfPos1, screwPi, y0, capDelta]
    have hy2 : (reflectY (bfPos o (-1) φ)) 1 = -(capX o * Real.sin capDelta - y0 * Real.cos capDelta) := by
      simp [reflectY, bfPos, bfPos1, screwPi, y0, capDelta]
    have hz2 : (reflectY (bfPos o (-1) φ)) 2 = -d + z2Off := by
      simp [reflectY, bfPos, bfPos1, screwPi, d]
    ext i; fin_cases i
    · change Real.cos (-min (paramZ 0 + z2Off) (max 0 ((reflectY (bfPos o (-1) φ)) 2)) * cAlpha) * (reflectY (bfPos o (-1) φ)) 0 -
          Real.sin (-min (paramZ 0 + z2Off) (max 0 ((reflectY (bfPos o (-1) φ)) 2)) * cAlpha) * (reflectY (bfPos o (-1) φ)) 1 =
          -(capX o * Real.cos α + y0 * Real.sin α)
      rw [hz2, hθ, hx2, hy2, Real.cos_sub α capDelta, Real.sin_sub α capDelta]
      linear_combination -(capX o * Real.cos α + y0 * Real.sin α) * Real.cos_sq_add_sin_sq capDelta
    · change Real.sin (-min (paramZ 0 + z2Off) (max 0 ((reflectY (bfPos o (-1) φ)) 2)) * cAlpha) * (reflectY (bfPos o (-1) φ)) 0 +
          Real.cos (-min (paramZ 0 + z2Off) (max 0 ((reflectY (bfPos o (-1) φ)) 2)) * cAlpha) * (reflectY (bfPos o (-1) φ)) 1 =
          -(capX o * Real.sin α - y0 * Real.cos α)
      rw [hz2, hθ, hx2, hy2, Real.cos_sub α capDelta, Real.sin_sub α capDelta]
      linear_combination -(capX o * Real.sin α - y0 * Real.cos α) * Real.cos_sq_add_sin_sq capDelta
    · exact hz2
  refine ⟨?_, hα_bd.1, hα_bd.2, hcos_gt, hsin_nn, hsin_lt, hx1_bd.1, hx1_bd.2⟩
  unfold preBodyMap; rw [hrot]
  have hsh : shiftZ2 (mkPt (-(capX o * Real.cos α + y0 * Real.sin α)) (-(capX o * Real.sin α - y0 * Real.cos α)) (-d + z2Off)) =
      mkPt (-(capX o * Real.cos α + y0 * Real.sin α)) (-(capX o * Real.sin α - y0 * Real.cos α)) (-d) := by
    ext i; fin_cases i <;> [rfl; rfl; skip]
    change -d + z2Off - min 1 (max 0 (-2 * -(capX o * Real.cos α + y0 * Real.sin α))) * z2Off = -d
    rw [max_eq_right (by linarith [hx1_bd.2]), min_eq_left (by linarith [hx1_bd.2])]; ring
  rw [hsh]
  ext i; fin_cases i
  · rfl
  · rfl
  · change -d + (11 : ℝ) / 25 * min 1 (max (-1) (2 * -(capX o * Real.cos α + y0 * Real.sin α))) *
        (-(capX o * Real.sin α - y0 * Real.cos α)) =
        -d + (11 : ℝ) / 25 * (capX o * Real.sin α - y0 * Real.cos α)
    rw [max_eq_left (by linarith [hx1_bd.2]), min_eq_right (by norm_num)]; ring

private lemma preBody_br_eq (o : Bool) {r : ℝ} (hr : r ∈ Set.Icc 0 z2Off) :
    preBodyMap 0 (reflectY (brPos o r)) =
      mkPt (capX2Bot o) (-capY2Bot o) (-capZ o - r + (11 : ℝ) / 25 * capY2Bot o) := by
  have hpz0 : paramZ 0 = 0 := by unfold paramZ; simp
  have hz_np : -capZ o + z2Off - r ≤ 0 := by
    cases o <;> linarith [hbZf_bd.1, hbZt_bd.1, hbZ2_bd.2, hr.1]
  have hx_lt : capX2Bot o < -2 := by
    cases o <;> linarith [hbX2f_bd.2, hbX2t_bd.2]
  have hθ : -min (paramZ 0 + z2Off) (max 0 (-capZ o + z2Off - r)) * cAlpha = 0 := by
    rw [hpz0, zero_add, max_eq_left hz_np, min_eq_right z2Off_pos.le]; ring
  have hrot : rotUnwind 0 (reflectY (brPos o r)) = mkPt (capX2Bot o) (-capY2Bot o) (-capZ o + z2Off - r) := by
    ext i; fin_cases i
    · change Real.cos (-min (paramZ 0 + z2Off) (max 0 (-capZ o + z2Off - r)) * cAlpha) * capX2Bot o -
          Real.sin (-min (paramZ 0 + z2Off) (max 0 (-capZ o + z2Off - r)) * cAlpha) * (-capY2Bot o) = capX2Bot o
      rw [hθ, Real.cos_zero, Real.sin_zero]; ring
    · change Real.sin (-min (paramZ 0 + z2Off) (max 0 (-capZ o + z2Off - r)) * cAlpha) * capX2Bot o +
          Real.cos (-min (paramZ 0 + z2Off) (max 0 (-capZ o + z2Off - r)) * cAlpha) * (-capY2Bot o) = -capY2Bot o
      rw [hθ, Real.cos_zero, Real.sin_zero]; ring
    · rfl
  unfold preBodyMap; rw [hrot]
  have hsh : shiftZ2 (mkPt (capX2Bot o) (-capY2Bot o) (-capZ o + z2Off - r)) =
      mkPt (capX2Bot o) (-capY2Bot o) (-capZ o - r) := by
    ext i; fin_cases i <;> [rfl; rfl; skip]
    change -capZ o + z2Off - r - min 1 (max 0 (-2 * capX2Bot o)) * z2Off = -capZ o - r
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring
  rw [hsh]
  ext i; fin_cases i
  · rfl
  · rfl
  · change -capZ o - r + (11 : ℝ) / 25 * min 1 (max (-1) (2 * capX2Bot o)) * (-capY2Bot o) =
        -capZ o - r + (11 : ℝ) / 25 * capY2Bot o
    rw [max_eq_left (by linarith), min_eq_right (by norm_num)]; ring

private lemma preBody_bs_eq (o : Bool) {α : ℝ} (hα : α ∈ Set.Icc 0 Real.pi) :
    let x1 := (capX2Bot o + capX o) / 2 + Real.cos α * ((capX2Bot o - capX o) / 2)
    let y1 := -((capY2Bot o + (-capY o)) / 2 + Real.cos α * ((capY2Bot o - (-capY o)) / 2))
    let z0 := -capZ o - capD o * Real.sin α
    preBodyMap 0 (reflectY (bsPos o α)) =
      mkPt x1 y1 (z0 - min 1 (max 0 (-2 * x1)) * z2Off + (11 : ℝ) / 25 * min 1 (max (-1) (2 * x1)) * y1) := by
  have hpz0 : paramZ 0 = 0 := by unfold paramZ; simp
  have hsn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2
  have hz_np : -capZ o - capD o * Real.sin α ≤ 0 := by
    have hD := capD_pos o
    cases o <;> nlinarith [hbZf_bd.1, hbZt_bd.1, hD]
  have hθ : -min (paramZ 0 + z2Off) (max 0 (-capZ o - capD o * Real.sin α)) * cAlpha = 0 := by
    rw [hpz0, zero_add, max_eq_left hz_np, min_eq_right z2Off_pos.le]; ring
  have hrot : rotUnwind 0 (reflectY (bsPos o α)) = reflectY (bsPos o α) := by
    ext i; fin_cases i
    · change Real.cos (-min (paramZ 0 + z2Off) (max 0 (-capZ o - capD o * Real.sin α)) * cAlpha) * (bsPos o α 0) -
          Real.sin (-min (paramZ 0 + z2Off) (max 0 (-capZ o - capD o * Real.sin α)) * cAlpha) * (-(bsPos o α 1)) = bsPos o α 0
      rw [hθ, Real.cos_zero, Real.sin_zero]; ring
    · change Real.sin (-min (paramZ 0 + z2Off) (max 0 (-capZ o - capD o * Real.sin α)) * cAlpha) * (bsPos o α 0) +
          Real.cos (-min (paramZ 0 + z2Off) (max 0 (-capZ o - capD o * Real.sin α)) * cAlpha) * (-(bsPos o α 1)) = -(bsPos o α 1)
      rw [hθ, Real.cos_zero, Real.sin_zero]; ring
    · rfl
  unfold preBodyMap; rw [hrot]; rfl

private lemma bs_coords_bounds (o : Bool) {α : ℝ} (hα : α ∈ Set.Icc 0 Real.pi) :
    let q := preBodyMap 0 (reflectY (bsPos o α))
    (o = false → |q 0| < 29 / 10 ∧ |q 1| < 1 ∧ q 2 < 0 ∧ -(13 : ℝ) / 2 < q 2) ∧
    (o = true → |q 0| < 48 / 10 ∧ |q 1| < 56 / 10 ∧ q 2 < -8 ∧ -22 < q 2) := by
  have heq := preBody_bs_eq o hα
  have hc1 := Real.neg_one_le_cos α; have hc2 := Real.cos_le_one α
  have hs0 : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2
  have hs1 : Real.sin α ≤ 1 := Real.sin_le_one α
  have hsh : ∀ x : ℝ, 0 ≤ min (1 : ℝ) (max 0 (-2 * x)) * z2Off ∧ min (1 : ℝ) (max 0 (-2 * x)) * z2Off ≤ z2Off := fun x =>
    ⟨mul_nonneg (le_min zero_le_one (le_max_left _ _)) z2Off_pos.le, mul_le_of_le_one_left z2Off_pos.le (min_le_left _ _)⟩
  have hcl : ∀ x : ℝ, |min (1 : ℝ) (max (-1) (2 * x))| ≤ 1 := fun x =>
    abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  have hconv : ∀ a b : ℝ, min a b ≤ (a + b) / 2 + Real.cos α * ((a - b) / 2) ∧
      (a + b) / 2 + Real.cos α * ((a - b) / 2) ≤ max a b := fun a b => by
    rw [show (a + b) / 2 + Real.cos α * ((a - b) / 2) = ((1 + Real.cos α) / 2) * a + ((1 - Real.cos α) / 2) * b by ring]
    exact ⟨by nlinarith [min_le_left a b, min_le_right a b], by nlinarith [le_max_left a b, le_max_right a b]⟩
  cases o
  · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    rw [heq]; dsimp only
    set x1 := (capX2Bot false + capX false) / 2 + Real.cos α * ((capX2Bot false - capX false) / 2)
    set y1 := -((capY2Bot false + -capY false) / 2 + Real.cos α * ((capY2Bot false - -capY false) / 2))
    have hx := hconv (capX2Bot false) (capX false)
    have hy := hconv (capY2Bot false) (-capY false)
    have hx_bd : |x1| < 29 / 10 := abs_lt.mpr
      ⟨lt_of_lt_of_le (lt_min (by linarith only [hbX2f_bd.1]) (by linarith [hbXf_bd.1])) hx.1,
       hx.2.trans_lt (max_lt (by linarith only [hbX2f_bd.2]) (by linarith [hbXf_bd.2]))⟩
    have hy_bd : |y1| < 1 := by
      rw [abs_neg, abs_lt]
      exact ⟨lt_of_lt_of_le (lt_min (by linarith [hbY2f_bd.1]) (by linarith [hbYf_bd.2])) hy.1,
        hy.2.trans_lt (max_lt (by linarith [hbY2f_bd.2]) (by linarith [hbYf_bd.1]))⟩
    have hph : |min (1 : ℝ) (max (-1) (2 * x1)) * y1| < 1 := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hcl x1)).trans_lt hy_bd
    have hshb := hsh x1
    have hph_lo := (abs_lt.mp hph).1
    have hph_hi := (abs_lt.mp hph).2
    have hmul_eq : (11 : ℝ) / 25 * min (1 : ℝ) (max (-1) (2 * x1)) * y1 = (11 : ℝ) / 25 * (min (1 : ℝ) (max (-1) (2 * x1)) * y1) := by ring
    have hz_lo := hbZf_bd.1; have hz_hi := hbZf_bd.2
    have hz2_hi := hbZ2_bd.2
    have hd_lo := hbDf_bd.1; have hd_hi := hbDf_bd.2
    exact ⟨hx_bd, hy_bd,
      by change -capZ false - capD false * Real.sin α - min 1 (max 0 (-2 * x1)) * z2Off + (11 : ℝ) / 25 * min 1 (max (-1) (2 * x1)) * y1 < 0
         rw [hmul_eq]; nlinarith only [hph_hi, hz_lo, hd_lo, hshb.1, hs0],
      by change -(13 : ℝ) / 2 < -capZ false - capD false * Real.sin α - min 1 (max 0 (-2 * x1)) * z2Off + (11 : ℝ) / 25 * min 1 (max (-1) (2 * x1)) * y1
         rw [hmul_eq]; nlinarith only [hph_lo, hz_hi, hz2_hi, hd_lo, hd_hi, hshb.2, hs0, hs1]⟩
  · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    rw [heq]; dsimp only
    set x1 := (capX2Bot true + capX true) / 2 + Real.cos α * ((capX2Bot true - capX true) / 2)
    set y1 := -((capY2Bot true + -capY true) / 2 + Real.cos α * ((capY2Bot true - -capY true) / 2))
    have hx := hconv (capX2Bot true) (capX true)
    have hy := hconv (capY2Bot true) (-capY true)
    have hx_bd : |x1| < 48 / 10 := abs_lt.mpr
      ⟨lt_of_lt_of_le (lt_min (by linarith [hbX2t_bd.1]) (by linarith [hbXt_bd.1])) hx.1,
       hx.2.trans_lt (max_lt (by linarith only [hbX2t_bd.2]) (by linarith [hbXt_bd.2]))⟩
    have hy_bd : |y1| < 56 / 10 := by
      rw [abs_neg, abs_lt]
      exact ⟨lt_of_lt_of_le (lt_min (by linarith [hbY2t_bd.1]) (by linarith [hbYt_bd.2])) hy.1,
        hy.2.trans_lt (max_lt (by linarith [hbY2t_bd.2]) (by linarith [hbYt_bd.1]))⟩
    have hph : |min (1 : ℝ) (max (-1) (2 * x1)) * y1| < 56 / 10 := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hcl x1)).trans_lt hy_bd
    have hshb := hsh x1
    have hph_lo := (abs_lt.mp hph).1
    have hph_hi := (abs_lt.mp hph).2
    have hmul_eq : (11 : ℝ) / 25 * min (1 : ℝ) (max (-1) (2 * x1)) * y1 = (11 : ℝ) / 25 * (min (1 : ℝ) (max (-1) (2 * x1)) * y1) := by ring
    have hz_lo := hbZt_bd.1; have hz_hi := hbZt_bd.2
    have hz2_hi := hbZ2_bd.2
    have hd_lo := hbDt_bd.1; have hd_hi := hbDt_bd.2
    exact ⟨hx_bd, hy_bd,
      by change -capZ true - capD true * Real.sin α - min 1 (max 0 (-2 * x1)) * z2Off + (11 : ℝ) / 25 * min 1 (max (-1) (2 * x1)) * y1 < -8
         rw [hmul_eq]; nlinarith only [hph_hi, hz_lo, hd_lo, hshb.1, hs0],
      by change -22 < -capZ true - capD true * Real.sin α - min 1 (max 0 (-2 * x1)) * z2Off + (11 : ℝ) / 25 * min 1 (max (-1) (2 * x1)) * y1
         rw [hmul_eq]; nlinarith only [hph_lo, hz_hi, hz2_hi, hd_lo, hd_hi, hshb.2, hs0, hs1]⟩

lemma botPreCurve_bounds (o : Bool) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 4) :
    |botPreCurve o s 0| < 4 ∧ botPreCurve o s 1 ≤ -1 ∧
    -25 < botPreCurve o s 1 ∧ |botPreCurve o s 2| < 50 ∧
    (o = false → |botPreCurve o s 0| < 3 / 2 ∧ -(15 : ℝ) / 2 < botPreCurve o s 1) ∧
    (o = true → (s ≤ 2 ∨ 3 ≤ s → 3 / 2 < |botPreCurve o s 0|) ∧
                (2 < s → s < 3 → botPreCurve o s 1 < -9)) := by
  have hcrad_gt : (1 : ℝ) < cRad := by unfold cRad; linarith [hbXf_bd.2, hbXt_bd.1]
  have hle0 : botPreCurve o s 1 ≤ -1 := by
    have hz0 := (capsPre_z_bounds 0).2
    have hmem : botPreCurve o s ∈ if o then preFanBotOutSet else preFanBotInSet :=
      botPreCurve_image o ▸ ⟨s, hs, rfl⟩
    cases o
    · rcases hmem with ⟨p, hp, heq⟩; rw [← heq]; change preBodyMap 0 (reflectY p) 2 - 1 ≤ -1; linarith [hz0 p (Or.inl hp)]
    · rcases hmem with ⟨p, hp, heq⟩; rw [← heq]; change preBodyMap 0 (reflectY p) 2 - 1 ≤ -1; linarith [hz0 p (Or.inr hp)]
  have hphi_in_lt : ∀ x : ℝ, |x| < 3 → |phiX x| < 3 / 2 := fun x hx => by
    have h3 : phiX 3 < 3 / 2 := by
      unfold phiX phiXPos
      simp only [show (0 : ℝ) ≤ 3 by norm_num, show ¬ (3 : ℝ) ≤ capX false by linarith [hbXf_bd.2],
        show (3 : ℝ) ≤ capX true by linarith [hbXt_bd.1], ↓reduceIte]
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, add_lt_add_iff_left, div_lt_div_iff₀ (by linarith [hbXf_bd.2, hbXt_bd.1]) (by norm_num)]
      linarith [hbXf_bd.1, hbXt_bd.1]
    rw [abs_lt]; rcases abs_lt.mp hx with ⟨hlo, hhi⟩
    exact ⟨by have := strictMono_phiX (show (-3 : ℝ) < x by linarith); rw [phiX_neg] at this; linarith,
           (strictMono_phiX hhi).trans h3⟩
  have hphi_out_gt : ∀ x : ℝ, 7 / 2 < |x| → 3 / 2 < |phiX x| := fun x hx => by
    have h72 : (3 : ℝ) / 2 < phiX (7 / 2) := by
      unfold phiX phiXPos
      simp only [show (0 : ℝ) ≤ 7 / 2 by norm_num, show ¬ (7 : ℝ) / 2 ≤ capX false by linarith [hbXf_bd.2],
        show (7 : ℝ) / 2 ≤ capX true by linarith [hbXt_bd.1], ↓reduceIte]
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, add_lt_add_iff_left, div_lt_div_iff₀ (by norm_num) (by linarith [hbXf_bd.2, hbXt_bd.1])]
      linarith [hbXf_bd.2, hbXt_bd.2]
    rcases lt_or_gt_of_ne (show x ≠ 0 by intro h0; rw [h0, abs_zero] at hx; linarith) with hn | hp
    · rw [abs_of_neg hn] at hx
      have hlt := strictMono_phiX (show x < -(7 / 2) by linarith)
      rw [phiX_neg] at hlt
      rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos hp] at hx
      have hgt := strictMono_phiX hx
      rw [abs_of_pos (by linarith)]; linarith
  have hz_div : ∀ y : ℝ, |y| < 40 → |-y / cRad| < 50 := fun y hy => by
    rw [abs_div, abs_neg, abs_of_pos cRad_pos, div_lt_iff₀ cRad_pos]; linarith
  unfold botPreCurve at hle0 ⊢
  by_cases h1 : s ≤ 1
  · simp only [h1, ↓reduceIte] at hle0 ⊢
    set φ := (1 - s) * capΘ o
    have hφ : φ ∈ Set.Icc 0 (capΘ o) := ⟨by nlinarith [h1, capΘ_pos o], by nlinarith [hs.1, capΘ_pos o]⟩
    have hp := preBody_bf_neg_eq o hφ; have hsc := bf_sin_cos_bounds o hφ; have hyb := bf_y0_bounds o hφ
    set y0 := capSgnPy o * capQ o * (capCz o - Real.cos φ)
    set d := capQ o * (Real.sin (capΘ o) - Real.sin φ)
    set α := capDelta - min z2Off (max 0 (-d + z2Off)) * cAlpha
    unfold step6BotMap; rw [hp.1]
    dsimp only; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    have hx4 : |phiX (-(capX o * Real.cos α + y0 * Real.sin α))| < 4 :=
      phiX_abs_lt_of_abs (abs_lt.mpr ⟨hp.2.2.2.2.2.2.1, by linarith [hp.2.2.2.2.2.2.2]⟩)
    have hd_le : d ≤ capZ o := by rw [capZ_eq_mul_sin]; nlinarith [capQ_pos o, hsc.1]
    refine ⟨hx4, by simpa [step6BotMap, hp.1] using hle0, ?_, ?_, ?_, ?_⟩
    · have hcos1 := Real.cos_le_one α
      have hcos_gt := hp.2.2.2.1; have hsin_nn := hp.2.2.2.2.1; have hsin_lt := hp.2.2.2.2.2.1
      cases o
      · have hy := hyb.1 rfl; change -25 < -d + 11 / 25 * (capX false * Real.sin α - y0 * Real.cos α) - 1
        nlinarith only [hd_le, hbZf_bd.2, hbXf_bd.1, hbYf_bd.1, hy.1, hy.2, hcos_gt, hcos1, hsin_nn]
      · have hy := hyb.2 rfl; change -25 < -d + 11 / 25 * (capX true * Real.sin α - y0 * Real.cos α) - 1
        nlinarith only [hd_le, hbZt_bd.2, hbXt_bd.1, hy.2, hcos_gt, hsin_nn]
    · apply hz_div
      have hcos1 := Real.cos_le_one α
      have hcos_gt := hp.2.2.2.1; have hsin_nn := hp.2.2.2.2.1; have hsin_lt := hp.2.2.2.2.2.1
      cases o
      · have hy := hyb.1 rfl; rw [abs_neg, abs_lt]
        exact ⟨by nlinarith only [hbXf_bd.1, hbYf_bd.1, hy.1, hy.2, hcos_gt, hcos1, hsin_nn],
               by nlinarith only [hbXf_bd.2, hy.1, hcos_gt, hsin_nn, hsin_lt]⟩
      · have hy := hyb.2 rfl; rw [abs_neg, abs_lt]
        exact ⟨by nlinarith only [hbXt_bd.1, hy.2, hcos_gt, hsin_nn],
               by nlinarith only [hbXt_bd.2, hbYt_bd.2, hy.1, hy.2, hcos_gt, hcos1, hsin_nn, hsin_lt]⟩
    · intro ho; subst ho; have hy := hyb.1 rfl
      have hcos1 := Real.cos_le_one α
      have hcos_gt := hp.2.2.2.1; have hsin_nn := hp.2.2.2.2.1; have hsin_lt := hp.2.2.2.2.2.1
      refine ⟨hphi_in_lt _ (abs_lt.mpr ⟨by nlinarith only [hbXf_bd.2, hbYf_bd.1, hy.1, hy.2, hcos_gt, hcos1, hsin_nn, hsin_lt], by linarith only [hp.2.2.2.2.2.2.2]⟩),
              by change -(15 : ℝ) / 2 < -d + 11 / 25 * (capX false * Real.sin α - y0 * Real.cos α) - 1
                 nlinarith only [hd_le, hbZf_bd.2, hbXf_bd.1, hbYf_bd.1, hy.1, hy.2, hcos_gt, hcos1, hsin_nn]⟩
    · intro ho; subst ho; have hy := hyb.2 rfl
      have hcos_gt := hp.2.2.2.1; have hsin_nn := hp.2.2.2.2.1; have hsin_lt := hp.2.2.2.2.2.1
      refine ⟨fun _ => hphi_out_gt _ (by rw [abs_of_neg (by linarith only [hp.2.2.2.2.2.2.2])]; nlinarith only [hbXt_bd.1, hbYt_bd.2, hy.1, hy.2, hcos_gt, hsin_nn, hsin_lt]),
              fun h2 _ => by linarith⟩
  · by_cases h2 : s ≤ 2
    · simp only [h1, h2, ↓reduceIte] at hle0 ⊢
      have hr : (s - 1) * z2Off ∈ Set.Icc 0 z2Off := ⟨by nlinarith only [h1, z2Off_pos], by nlinarith only [h2, z2Off_pos]⟩
      have hp := preBody_br_eq o hr
      unfold step6BotMap; rw [hp]
      dsimp only; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      have hx_abs : |capX2Bot o| < 5 := by
        cases o <;> rw [abs_lt] <;> constructor <;> linarith only [hbX2f_bd.1, hbX2f_bd.2, hbX2t_bd.1, hbX2t_bd.2]
      refine ⟨phiX_abs_lt_of_abs hx_abs, by simpa [step6BotMap, hp] using hle0, ?_, ?_, ?_, ?_⟩
      · cases o <;> change -25 < -capZ _ - (s - 1) * z2Off + 11 / 25 * capY2Bot _ - 1 <;>
          linarith only [hr.2, hbZf_bd.2, hbZt_bd.2, hbZ2_bd.2, hbY2f_bd.1, hbY2t_bd.1]
      · apply hz_div; cases o <;> rw [abs_neg, abs_lt] <;> constructor <;>
          linarith [hbY2f_bd.1, hbY2f_bd.2, hbY2t_bd.1, hbY2t_bd.2]
      · intro ho; subst ho
        refine ⟨hphi_in_lt _ (abs_lt.mpr ⟨by linarith only [hbX2f_bd.1], by linarith only [hbX2f_bd.2]⟩),
                by change -(15 : ℝ) / 2 < -capZ false - (s - 1) * z2Off + 11 / 25 * capY2Bot false - 1
                   linarith only [hr.2, hbZf_bd.2, hbZ2_bd.2, hbY2f_bd.1]⟩
      · intro ho; subst ho
        refine ⟨fun _ => hphi_out_gt _ (by rw [abs_of_neg (by linarith only [hbX2t_bd.2])]; linarith only [hbX2t_bd.2]),
                fun h2' _ => by linarith⟩
    · by_cases h3 : s ≤ 3
      · simp only [h1, h2, h3, ↓reduceIte] at hle0 ⊢
        have hα : (s - 2) * Real.pi ∈ Set.Icc 0 Real.pi :=
          ⟨by nlinarith [not_le.mp h2, Real.pi_pos], by nlinarith [h3, Real.pi_pos]⟩
        have hbd := bs_coords_bounds o hα
        unfold step6BotMap
        refine ⟨?_, by simpa [step6BotMap] using hle0, ?_, ?_, ?_, ?_⟩
        · cases o
          · exact phiX_abs_lt_of_abs (by linarith [(hbd.1 rfl).1])
          · exact phiX_abs_lt_of_abs (by linarith [(hbd.2 rfl).1])
        · cases o <;> change -25 < preBodyMap 0 (reflectY (bsPos _ _)) 2 - 1
          · linarith [(hbd.1 rfl).2.2.2]
          · linarith [(hbd.2 rfl).2.2.2]
        · apply hz_div; cases o <;> [linarith [(hbd.1 rfl).2.1]; linarith [(hbd.2 rfl).2.1]]
        · intro ho; subst ho; have h := hbd.1 rfl
          exact ⟨hphi_in_lt _ (by linarith [h.1]), by change -(15 : ℝ) / 2 < preBodyMap 0 (reflectY (bsPos false _)) 2 - 1; linarith [h.2.2.2]⟩
        · intro ho; subst ho; have h := hbd.2 rfl
          refine ⟨fun hside => ?_, fun _ _ => by change preBodyMap 0 (reflectY (bsPos true _)) 2 - 1 < -9; linarith [h.2.2.1]⟩
          rcases hside with h2' | h3'
          · exact h2'.elim
          · have hs3 : s = 3 := le_antisymm h3 h3'; subst hs3
            rw [show (3 - 2 : ℝ) * Real.pi = Real.pi by ring, bsPos_pi]
            have hp := preBody_bf_pos_eq true ⟨le_rfl, (capΘ_pos true).le⟩
            rw [hp]; change 3 / 2 < |phiX (capX true)|; rw [phiX_capX_true]; norm_num
      · simp only [h1, h2, h3, ↓reduceIte] at hle0 ⊢
        set φ := (s - 3) * capΘ o
        have hφ : φ ∈ Set.Icc 0 (capΘ o) := ⟨by nlinarith [not_le.mp h3, capΘ_pos o], by nlinarith [hs.2, capΘ_pos o]⟩
        have hp := preBody_bf_pos_eq o hφ; have hsc := bf_sin_cos_bounds o hφ; have hyb := bf_y0_bounds o hφ
        set y0 := capSgnPy o * capQ o * (capCz o - Real.cos φ)
        set d := capQ o * (Real.sin (capΘ o) - Real.sin φ)
        have hd_le : d ≤ capZ o := by rw [capZ_eq_mul_sin]; nlinarith [capQ_pos o, hsc.1]
        unfold step6BotMap; rw [hp]
        dsimp only; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
        have hx_val : phiX (capX o) = if o then 3 else 1 := by cases o <;> simp [phiX_capX_false, phiX_capX_true]
        refine ⟨by rw [hx_val]; cases o <;> norm_num, by simpa [step6BotMap, hp] using hle0, ?_, ?_, ?_, ?_⟩
        · cases o
          · have hy := hyb.1 rfl; change -25 < -d - 11 / 25 * y0 - 1; linarith [hd_le, hbZf_bd.2, hbYf_bd.1]
          · have hy := hyb.2 rfl; change -25 < -d - 11 / 25 * y0 - 1; linarith [hd_le, hbZt_bd.2, hy.2]
        · apply hz_div; cases o
          · have hy := hyb.1 rfl; rw [abs_neg, abs_lt]; constructor <;> linarith [hy.1, hy.2, hbYf_bd.1]
          · have hy := hyb.2 rfl; rw [abs_neg, abs_lt]; constructor <;> linarith [hy.1, hy.2, hbYt_bd.2]
        · intro ho; subst ho; have hy := hyb.1 rfl
          refine ⟨by rw [phiX_capX_false]; norm_num,
                  by change -(15 : ℝ) / 2 < -d - 11 / 25 * y0 - 1; linarith [hd_le, hbZf_bd.2, hbYf_bd.1]⟩
        · intro ho; subst ho
          exact ⟨fun _ => by rw [phiX_capX_true]; norm_num, fun _ h3' => by linarith⟩

noncomputable def botTSrcCore (o : Bool) (s : ℝ) : ℝ :=
  let p := botPreCurve o s; p 0 / ((-p 1) * cScale (p 0))

lemma botTSrcCore_bdy (o : Bool) : botTSrcCore o 0 = -2 ∧ botTSrcCore o 4 = 2 := by
  have he := botPreCurve_ends o
  constructor
  · unfold botTSrcCore; rw [he.1]; cases o <;> simp [cScale] <;> norm_num
  · unfold botTSrcCore; rw [he.2]; cases o <;> simp [cScale] <;> norm_num

private lemma strictMonoOn_bf_neg_z1 (o : Bool) :
    StrictMonoOn (fun φ => (preBodyMap 0 (reflectY (bfPos o (-1) φ))) 2) (Set.Icc 0 (capΘ o)) := by
  have hθ0 := capΘ_pos o; have hθ1 := capΘ_lt_pi_half o; have hq := capQ_pos o
  have hsc0 : z2Off / capQ o < Real.sin (capΘ o) := by
    rw [div_lt_iff₀ hq, mul_comm, ← capZ_eq_mul_sin]
    cases o <;> linarith [hbZf_bd.1, hbZt_bd.1, hbZ2_bd.2]
  set sCut := Real.sin (capΘ o) - z2Off / capQ o
  have hsCut : 0 < sCut ∧ sCut < Real.sin (capΘ o) := ⟨by dsimp [sCut]; linarith, by dsimp [sCut]; linarith [div_pos z2Off_pos hq]⟩
  set φCut := Real.arcsin sCut
  have hφCut : 0 < φCut ∧ φCut < capΘ o := by
    refine ⟨Real.arcsin_pos.mpr hsCut.1, ?_⟩
    have h1 : Real.arcsin sCut < Real.arcsin (Real.sin (capΘ o)) :=
      Real.strictMonoOn_arcsin ⟨by linarith [hsCut.1], hsCut.2.le.trans (Real.sin_le_one _)⟩
        ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩ hsCut.2
    rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) hθ1.le] at h1
  have hsinCut : Real.sin φCut = sCut := Real.sin_arcsin (by linarith) (hsCut.2.le.trans (Real.sin_le_one _))
  -- Region A: [0, φCut] where d(φ) ≥ z2Off, α = capDelta constant
  let fA : ℝ → ℝ := fun φ => -capQ o * (Real.sin (capΘ o) - Real.sin φ) +
      (11 : ℝ) / 25 * (capX o * Real.sin capDelta - capSgnPy o * capQ o * (capCz o - Real.cos φ) * Real.cos capDelta)
  have hfA_eq : ∀ φ ∈ Set.Icc 0 φCut, (preBodyMap 0 (reflectY (bfPos o (-1) φ))) 2 = fA φ := fun φ hφ => by
    have hφ' : φ ∈ Set.Icc 0 (capΘ o) := ⟨hφ.1, hφ.2.trans hφCut.2.le⟩
    have hp := preBody_bf_neg_eq o hφ'
    have hsn : Real.sin φ ≤ sCut := hsinCut ▸
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ'.2]⟩
        ⟨by linarith [hφCut.1, Real.pi_pos], by linarith [hφCut.2]⟩ hφ.2
    have hd_ge : z2Off ≤ capQ o * (Real.sin (capΘ o) - Real.sin φ) := by
      have : z2Off / capQ o ≤ Real.sin (capΘ o) - Real.sin φ := by dsimp [sCut] at hsn; linarith
      rwa [div_le_iff₀ hq, mul_comm] at this
    have hα : capDelta - min z2Off (max 0 (-(capQ o * (Real.sin (capΘ o) - Real.sin φ)) + z2Off)) * cAlpha = capDelta := by
      rw [max_eq_left (by linarith), min_eq_right z2Off_pos.le]; ring
    rw [hp.1]; change -(capQ o * (Real.sin (capΘ o) - Real.sin φ)) + (11 : ℝ) / 25 * _ = fA φ
    rw [hα]; dsimp [fA]; ring
  have hfA_mono : StrictMonoOn fA (Set.Icc 0 φCut) := by
    have hd : ∀ φ, HasDerivAt fA (capQ o * (Real.cos φ - (11 : ℝ) / 25 * capSgnPy o * Real.cos capDelta * Real.sin φ)) φ := fun φ => by
      have h1 : HasDerivAt (fun t => -capQ o * (Real.sin (capΘ o) - Real.sin t)) (capQ o * Real.cos φ) φ := by
        convert ((hasDerivAt_const φ (Real.sin (capΘ o))).sub (Real.hasDerivAt_sin φ)).const_mul (-capQ o) using 1; ring
      have h2 : HasDerivAt (fun t => capX o * Real.sin capDelta - capSgnPy o * capQ o * (capCz o - Real.cos t) * Real.cos capDelta)
          (-(capSgnPy o * capQ o * Real.sin φ * Real.cos capDelta)) φ := by
        have hc := ((hasDerivAt_const φ (capCz o)).sub (Real.hasDerivAt_cos φ)).const_mul (capSgnPy o * capQ o)
        convert (hasDerivAt_const φ _).sub (hc.mul_const (Real.cos capDelta)) using 1; ring
      convert h1.add (h2.const_mul ((11 : ℝ) / 25)) using 1; ring
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr fun φ => (hd φ).continuousAt).continuousOn
    intro φ hφ; rw [interior_Icc] at hφ; rw [(hd φ).deriv]
    have hsc := bf_sin_cos_bounds o ⟨hφ.1.le, hφ.2.le.trans hφCut.2.le⟩
    cases o
    · simp only [capSgnPy, Bool.false_eq_true, ↓reduceIte]
      exact mul_pos hq (by nlinarith only [hsc.1, hsc.2.2.1, capCz_pos false, cos_capDelta_pos])
    · simp only [capSgnPy, ↓reduceIte]
      exact mul_pos hq (by nlinarith only [hsc.1, hsc.2.1, hsc.2.2.1, hbCzt_bd.1, hbCzt_bd.2, cos_capDelta_pos, Real.cos_le_one capDelta])
  -- Region B: [φCut, capΘ o] where d(φ) ≤ z2Off, α(φ) = d(φ) * cAlpha
  let dFn : ℝ → ℝ := fun φ => capQ o * (Real.sin (capΘ o) - Real.sin φ)
  let y0Fn : ℝ → ℝ := fun φ => capSgnPy o * capQ o * (capCz o - Real.cos φ)
  let αFn : ℝ → ℝ := fun φ => dFn φ * cAlpha
  let fB : ℝ → ℝ := fun φ => -dFn φ + (11 : ℝ) / 25 * (capX o * Real.sin (αFn φ) - y0Fn φ * Real.cos (αFn φ))
  have hfB_eq : ∀ φ ∈ Set.Icc φCut (capΘ o), (preBodyMap 0 (reflectY (bfPos o (-1) φ))) 2 = fB φ := fun φ hφ => by
    have hφ' : φ ∈ Set.Icc 0 (capΘ o) := ⟨hφCut.1.le.trans hφ.1, hφ.2⟩
    have hp := preBody_bf_neg_eq o hφ'
    have hsn : sCut ≤ Real.sin φ := hsinCut ▸
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hφCut.1, Real.pi_pos], by linarith [hφCut.2]⟩
        ⟨by linarith [hφ'.1, Real.pi_pos], by linarith [hφ'.2]⟩ hφ.1
    have hd_le : dFn φ ≤ z2Off := by
      have : Real.sin (capΘ o) - Real.sin φ ≤ z2Off / capQ o := by dsimp [sCut] at hsn; linarith
      dsimp [dFn]; rwa [le_div_iff₀ hq, mul_comm] at this
    have hd_nn : 0 ≤ dFn φ := mul_nonneg hq.le (by linarith [(bf_sin_cos_bounds o hφ').2.1])
    have hα : capDelta - min z2Off (max 0 (-dFn φ + z2Off)) * cAlpha = αFn φ := by
      rw [max_eq_right (by linarith), min_eq_right (by linarith), ← z2Off_mul_cAlpha]; dsimp [αFn]; ring
    rw [hp.1]; change -dFn φ + (11 : ℝ) / 25 * _ = fB φ; rw [hα]
  have hfB_mono : StrictMonoOn fB (Set.Icc φCut (capΘ o)) := by
    have hd : ∀ φ, HasDerivAt fB
        (capQ o * (Real.cos φ * (1 - (11 : ℝ) / 25 * cAlpha * (capX o * Real.cos (αFn φ) + y0Fn φ * Real.sin (αFn φ))) -
          (11 : ℝ) / 25 * capSgnPy o * Real.cos (αFn φ) * Real.sin φ)) φ := fun φ => by
      have hdD : HasDerivAt dFn (-capQ o * Real.cos φ) φ := by
        convert ((hasDerivAt_const φ (Real.sin (capΘ o))).sub (Real.hasDerivAt_sin φ)).const_mul (capQ o) using 1; ring
      have hdα : HasDerivAt αFn (-capQ o * Real.cos φ * cAlpha) φ := hdD.mul_const cAlpha
      have hdY : HasDerivAt y0Fn (capSgnPy o * capQ o * Real.sin φ) φ := by
        convert ((hasDerivAt_const φ (capCz o)).sub (Real.hasDerivAt_cos φ)).const_mul (capSgnPy o * capQ o) using 1; ring
      have hs := ((Real.hasDerivAt_sin (αFn φ)).comp φ hdα).const_mul (capX o)
      have hc := hdY.mul ((Real.hasDerivAt_cos (αFn φ)).comp φ hdα)
      have hcomb : HasDerivAt fB _ φ := hdD.neg.add ((hs.sub hc).const_mul ((11 : ℝ) / 25))
      convert hcomb using 1; dsimp only [Function.comp_apply]; ring
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr fun φ => (hd φ).continuousAt).continuousOn
    intro φ hφ; rw [interior_Icc] at hφ; rw [(hd φ).deriv]
    have hφ' : φ ∈ Set.Icc 0 (capΘ o) := ⟨hφCut.1.le.trans hφ.1.le, hφ.2.le⟩
    have hsc := bf_sin_cos_bounds o hφ'; have hyb := bf_y0_bounds o hφ'
    have hα_bd : 0 ≤ αFn φ ∧ αFn φ ≤ capDelta := by
      have hsn : sCut ≤ Real.sin φ := hsinCut ▸
        Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hφCut.1, Real.pi_pos], by linarith [hφCut.2]⟩
          ⟨by linarith [hφ'.1, Real.pi_pos], by linarith [hφ'.2]⟩ hφ.1.le
      have hd_le : dFn φ ≤ z2Off := by
        have : Real.sin (capΘ o) - Real.sin φ ≤ z2Off / capQ o := by dsimp [sCut] at hsn; linarith
        dsimp [dFn]; rwa [le_div_iff₀ hq, mul_comm] at this
      have hd_nn : 0 ≤ dFn φ := mul_nonneg hq.le (by linarith [hsc.2.1])
      exact ⟨mul_nonneg hd_nn hbAlp_bd.1.le,
        (mul_le_mul_of_nonneg_right hd_le hbAlp_bd.1.le).trans_eq z2Off_mul_cAlpha⟩
    have hΔ_lt : capDelta < Real.pi / 2 := by
      rw [← z2Off_mul_cAlpha]
      nlinarith only [z2Off_pos, hbZ2_bd.2, hbAlp_bd.1, hbAlp_bd.2, Real.pi_gt_three]
    have hsinα_nn : 0 ≤ Real.sin (αFn φ) := Real.sin_nonneg_of_nonneg_of_le_pi hα_bd.1 (by linarith [Real.pi_pos])
    have hsinα_lt : Real.sin (αFn φ) < 20 / 100 :=
      (Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith⟩
        ⟨by linarith [Real.pi_pos], hΔ_lt.le⟩ hα_bd.2).trans_lt hbDel_bd.2
    have hcosα_pos : 0 < Real.cos (αFn φ) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    cases o
    · have hy := hyb.1 rfl; simp only [capSgnPy, Bool.false_eq_true, ↓reduceIte]
      have hterm : capX false * Real.cos (αFn φ) + y0Fn φ * Real.sin (αFn φ) < 3 := by
        dsimp [y0Fn]; nlinarith only [hbXf_bd.2, hbYf_bd.1, hy.1, hy.2, Real.cos_le_one (αFn φ), hcosα_pos, hsinα_nn, hsinα_lt]
      have h1m : (1 : ℝ) / 2 < 1 - (11 : ℝ) / 25 * cAlpha * (capX false * Real.cos (αFn φ) + y0Fn φ * Real.sin (αFn φ)) := by
        nlinarith only [hbAlp_bd.1, hbAlp_bd.2, hterm]
      exact mul_pos hq (by nlinarith only [hsc.1, hsc.2.2.1, capCz_pos false, h1m, hcosα_pos])
    · have hy := hyb.2 rfl; simp only [capSgnPy, ↓reduceIte]
      have hterm : capX true * Real.cos (αFn φ) + y0Fn φ * Real.sin (αFn φ) < 476 / 100 := by
        dsimp [y0Fn]; nlinarith only [hbXt_bd.1, hbXt_bd.2, hy.2, Real.cos_le_one (αFn φ), hsinα_nn]
      have h1m : (58 : ℝ) / 100 < 1 - (11 : ℝ) / 25 * cAlpha * (capX true * Real.cos (αFn φ) + y0Fn φ * Real.sin (αFn φ)) := by
        nlinarith only [hbAlp_bd.1, hbAlp_bd.2, hterm]
      exact mul_pos hq (by nlinarith only [hsc.1, hsc.2.1, hsc.2.2.1, hbCzt_bd.1, hbCzt_bd.2, h1m, hcosα_pos, Real.cos_le_one (αFn φ)])
  exact strictMonoOn_union_Icc
    (fun a ha b hb' hab => by rw [hfA_eq a ha, hfA_eq b hb']; exact hfA_mono ha hb' hab)
    (fun a ha b hb' hab => by rw [hfB_eq a ha, hfB_eq b hb']; exact hfB_mono ha hb' hab)

private lemma strictMonoOn_bf_pos_z1 (o : Bool) :
    StrictMonoOn (fun φ => (preBodyMap 0 (reflectY (bfPos o 1 φ))) 2) (Set.Icc 0 (capΘ o)) := by
  have hb := bot_cap_bounds; have hq := capQ_pos o
  let f : ℝ → ℝ := fun φ => -capQ o * (Real.sin (capΘ o) - Real.sin φ) -
      (11 : ℝ) / 25 * (capSgnPy o * capQ o * (capCz o - Real.cos φ))
  have hfeq : ∀ φ ∈ Set.Icc 0 (capΘ o), (preBodyMap 0 (reflectY (bfPos o 1 φ))) 2 = f φ := fun φ hφ => by
    rw [preBody_bf_pos_eq o hφ]; dsimp [f]; ring
  have hd : ∀ φ, HasDerivAt f (capQ o * (Real.cos φ - (11 : ℝ) / 25 * capSgnPy o * Real.sin φ)) φ := fun φ => by
    have h1 : HasDerivAt (fun t => -capQ o * (Real.sin (capΘ o) - Real.sin t)) (capQ o * Real.cos φ) φ := by
      convert ((hasDerivAt_const φ (Real.sin (capΘ o))).sub (Real.hasDerivAt_sin φ)).const_mul (-capQ o) using 1; ring
    have h2 : HasDerivAt (fun t => capSgnPy o * capQ o * (capCz o - Real.cos t)) (capSgnPy o * capQ o * Real.sin φ) φ := by
      convert ((hasDerivAt_const φ (capCz o)).sub (Real.hasDerivAt_cos φ)).const_mul (capSgnPy o * capQ o) using 1; ring
    convert h1.sub (h2.const_mul ((11 : ℝ) / 25)) using 1; ring
  have hfm : StrictMonoOn f (Set.Icc 0 (capΘ o)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr fun φ => (hd φ).continuousAt).continuousOn fun φ hφ => by
        rw [interior_Icc] at hφ; rw [(hd φ).deriv]
        have hsc := bf_sin_cos_bounds o ⟨hφ.1.le, hφ.2.le⟩
        cases o
        · simp only [capSgnPy, Bool.false_eq_true, ↓reduceIte]; nlinarith [hq, hsc.1, hsc.2.2.1, capCz_pos false]
        · simp only [capSgnPy, ↓reduceIte]; nlinarith [hq, hsc.1, hsc.2.1, hsc.2.2.1, hbCzt_bd.1, hbCzt_bd.2]
  exact fun a ha b hb' hab => by dsimp only; rw [hfeq a ha, hfeq b hb']; exact hfm ha hb' hab

private lemma bs_t_mid_piece (o : Bool)
    {mx hx my hy xThr αL αR : ℝ}
    (hhx_neg : hx < 0)
    (hmx_def : mx = (capX2Bot o + capX o) / 2)
    (hhx_def : hx = (capX2Bot o - capX o) / 2)
    (hmy_def : my = (capY2Bot o + -capY o) / 2)
    (hhy_def : hy = (capY2Bot o - -capY o) / 2)
    (hxThr_bd : (109 : ℝ) / 100 < xThr ∧ xThr < 110 / 100)
    (hαL_ioo : αL ∈ Set.Ioo 0 Real.pi)
    (hαR_ioo : αR ∈ Set.Ioo 0 Real.pi)
    (hαL_cos : Real.cos αL = (-xThr - mx) / hx)
    (hαR_cos : Real.cos αR = (xThr - mx) / hx)
    (hαL_x : mx + Real.cos αL * hx = -xThr)
    (hαR_x : mx + Real.cos αR * hx = xThr)
    (hxFn_strictMono : StrictMonoOn (fun α => mx + Real.cos α * hx) (Set.Icc 0 Real.pi))
    (h1z_pos : ∀ α ∈ Set.Icc 0 Real.pi, 1 ≤ 1 - (-capZ o - capD o * Real.sin α - min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off + (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * -(my + Real.cos α * hy)))
    {a b : ℝ} {cSh sSh cPh sPh : ℝ}
    (ha : αL ≤ a) (_hab : a < b) (hbR : b ≤ αR)
    (hz_eq : ∀ α ∈ Set.Icc a b,
      (-capZ o - capD o * Real.sin α - min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off + (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * -(my + Real.cos α * hy)) =
      -capZ o - capD o * Real.sin α - (cSh + sSh * (mx + Real.cos α * hx)) * z2Off +
        (11 : ℝ) / 25 * (cPh + sPh * (mx + Real.cos α * hx)) * -(my + Real.cos α * hy))
    (hlip : ∀ α ∈ Set.Ioo a b,
      |sSh| * |mx + Real.cos α * hx| ≤ 1 ∧ |sPh| * |mx + Real.cos α * hx| ≤ 1 ∧ |cPh + sPh * (mx + Real.cos α * hx)| ≤ 1) :
    StrictMonoOn (fun α => (mx + Real.cos α * hx) / (1 - (-capZ o - capD o * Real.sin α - min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off + (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * -(my + Real.cos α * hy)))) (Set.Icc a b) := by
  let xFn : ℝ → ℝ := fun α => mx + Real.cos α * hx
  let yFn : ℝ → ℝ := fun α => -(my + Real.cos α * hy)
  let zFn : ℝ → ℝ := fun α => -capZ o - capD o * Real.sin α - min 1 (max 0 (-2 * xFn α)) * z2Off + (11 : ℝ) / 25 * min 1 (max (-1) (2 * xFn α)) * yFn α
  let zP : ℝ → ℝ := fun α => -capZ o - capD o * Real.sin α - (cSh + sSh * xFn α) * z2Off +
      (11 : ℝ) / 25 * (cPh + sPh * xFn α) * yFn α
  let qP : ℝ → ℝ := fun α => xFn α / (1 - zP α)
  have hzP_pos : ∀ α ∈ Set.Icc a b, 1 ≤ 1 - zP α := fun α hα => by
    dsimp only [zP]; rw [← hz_eq α hα]; exact h1z_pos α ⟨hαL_ioo.1.le.trans (ha.trans hα.1), (hα.2.trans hbR).trans hαR_ioo.2.le⟩
  have hd_zP : ∀ α, HasDerivAt zP
      (-capD o * Real.cos α + sSh * Real.sin α * hx * z2Off +
        (11 : ℝ) / 25 * ((-sPh * Real.sin α * hx) * yFn α + (cPh + sPh * xFn α) * (Real.sin α * hy))) α := fun α => by
    have hdx : HasDerivAt xFn (-Real.sin α * hx) α := by
      convert (hasDerivAt_const α mx).add ((Real.hasDerivAt_cos α).mul_const hx) using 1; ring
    have hdy : HasDerivAt yFn (Real.sin α * hy) α := by
      convert ((hasDerivAt_const α my).add ((Real.hasDerivAt_cos α).mul_const hy)).neg using 1; ring
    have h1 : HasDerivAt (fun t => -capZ o - capD o * Real.sin t) (-capD o * Real.cos α) α := by
      convert (hasDerivAt_const α _).sub ((Real.hasDerivAt_sin α).const_mul (capD o)) using 1; ring
    have h2 : HasDerivAt (fun t => (cSh + sSh * xFn t) * z2Off) (sSh * (-Real.sin α * hx) * z2Off) α := by
      convert ((hasDerivAt_const α cSh).add (hdx.const_mul sSh)).mul_const z2Off using 1; ring
    have h3 : HasDerivAt (fun t => (11 : ℝ) / 25 * (cPh + sPh * xFn t) * yFn t)
        ((11 : ℝ) / 25 * ((sPh * (-Real.sin α * hx)) * yFn α + (cPh + sPh * xFn α) * (Real.sin α * hy))) α := by
      have hp : HasDerivAt (fun t => (cPh + sPh * xFn t) * yFn t)
          (sPh * (-Real.sin α * hx) * yFn α + (cPh + sPh * xFn α) * (Real.sin α * hy)) α := by
        have hlin : HasDerivAt (fun t => cPh + sPh * xFn t) (sPh * (-Real.sin α * hx)) α := by
          convert (hasDerivAt_const α cPh).add (hdx.const_mul sPh) using 1; ring
        exact hlin.mul hdy
      have hp' := hp.const_mul ((11 : ℝ) / 25)
      rw [show (fun t => (11 : ℝ) / 25 * ((cPh + sPh * xFn t) * yFn t)) =
          (fun t => (11 : ℝ) / 25 * (cPh + sPh * xFn t) * yFn t) by ext t; ring] at hp'
      convert hp' using 1
    convert (h1.sub h2).add h3 using 1; ring
  have hd_qP : ∀ α ∈ Set.Icc a b, HasDerivAt qP
      (((-Real.sin α * hx) * (1 - zP α) + xFn α * (-capD o * Real.cos α + sSh * Real.sin α * hx * z2Off +
        (11 : ℝ) / 25 * ((-sPh * Real.sin α * hx) * yFn α + (cPh + sPh * xFn α) * (Real.sin α * hy)))) / (1 - zP α) ^ 2) α := fun α hα => by
    have hdx : HasDerivAt xFn (-Real.sin α * hx) α := by
      convert (hasDerivAt_const α mx).add ((Real.hasDerivAt_cos α).mul_const hx) using 1; ring
    have hden : HasDerivAt (fun t => 1 - zP t)
        (-(-capD o * Real.cos α + sSh * Real.sin α * hx * z2Off +
          (11 : ℝ) / 25 * ((-sPh * Real.sin α * hx) * yFn α + (cPh + sPh * xFn α) * (Real.sin α * hy)))) α := by
      convert (hasDerivAt_const α 1).sub (hd_zP α) using 1; ring
    convert hdx.div hden (by linarith [hzP_pos α hα]) using 1; ring
  have hqP_mono : StrictMonoOn qP (Set.Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun α hα => (hd_qP α hα).continuousAt.continuousWithinAt) fun α hα => by
        rw [interior_Icc] at hα; rw [(hd_qP α ⟨hα.1.le, hα.2.le⟩).deriv]
        have hαp : α ∈ Set.Icc 0 Real.pi := ⟨hαL_ioo.1.le.trans (ha.trans hα.1.le), (hα.2.le.trans hbR).trans hαR_ioo.2.le⟩
        apply div_pos _ (sq_pos_of_pos (by linarith [hzP_pos α ⟨hα.1.le, hα.2.le⟩]))
        have hx_le : |xFn α| ≤ xThr := abs_le.mpr
          ⟨hαL_x ▸ hxFn_strictMono.monotoneOn ⟨hαL_ioo.1.le, hαL_ioo.2.le⟩ hαp (ha.trans hα.1.le),
           hαR_x ▸ hxFn_strictMono.monotoneOn hαp ⟨hαR_ioo.1.le, hαR_ioo.2.le⟩ (hα.2.le.trans hbR)⟩
        have hcos_abs : |Real.cos α| < 42 / 100 := by
          have h1 : Real.cos α ≤ (-xThr - mx) / hx :=
            hαL_cos ▸ Real.strictAntiOn_cos.antitoneOn ⟨hαL_ioo.1.le, hαL_ioo.2.le⟩ hαp (ha.trans hα.1.le)
          have h2 : (xThr - mx) / hx ≤ Real.cos α :=
            hαR_cos ▸ Real.strictAntiOn_cos.antitoneOn hαp ⟨hαR_ioo.1.le, hαR_ioo.2.le⟩ (hα.2.le.trans hbR)
          rw [abs_lt]; constructor
          · refine lt_of_lt_of_le ?_ h2
            rw [lt_div_iff_of_neg hhx_neg]; rw [hmx_def, hhx_def]
            cases o <;> linarith only [hxThr_bd.1, hxThr_bd.2, hbXf_bd.1, hbXf_bd.2, hbXt_bd.1, hbXt_bd.2, hbX2f_bd.1, hbX2f_bd.2,
              hbX2t_bd.1, hbX2t_bd.2]
          · refine h1.trans_lt ?_
            rw [div_lt_iff_of_neg hhx_neg]; rw [hmx_def, hhx_def]
            cases o <;> linarith only [hxThr_bd.1, hxThr_bd.2, hbXf_bd.1, hbXf_bd.2, hbXt_bd.1, hbXt_bd.2, hbX2f_bd.1, hbX2f_bd.2,
              hbX2t_bd.1, hbX2t_bd.2]
        have hsn_gt : (9 : ℝ) / 10 < Real.sin α := by
          have hsn0 : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hαp.1 hαp.2
          have hcsq : Real.cos α ^ 2 < (42 / 100 : ℝ) ^ 2 := by nlinarith only [(abs_lt.mp hcos_abs).1, (abs_lt.mp hcos_abs).2]
          have hssq : (9 / 10 : ℝ) ^ 2 < Real.sin α ^ 2 := by linarith only [hcsq, Real.sin_sq_add_cos_sq α]
          nlinarith only [hsn0, hssq]
        have hsn_le : Real.sin α ≤ 1 := Real.sin_le_one α
        have hbd := bs_coords_bounds o hαp
        have hheq := preBody_bs_eq o hαp
        have hl := hlip α hα
        have hsh_nn : 0 ≤ min (1 : ℝ) (max 0 (-2 * xFn α)) * z2Off :=
          mul_nonneg (le_min zero_le_one (le_max_left _ _)) z2Off_pos.le
        have hcl1 : |min (1 : ℝ) (max (-1) (2 * xFn α))| ≤ 1 :=
          abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
        have ht1 : |xFn α * (-capD o * Real.cos α)| ≤ xThr * capD o * (42 / 100) := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (capD_pos o)]
          have h1 := mul_le_mul_of_nonneg_right hx_le (capD_pos o).le
          have h2 := mul_le_mul h1 hcos_abs.le (abs_nonneg _) (mul_nonneg (by linarith only [hxThr_bd.1]) (capD_pos o).le)
          linarith only [h2]
        have ht2 : |xFn α * (sSh * Real.sin α * hx * z2Off)| ≤ -hx := by
          rw [show xFn α * (sSh * Real.sin α * hx * z2Off) = -((sSh * xFn α) * (Real.sin α * (-hx) * z2Off)) by ring,
              abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith only [hhx_neg] : 0 < -hx),
              abs_of_pos z2Off_pos, abs_of_pos (by linarith only [hsn_gt] : 0 < Real.sin α)]
          have h1 : Real.sin α * (-hx) * z2Off ≤ -hx := by
            have hsz : Real.sin α * z2Off ≤ 1 := by nlinarith only [hsn_gt, hsn_le, hbZ2_bd.2, z2Off_pos]
            nlinarith only [hsz, hhx_neg]
          have h1_nn : 0 ≤ Real.sin α * (-hx) * z2Off :=
            mul_nonneg (mul_nonneg (by linarith only [hsn_gt]) (by linarith only [hhx_neg])) z2Off_pos.le
          have h0_nn : 0 ≤ |sSh| * |xFn α| := mul_nonneg (abs_nonneg sSh) (abs_nonneg (xFn α))
          nlinarith only [hl.1, h1, h1_nn, h0_nn, hhx_neg]
        have ht3 : |xFn α * ((11 : ℝ) / 25 * ((-sPh * Real.sin α * hx) * yFn α))| ≤ (11 : ℝ) / 25 * (-hx) * |yFn α| := by
          rw [show xFn α * ((11 : ℝ) / 25 * ((-sPh * Real.sin α * hx) * yFn α)) =
              ((11 : ℝ) / 25) * (sPh * xFn α) * (Real.sin α * (-hx)) * yFn α by ring,
              abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 11 / 25),
              abs_of_pos (by linarith only [hsn_gt] : 0 < Real.sin α), abs_of_pos (by linarith only [hhx_neg] : 0 < -hx)]
          have h1 : (11 : ℝ) / 25 * (|sPh| * |xFn α|) * (Real.sin α * -hx) ≤ (11 : ℝ) / 25 * 1 * (1 * -hx) := by
            have ha1 : |sPh| * |xFn α| ≤ 1 := hl.2.1
            have ha2 : 0 ≤ |sPh| * |xFn α| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
            have hb1 : Real.sin α * (-hx) ≤ -hx := by nlinarith only [hsn_le, hhx_neg]
            have hb2 : 0 ≤ Real.sin α * (-hx) := by nlinarith only [hsn_gt, hhx_neg]
            nlinarith only [ha1, ha2, hb1, hb2, hhx_neg]
          nlinarith only [mul_le_mul_of_nonneg_right h1 (abs_nonneg (yFn α))]
        have ht4 : |xFn α * ((11 : ℝ) / 25 * ((cPh + sPh * xFn α) * (Real.sin α * hy)))| ≤ (11 : ℝ) / 25 * xThr * |hy| := by
          rw [show xFn α * ((11 : ℝ) / 25 * ((cPh + sPh * xFn α) * (Real.sin α * hy))) =
              ((11 : ℝ) / 25) * xFn α * (cPh + sPh * xFn α) * Real.sin α * hy by ring,
              abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 11 / 25),
              abs_of_pos (by linarith only [hsn_gt] : 0 < Real.sin α)]
          have h1 : (11 : ℝ) / 25 * |xFn α| * |cPh + sPh * xFn α| * Real.sin α ≤ (11 : ℝ) / 25 * xThr * 1 * 1 := by
            have h1a : |xFn α| * |cPh + sPh * xFn α| ≤ xThr := by
              nlinarith only [hx_le, hl.2.2, abs_nonneg (xFn α), abs_nonneg (cPh + sPh * xFn α)]
            have h1b : 0 ≤ |xFn α| * |cPh + sPh * xFn α| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
            nlinarith only [h1a, h1b, hsn_gt, hsn_le, hxThr_bd.1]
          nlinarith only [mul_le_mul_of_nonneg_right h1 (abs_nonneg hy)]
        have hsum_abs : |xFn α * (-capD o * Real.cos α + sSh * Real.sin α * hx * z2Off +
            (11 : ℝ) / 25 * ((-sPh * Real.sin α * hx) * yFn α + (cPh + sPh * xFn α) * (Real.sin α * hy)))| ≤
            xThr * capD o * (42 / 100) + (-hx) + (11 : ℝ) / 25 * (-hx) * |yFn α| + (11 : ℝ) / 25 * xThr * |hy| := by
          have hrew : xFn α * (-capD o * Real.cos α + sSh * Real.sin α * hx * z2Off +
              (11 : ℝ) / 25 * ((-sPh * Real.sin α * hx) * yFn α + (cPh + sPh * xFn α) * (Real.sin α * hy))) =
              (xFn α * (-capD o * Real.cos α) + xFn α * (sSh * Real.sin α * hx * z2Off)) +
              (xFn α * ((11 : ℝ) / 25 * ((-sPh * Real.sin α * hx) * yFn α)) +
               xFn α * ((11 : ℝ) / 25 * ((cPh + sPh * xFn α) * (Real.sin α * hy)))) := by ring
          rw [hrew]
          calc _ ≤ |xFn α * (-capD o * Real.cos α) + xFn α * (sSh * Real.sin α * hx * z2Off)| +
                   |xFn α * ((11 : ℝ) / 25 * ((-sPh * Real.sin α * hx) * yFn α)) +
                    xFn α * ((11 : ℝ) / 25 * ((cPh + sPh * xFn α) * (Real.sin α * hy)))| := abs_add_le _ _
            _ ≤ (|xFn α * (-capD o * Real.cos α)| + |xFn α * (sSh * Real.sin α * hx * z2Off)|) +
                (|xFn α * ((11 : ℝ) / 25 * ((-sPh * Real.sin α * hx) * yFn α))| +
                 |xFn α * ((11 : ℝ) / 25 * ((cPh + sPh * xFn α) * (Real.sin α * hy)))|) :=
                  add_le_add (abs_add_le _ _) (abs_add_le _ _)
            _ ≤ _ := by linarith only [ht1, ht2, ht3, ht4]
        have h1z_lb : 1 + capZ o + capD o * (9 / 10) - (11 : ℝ) / 25 * |yFn α| ≤ 1 - zP α := by
          dsimp only [zP]; rw [← hz_eq α ⟨hα.1.le, hα.2.le⟩]
          have hph : |min (1 : ℝ) (max (-1) (2 * xFn α)) * yFn α| ≤ |yFn α| := by
            rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hcl1
          nlinarith only [(abs_le.mp hph).2, hsn_gt, capD_pos o, hsh_nn]
        cases o
        · have hy1 : |yFn α| < 1 := by
            have h := (hbd.1 rfl).2.1; rw [hheq] at h
            dsimp only [yFn]; rw [hmy_def, hhy_def]; exact (by simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue] using h)
          have hhx_bd : (280 : ℝ) / 100 < -hx ∧ -hx < 282 / 100 := by
            rw [hhx_def]; constructor <;> linarith only [hxThr_bd.1, hbXf_bd.1, hbXf_bd.2, hbX2f_bd.1, hbX2f_bd.2]
          have hhy_bd : |hy| < 65 / 100 := by
            rw [hhy_def]; rw [abs_lt]; constructor <;> linarith only [hbYf_bd.1, hbYf_bd.2, hbY2f_bd.1, hbY2f_bd.2]
          have hmain : (13 : ℝ) < (-Real.sin α * hx) * (1 - zP α) := by
            have h1z : (52 : ℝ) / 10 < 1 - zP α := by nlinarith only [h1z_lb, hbZf_bd.1, hbDf_bd.1, hy1]
            have hsp : (252 : ℝ) / 100 < -Real.sin α * hx := by nlinarith only [hsn_gt, hhx_bd.1]
            nlinarith only [h1z, hsp]
          have herr : xThr * capD false * (42 / 100) + (-hx) + (11 : ℝ) / 25 * (-hx) * |yFn α| + (11 : ℝ) / 25 * xThr * |hy| < 10 := by
            nlinarith only [hxThr_bd.1, hxThr_bd.2, hbDf_bd.1, hbDf_bd.2, hhx_bd.1, hhx_bd.2, hy1, hhy_bd, abs_nonneg (yFn α), abs_nonneg hy]
          linarith only [hmain, herr, (abs_le.mp hsum_abs).1]
        · have hy1 : |yFn α| < 56 / 10 := by
            have h := (hbd.2 rfl).2.1; rw [hheq] at h
            dsimp only [yFn]; rw [hmy_def, hhy_def]; exact (by simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue] using h)
          have hhx_bd : (424 : ℝ) / 100 < -hx ∧ -hx < 426 / 100 := by
            rw [hhx_def]; constructor <;> linarith only [hxThr_bd.1, hbXt_bd.1, hbXt_bd.2, hbX2t_bd.1, hbX2t_bd.2]
          have hhy_bd : |hy| < 515 / 100 := by
            rw [hhy_def]; rw [abs_lt]; constructor <;> linarith only [hbYt_bd.1, hbYt_bd.2, hbY2t_bd.1, hbY2t_bd.2]
          have hmain : (55 : ℝ) < (-Real.sin α * hx) * (1 - zP α) := by
            have h1z : (15 : ℝ) < 1 - zP α := by nlinarith only [h1z_lb, hbZt_bd.1, hbDt_bd.1, hy1]
            have hsp : (381 : ℝ) / 100 < -Real.sin α * hx := by nlinarith only [hsn_gt, hhx_bd.1]
            nlinarith only [h1z, hsp]
          have herr : xThr * capD true * (42 / 100) + (-hx) + (11 : ℝ) / 25 * (-hx) * |yFn α| + (11 : ℝ) / 25 * xThr * |hy| < 30 := by
            nlinarith only [hxThr_bd.1, hxThr_bd.2, hbDt_bd.1, hbDt_bd.2, hhx_bd.1, hhx_bd.2, hy1, hhy_bd, abs_nonneg (yFn α), abs_nonneg hy]
          linarith only [hmain, herr, (abs_le.mp hsum_abs).1]
  exact fun x hx y hy hxy => by dsimp only; rw [hz_eq x hx, hz_eq y hy]; exact hqP_mono hx hy hxy

private lemma bs_t_left_part (o : Bool)
    {mx hx my hy xThr αL : ℝ}
    (hhx_neg : hx < 0)
    (hmx_def : mx = (capX2Bot o + capX o) / 2)
    (hhx_def : hx = (capX2Bot o - capX o) / 2)
    (hmy_def : my = (capY2Bot o + -capY o) / 2)
    (hhy_def : hy = (capY2Bot o - -capY o) / 2)
    (hxThr_bd : (109 : ℝ) / 100 < xThr ∧ xThr < 110 / 100)
    (hxThr_ge : (2 : ℝ) / 5 * capX false ≤ xThr)
    (hαL_ioo : αL ∈ Set.Ioo 0 Real.pi)
    (hαL_cos : Real.cos αL = (-xThr - mx) / hx)
    (hαL_x : mx + Real.cos αL * hx = -xThr)
    (hxFn_strictMono : StrictMonoOn (fun α => mx + Real.cos α * hx) (Set.Icc 0 Real.pi))
    (hstep_eq : ∀ α ∈ Set.Icc 0 Real.pi, step6BotMap (bsPos o α) = mkPt (phiX (mx + Real.cos α * hx)) ((-capZ o - capD o * Real.sin α - min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off + (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * -(my + Real.cos α * hy)) - 1) (-(-(my + Real.cos α * hy)) / cRad))
    (h1z_pos : ∀ α ∈ Set.Icc 0 Real.pi, 1 ≤ 1 - (-capZ o - capD o * Real.sin α - min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off + (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * -(my + Real.cos α * hy))) :
    StrictMonoOn (fun α => let p := step6BotMap (bsPos o α); p 0 / ((-p 1) * cScale (p 0))) (Set.Icc 0 αL) := by
  let xFn : ℝ → ℝ := fun α => mx + Real.cos α * hx
  let yFn : ℝ → ℝ := fun α => -(my + Real.cos α * hy)
  let zFn : ℝ → ℝ := fun α => -capZ o - capD o * Real.sin α - min 1 (max 0 (-2 * xFn α)) * z2Off + (11 : ℝ) / 25 * min 1 (max (-1) (2 * xFn α)) * yFn α
  let zL : ℝ → ℝ := fun α => -capZ o - z2Off - capD o * Real.sin α + (11 : ℝ) / 25 * (my + Real.cos α * hy)
  have hzL_eq : ∀ α ∈ Set.Icc 0 αL, zFn α = zL α ∧ xFn α ≤ -xThr ∧ -5 < xFn α := fun α hα => by
    have hαp : α ∈ Set.Icc 0 Real.pi := ⟨hα.1, hα.2.trans hαL_ioo.2.le⟩
    have hxle : xFn α ≤ -xThr := hαL_x ▸ hxFn_strictMono.monotoneOn hαp ⟨hαL_ioo.1.le, hαL_ioo.2.le⟩ hα.2
    have hbd := bs_coords_bounds o hαp
    have hxgt : -5 < xFn α := by
      have heq := preBody_bs_eq o hαp
      cases o
      · have h := (hbd.1 rfl).1; rw [heq] at h; dsimp only [xFn]; rw [hmx_def, hhx_def]; linarith only [(abs_lt.mp (by simpa only [mkPt, PiLp.toLp_apply, Matrix.cons_val_zero] using h : |(capX2Bot false + capX false) / 2 + Real.cos α * ((capX2Bot false - capX false) / 2)| < 29 / 10)).1]
      · have h := (hbd.2 rfl).1; rw [heq] at h; dsimp only [xFn]; rw [hmx_def, hhx_def]; linarith only [(abs_lt.mp (by simpa only [mkPt, PiLp.toLp_apply, Matrix.cons_val_zero] using h : |(capX2Bot true + capX true) / 2 + Real.cos α * ((capX2Bot true - capX true) / 2)| < 48 / 10)).1]
    refine ⟨?_, hxle, hxgt⟩
    dsimp [zFn, zL, yFn]
    rw [max_eq_right (by linarith only [hxle, hxThr_bd.1] : (0 : ℝ) ≤ -2 * xFn α), min_eq_left (by linarith only [hxle, hxThr_bd.1] : (1 : ℝ) ≤ -2 * xFn α),
        max_eq_left (by linarith only [hxle, hxThr_bd.1] : 2 * xFn α ≤ -1), min_eq_right (by norm_num)]; ring
  have hzL_anti : StrictAntiOn zL (Set.Icc 0 αL) := by
    have hd : ∀ α, HasDerivAt zL (-capD o * Real.cos α - (11 : ℝ) / 25 * hy * Real.sin α) α := fun α => by
      have h1 : HasDerivAt (fun t => -capZ o - z2Off - capD o * Real.sin t) (-capD o * Real.cos α) α := by
        convert (hasDerivAt_const α _).sub ((Real.hasDerivAt_sin α).const_mul (capD o)) using 1; ring
      have h2 : HasDerivAt (fun t => my + Real.cos t * hy) (-Real.sin α * hy) α := by
        convert (hasDerivAt_const α my).add ((Real.hasDerivAt_cos α).mul_const hy) using 1; ring
      convert h1.add (h2.const_mul ((11 : ℝ) / 25)) using 1; ring
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr fun α => (hd α).continuousAt).continuousOn
    intro α hα; rw [interior_Icc] at hα; rw [(hd α).deriv]
    have hcos_ge : (-xThr - mx) / hx ≤ Real.cos α :=
      hαL_cos ▸ Real.strictAntiOn_cos.antitoneOn ⟨hα.1.le, hα.2.le.trans hαL_ioo.2.le⟩ ⟨hαL_ioo.1.le, hαL_ioo.2.le⟩ hα.2.le
    have hsn_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα.1.le (hα.2.le.trans hαL_ioo.2.le)
    have hsn_le : Real.sin α ≤ 1 := Real.sin_le_one α
    cases o
    · have hc : (30 : ℝ) / 100 < Real.cos α := by
        refine lt_of_lt_of_le ?_ hcos_ge
        rw [lt_div_iff_of_neg hhx_neg]; rw [hmx_def, hhx_def]
        linarith [hxThr_bd.1, hbXf_bd.1, hbXf_bd.2, hbX2f_bd.1, hbX2f_bd.2]
      have hhy : |hy| < 65 / 100 := by
        rw [hhy_def]; rw [abs_lt]; constructor <;> linarith only [hbYf_bd.1, hbYf_bd.2, hbY2f_bd.1, hbY2f_bd.2]
      nlinarith only [hbDf_bd.1, hc, hsn_nn, hsn_le, (abs_lt.mp hhy).1, (abs_lt.mp hhy).2]
    · have hc : (30 : ℝ) / 100 < Real.cos α := by
        refine lt_of_lt_of_le ?_ hcos_ge
        rw [lt_div_iff_of_neg hhx_neg]; rw [hmx_def, hhx_def]
        linarith only [hxThr_bd.1, hbXt_bd.1, hbXt_bd.2, hbX2t_bd.1, hbX2t_bd.2]
      have hhy : 5 < hy := by rw [hhy_def]; linarith only [hbYt_bd.1, hbY2t_bd.1]
      nlinarith only [hbDt_bd.1, hc, hsn_nn, hhy]
  have ht_eq : ∀ α ∈ Set.Icc 0 αL, (let p := step6BotMap (bsPos o α); p 0 / ((-p 1) * cScale (p 0))) = -2 / (1 - zL α) := fun α hα => by
    have hαp : α ∈ Set.Icc 0 Real.pi := ⟨hα.1, hα.2.trans hαL_ioo.2.le⟩
    have hq := hzL_eq α hα
    have hph := phiX_neg_band hq.2.2 (by linarith only [hq.2.1, hxThr_ge])
    have hcs : cScale (phiX (xFn α)) = -phiX (xFn α) / 2 := by
      rw [cScale_eq_half_abs' (by rw [abs_of_neg (by linarith)]; linarith) (by rw [abs_of_neg (by linarith)]; linarith),
          abs_of_neg (by linarith)]
    rw [hstep_eq α hαp]; change phiX (xFn α) / (-(zFn α - 1) * cScale (phiX (xFn α))) = _; rw [hq.1, hcs]
    have h1z : 0 < 1 - zL α := by have hp := h1z_pos α hαp; change 1 ≤ 1 - zFn α at hp; rw [hq.1] at hp; linarith only [hp]
    have hden : 1 - zL α ≠ 0 := h1z.ne'
    have hden2 : -(zL α - 1) ≠ 0 := by linarith only [h1z]
    rw [div_eq_div_iff (mul_ne_zero hden2 (by linarith only [hph.2])) hden]; ring
  intro a ha b hb' hab
  dsimp only; rw [ht_eq a ha, ht_eq b hb']
  have hza : 0 < 1 - zL a := by have hp := h1z_pos a ⟨ha.1, ha.2.trans hαL_ioo.2.le⟩; change 1 ≤ 1 - zFn a at hp; rw [(hzL_eq a ha).1] at hp; linarith only [hp]
  have hzb : 0 < 1 - zL b := by have hp := h1z_pos b ⟨hb'.1, hb'.2.trans hαL_ioo.2.le⟩; change 1 ≤ 1 - zFn b at hp; rw [(hzL_eq b hb').1] at hp; linarith only [hp]
  rw [div_lt_div_iff₀ hza hzb]; linarith only [hzL_anti ha hb' hab]

private lemma strictMonoOn_bs_t (o : Bool) :
    StrictMonoOn (fun α => let p := step6BotMap (bsPos o α); p 0 / ((-p 1) * cScale (p 0))) (Set.Icc 0 Real.pi) := by
  set mx := (capX2Bot o + capX o) / 2
  set hx := (capX2Bot o - capX o) / 2
  set my := (capY2Bot o + (-capY o)) / 2
  set hy := (capY2Bot o - (-capY o)) / 2
  have hhx_neg : hx < 0 := by
    dsimp [hx]; cases o <;> linarith [hbXf_bd.1, hbXt_bd.1, hbX2f_bd.2, hbX2t_bd.2]
  set xThr := (2 : ℝ) / 5 * capX false
  have hxThr_bd : (109 : ℝ) / 100 < xThr ∧ xThr < 110 / 100 := by dsimp [xThr]; constructor <;> linarith only [hbXf_bd.1, hbXf_bd.2]
  let xFn : ℝ → ℝ := fun α => mx + Real.cos α * hx
  let yFn : ℝ → ℝ := fun α => -(my + Real.cos α * hy)
  let zFn : ℝ → ℝ := fun α => -capZ o - capD o * Real.sin α - min 1 (max 0 (-2 * xFn α)) * z2Off +
      (11 : ℝ) / 25 * min 1 (max (-1) (2 * xFn α)) * yFn α
  have hstep_eq : ∀ α ∈ Set.Icc 0 Real.pi,
      step6BotMap (bsPos o α) = mkPt (phiX (xFn α)) (zFn α - 1) (-yFn α / cRad) := fun α hα => by
    unfold step6BotMap; rw [preBody_bs_eq o hα]; rfl
  have hxFn_strictMono : StrictMonoOn xFn (Set.Icc 0 Real.pi) := fun a ha b hb' hab => by
    dsimp [xFn]; have := Real.strictAntiOn_cos ha hb' hab; nlinarith
  have hαOf : ∀ v : ℝ, -xThr ≤ v → v ≤ xThr →
      ∃ α ∈ Set.Ioo 0 Real.pi, Real.cos α = (v - mx) / hx ∧ xFn α = v ∧
        |(v - mx) / hx| < 42 / 100 := fun v hv1 hv2 => by
    have hcos_abs : |(v - mx) / hx| < 42 / 100 := by
      rw [abs_div, abs_of_neg hhx_neg, div_lt_iff₀ (by linarith)]
      cases o <;> dsimp [mx, hx] <;> rw [abs_lt] <;> constructor <;>
        linarith [hbXf_bd.1, hbXf_bd.2, hbXt_bd.1, hbXt_bd.2, hbX2f_bd.1, hbX2f_bd.2,
                  hbX2t_bd.1, hbX2t_bd.2]
    set c := (v - mx) / hx
    have hc1 : -1 < c := by linarith [(abs_lt.mp hcos_abs).1]
    have hc2 : c < 1 := by linarith [(abs_lt.mp hcos_abs).2]
    refine ⟨Real.arccos c, ⟨Real.arccos_pos.mpr hc2, Real.arccos_lt_pi.mpr hc1⟩,
      Real.cos_arccos hc1.le hc2.le, ?_, hcos_abs⟩
    dsimp [xFn]; rw [Real.cos_arccos hc1.le hc2.le]; dsimp [c]; field_simp [hhx_neg.ne]; ring
  rcases hαOf (-xThr) le_rfl (by linarith) with ⟨αL, hαL_ioo, hαL_cos, hαL_x, _⟩
  rcases hαOf (-(1 : ℝ) / 2) (by linarith) (by linarith) with ⟨α1, hα1_ioo, _, hα1_x, _⟩
  rcases hαOf 0 (by linarith) (by linarith) with ⟨α2, hα2_ioo, _, hα2_x, _⟩
  rcases hαOf ((1 : ℝ) / 2) (by linarith) (by linarith) with ⟨α3, hα3_ioo, _, hα3_x, _⟩
  rcases hαOf xThr (by linarith) le_rfl with ⟨αR, hαR_ioo, hαR_cos, hαR_x, _⟩
  have hord : ∀ {a b : ℝ}, a ∈ Set.Icc 0 Real.pi → b ∈ Set.Icc 0 Real.pi → xFn a < xFn b → a < b := fun ha hb' hlt => by
    by_contra hle; push Not at hle; linarith only [hlt, hxFn_strictMono.monotoneOn hb' ha hle]
  have hL1 : αL < α1 := hord ⟨hαL_ioo.1.le, hαL_ioo.2.le⟩ ⟨hα1_ioo.1.le, hα1_ioo.2.le⟩ (by linarith)
  have h12 : α1 < α2 := hord ⟨hα1_ioo.1.le, hα1_ioo.2.le⟩ ⟨hα2_ioo.1.le, hα2_ioo.2.le⟩ (by linarith)
  have h23 : α2 < α3 := hord ⟨hα2_ioo.1.le, hα2_ioo.2.le⟩ ⟨hα3_ioo.1.le, hα3_ioo.2.le⟩ (by linarith)
  have h3R : α3 < αR := hord ⟨hα3_ioo.1.le, hα3_ioo.2.le⟩ ⟨hαR_ioo.1.le, hαR_ioo.2.le⟩ (by linarith)
  have h1z_pos : ∀ α ∈ Set.Icc 0 Real.pi, 1 ≤ 1 - zFn α := fun α hα => by
    have hbd := bs_coords_bounds o hα
    have heq := preBody_bs_eq o hα
    have hz0 : zFn α < 0 := by
      cases o
      · have h := (hbd.1 rfl).2.2.1; rw [heq] at h; simp only [Matrix.cons_val_two] at h; exact h
      · have h := (hbd.2 rfl).2.2.1; rw [heq] at h; change zFn α < _ at h; linarith
    linarith
  have hLeft : StrictMonoOn (fun α => let p := step6BotMap (bsPos o α); p 0 / ((-p 1) * cScale (p 0))) (Set.Icc 0 αL) :=
    bs_t_left_part o hhx_neg rfl rfl rfl rfl hxThr_bd le_rfl hαL_ioo hαL_cos hαL_x hxFn_strictMono hstep_eq h1z_pos
  -- Part 2: Right region [αR, π] -> xFn α ≥ xThr > 1/2, t = 2 / (1 - zFn α), zFn' > 0!
  have hRight : StrictMonoOn (fun α => let p := step6BotMap (bsPos o α); p 0 / ((-p 1) * cScale (p 0))) (Set.Icc αR Real.pi) := by
    let zR : ℝ → ℝ := fun α => -capZ o - capD o * Real.sin α - (11 : ℝ) / 25 * (my + Real.cos α * hy)
    have hzR_eq : ∀ α ∈ Set.Icc αR Real.pi, zFn α = zR α ∧ xThr ≤ xFn α ∧ xFn α < 5 := fun α hα => by
      have hαp : α ∈ Set.Icc 0 Real.pi := ⟨hαR_ioo.1.le.trans hα.1, hα.2⟩
      have hxge : xThr ≤ xFn α := hαR_x ▸ hxFn_strictMono.monotoneOn ⟨hαR_ioo.1.le, hαR_ioo.2.le⟩ hαp hα.1
      have hbd := bs_coords_bounds o hαp
      have hxlt : xFn α < 5 := by
        have heq := preBody_bs_eq o hαp
        cases o
        · have h := (hbd.1 rfl).1; rw [heq] at h; change |xFn α| < _ at h; linarith only [(abs_lt.mp h).2]
        · have h := (hbd.2 rfl).1; rw [heq] at h; change |xFn α| < _ at h; linarith only [(abs_lt.mp h).2]
      refine ⟨?_, hxge, hxlt⟩
      dsimp [zFn, zR, yFn]
      rw [max_eq_left (by linarith only [hxge, hxThr_bd.1] : -2 * xFn α ≤ 0), min_eq_right zero_le_one,
          max_eq_right (by linarith only [hxge, hxThr_bd.1] : (-1 : ℝ) ≤ 2 * xFn α), min_eq_left (by linarith only [hxge, hxThr_bd.1] : (1 : ℝ) ≤ 2 * xFn α)]; ring
    have hzR_mono : StrictMonoOn zR (Set.Icc αR Real.pi) := by
      have hd : ∀ α, HasDerivAt zR (-capD o * Real.cos α + (11 : ℝ) / 25 * hy * Real.sin α) α := fun α => by
        have h1 : HasDerivAt (fun t => -capZ o - capD o * Real.sin t) (-capD o * Real.cos α) α := by
          convert (hasDerivAt_const α _).sub ((Real.hasDerivAt_sin α).const_mul (capD o)) using 1; ring
        have h2 : HasDerivAt (fun t => my + Real.cos t * hy) (-Real.sin α * hy) α := by
          convert (hasDerivAt_const α my).add ((Real.hasDerivAt_cos α).mul_const hy) using 1; ring
        convert h1.sub (h2.const_mul ((11 : ℝ) / 25)) using 1; ring
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuous_iff_continuousAt.mpr fun α => (hd α).continuousAt).continuousOn
      intro α hα; rw [interior_Icc] at hα; rw [(hd α).deriv]
      have hcos_le : Real.cos α ≤ (xThr - mx) / hx :=
        hαR_cos ▸ Real.strictAntiOn_cos.antitoneOn ⟨hαR_ioo.1.le, hαR_ioo.2.le⟩ ⟨hαR_ioo.1.le.trans hα.1.le, hα.2.le⟩ hα.1.le
      have hsn_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi (hαR_ioo.1.le.trans hα.1.le) hα.2.le
      have hsn_le : Real.sin α ≤ 1 := Real.sin_le_one α
      cases o
      · have hc : Real.cos α < -(40 : ℝ) / 100 := by
          refine hcos_le.trans_lt ?_
          rw [div_lt_iff_of_neg hhx_neg]; dsimp [mx, hx]
          linarith only [hxThr_bd.1, hbXf_bd.1, hbXf_bd.2, hbX2f_bd.1, hbX2f_bd.2]
        have hhy : |hy| < 65 / 100 := by
          dsimp [hy]; rw [abs_lt]; constructor <;> linarith only [hbYf_bd.1, hbYf_bd.2, hbY2f_bd.1, hbY2f_bd.2]
        nlinarith only [hbDf_bd.1, hc, hsn_nn, hsn_le, (abs_lt.mp hhy).1, (abs_lt.mp hhy).2]
      · have hc : Real.cos α < -(13 : ℝ) / 100 := by
          refine hcos_le.trans_lt ?_
          rw [div_lt_iff_of_neg hhx_neg]; dsimp [mx, hx]
          linarith only [hxThr_bd.1, hbXt_bd.1, hbXt_bd.2, hbX2t_bd.1, hbX2t_bd.2]
        have hhy : 5 < hy := by dsimp [hy]; linarith only [hbYt_bd.1, hbY2t_bd.1]
        nlinarith only [hbDt_bd.1, hc, hsn_nn, hhy]
    have ht_eq : ∀ α ∈ Set.Icc αR Real.pi, (let p := step6BotMap (bsPos o α); p 0 / ((-p 1) * cScale (p 0))) = 2 / (1 - zR α) := fun α hα => by
      have hαp : α ∈ Set.Icc 0 Real.pi := ⟨hαR_ioo.1.le.trans hα.1, hα.2⟩
      have hq := hzR_eq α hα
      have hph := phiX_pos_band hq.2.1 hq.2.2
      have hcs : cScale (phiX (xFn α)) = phiX (xFn α) / 2 := by
        rw [cScale_eq_half_abs' (by rw [abs_of_pos (by linarith)]; linarith) (by rw [abs_of_pos (by linarith)]; linarith),
            abs_of_pos (by linarith)]
      rw [hstep_eq α hαp]; change phiX (xFn α) / (-(zFn α - 1) * cScale (phiX (xFn α))) = _; rw [hq.1, hcs]
      have h1z : 0 < 1 - zR α := by linarith only [hq.1 ▸ h1z_pos α hαp]
      have hden : 1 - zR α ≠ 0 := h1z.ne'
      have hden2 : -(zR α - 1) ≠ 0 := by linarith only [h1z]
      rw [div_eq_div_iff (mul_ne_zero hden2 (by linarith only [hph.1])) hden]; ring
    intro a ha b hb' hab
    dsimp only; rw [ht_eq a ha, ht_eq b hb']
    have hza : 0 < 1 - zR a := by linarith only [(hzR_eq a ha).1 ▸ h1z_pos a ⟨hαR_ioo.1.le.trans ha.1, ha.2⟩]
    have hzb : 0 < 1 - zR b := by linarith only [(hzR_eq b hb').1 ▸ h1z_pos b ⟨hαR_ioo.1.le.trans hb'.1, hb'.2⟩]
    rw [div_lt_div_iff₀ hza hzb]; linarith only [hzR_mono ha hb' hab]
  -- Part 3: Middle region [αL, αR] -> |xFn α| ≤ xThr < capX false, cScale = 1/5, t = (5/capX false) * xFn / (1 - zFn)
  have hMid_piece : ∀ {a b : ℝ} {cSh sSh cPh sPh : ℝ},
      αL ≤ a → a < b → b ≤ αR →
      (∀ α ∈ Set.Icc a b,
        zFn α = -capZ o - capD o * Real.sin α - (cSh + sSh * xFn α) * z2Off +
                (11 : ℝ) / 25 * (cPh + sPh * xFn α) * yFn α) →
      (∀ α ∈ Set.Ioo a b,
        |sSh| * |xFn α| ≤ 1 ∧ |sPh| * |xFn α| ≤ 1 ∧ |cPh + sPh * xFn α| ≤ 1) →
      StrictMonoOn (fun α => xFn α / (1 - zFn α)) (Set.Icc a b) :=
    fun ha hab hbR hz_eq hlip =>
      bs_t_mid_piece o hhx_neg rfl rfl rfl rfl hxThr_bd hαL_ioo hαR_ioo hαL_cos hαR_cos hαL_x hαR_x hxFn_strictMono h1z_pos ha hab hbR hz_eq hlip
  have hM1 : StrictMonoOn (fun α => xFn α / (1 - zFn α)) (Set.Icc αL α1) :=
    hMid_piece (cSh := 1) (sSh := 0) (cPh := -1) (sPh := 0) le_rfl hL1 (h12.trans (h23.trans h3R)).le
      (fun α hα => by
        have hαp : α ∈ Set.Icc 0 Real.pi := ⟨hαL_ioo.1.le.trans hα.1, hα.2.trans hα1_ioo.2.le⟩
        have hxle : xFn α ≤ -(1 : ℝ) / 2 := hα1_x ▸ hxFn_strictMono.monotoneOn hαp ⟨hα1_ioo.1.le, hα1_ioo.2.le⟩ hα.2
        dsimp [zFn]; rw [max_eq_right (by linarith), min_eq_left (by linarith), max_eq_left (by linarith), min_eq_right (by norm_num)]; ring)
      (fun _ _ => by norm_num)
  have hM2 : StrictMonoOn (fun α => xFn α / (1 - zFn α)) (Set.Icc α1 α2) :=
    hMid_piece (cSh := 0) (sSh := -2) (cPh := 0) (sPh := 2) hL1.le h12 (h23.trans h3R).le
      (fun α hα => by
        have hαp : α ∈ Set.Icc 0 Real.pi := ⟨hα1_ioo.1.le.trans hα.1, hα.2.trans hα2_ioo.2.le⟩
        have hx1 : -(1 : ℝ) / 2 ≤ xFn α := hα1_x ▸ hxFn_strictMono.monotoneOn ⟨hα1_ioo.1.le, hα1_ioo.2.le⟩ hαp hα.1
        have hx2 : xFn α ≤ 0 := hα2_x ▸ hxFn_strictMono.monotoneOn hαp ⟨hα2_ioo.1.le, hα2_ioo.2.le⟩ hα.2
        dsimp [zFn]; rw [max_eq_right (by linarith), min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by linarith)]; ring)
      (fun α hα => by
        have hαp : α ∈ Set.Icc 0 Real.pi := ⟨hα1_ioo.1.le.trans hα.1.le, hα.2.le.trans hα2_ioo.2.le⟩
        have hx1 : -(1 : ℝ) / 2 ≤ xFn α := hα1_x ▸ hxFn_strictMono.monotoneOn ⟨hα1_ioo.1.le, hα1_ioo.2.le⟩ hαp hα.1.le
        have hx2 : xFn α ≤ 0 := hα2_x ▸ hxFn_strictMono.monotoneOn hαp ⟨hα2_ioo.1.le, hα2_ioo.2.le⟩ hα.2.le
        have habs : |xFn α| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [hx1], by linarith only [hx2]⟩
        refine ⟨by rw [abs_neg, abs_of_pos zero_lt_two]; linarith, by rw [abs_of_pos zero_lt_two]; linarith,
                by rw [zero_add, abs_mul, abs_of_pos zero_lt_two]; linarith⟩)
  have hM3 : StrictMonoOn (fun α => xFn α / (1 - zFn α)) (Set.Icc α2 α3) :=
    hMid_piece (cSh := 0) (sSh := 0) (cPh := 0) (sPh := 2) (hL1.trans h12).le h23 h3R.le
      (fun α hα => by
        have hαp : α ∈ Set.Icc 0 Real.pi := ⟨hα2_ioo.1.le.trans hα.1, hα.2.trans hα3_ioo.2.le⟩
        have hx1 : 0 ≤ xFn α := hα2_x ▸ hxFn_strictMono.monotoneOn ⟨hα2_ioo.1.le, hα2_ioo.2.le⟩ hαp hα.1
        have hx2 : xFn α ≤ (1 : ℝ) / 2 := hα3_x ▸ hxFn_strictMono.monotoneOn hαp ⟨hα3_ioo.1.le, hα3_ioo.2.le⟩ hα.2
        dsimp [zFn]; rw [max_eq_left (by linarith), min_eq_right zero_le_one, max_eq_right (by linarith), min_eq_right (by linarith)]; ring)
      (fun α hα => by
        have hαp : α ∈ Set.Icc 0 Real.pi := ⟨hα2_ioo.1.le.trans hα.1.le, hα.2.le.trans hα3_ioo.2.le⟩
        have hx1 : 0 ≤ xFn α := hα2_x ▸ hxFn_strictMono.monotoneOn ⟨hα2_ioo.1.le, hα2_ioo.2.le⟩ hαp hα.1.le
        have hx2 : xFn α ≤ (1 : ℝ) / 2 := hα3_x ▸ hxFn_strictMono.monotoneOn hαp ⟨hα3_ioo.1.le, hα3_ioo.2.le⟩ hα.2.le
        have habs : |xFn α| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hx2⟩
        refine ⟨by norm_num, by rw [abs_of_pos zero_lt_two]; linarith,
                by rw [zero_add, abs_mul, abs_of_pos zero_lt_two]; linarith⟩)
  have hM4 : StrictMonoOn (fun α => xFn α / (1 - zFn α)) (Set.Icc α3 αR) :=
    hMid_piece (cSh := 0) (sSh := 0) (cPh := 1) (sPh := 0) (hL1.trans (h12.trans h23)).le h3R le_rfl
      (fun α hα => by
        have hαp : α ∈ Set.Icc 0 Real.pi := ⟨hα3_ioo.1.le.trans hα.1, hα.2.trans hαR_ioo.2.le⟩
        have hxge : (1 : ℝ) / 2 ≤ xFn α := hα3_x ▸ hxFn_strictMono.monotoneOn ⟨hα3_ioo.1.le, hα3_ioo.2.le⟩ hαp hα.1
        dsimp [zFn]; rw [max_eq_left (by linarith), min_eq_right zero_le_one, max_eq_right (by linarith), min_eq_left (by linarith)]; ring)
      (fun _ _ => by norm_num)
  have hMid_q : StrictMonoOn (fun α => xFn α / (1 - zFn α)) (Set.Icc αL αR) :=
    strictMonoOn_union_Icc (strictMonoOn_union_Icc (strictMonoOn_union_Icc hM1 hM2) hM3) hM4
  have hMid : StrictMonoOn (fun α => let p := step6BotMap (bsPos o α); p 0 / ((-p 1) * cScale (p 0))) (Set.Icc αL αR) := by
    have hcf : 0 < capX false := lt_trans (by norm_num) hbXf_bd.1
    have hcx : 0 < 5 / capX false := div_pos (by norm_num) hcf
    have ht_eq : ∀ α ∈ Set.Icc αL αR,
        (let p := step6BotMap (bsPos o α); p 0 / ((-p 1) * cScale (p 0))) = (5 / capX false) * (xFn α / (1 - zFn α)) := fun α hα => by
      have hαp : α ∈ Set.Icc 0 Real.pi := ⟨hαL_ioo.1.le.trans hα.1, hα.2.trans hαR_ioo.2.le⟩
      have hx_le : |xFn α| ≤ xThr := abs_le.mpr
        ⟨hαL_x ▸ hxFn_strictMono.monotoneOn ⟨hαL_ioo.1.le, hαL_ioo.2.le⟩ hαp hα.1,
         hαR_x ▸ hxFn_strictMono.monotoneOn hαp ⟨hαR_ioo.1.le, hαR_ioo.2.le⟩ hα.2⟩
      have hph : phiX (xFn α) = xFn α / capX false := phiX_small_band (hx_le.trans (by dsimp [xThr]; linarith only [hbXf_bd.1]))
      have hph_le : |phiX (xFn α)| ≤ 2 / 5 := by
        rw [hph, abs_div, abs_of_pos hcf, div_le_iff₀ hcf]; dsimp [xThr] at hx_le; linarith only [hx_le]
      have hcs : cScale (phiX (xFn α)) = 1 / 5 := by
        unfold cScale; rw [max_eq_left hph_le, min_eq_right (by norm_num)]; norm_num
      rw [hstep_eq α hαp]; change phiX (xFn α) / (-(zFn α - 1) * cScale (phiX (xFn α))) = _; rw [hcs, hph]
      have h1z : 0 < 1 - zFn α := by linarith only [h1z_pos α hαp]
      have hden : 1 - zFn α ≠ 0 := h1z.ne'
      have hden2 : -(zFn α - 1) ≠ 0 := by linarith only [h1z]
      rw [div_div, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hcf.ne' (mul_ne_zero hden2 (by norm_num))) (mul_ne_zero hcf.ne' hden)]; ring
    intro a ha b hb' hab
    dsimp only; rw [ht_eq a ha, ht_eq b hb']
    exact mul_lt_mul_of_pos_left (hMid_q ha hb' hab) hcx
  exact strictMonoOn_union_Icc (strictMonoOn_union_Icc hLeft hMid) hRight

lemma strictMonoOn_botTSrcCore (o : Bool) : StrictMonoOn (botTSrcCore o) (Set.Icc (0 : ℝ) 4) := by
  have hθ := capΘ_pos o; have hz := z2Off_pos
  have h1 : StrictMonoOn (botTSrcCore o) (Set.Icc (0 : ℝ) 1) := by
    have ht_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        botTSrcCore o s = -2 / (1 - (preBodyMap 0 (reflectY (bfPos o (-1) ((1 - s) * capΘ o)))) 2) := fun s hs => by
      have hφ : (1 - s) * capΘ o ∈ Set.Icc 0 (capΘ o) := ⟨by nlinarith only [hs.2, hθ], by nlinarith only [hs.1, hθ]⟩
      have hp := preBody_bf_neg_eq o hφ
      have hx_band := phiX_neg_band hp.2.2.2.2.2.2.1 (by linarith [hp.2.2.2.2.2.2.2, hbXf_bd.2])
      have hcs : cScale (phiX ((preBodyMap 0 (reflectY (bfPos o (-1) ((1 - s) * capΘ o)))) 0)) =
          -phiX ((preBodyMap 0 (reflectY (bfPos o (-1) ((1 - s) * capΘ o)))) 0) / 2 := by
        rw [hp.1]
        change cScale (phiX (-(capX o * Real.cos _ + _ * Real.sin _))) = -phiX (-(capX o * Real.cos _ + _ * Real.sin _)) / 2
        rw [cScale_eq_half_abs' (by rw [abs_of_neg (by linarith only [hx_band.2])]; linarith only [hx_band.2])
              (by rw [abs_of_neg (by linarith only [hx_band.2])]; linarith only [hx_band.1]),
            abs_of_neg (by linarith only [hx_band.2])]
      have hy_pos : 0 < -(botPreCurve o s 1) := by linarith [(botPreCurve_bounds o ⟨hs.1, by linarith [hs.2]⟩).2.1]
      unfold botTSrcCore botPreCurve; simp only [hs.2, ↓reduceIte]
      change phiX ((preBodyMap 0 (reflectY (bfPos o (-1) ((1 - s) * capΘ o)))) 0) /
          (-((preBodyMap 0 (reflectY (bfPos o (-1) ((1 - s) * capΘ o)))) 2 - 1) *
            cScale (phiX ((preBodyMap 0 (reflectY (bfPos o (-1) ((1 - s) * capΘ o)))) 0))) = _
      rw [hcs]
      have h1z : 0 < 1 - (preBodyMap 0 (reflectY (bfPos o (-1) ((1 - s) * capΘ o)))) 2 := by
        have : -((preBodyMap 0 (reflectY (bfPos o (-1) ((1 - s) * capΘ o)))) 2 - 1) > 0 := by
          simpa [botPreCurve, hs.2, step6BotMap] using hy_pos
        linarith only [this]
      have hx_neg : -phiX ((preBodyMap 0 (reflectY (bfPos o (-1) ((1 - s) * capΘ o)))) 0) / 2 ≠ 0 := by
        rw [hp.1]; change -phiX (-(capX o * Real.cos _ + _ * Real.sin _)) / 2 ≠ 0; linarith only [hx_band.2]
      have hden2 : -((preBodyMap 0 (reflectY (bfPos o (-1) ((1 - s) * capΘ o)))) 2 - 1) ≠ 0 := by linarith only [h1z]
      rw [div_eq_div_iff (mul_ne_zero hden2 hx_neg) h1z.ne']; ring
    intro a ha b hb' hab
    rw [ht_eq a ha, ht_eq b hb']
    have hza : 0 < 1 - (preBodyMap 0 (reflectY (bfPos o (-1) ((1 - a) * capΘ o)))) 2 := by
      have h := (botPreCurve_bounds o ⟨ha.1, by linarith [ha.2]⟩).2.1
      simp only [botPreCurve, ha.2, ↓reduceIte, step6BotMap] at h; change _ - 1 ≤ -1 at h; linarith
    have hzb : 0 < 1 - (preBodyMap 0 (reflectY (bfPos o (-1) ((1 - b) * capΘ o)))) 2 := by
      have h := (botPreCurve_bounds o ⟨hb'.1, by linarith [hb'.2]⟩).2.1
      simp only [botPreCurve, hb'.2, ↓reduceIte, step6BotMap] at h; change _ - 1 ≤ -1 at h; linarith
    rw [div_lt_div_iff₀ hza hzb]
    have hlt := strictMonoOn_bf_neg_z1 o (a := (1 - b) * capΘ o) (b := (1 - a) * capΘ o)
      ⟨by nlinarith only [hb'.2, hθ], by nlinarith only [hb'.1, hθ]⟩
      ⟨by nlinarith only [ha.2, hθ], by nlinarith only [ha.1, hθ]⟩
      (by nlinarith only [hab, hθ])
    linarith only [hlt]
  have h2 : StrictMonoOn (botTSrcCore o) (Set.Icc (1 : ℝ) 2) := by
    have hx_band : -4 < phiX (capX2Bot o) ∧ phiX (capX2Bot o) ≤ -(2 : ℝ) / 5 := by
      apply phiX_neg_band
      · cases o <;> linarith [hbX2f_bd.1, hbX2t_bd.1]
      · cases o <;> linarith [hbXf_bd.2, hbX2f_bd.2, hbX2t_bd.2]
    have hcs : cScale (phiX (capX2Bot o)) = -phiX (capX2Bot o) / 2 := by
      rw [cScale_eq_half_abs' (by rw [abs_of_neg (by linarith)]; linarith) (by rw [abs_of_neg (by linarith)]; linarith),
          abs_of_neg (by linarith)]
    have ht_eq : ∀ s ∈ Set.Icc (1 : ℝ) 2,
        botTSrcCore o s = -2 / (1 + capZ o + (s - 1) * z2Off - (11 : ℝ) / 25 * capY2Bot o) := fun s hs => by
      have hr : (s - 1) * z2Off ∈ Set.Icc 0 z2Off := ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      have hcurve : botPreCurve o s = step6BotMap (brPos o ((s - 1) * z2Off)) := by
        unfold botPreCurve; rcases eq_or_lt_of_le hs.1 with rfl | hgt
        · simp only [le_rfl, ↓reduceIte, sub_self, zero_mul, brPos_zero]
        · simp [not_le.mpr hgt, hs.2]
      have hden_pos : 0 < 1 + capZ o + (s - 1) * z2Off - (11 : ℝ) / 25 * capY2Bot o := by
        have hsz : 0 ≤ (s - 1) * z2Off := mul_nonneg (by linarith [hs.1]) hz.le
        cases o <;> linarith only [hsz, hbZf_bd.1, hbZt_bd.1, hbY2f_bd.2, hbY2t_bd.2]
      unfold botTSrcCore; dsimp only; rw [hcurve]; unfold step6BotMap; rw [preBody_br_eq o hr]
      change phiX (capX2Bot o) / (-((-capZ o - (s - 1) * z2Off + (11 : ℝ) / 25 * capY2Bot o) - 1) * cScale (phiX (capX2Bot o))) = _
      rw [hcs]
      have hden2 : -((-capZ o - (s - 1) * z2Off + (11 : ℝ) / 25 * capY2Bot o) - 1) ≠ 0 := by linarith only [hden_pos]
      rw [div_eq_div_iff (mul_ne_zero hden2 (by linarith only [hx_band.2])) hden_pos.ne']; ring
    intro a ha b hb' _hab
    rw [ht_eq a ha, ht_eq b hb']
    have hda : 0 < 1 + capZ o + (a - 1) * z2Off - (11 : ℝ) / 25 * capY2Bot o := by
      have haz : 0 ≤ (a - 1) * z2Off := mul_nonneg (by linarith [ha.1]) hz.le
      cases o <;> linarith only [haz, hbZf_bd.1, hbZt_bd.1, hbY2f_bd.2, hbY2t_bd.2]
    have hdb : 0 < 1 + capZ o + (b - 1) * z2Off - (11 : ℝ) / 25 * capY2Bot o := by
      have hbz : 0 ≤ (b - 1) * z2Off := mul_nonneg (by linarith [hb'.1]) hz.le
      cases o <;> linarith only [hbz, hbZf_bd.1, hbZt_bd.1, hbY2f_bd.2, hbY2t_bd.2]
    rw [div_lt_div_iff₀ hda hdb]; nlinarith
  have h3 : StrictMonoOn (botTSrcCore o) (Set.Icc (2 : ℝ) 3) := by
    have hcurve : ∀ s ∈ Set.Icc (2 : ℝ) 3, botPreCurve o s = step6BotMap (bsPos o ((s - 2) * Real.pi)) := fun s hs => by
      unfold botPreCurve; rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · simp only [show ¬ (2 : ℝ) ≤ 1 by norm_num, le_rfl, ↓reduceIte, show (2 - 1 : ℝ) * z2Off = z2Off by ring,
          sub_self, zero_mul, bsPos_zero]
      · simp [show ¬ s ≤ 1 by linarith, not_le.mpr hgt, hs.2]
    intro a ha b hb' hab
    unfold botTSrcCore; rw [hcurve a ha, hcurve b hb']
    exact strictMonoOn_bs_t o
      ⟨by nlinarith [ha.1, Real.pi_pos], by nlinarith [ha.2, Real.pi_pos]⟩
      ⟨by nlinarith [hb'.1, Real.pi_pos], by nlinarith [hb'.2, Real.pi_pos]⟩
      (by nlinarith [Real.pi_pos])
  have h4 : StrictMonoOn (botTSrcCore o) (Set.Icc (3 : ℝ) 4) := by
    have hcurve : ∀ s ∈ Set.Icc (3 : ℝ) 4, botPreCurve o s = step6BotMap (bfPos o 1 ((s - 3) * capΘ o)) := fun s hs => by
      unfold botPreCurve; rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · simp only [show ¬ (3 : ℝ) ≤ 1 by norm_num, show ¬ (3 : ℝ) ≤ 2 by norm_num, le_rfl, ↓reduceIte,
          show (3 - 2 : ℝ) * Real.pi = Real.pi by ring, sub_self, zero_mul, bsPos_pi]
      · simp [show ¬ s ≤ 1 by linarith, show ¬ s ≤ 2 by linarith, not_le.mpr hgt]
    have hx_val : phiX (capX o) = if o then 3 else 1 := by cases o <;> simp [phiX_capX_false, phiX_capX_true]
    have hcs : cScale (phiX (capX o)) = phiX (capX o) / 2 := by
      rw [hx_val]; cases o <;> simp [cScale] <;> norm_num
    have ht_eq : ∀ s ∈ Set.Icc (3 : ℝ) 4,
        botTSrcCore o s = 2 / (1 - (preBodyMap 0 (reflectY (bfPos o 1 ((s - 3) * capΘ o)))) 2) := fun s hs => by
      have hφ : (s - 3) * capΘ o ∈ Set.Icc 0 (capΘ o) := ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      have hp := preBody_bf_pos_eq o hφ
      have hy_pos : 0 < -(botPreCurve o s 1) := by linarith [(botPreCurve_bounds o ⟨by linarith [hs.1], hs.2⟩).2.1]
      unfold botTSrcCore; dsimp only; rw [hcurve s hs]
      change phiX ((preBodyMap 0 (reflectY (bfPos o 1 ((s - 3) * capΘ o)))) 0) /
          (-((preBodyMap 0 (reflectY (bfPos o 1 ((s - 3) * capΘ o)))) 2 - 1) *
            cScale (phiX ((preBodyMap 0 (reflectY (bfPos o 1 ((s - 3) * capΘ o)))) 0))) = _
      have hx0 : (preBodyMap 0 (reflectY (bfPos o 1 ((s - 3) * capΘ o)))) 0 = capX o := by rw [hp]; rfl
      rw [hx0, hcs]
      have h1z : 0 < 1 - (preBodyMap 0 (reflectY (bfPos o 1 ((s - 3) * capΘ o)))) 2 := by
        rw [hcurve s hs, step6BotMap] at hy_pos; change 0 < -(_ - 1) at hy_pos; linarith only [hy_pos]
      have hx_pos : phiX (capX o) / 2 ≠ 0 := by rw [hx_val]; cases o <;> norm_num
      have hden2 : -((preBodyMap 0 (reflectY (bfPos o 1 ((s - 3) * capΘ o)))) 2 - 1) ≠ 0 := by linarith only [h1z]
      rw [div_eq_div_iff (mul_ne_zero hden2 hx_pos) h1z.ne']; ring
    intro a ha b hb' hab
    rw [ht_eq a ha, ht_eq b hb']
    have hza : 0 < 1 - (preBodyMap 0 (reflectY (bfPos o 1 ((a - 3) * capΘ o)))) 2 := by
      have h := (botPreCurve_bounds o ⟨by linarith [ha.1], ha.2⟩).2.1
      rw [hcurve a ha, step6BotMap] at h; change _ - 1 ≤ -1 at h; linarith
    have hzb : 0 < 1 - (preBodyMap 0 (reflectY (bfPos o 1 ((b - 3) * capΘ o)))) 2 := by
      have h := (botPreCurve_bounds o ⟨by linarith [hb'.1], hb'.2⟩).2.1
      rw [hcurve b hb', step6BotMap] at h; change _ - 1 ≤ -1 at h; linarith
    rw [div_lt_div_iff₀ hza hzb]
    have hlt := strictMonoOn_bf_pos_z1 o (a := (a - 3) * capΘ o) (b := (b - 3) * capΘ o)
      ⟨by nlinarith only [ha.1, hθ], by nlinarith only [ha.2, hθ]⟩
      ⟨by nlinarith only [hb'.1, hθ], by nlinarith only [hb'.2, hθ]⟩
      (by nlinarith only [hab, hθ])
    linarith only [hlt]
  exact strictMonoOn_union_Icc (strictMonoOn_union_Icc (strictMonoOn_union_Icc h1 h2) h3) h4

noncomputable def botTSrc (o : Bool) (s : ℝ) : ℝ :=
  if s ≤ 0 then -2 + s else if s ≤ 4 then botTSrcCore o s else 2 + (s - 4)

lemma continuous_botTSrc (o : Bool) : Continuous (botTSrc o) := by
  have hcCore : ContinuousOn (botTSrcCore o) (Set.Icc (0 : ℝ) 4) := by
    unfold botTSrcCore
    refine ((continuous_proj3 0).comp (continuous_botPreCurve o)).continuousOn.div
      ((((continuous_proj3 1).comp (continuous_botPreCurve o)).neg.mul
        (continuous_cScale.comp ((continuous_proj3 0).comp (continuous_botPreCurve o)))).continuousOn)
      fun s hs => mul_ne_zero (by linarith [(botPreCurve_bounds o hs).2.1]) (cScale_pos _).ne'
  have hb := botTSrcCore_bdy o
  have h1 : ContinuousOn (botTSrc o) (Set.Iic (0 : ℝ)) :=
    (continuous_const.add continuous_id : Continuous (fun s : ℝ => (-2 : ℝ) + s)).continuousOn.congr fun s hs => by
      unfold botTSrc; simp [Set.mem_Iic.mp hs]
  have h2 : ContinuousOn (botTSrc o) (Set.Icc (0 : ℝ) 4) :=
    hcCore.congr fun s hs => by
      unfold botTSrc; rcases eq_or_lt_of_le hs.1 with rfl | hp
      · simp [hb.1]
      · simp [not_le.mpr hp, hs.2]
  have h3 : ContinuousOn (botTSrc o) (Set.Ici (4 : ℝ)) :=
    (continuous_const.add (continuous_id.sub continuous_const) : Continuous (fun s : ℝ => (2 : ℝ) + (s - 4))).continuousOn.congr fun s hs => by
      unfold botTSrc; rcases eq_or_lt_of_le hs with rfl | hp
      · simp [hb.2]
      · simp [show ¬ s ≤ 0 by linarith, not_le.mpr hp]
  have hun : (Set.Iic (0 : ℝ) ∪ Set.Icc 0 4) ∪ Set.Ici 4 = Set.univ := by
    ext s; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_univ, iff_true]
    by_cases h0 : s ≤ 0; · exact Or.inl (Or.inl h0)
    by_cases h4 : s ≤ 4; · exact Or.inl (Or.inr ⟨by linarith, h4⟩)
    exact Or.inr (by linarith)
  rw [← continuousOn_univ, ← hun]
  exact ((h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc).union_of_isClosed h3 (isClosed_Iic.union isClosed_Icc) isClosed_Ici)

lemma strictMono_botTSrc (o : Bool) : StrictMono (botTSrc o) := by
  have hm := strictMonoOn_botTSrcCore o; have hb := botTSrcCore_bdy o
  intro a b hab; unfold botTSrc
  by_cases ha0 : a ≤ 0
  · simp only [ha0, ↓reduceIte]
    by_cases hb0 : b ≤ 0
    · simp only [hb0, ↓reduceIte]; linarith
    · simp only [hb0, ↓reduceIte]
      by_cases hb4 : b ≤ 4
      · simp only [hb4, ↓reduceIte]
        linarith [hm ⟨le_rfl, by norm_num⟩ ⟨by linarith, hb4⟩ (by linarith), hb.1]
      · simp only [hb4, ↓reduceIte]; linarith
  · simp only [ha0, ↓reduceIte]
    have hb0 : ¬ b ≤ 0 := by linarith
    simp only [hb0, ↓reduceIte]
    by_cases ha4 : a ≤ 4
    · simp only [ha4, ↓reduceIte]
      by_cases hb4 : b ≤ 4
      · simp only [hb4, ↓reduceIte]
        exact hm ⟨by linarith, ha4⟩ ⟨by linarith, hb4⟩ hab
      · simp only [hb4, ↓reduceIte]
        rcases eq_or_lt_of_le ha4 with rfl | hlt
        · rw [hb.2]; linarith
        · linarith [hm ⟨by linarith, ha4⟩ ⟨by norm_num, le_rfl⟩ hlt, hb.2]
    · simp only [ha4, ↓reduceIte, show ¬ b ≤ 4 by linarith]; linarith

private lemma hFan_botPreCurve (o : Bool) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 4) :
    let p := botPreCurve o s
    let t := botTSrcCore o s
    let w := (2 / Real.sqrt 5) * (-p 1) * cScale (p 0)
    hFan p = mkPt (t * w) (-w) (p 2) := by
  set p := botPreCurve o s
  have hbd := botPreCurve_bounds o hs
  have hcm := strictMonoOn_botTSrcCore o; have hcb := botTSrcCore_bdy o
  have ht_lo : -2 ≤ botTSrcCore o s := hcb.1 ▸ hcm.monotoneOn ⟨le_rfl, by norm_num⟩ hs hs.1
  have ht_hi : botTSrcCore o s ≤ 2 := hcb.2 ▸ hcm.monotoneOn hs ⟨by norm_num, le_rfl⟩ hs.2
  have hc_pos : 0 < cScale (p 0) := cScale_pos _
  have hy_pos : 0 < -p 1 := by linarith [hbd.2.1]
  have habs_t : |p 0| ≤ 2 * (-p 1 * cScale (p 0)) := by
    have h1 : |botTSrcCore o s| ≤ 2 := abs_le.mpr ⟨ht_lo, ht_hi⟩
    unfold botTSrcCore at h1; dsimp only at h1
    rw [abs_div, abs_of_pos (mul_pos hy_pos hc_pos), div_le_iff₀ (mul_pos hy_pos hc_pos)] at h1
    exact h1
  have hrf : rFactor (p 0) (p 1 * cScale (p 0)) = 2 / Real.sqrt 5 := by
    have hr_pos : 0 < Real.sqrt (p 0 ^ 2 + (p 1 * cScale (p 0)) ^ 2) :=
      Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero (by linarith) hc_pos.ne')))
    have hle : |p 0| / Real.sqrt (p 0 ^ 2 + (p 1 * cScale (p 0)) ^ 2) ≤ 2 / Real.sqrt 5 := by
      rw [div_le_div_iff₀ hr_pos (by positivity)]
      have hsq : (|p 0| * Real.sqrt 5) ^ 2 ≤ (2 * Real.sqrt (p 0 ^ 2 + (p 1 * cScale (p 0)) ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
        have h2 := mul_self_le_mul_self (abs_nonneg (p 0)) habs_t
        rw [← sq, sq_abs] at h2; nlinarith
      nlinarith [mul_nonneg (abs_nonneg (p 0)) (Real.sqrt_nonneg 5), hr_pos]
    have hle1 : 2 / Real.sqrt 5 ≤ 1 := (div_le_one (by positivity)).mpr
      (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5])
    unfold rFactor; simp only [hr_pos.ne', ↓reduceIte, min_eq_right (hle.trans hle1), max_eq_left hle]
  change hFanS 1 p = _; unfold hFanS botTSrcCore; dsimp only
  rw [show cScaleS 1 (p 0) = cScale (p 0) by unfold cScaleS; simp,
      show rFactorS 1 (p 0) (p 1 * cScale (p 0)) = 2 / Real.sqrt 5 by unfold rFactorS; simp [hrf]]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]; dsimp only [p] at hc_pos hy_pos ⊢
    field_simp [(by linarith : botPreCurve o s 1 ≠ 0), (by linarith : -botPreCurve o s 1 ≠ 0), hc_pos.ne', (by positivity : Real.sqrt 5 ≠ 0)]
  · simp only [Fin.mk_one, Matrix.cons_val_one]; ring
  · rfl

lemma exists_bot_graphs :
    ∃ (wIn wOut zIn zOut : ℝ → ℝ),
      Continuous wIn ∧ Continuous wOut ∧ Continuous zIn ∧ Continuous zOut ∧
      (wIn (-2) = 1 / Real.sqrt 5 ∧ wIn 2 = 1 / Real.sqrt 5) ∧
      (wOut (-2) = 3 / Real.sqrt 5 ∧ wOut 2 = 3 / Real.sqrt 5) ∧
      (zIn (-2) = 0 ∧ zIn 2 = 0) ∧
      (zOut (-2) = 0 ∧ zOut 2 = 0) ∧
      (∀ t ∈ Set.Icc (-2 : ℝ) 2, (1 : ℝ) / 10 < wIn t ∧ wIn t < 200 ∧
        (1 : ℝ) / 10 < wOut t ∧ wOut t < 200) ∧
      (∀ t ∈ Set.Icc (-2 : ℝ) 2, wIn t < wOut t) ∧
      (∀ t ∈ Set.Icc (-2 : ℝ) 2, |zIn t| < 50 ∧ |zOut t| < 50) ∧
      hFan '' preFanBotInSet = {q | ∃ t ∈ Set.Icc (-2 : ℝ) 2, q = mkPt (t * wIn t) (-wIn t) (zIn t)} ∧
      hFan '' preFanBotOutSet = {q | ∃ t ∈ Set.Icc (-2 : ℝ) 2, q = mkPt (t * wOut t) (-wOut t) (zOut t)} := by
  have hinv_one : ∀ o, ∃ sF : ℝ → ℝ, Continuous sF ∧
      (∀ s, sF (botTSrc o s) = s) ∧ (∀ t, botTSrc o (sF t) = t) := fun o => by
    have hsurj : Function.Surjective (botTSrc o) := fun y => by
      by_cases h1 : y ≤ -2
      · exact ⟨y + 2, by unfold botTSrc; simp [show y + 2 ≤ 0 by linarith]⟩
      · by_cases h2 : y ≤ 2
        · rcases intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 4) (continuous_botTSrc o).continuousOn
            (by rw [show botTSrc o 0 = -2 by unfold botTSrc; simp,
                    show botTSrc o 4 = 2 by unfold botTSrc; simp [(botTSrcCore_bdy o).2]]
                exact ⟨by linarith, h2⟩) with ⟨s, _, hs⟩
          exact ⟨s, hs⟩
        · exact ⟨y + 2, by unfold botTSrc; simp [show ¬ y + 2 ≤ 0 by linarith, show ¬ y + 2 ≤ 4 by linarith]; ring⟩
    rcases continuous_param_inv (f := fun _ : Unit => botTSrc o) ((continuous_botTSrc o).comp continuous_snd)
      (fun _ => strictMono_botTSrc o) (fun _ => hsurj) with ⟨g, hgc, hgl, hgr⟩
    exact ⟨fun t => g () t, hgc.comp (continuous_const.prodMk continuous_id), fun s => hgl () s, fun t => hgr () t⟩
  rcases hinv_one false with ⟨sIn, hsIn_c, hsIn_l, hsIn_r⟩
  rcases hinv_one true with ⟨sOut, hsOut_c, hsOut_l, hsOut_r⟩
  let wFn : Bool → (ℝ → ℝ) → ℝ → ℝ := fun o sF t =>
    (2 / Real.sqrt 5) * (-botPreCurve o (sF t) 1) * cScale (botPreCurve o (sF t) 0)
  let zFn : Bool → (ℝ → ℝ) → ℝ → ℝ := fun o sF t => botPreCurve o (sF t) 2
  have hb04 : ∀ o, botTSrc o 0 = -2 ∧ botTSrc o 4 = 2 := fun o =>
    ⟨by unfold botTSrc; simp, by unfold botTSrc; simp [(botTSrcCore_bdy o).2]⟩
  have hs_mem : ∀ o (sF : ℝ → ℝ), (∀ t, botTSrc o (sF t) = t) →
      ∀ t ∈ Set.Icc (-2 : ℝ) 2, sF t ∈ Set.Icc (0 : ℝ) 4 ∧ botTSrcCore o (sF t) = t := fun o sF hgr t ht => by
    have hge : 0 ≤ sF t := (strictMono_botTSrc o).le_iff_le.mp (by rw [(hb04 o).1, hgr]; exact ht.1)
    have hle : sF t ≤ 4 := (strictMono_botTSrc o).le_iff_le.mp (by rw [(hb04 o).2, hgr]; exact ht.2)
    have hcore : botTSrcCore o (sF t) = t := by
      have h := hgr t; unfold botTSrc at h
      by_cases hz : sF t ≤ 0
      · have hs0 : sF t = 0 := le_antisymm hz hge; rw [hs0] at h ⊢; simp at h; rw [(botTSrcCore_bdy o).1]; linarith
      · simp only [hz, hle, ↓reduceIte] at h; exact h
    exact ⟨⟨hge, hle⟩, hcore⟩
  have hs_pts : ∀ o (sF : ℝ → ℝ), (∀ s, sF (botTSrc o s) = s) → sF (-2) = 0 ∧ sF 2 = 4 := fun o sF hgl =>
    ⟨(hb04 o).1 ▸ hgl 0, (hb04 o).2 ▸ hgl 4⟩
  have hw_c : ∀ o (sF : ℝ → ℝ), Continuous sF → Continuous (wFn o sF) := fun o sF hsFc =>
    (continuous_const.mul ((continuous_proj3 1).comp ((continuous_botPreCurve o).comp hsFc)).neg).mul
      (continuous_cScale.comp ((continuous_proj3 0).comp ((continuous_botPreCurve o).comp hsFc)))
  have hw_bd : ∀ o (sF : ℝ → ℝ), (∀ t, botTSrc o (sF t) = t) →
      ∀ t ∈ Set.Icc (-2 : ℝ) 2, (1 : ℝ) / 10 < wFn o sF t ∧ wFn o sF t < 200 := fun o sF hgr t ht => by
    have hbd := botPreCurve_bounds o (hs_mem o sF hgr t ht).1
    have h5_lt : Real.sqrt 5 < 3 := by
      rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h5_gt : 2 < Real.sqrt 5 := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hc_lo := cScale_ge_fifth (botPreCurve o (sF t) 0)
    have hc_hi : cScale (botPreCurve o (sF t) 0) ≤ 2 := by
      unfold cScale; linarith [min_le_left (4 : ℝ) (max ((2 : ℝ) / 5) |botPreCurve o (sF t) 0|)]
    dsimp only [wFn]
    exact ⟨by have h25 : (2 : ℝ) / 3 < 2 / Real.sqrt 5 := (div_lt_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith)
              have h1 : (2 : ℝ) / 3 < (2 / Real.sqrt 5) * (-botPreCurve o (sF t) 1) := by nlinarith [hbd.2.1, h25]
              nlinarith [hc_lo, h1],
           by have h25 : 2 / Real.sqrt 5 < 1 := (div_lt_one (by positivity)).mpr (by linarith)
              have h1 : (2 / Real.sqrt 5) * (-botPreCurve o (sF t) 1) < 25 := by nlinarith [hbd.2.2.1, hbd.2.1, h25]
              nlinarith [hc_hi, h1]⟩
  have himg_one : ∀ o (sF : ℝ → ℝ), (∀ s, sF (botTSrc o s) = s) → (∀ t, botTSrc o (sF t) = t) →
      hFan '' (if o then preFanBotOutSet else preFanBotInSet) =
        {q | ∃ t ∈ Set.Icc (-2 : ℝ) 2, q = mkPt (t * wFn o sF t) (-wFn o sF t) (zFn o sF t)} := fun o sF hgl hgr => by
    rw [← botPreCurve_image o, ← Set.image_comp]; ext q; refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩
      have hts_eq : botTSrc o s = botTSrcCore o s := by
        unfold botTSrc; rcases eq_or_lt_of_le hs.1 with rfl | hp
        · simp [(botTSrcCore_bdy o).1]
        · simp [not_le.mpr hp, hs.2]
      have ht_mem : botTSrcCore o s ∈ Set.Icc (-2 : ℝ) 2 :=
        ⟨(botTSrcCore_bdy o).1 ▸ (strictMonoOn_botTSrcCore o).monotoneOn ⟨le_rfl, by norm_num⟩ hs hs.1,
         (botTSrcCore_bdy o).2 ▸ (strictMonoOn_botTSrcCore o).monotoneOn hs ⟨by norm_num, le_rfl⟩ hs.2⟩
      refine ⟨botTSrcCore o s, ht_mem, ?_⟩
      have hs_back : sF (botTSrcCore o s) = s := by rw [← hts_eq, hgl s]
      dsimp [wFn, zFn]; rw [hs_back]; exact hFan_botPreCurve o hs
    · rintro ⟨t, ht, rfl⟩
      have hm := hs_mem o sF hgr t ht
      refine ⟨sF t, hm.1, ?_⟩
      change hFan (botPreCurve o (sF t)) = _
      have hf := hFan_botPreCurve o hm.1; rw [hm.2] at hf; exact hf
  have h5_pos : 0 < 2 / Real.sqrt 5 := by positivity
  refine ⟨wFn false sIn, wFn true sOut, zFn false sIn, zFn true sOut,
    hw_c false sIn hsIn_c, hw_c true sOut hsOut_c,
    (continuous_proj3 2).comp ((continuous_botPreCurve false).comp hsIn_c),
    (continuous_proj3 2).comp ((continuous_botPreCurve true).comp hsOut_c),
    ⟨by dsimp [wFn]; rw [(hs_pts false sIn hsIn_l).1, (botPreCurve_ends false).1]; norm_num [cScale, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons],
     by dsimp [wFn]; rw [(hs_pts false sIn hsIn_l).2, (botPreCurve_ends false).2]; norm_num [cScale, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]⟩,
    ⟨by dsimp [wFn]; rw [(hs_pts true sOut hsOut_l).1, (botPreCurve_ends true).1]; norm_num [cScale, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons],
     by dsimp [wFn]; rw [(hs_pts true sOut hsOut_l).2, (botPreCurve_ends true).2]; norm_num [cScale, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]⟩,
    ⟨by dsimp [zFn]; rw [(hs_pts false sIn hsIn_l).1, (botPreCurve_ends false).1]; rfl,
     by dsimp [zFn]; rw [(hs_pts false sIn hsIn_l).2, (botPreCurve_ends false).2]; rfl⟩,
    ⟨by dsimp [zFn]; rw [(hs_pts true sOut hsOut_l).1, (botPreCurve_ends true).1]; rfl,
     by dsimp [zFn]; rw [(hs_pts true sOut hsOut_l).2, (botPreCurve_ends true).2]; rfl⟩,
    fun t ht => ⟨(hw_bd false sIn hsIn_r t ht).1, (hw_bd false sIn hsIn_r t ht).2,
                 (hw_bd true sOut hsOut_r t ht).1, (hw_bd true sOut hsOut_r t ht).2⟩,
    fun t ht => ?_,
    fun t ht => ⟨(botPreCurve_bounds false (hs_mem false sIn hsIn_r t ht).1).2.2.2.1,
                 (botPreCurve_bounds true (hs_mem true sOut hsOut_r t ht).1).2.2.2.1⟩,
    by simpa using himg_one false sIn hsIn_l hsIn_r,
    by simpa using himg_one true sOut hsOut_l hsOut_r⟩
  -- Global separation wIn t < wOut t on [-2, 2]
  have hmIn := hs_mem false sIn hsIn_r t ht; have hmOut := hs_mem true sOut hsOut_r t ht
  have hbdIn := botPreCurve_bounds false hmIn.1; have hbdOut := botPreCurve_bounds true hmOut.1
  set pIn := botPreCurve false (sIn t); set pOut := botPreCurve true (sOut t)
  by_cases hside : sOut t ≤ 2 ∨ 3 ≤ sOut t
  · have hxOut : (3 : ℝ) / 2 < |pOut 0| := (hbdOut.2.2.2.2.2 rfl).1 hside
    have hxIn : |pIn 0| < (3 : ℝ) / 2 := (hbdIn.2.2.2.2.1 rfl).1
    have ht_id : ∀ (p : R3), 0 < -p 1 → p 0 / ((-p 1) * cScale (p 0)) = t →
        |t| * ((2 / Real.sqrt 5) * (-p 1) * cScale (p 0)) = (2 / Real.sqrt 5) * |p 0| := fun p hy hteq => by
      have hc := cScale_pos (p 0)
      rw [← hteq, abs_div, abs_of_pos (mul_pos hy hc)]
      field_simp [hy.ne', (by linarith : p 1 ≠ 0), hc.ne', (by positivity : Real.sqrt 5 ≠ 0)]
    have hIn_eq := ht_id pIn (by linarith [hbdIn.2.1]) hmIn.2
    have hOut_eq := ht_id pOut (by linarith [hbdOut.2.1]) hmOut.2
    have ht_pos : 0 < |t| := by
      have : |pOut 0| > 0 := by linarith
      rw [← hmOut.2]; unfold botTSrcCore; dsimp only
      rw [abs_div, abs_of_pos (mul_pos (by linarith [hbdOut.2.1]) (cScale_pos _))]
      exact div_pos (by simpa [pOut] using this) (mul_pos (by linarith [hbdOut.2.1]) (cScale_pos _))
    dsimp only [wFn]
    nlinarith [mul_lt_mul_of_pos_left (hxIn.trans hxOut) h5_pos, hIn_eq, hOut_eq]
  · push Not at hside
    have hyOut : pOut 1 < -9 := (hbdOut.2.2.2.2.2 rfl).2 hside.1 hside.2
    have hyIn : -(15 : ℝ) / 2 < pIn 1 := (hbdIn.2.2.2.2.1 rfl).2
    have ht_lt : |t| < 2 / 9 := by
      have hle2 := abs_le_two_cScale hbdOut.1.le
      rw [← hmOut.2]; unfold botTSrcCore; dsimp only
      have hc := cScale_pos (pOut 0)
      rw [abs_div, abs_of_pos (mul_pos (by linarith [hbdOut.2.1]) hc), div_lt_div_iff₀ (mul_pos (by linarith [hbdOut.2.1]) hc) (by norm_num)]
      nlinarith
    have hxIn_lt : |pIn 0| < 2 / 5 := by
      by_contra hge; push Not at hge
      have hcs : cScale (pIn 0) = |pIn 0| / 2 := cScale_eq_half_abs' hge hbdIn.1.le
      have ht_ge : (4 : ℝ) / 15 < |t| := by
        rw [← hmIn.2]; unfold botTSrcCore; dsimp only
        rw [abs_div, abs_of_pos (mul_pos (by linarith [hbdIn.2.1]) (cScale_pos _)), hcs]
        have hax : 0 < |pIn 0| := by linarith
        rw [div_lt_div_iff₀ (by norm_num) (mul_pos (by linarith [hbdIn.2.1]) (by linarith))]; nlinarith
      linarith
    have hcIn : cScale (pIn 0) = 1 / 5 := by
      unfold cScale; rw [max_eq_left hxIn_lt.le, min_eq_right (by norm_num)]; norm_num
    have hcOut := cScale_ge_fifth (pOut 0)
    dsimp only [wFn]; rw [hcIn]
    have hcmp : (-pIn 1) * ((1 : ℝ) / 5) < (-pOut 1) * cScale (pOut 0) := by nlinarith only [hyIn, hyOut, hcOut]
    rw [mul_assoc, mul_assoc]
    exact mul_lt_mul_of_pos_left hcmp h5_pos

end TightKnotC22b
