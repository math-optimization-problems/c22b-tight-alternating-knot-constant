module

public import C22b.IsotopyBotModelTor


@[expose] public section

open Real

namespace TightKnotC22b


noncomputable def botPreCurve (o : Bool) (s : ℝ) : R3 :=
  if s ≤ 1 then step6BotMap (bfPos o (-1) ((1 - s) * capΘ o))
  else if s ≤ 2 then step6BotMap (bsPos o ((s - 1) * Real.pi))
  else step6BotMap (bfPos o 1 ((s - 2) * capΘ o))

private lemma bf_bs_join (o : Bool) :
    bfPos o (-1) 0 = bsPos o 0 ∧ bfPos o 1 0 = bsPos o Real.pi := by
  constructor <;> (rw [bfPos_zero]; ext i; fin_cases i <;> simp [bsPos])

lemma continuous_botPreCurve (o : Bool) : Continuous (botPreCurve o) := by
  unfold botPreCurve
  have hs6 : Continuous step6BotMap :=
    continuous_toLp3 (continuous_phiX.comp (continuous_proj3 0))
      ((continuous_proj3 2).sub continuous_const) ((continuous_proj3 1).div_const _)
  have hbf : ∀ cs : Int, Continuous (bfPos o cs) := fun cs =>
    continuous_toLp3 continuous_const
      (continuous_const.mul (continuous_const.sub Real.continuous_cos))
      (continuous_const.mul (continuous_const.sub Real.continuous_sin))
  have hbs : Continuous (bsPos o) :=
    continuous_toLp3 (Real.continuous_cos.neg.mul continuous_const)
      (Real.continuous_cos.mul continuous_const)
      (continuous_const.sub (continuous_const.mul Real.continuous_sin))
  have htail : Continuous (fun s : ℝ => if s ≤ 2 then step6BotMap (bsPos o ((s - 1) * Real.pi))
      else step6BotMap (bfPos o 1 ((s - 2) * capΘ o))) :=
    Continuous.if_le
      (hs6.comp (hbs.comp ((continuous_id.sub continuous_const).mul continuous_const)))
      (hs6.comp ((hbf 1).comp ((continuous_id.sub continuous_const).mul continuous_const)))
      continuous_id continuous_const fun s hs => by
        subst hs; congr 1
        rw [show (2 - 1 : ℝ) * Real.pi = Real.pi by ring, show (2 - 2 : ℝ) * capΘ o = 0 by ring, (bf_bs_join o).2]
  exact Continuous.if_le
    (hs6.comp ((hbf (-1)).comp ((continuous_const.sub continuous_id).mul continuous_const)))
    htail continuous_id continuous_const fun s hs => by
      subst hs; simp only [show (1 : ℝ) ≤ 2 by norm_num, ↓reduceIte]; congr 1
      rw [show (1 - 1 : ℝ) * capΘ o = 0 by ring, show (1 - 1 : ℝ) * Real.pi = 0 by ring, (bf_bs_join o).1]

lemma botPreCurve_image (o : Bool) :
    botPreCurve o '' Set.Icc (0 : ℝ) 3 = if o then preFanBotOutSet else preFanBotInSet := by
  have hθ := capΘ_pos o
  have hseg1 : botPreCurve o '' Set.Icc (0 : ℝ) 1 = step6BotMap '' (bfPos o (-1) '' Set.Icc 0 (capΘ o)) := by
    ext q; refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, ⟨(1 - s) * capΘ o, ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩, rfl⟩, by simp [botPreCurve, hs.2]⟩
    · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
      have hs1 : 1 - φ / capΘ o ≤ 1 := by linarith [div_nonneg hφ.1 hθ.le]
      refine ⟨1 - φ / capΘ o, ⟨by linarith [(div_le_one hθ).mpr hφ.2], hs1⟩, ?_⟩
      unfold botPreCurve; simp only [hs1, ↓reduceIte]; congr 2; field_simp [hθ.ne']; ring
  have hseg2 : botPreCurve o '' Set.Icc (1 : ℝ) 2 = step6BotMap '' (bsPos o '' Set.Icc 0 Real.pi) := by
    ext q; refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨_, ⟨(s - 1) * Real.pi, ⟨by nlinarith [hs.1, Real.pi_pos], by nlinarith [hs.2, Real.pi_pos]⟩, rfl⟩, ?_⟩
      unfold botPreCurve; by_cases h1 : s ≤ 1
      · have hs1 : s = 1 := le_antisymm h1 hs.1; subst hs1
        simp only [le_rfl, ↓reduceIte, sub_self, zero_mul, (bf_bs_join o).1]
      · simp [h1, hs.2]
    · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
      have hs2 : 1 + α / Real.pi ≤ 2 := by linarith [(div_le_one Real.pi_pos).mpr hα.2]
      refine ⟨1 + α / Real.pi, ⟨by linarith [div_nonneg hα.1 Real.pi_pos.le], hs2⟩, ?_⟩
      unfold botPreCurve; rcases eq_or_lt_of_le hα.1 with rfl | hpos
      · simp only [zero_div, add_zero, le_rfl, ↓reduceIte, sub_self, zero_mul, (bf_bs_join o).1]
      · have hgt : 1 < 1 + α / Real.pi := by linarith [div_pos hpos Real.pi_pos]
        simp only [not_le.mpr hgt, hs2, ↓reduceIte]; congr 2; field_simp [Real.pi_ne_zero]; ring
  have hseg3 : botPreCurve o '' Set.Icc (2 : ℝ) 3 = step6BotMap '' (bfPos o 1 '' Set.Icc 0 (capΘ o)) := by
    ext q; refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨_, ⟨(s - 2) * capΘ o, ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, rfl⟩, ?_⟩
      unfold botPreCurve; by_cases h2 : s ≤ 2
      · have hs2 : s = 2 := le_antisymm h2 hs.1; subst hs2
        simp only [show ¬ (2 : ℝ) ≤ 1 by norm_num, le_rfl, ↓reduceIte, sub_self, zero_mul,
          show (2 - 1 : ℝ) * Real.pi = Real.pi by ring, (bf_bs_join o).2]
      · simp [show ¬ s ≤ 1 by linarith, h2]
    · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
      refine ⟨2 + φ / capΘ o, ⟨by linarith [div_nonneg hφ.1 hθ.le], by linarith [(div_le_one hθ).mpr hφ.2]⟩, ?_⟩
      unfold botPreCurve; rcases eq_or_lt_of_le hφ.1 with rfl | hpos
      · simp only [zero_div, add_zero, show ¬ (2 : ℝ) ≤ 1 by norm_num, le_rfl, ↓reduceIte,
          show (2 - 1 : ℝ) * Real.pi = Real.pi by ring, (bf_bs_join o).2]
      · have hgt : 2 < 2 + φ / capΘ o := by linarith [div_pos hpos hθ]
        simp only [show ¬ 2 + φ / capΘ o ≤ 1 by linarith, not_le.mpr hgt, ↓reduceIte]
        congr 2; field_simp [hθ.ne']; ring
  have hun : Set.Icc (0 : ℝ) 3 = (Set.Icc 0 1 ∪ Set.Icc 1 2) ∪ Set.Icc 2 3 := by
    rw [Set.Icc_union_Icc_eq_Icc zero_le_one (by norm_num), Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  rw [hun, Set.image_union, Set.image_union, hseg1, hseg2, hseg3, ← Set.image_union, ← Set.image_union]
  cases o <;> rfl

lemma botPreCurve_symm (o : Bool) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 3) :
    botPreCurve o (3 - s) = mkPt (-botPreCurve o s 0) (botPreCurve o s 1) (-botPreCurve o s 2) := by
  unfold botPreCurve
  by_cases h1 : s ≤ 1
  · rcases eq_or_lt_of_le h1 with rfl | hlt
    · simp only [show (3 - 1 : ℝ) = 2 by norm_num, show ¬ (2 : ℝ) ≤ 1 by norm_num, le_rfl, ↓reduceIte,
        sub_self, zero_mul, show (2 - 1 : ℝ) * Real.pi = Real.pi by ring, bfPos_zero]
      ext i; fin_cases i <;> simp [step6BotMap, bsPos, phiX_neg, neg_div]
    · simp only [h1, show ¬ 3 - s ≤ 1 by linarith, show ¬ 3 - s ≤ 2 by linarith, ↓reduceIte,
        show (3 - s) - 2 = 1 - s by ring]
      ext i; fin_cases i <;> simp [step6BotMap, bfPos, phiX_neg]; ring
  · by_cases h2 : s ≤ 2
    · rcases eq_or_lt_of_le h2 with rfl | hlt
      · simp only [show (3 - 2 : ℝ) = 1 by norm_num, le_rfl, show ¬ (2 : ℝ) ≤ 1 by norm_num, ↓reduceIte,
          sub_self, zero_mul, show (2 - 1 : ℝ) * Real.pi = Real.pi by ring, bfPos_zero]
        ext i; fin_cases i <;> simp [step6BotMap, bsPos, phiX_neg, neg_div]
      · simp only [h1, h2, show ¬ 3 - s ≤ 1 by linarith, show 3 - s ≤ 2 by linarith, ↓reduceIte,
          show (3 - s - 1) * Real.pi = Real.pi - (s - 1) * Real.pi by ring]
        ext i; fin_cases i <;> simp [step6BotMap, bsPos, phiX_neg, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]
    · simp only [h1, h2, show 3 - s ≤ 1 by linarith, ↓reduceIte, show 1 - (3 - s) = s - 2 by ring]
      ext i; fin_cases i <;> simp [step6BotMap, bfPos, phiX_neg]; ring

lemma botPreCurve_bounds (o : Bool) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 3) :
    |botPreCurve o s 0| ≤ 3 ∧ botPreCurve o s 1 ≤ -1 ∧
    -(1 + capZ o + capD o) ≤ botPreCurve o s 1 ∧ |botPreCurve o s 2| < 50 := by
  have hq := capQ_pos o; have hθ0 := capΘ_pos o; have hθ1 := capΘ_lt_pi_half o
  have hcrad : 1 < cRad := by unfold cRad; linarith [capX_sep_gt_two]
  have hYbd : |capY o| < 20 := by
    cases o
    · rw [abs_of_pos capY_in_pos]; linarith [capY_in_lt_tenth]
    · rw [abs_of_neg (by linarith [capY_out_lt_neg_five])]; linarith [capY_out_gt_neg20]
  have hXle : |phiX (capX o)| ≤ 3 := by cases o <;> [rw [phiX_capX_false]; rw [phiX_capX_true]] <;> norm_num
  have hXpos : 0 < capX o := by cases o <;> [linarith [capX_in_gt_two]; linarith [capX_out_gt_one]]
  have hfil : ∀ (cs : Int) (φ : ℝ), (cs = 1 ∨ cs = -1) → φ ∈ Set.Icc 0 (capΘ o) →
      |step6BotMap (bfPos o cs φ) 0| ≤ 3 ∧ step6BotMap (bfPos o cs φ) 1 ≤ -1 ∧
      -(1 + capZ o + capD o) ≤ step6BotMap (bfPos o cs φ) 1 ∧ |step6BotMap (bfPos o cs φ) 2| < 50 := by
    intro cs φ hcs hφ
    have hsin_le : Real.sin φ ≤ Real.sin (capΘ o) :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hφ.1], by linarith [hφ.2]⟩ ⟨by linarith, hθ1.le⟩ hφ.2
    have hsin_nn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2])
    have hcos_ge : capCz o ≤ Real.cos φ := by
      rw [show capCz o = Real.cos (capΘ o) from
        (Real.cos_arccos (by linarith [capCz_pos o]) (by linarith [capCz_lt_one o])).symm]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hφ.1, by linarith [hφ.2, Real.pi_pos]⟩ ⟨hθ0.le, by linarith [Real.pi_pos]⟩ hφ.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · change |phiX ((cs : ℝ) * capX o)| ≤ 3
      rcases hcs with rfl | rfl <;> [simpa using hXle; simpa [phiX_neg] using hXle]
    · change -capQ o * (Real.sin (capΘ o) - Real.sin φ) - 1 ≤ -1; nlinarith
    · change -(1 + capZ o + capD o) ≤ -capQ o * (Real.sin (capΘ o) - Real.sin φ) - 1
      rw [capZ_eq_mul_sin]; nlinarith [capD_pos o]
    · change |((cs : ℝ) * capSgnPy o * capQ o * (capCz o - Real.cos φ)) / cRad| < 50
      rw [abs_div, abs_of_pos (by linarith : 0 < cRad), div_lt_iff₀ (by linarith)]
      have hcs1 : |(cs : ℝ)| = 1 := by rcases hcs with rfl | rfl <;> norm_num
      have hsg1 : |capSgnPy o| = 1 := by cases o <;> simp [capSgnPy]
      have hnum : |(cs : ℝ) * capSgnPy o * capQ o * (capCz o - Real.cos φ)| ≤ |capY o| := by
        unfold capY
        rw [abs_mul, abs_mul, abs_mul, hcs1, hsg1, abs_mul, abs_mul, hsg1, abs_of_pos hq,
          abs_of_nonpos (by linarith : capCz o - Real.cos φ ≤ 0),
          abs_of_nonneg (by linarith [capCz_lt_one o] : 0 ≤ 1 - capCz o)]
        nlinarith [Real.cos_le_one φ]
      linarith
  unfold botPreCurve; split_ifs with h1 h2
  · exact hfil (-1) ((1 - s) * capΘ o) (Or.inr rfl) ⟨by nlinarith [h1], by nlinarith [hs.1]⟩
  · set α := (s - 1) * Real.pi
    have hα : α ∈ Set.Icc 0 Real.pi := ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2
    have hcz : 0 < capZ o := by cases o <;> [linarith [capZ_in_gt_two]; exact capZ_out_pos]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change |phiX (-Real.cos α * capX o)| ≤ 3
      have hlo := strictMono_phiX.monotone (show -capX o ≤ -Real.cos α * capX o by nlinarith [Real.cos_le_one α])
      have hhi := strictMono_phiX.monotone (show -Real.cos α * capX o ≤ capX o by nlinarith [Real.neg_one_le_cos α])
      rw [phiX_neg] at hlo
      have hp_nn : 0 ≤ phiX (capX o) := by cases o <;> [rw [phiX_capX_false]; rw [phiX_capX_true]] <;> norm_num
      rw [abs_of_nonneg hp_nn] at hXle
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · change -capZ o - capD o * Real.sin α - 1 ≤ -1; nlinarith [capD_pos o]
    · change -(1 + capZ o + capD o) ≤ -capZ o - capD o * Real.sin α - 1; nlinarith [capD_pos o, Real.sin_le_one α]
    · change |(Real.cos α * capY o) / cRad| < 50
      rw [abs_div, abs_of_pos (by linarith : 0 < cRad), abs_mul, div_lt_iff₀ (by linarith)]
      linarith [mul_le_of_le_one_left (abs_nonneg (capY o)) (Real.abs_cos_le_one α)]
  · exact hfil 1 ((s - 2) * capΘ o) (Or.inl rfl) ⟨by nlinarith, by nlinarith [hs.2]⟩


noncomputable def botTSrcCore (o : Bool) (s : ℝ) : ℝ :=
  let p := botPreCurve o s; p 0 / ((-p 1) * cScale (p 0))

noncomputable def botTSrc (o : Bool) (s : ℝ) : ℝ :=
  if s ≤ 0 then -2 + s else if s ≤ 3 then botTSrcCore o s else 2 + (s - 3)

private lemma botPreCurve_end0 (o : Bool) :
    botPreCurve o 0 = mkPt (if o then -1 else -3) (-1) 0 := by
  unfold botPreCurve
  simp only [show (0 : ℝ) ≤ 1 by norm_num, sub_zero, one_mul, ↓reduceIte,
    bfPos_theta o (-1) (Or.inr rfl), strandPos_zero_eq o (-1) (Or.inr rfl)]
  ext i; fin_cases i
  · change phiX (((-1 : Int) : ℝ) * capX o) = if o then -1 else -3
    push_cast; rw [neg_one_mul, phiX_neg]; cases o <;> simp [phiX_capX_false, phiX_capX_true]
  · change (0 : ℝ) - 1 = -1; ring
  · change (0 : ℝ) / cRad = 0; simp

lemma botTSrcCore_bdy (o : Bool) :
    botTSrcCore o 0 = -2 ∧ botTSrcCore o (3 / 2) = 0 ∧ botTSrcCore o 3 = 2 := by
  have h0 := botPreCurve_end0 o
  have h3 : botPreCurve o 3 = mkPt (if o then 1 else 3) (-1) 0 := by
    have hs := botPreCurve_symm o ⟨le_rfl, by norm_num⟩; simp only [sub_zero] at hs
    rw [hs, h0]; ext i; fin_cases i <;> cases o <;> simp
  have hm : botPreCurve o (3 / 2) 0 = 0 := by
    unfold botPreCurve
    simp only [show ¬ ((3 : ℝ) / 2 ≤ 1) by norm_num, show (3 : ℝ) / 2 ≤ 2 by norm_num, ↓reduceIte,
      show ((3 : ℝ) / 2 - 1) * Real.pi = Real.pi / 2 by ring]
    change phiX (-Real.cos (Real.pi / 2) * capX o) = 0; rw [Real.cos_pi_div_two]; simp [phiX, phiXPos_zero]
  exact ⟨by unfold botTSrcCore; dsimp only; rw [h0]; cases o <;> simp [cScale] <;> norm_num,
         by unfold botTSrcCore; dsimp only; rw [hm]; simp,
         by unfold botTSrcCore; dsimp only; rw [h3]; cases o <;> simp [cScale] <;> norm_num⟩

lemma botTSrcCore_symm (o : Bool) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 3) :
    botTSrcCore o (3 - s) = -botTSrcCore o s := by
  unfold botTSrcCore; rw [botPreCurve_symm o hs]
  change (-botPreCurve o s 0) / ((-botPreCurve o s 1) * cScale (-botPreCurve o s 0)) = _
  rw [show cScale (-botPreCurve o s 0) = cScale (botPreCurve o s 0) by unfold cScale; rw [abs_neg], neg_div]

private lemma mono_div_cScale {a b : ℝ} (ha : -3 ≤ a) (hab : a ≤ b) (hb : b ≤ 0) :
    a / cScale a ≤ b / cScale b := by
  have hval : ∀ x : ℝ, -3 ≤ x → x ≤ 0 → x / cScale x = if x ≤ -(2 : ℝ) / 5 then -2 else 5 * x := by
    intro x hx1 hx2; unfold cScale; rw [abs_of_nonpos hx2]
    split_ifs with h
    · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; field_simp [(by linarith : x ≠ 0)]
    · rw [max_eq_left (by linarith), min_eq_right (by norm_num)]; ring
  rw [hval a ha (hab.trans hb), hval b (ha.trans hab) hb]; split_ifs <;> linarith

lemma strictMono_botTSrc (o : Bool) : StrictMono (botTSrc o) := by
  have hθ0 := capΘ_pos o; have hθ1 := capΘ_lt_pi_half o; have hq := capQ_pos o; have hd := capD_pos o
  have hXpos : 0 < capX o := by cases o <;> [linarith [capX_in_gt_two]; linarith [capX_out_gt_one]]
  have hp1 : StrictMonoOn (botTSrcCore o) (Set.Icc (0 : ℝ) 1) := by
    have hform : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        botTSrcCore o s = -2 / (1 + capQ o * (Real.sin (capΘ o) - Real.sin ((1 - s) * capΘ o))) := by
      intro s hs; unfold botTSrcCore botPreCurve; simp only [hs.2, ↓reduceIte]
      have hx : phiX (((-1 : Int) : ℝ) * capX o) = if o then -1 else -3 := by
        push_cast; rw [neg_one_mul, phiX_neg]; cases o <;> simp [phiX_capX_false, phiX_capX_true]
      have hc : (if o then (-1 : ℝ) else -3) / cScale (if o then (-1 : ℝ) else -3) = -2 := by
        cases o <;> simp [cScale] <;> norm_num
      change phiX (((-1 : Int) : ℝ) * capX o) / ((-(-capQ o * (Real.sin (capΘ o) - Real.sin ((1 - s) * capΘ o)) - 1)) * cScale (phiX (((-1 : Int) : ℝ) * capX o))) = _
      rw [hx, div_mul_eq_div_div_swap, hc]; ring_nf
    intro a ha b hb hab; rw [hform a ha, hform b hb]
    have hsl : Real.sin ((1 - b) * capΘ o) < Real.sin ((1 - a) * capΘ o) :=
      Real.strictMonoOn_sin ⟨by nlinarith [hb.2, Real.pi_pos], by nlinarith [hb.1]⟩
        ⟨by nlinarith [ha.2, Real.pi_pos], by nlinarith [ha.1]⟩ (by nlinarith)
    have hda : 0 < 1 + capQ o * (Real.sin (capΘ o) - Real.sin ((1 - a) * capΘ o)) := by
      have : Real.sin ((1 - a) * capΘ o) ≤ Real.sin (capΘ o) :=
        Real.strictMonoOn_sin.monotoneOn ⟨by nlinarith [ha.2, Real.pi_pos], by nlinarith [ha.1]⟩
          ⟨by linarith [hθ0, Real.pi_pos], hθ1.le⟩ (by nlinarith [ha.1] : (1 - a) * capΘ o ≤ capΘ o)
      nlinarith
    rw [div_lt_div_iff₀ hda (by nlinarith)]; nlinarith
  have hp2 : StrictMonoOn (botTSrcCore o) (Set.Icc (1 : ℝ) (3 / 2)) := by
    have hvals : ∀ s ∈ Set.Icc (1 : ℝ) (3 / 2),
        botPreCurve o s 0 = phiX (-Real.cos ((s - 1) * Real.pi) * capX o) ∧
        -botPreCurve o s 1 = 1 + capZ o + capD o * Real.sin ((s - 1) * Real.pi) := fun s hs => by
      unfold botPreCurve; by_cases h1 : s ≤ 1
      · have hs1 : s = 1 := le_antisymm h1 hs.1; subst hs1
        simp only [le_rfl, ↓reduceIte, sub_self, zero_mul, bfPos_zero, Real.cos_zero, Real.sin_zero]
        exact ⟨by change phiX (((-1 : Int) : ℝ) * capX o) = _; push_cast; rfl, by change -(-capZ o - 1) = _; ring⟩
      · simp only [h1, show s ≤ 2 by linarith [hs.2], ↓reduceIte]
        exact ⟨rfl, by change -(-capZ o - capD o * Real.sin ((s - 1) * Real.pi) - 1) = _; ring⟩
    intro a ha b hb hab
    have hva := hvals a ha; have hvb := hvals b hb
    have hbdA := botPreCurve_bounds o (s := a) ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hcos_lt : Real.cos ((b - 1) * Real.pi) < Real.cos ((a - 1) * Real.pi) :=
      Real.strictAntiOn_cos ⟨by nlinarith [ha.1, Real.pi_pos], by nlinarith [ha.2, Real.pi_pos]⟩
        ⟨by nlinarith [hb.1, Real.pi_pos], by nlinarith [hb.2, Real.pi_pos]⟩ (by nlinarith [Real.pi_pos])
    have hcos_nn : 0 ≤ Real.cos ((b - 1) * Real.pi) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hb.1, Real.pi_pos], by nlinarith [hb.2, Real.pi_pos]⟩
    have hsin_lt : Real.sin ((a - 1) * Real.pi) < Real.sin ((b - 1) * Real.pi) :=
      Real.strictMonoOn_sin ⟨by nlinarith [ha.1, Real.pi_pos], by nlinarith [ha.2, Real.pi_pos]⟩
        ⟨by nlinarith [hb.1, Real.pi_pos], by nlinarith [hb.2, Real.pi_pos]⟩ (by nlinarith [Real.pi_pos])
    have hphi0 : (0 : ℝ) = phiX 0 := by unfold phiX; simp [phiXPos_zero]
    have hXa_lt : botPreCurve o a 0 < 0 := by rw [hva.1, hphi0]; exact strictMono_phiX (by nlinarith)
    have hXb_le : botPreCurve o b 0 ≤ 0 := by rw [hvb.1, hphi0]; exact strictMono_phiX.monotone (by nlinarith)
    have hXab : botPreCurve o a 0 < botPreCurve o b 0 := by
      rw [hva.1, hvb.1]; exact strictMono_phiX (mul_lt_mul_of_pos_right (neg_lt_neg hcos_lt) hXpos)
    have hf_le := mono_div_cScale (abs_le.mp hbdA.1).1 hXab.le hXb_le
    have hf_neg := div_neg_of_neg_of_pos hXa_lt (cScale_pos (botPreCurve o a 0))
    have hyA : 0 < -botPreCurve o a 1 := by linarith [hbdA.2.1]
    have hy_lt : -botPreCurve o a 1 < -botPreCurve o b 1 := by rw [hva.2, hvb.2]; nlinarith [hsin_lt, hd]
    unfold botTSrcCore; rw [div_mul_eq_div_div_swap, div_mul_eq_div_div_swap, div_lt_div_iff₀ hyA (by linarith)]
    nlinarith
  have hhalf : StrictMonoOn (botTSrcCore o) (Set.Icc (0 : ℝ) (3 / 2)) := fun a ha b hb hab => by
    by_cases h1 : b ≤ 1
    · exact hp1 ⟨ha.1, hab.le.trans h1⟩ ⟨hb.1, h1⟩ hab
    · by_cases h2 : 1 ≤ a
      · exact hp2 ⟨h2, ha.2⟩ ⟨h2.trans hab.le, hb.2⟩ hab
      · exact (hp1 ⟨ha.1, (not_le.mp h2).le⟩ ⟨zero_le_one, le_rfl⟩ (not_le.mp h2)).trans
          (hp2 ⟨le_rfl, by norm_num⟩ ⟨(not_le.mp h1).le, hb.2⟩ (not_le.mp h1))
  have hfull : StrictMonoOn (botTSrcCore o) (Set.Icc (0 : ℝ) 3) := fun a ha b hb hab => by
    by_cases hb3 : b ≤ 3 / 2
    · exact hhalf ⟨ha.1, hab.le.trans hb3⟩ ⟨hb.1, hb3⟩ hab
    · by_cases ha3 : 3 / 2 ≤ a
      · have hsym := hhalf ⟨by linarith [hb.2], by linarith [not_le.mp hb3]⟩
          ⟨by linarith [ha.2], by linarith⟩ (by linarith : 3 - b < 3 - a)
        rw [botTSrcCore_symm o hb, botTSrcCore_symm o ha] at hsym; linarith
      · have h1 : botTSrcCore o a < 0 := (botTSrcCore_bdy o).2.1 ▸
          hhalf ⟨ha.1, (not_le.mp ha3).le⟩ ⟨by norm_num, le_rfl⟩ (not_le.mp ha3)
        have h2 := hhalf ⟨by linarith [hb.2], by linarith [not_le.mp hb3]⟩
          ⟨by norm_num, le_rfl⟩ (by linarith [not_le.mp hb3] : 3 - b < 3 / 2)
        rw [botTSrcCore_symm o hb, (botTSrcCore_bdy o).2.1] at h2; linarith
  intro a b hab; unfold botTSrc; split_ifs with ha0 hb0 hb3 ha3 hb0' hb3' <;> try linarith
  · have := hfull ⟨le_rfl, by norm_num⟩ ⟨by linarith, hb3⟩ (by linarith)
    rw [(botTSrcCore_bdy o).1] at this; linarith
  · exact hfull ⟨by linarith, ha3⟩ ⟨by linarith, hb3'⟩ hab
  · have hle : botTSrcCore o a ≤ 2 := (botTSrcCore_bdy o).2.2 ▸
      hfull.monotoneOn ⟨by linarith, ha3⟩ ⟨by norm_num, le_rfl⟩ ha3
    linarith

lemma continuous_botTSrc (o : Bool) : Continuous (botTSrc o) := by
  have hcore_c : ContinuousOn (botTSrcCore o) (Set.Icc (0 : ℝ) 3) :=
    (((continuous_proj3 0).comp (continuous_botPreCurve o)).continuousOn).div
      ((((continuous_proj3 1).comp (continuous_botPreCurve o)).neg.mul
        (continuous_cScale.comp ((continuous_proj3 0).comp (continuous_botPreCurve o)))).continuousOn)
      fun s hs => mul_ne_zero (by linarith [(botPreCurve_bounds o hs).2.1]) (cScale_pos _).ne'
  have h03 : ContinuousOn (fun s => if s ≤ 0 then -2 + s else botTSrcCore o s) (Set.Iic 3) := by
    rw [show Set.Iic (3 : ℝ) = Set.Iic 0 ∪ Set.Icc 0 3 by
      ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
      exact ⟨fun h => (le_total x 0).elim Or.inl fun h0 => Or.inr ⟨h0, h⟩, fun h => h.elim (fun h0 => by linarith) And.right⟩]
    refine ContinuousOn.union_of_isClosed
      (((continuous_const (y := (-2 : ℝ))).add continuous_id).continuousOn.congr fun s hs => by simp [Set.mem_Iic.mp hs])
      (hcore_c.congr fun s hs => by
        by_cases h0 : s ≤ 0
        · have heq : s = 0 := le_antisymm h0 hs.1; subst heq; simp [(botTSrcCore_bdy o).1]
        · simp [h0]) isClosed_Iic isClosed_Icc
  have hfull : Continuous (fun s : ℝ => if s ≤ 3 then (if s ≤ 0 then -2 + s else botTSrcCore o s) else 2 + (s - 3)) := by
    rw [← continuousOn_univ, show (Set.univ : Set ℝ) = Set.Iic 3 ∪ Set.Ici 3 by ext x; simp]
    exact ContinuousOn.union_of_isClosed
      (h03.congr fun s hs => by simp [Set.mem_Iic.mp hs])
      (((continuous_const (y := (2 : ℝ))).add (continuous_id.sub (continuous_const (y := (3 : ℝ))))).continuousOn.congr fun s hs => by
        by_cases h3 : s ≤ 3
        · have heq : s = 3 := le_antisymm h3 hs; subst heq; simp [(botTSrcCore_bdy o).2.2]
        · simp [h3]) isClosed_Iic isClosed_Ici
  exact hfull.congr fun s => by unfold botTSrc; by_cases h0 : s ≤ 0 <;> [simp [h0, show s ≤ 3 by linarith]; simp [h0]]

lemma hFan_botPreCurve_eval (o : Bool) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 3) :
    let p := botPreCurve o s
    let w := (2 / Real.sqrt 5) * (-p 1) * cScale (p 0)
    hFan p = mkPt (botTSrcCore o s * w) (-w) (p 2) := by
  have hbd := botPreCurve_bounds o hs
  set p := botPreCurve o s
  have hc_pos := cScale_pos (p 0)
  have hcs_ge : |p 0| / 2 ≤ cScale (p 0) := by
    unfold cScale; rw [min_eq_right (max_le (by norm_num) (by linarith [hbd.1]))]
    linarith [le_max_right ((2 : ℝ) / 5) |p 0|]
  have hy_ge1 : 1 ≤ -p 1 := by linarith [hbd.2.1]
  have hys_neg : p 1 * cScale (p 0) < 0 := mul_neg_of_neg_of_pos (by linarith) hc_pos
  have hrf : rFactor (p 0) (p 1 * cScale (p 0)) = 2 / Real.sqrt 5 := by
    have hr_pos : 0 < Real.sqrt (p 0 ^ 2 + (p 1 * cScale (p 0)) ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (p 0), sq_pos_of_neg hys_neg])
    have hle : |p 0| / Real.sqrt (p 0 ^ 2 + (p 1 * cScale (p 0)) ^ 2) ≤ 2 / Real.sqrt 5 := by
      rw [div_le_div_iff₀ hr_pos (by positivity)]
      have hsq : (|p 0| * Real.sqrt 5) ^ 2 ≤ (2 * Real.sqrt (p 0 ^ 2 + (p 1 * cScale (p 0)) ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
        have h1 : |p 0| ≤ 2 * (-p 1 * cScale (p 0)) := by nlinarith
        have h2 := mul_self_le_mul_self (abs_nonneg (p 0)) h1
        rw [← sq, sq_abs] at h2; nlinarith
      nlinarith [mul_nonneg (abs_nonneg (p 0)) (Real.sqrt_nonneg 5), hr_pos]
    have hle1 : 2 / Real.sqrt 5 ≤ 1 := (div_le_one (by positivity)).mpr
      (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5])
    unfold rFactor; simp only [hr_pos.ne', ↓reduceIte, min_eq_right (hle.trans hle1), max_eq_left hle]
  change hFanS 1 p = _; unfold hFanS botTSrcCore; dsimp only
  rw [show cScaleS 1 (p 0) = cScale (p 0) by unfold cScaleS; simp,
      show rFactorS 1 (p 0) (p 1 * cScale (p 0)) = 2 / Real.sqrt 5 by unfold rFactorS; simp [hrf]]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]; dsimp only [p] at hc_pos ⊢
    field_simp [(by linarith : botPreCurve o s 1 ≠ 0), (by linarith : -botPreCurve o s 1 ≠ 0), hc_pos.ne', (by positivity : Real.sqrt 5 ≠ 0)]
  · simp only [Fin.mk_one, Matrix.cons_val_one]; ring
  · rfl


lemma exists_botSrc_graphs :
    ∃ (wIn wOut zIn zOut : ℝ → ℝ),
      Continuous wIn ∧ Continuous wOut ∧ Continuous zIn ∧ Continuous zOut ∧
      (wIn (-2) = botWTor false (-2) ∧ wIn 2 = botWTor false 2 ∧
       wOut (-2) = botWTor true (-2) ∧ wOut 2 = botWTor true 2) ∧
      (zIn (-2) = 0 ∧ zIn 0 = 0 ∧ zIn 2 = 0 ∧ zOut (-2) = 0 ∧ zOut 0 = 0 ∧ zOut 2 = 0) ∧
      (∀ t ∈ Set.Icc (-2 : ℝ) 2, (1 : ℝ) / 10 < wIn t ∧ wIn t < 200 ∧
        (1 : ℝ) / 10 < wOut t ∧ wOut t < 200) ∧
      (∀ t ∈ Set.Icc (-2 : ℝ) 2, |zIn t| < 50 ∧ |zOut t| < 50) ∧
      (∀ t ∈ Set.Ioo (-2 : ℝ) 0, 0 < zIn t ∧ zOut t < 0) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 2, zIn t < 0 ∧ 0 < zOut t) ∧
      (∀ t ∈ Set.Icc (-(1 : ℝ) / 6) ((1 : ℝ) / 6), wIn t < wOut t) ∧
      hFan '' preFanBotInSet = {q | ∃ t ∈ Set.Icc (-2 : ℝ) 2, q = mkPt (t * wIn t) (-wIn t) (zIn t)} ∧
      hFan '' preFanBotOutSet = {q | ∃ t ∈ Set.Icc (-2 : ℝ) 2, q = mkPt (t * wOut t) (-wOut t) (zOut t)} := by
  have hinv_one : ∀ o, ∃ sF : ℝ → ℝ, Continuous sF ∧
      (∀ s, sF (botTSrc o s) = s) ∧ (∀ t, botTSrc o (sF t) = t) := fun o => by
    have hsurj : Function.Surjective (botTSrc o) := fun y => by
      by_cases h1 : y ≤ -2
      · exact ⟨y + 2, by unfold botTSrc; simp [show y + 2 ≤ 0 by linarith]⟩
      · by_cases h2 : y ≤ 2
        · rcases intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 3) (continuous_botTSrc o).continuousOn
            (by rw [show botTSrc o 0 = -2 by unfold botTSrc; simp,
                    show botTSrc o 3 = 2 by unfold botTSrc; simp [(botTSrcCore_bdy o).2.2]]
                exact ⟨by linarith, h2⟩) with ⟨s, _, hs⟩
          exact ⟨s, hs⟩
        · exact ⟨y + 1, by unfold botTSrc; simp [show ¬ y + 1 ≤ 0 by linarith, show ¬ y + 1 ≤ 3 by linarith]; ring⟩
    rcases continuous_param_inv (f := fun _ : Unit => botTSrc o) ((continuous_botTSrc o).comp continuous_snd)
      (fun _ => strictMono_botTSrc o) (fun _ => hsurj) with ⟨g, hgc, hgl, hgr⟩
    exact ⟨fun t => g () t, hgc.comp (continuous_const.prodMk continuous_id), fun s => hgl () s, fun t => hgr () t⟩
  rcases hinv_one false with ⟨sIn, hsIn_c, hsIn_l, hsIn_r⟩
  rcases hinv_one true with ⟨sOut, hsOut_c, hsOut_l, hsOut_r⟩
  let wFn : Bool → (ℝ → ℝ) → ℝ → ℝ := fun o sF t =>
    (2 / Real.sqrt 5) * (-botPreCurve o (sF t) 1) * cScale (botPreCurve o (sF t) 0)
  let zFn : Bool → (ℝ → ℝ) → ℝ → ℝ := fun o sF t => botPreCurve o (sF t) 2
  have hb03 : ∀ o, botTSrc o 0 = -2 ∧ botTSrc o (3 / 2) = 0 ∧ botTSrc o 3 = 2 := fun o =>
    ⟨by unfold botTSrc; simp, by unfold botTSrc; norm_num [(botTSrcCore_bdy o).2.1],
     by unfold botTSrc; simp [(botTSrcCore_bdy o).2.2]⟩
  have hs_mem : ∀ o (sF : ℝ → ℝ), (∀ t, botTSrc o (sF t) = t) →
      ∀ t ∈ Set.Icc (-2 : ℝ) 2, sF t ∈ Set.Icc (0 : ℝ) 3 ∧ botTSrcCore o (sF t) = t := fun o sF hgr t ht => by
    have hge : 0 ≤ sF t := (strictMono_botTSrc o).le_iff_le.mp (by rw [(hb03 o).1, hgr]; exact ht.1)
    have hle : sF t ≤ 3 := (strictMono_botTSrc o).le_iff_le.mp (by rw [(hb03 o).2.2, hgr]; exact ht.2)
    have hcore : botTSrcCore o (sF t) = t := by
      have h := hgr t; unfold botTSrc at h
      by_cases hz : sF t ≤ 0
      · have hs0 : sF t = 0 := le_antisymm hz hge; rw [hs0] at h ⊢; simp at h; rw [(botTSrcCore_bdy o).1]; linarith
      · simp only [hz, hle, ↓reduceIte] at h; exact h
    exact ⟨⟨hge, hle⟩, hcore⟩
  have hs_pts : ∀ o (sF : ℝ → ℝ), (∀ s, sF (botTSrc o s) = s) →
      sF (-2) = 0 ∧ sF 0 = 3 / 2 ∧ sF 2 = 3 := fun o sF hgl =>
    ⟨(hb03 o).1 ▸ hgl 0, (hb03 o).2.1 ▸ hgl (3 / 2), (hb03 o).2.2 ▸ hgl 3⟩
  have hw_c : ∀ o (sF : ℝ → ℝ), Continuous sF → Continuous (wFn o sF) := fun o sF hsFc =>
    (continuous_const.mul ((continuous_proj3 1).comp ((continuous_botPreCurve o).comp hsFc)).neg).mul
      (continuous_cScale.comp ((continuous_proj3 0).comp ((continuous_botPreCurve o).comp hsFc)))
  have hw_ends : ∀ o (sF : ℝ → ℝ), (∀ s, sF (botTSrc o s) = s) →
      wFn o sF (-2) = botWTor o (-2) ∧ wFn o sF 2 = botWTor o 2 := fun o sF hgl => by
    have hp := hs_pts o sF hgl; have h0 := botPreCurve_end0 o
    have hsym := botPreCurve_symm o ⟨le_rfl, by norm_num⟩; simp only [sub_zero] at hsym
    dsimp only [wFn]; rw [hp.1, hp.2.2, (botWTor_bdy o).1, (botWTor_bdy o).2, hsym, h0]
    cases o <;> simp [cScale] <;> norm_num
  have hz_ends : ∀ o (sF : ℝ → ℝ), (∀ s, sF (botTSrc o s) = s) →
      zFn o sF (-2) = 0 ∧ zFn o sF 0 = 0 ∧ zFn o sF 2 = 0 := fun o sF hgl => by
    have hp := hs_pts o sF hgl; have h0 := botPreCurve_end0 o
    have hsym := botPreCurve_symm o ⟨le_rfl, by norm_num⟩; simp only [sub_zero] at hsym
    have hm : botPreCurve o (3 / 2) 2 = 0 := by
      unfold botPreCurve
      simp only [show ¬ ((3 : ℝ) / 2 ≤ 1) by norm_num, show (3 : ℝ) / 2 ≤ 2 by norm_num, ↓reduceIte,
        show ((3 : ℝ) / 2 - 1) * Real.pi = Real.pi / 2 by ring]
      change (Real.cos (Real.pi / 2) * capY o) / cRad = 0; rw [Real.cos_pi_div_two]; simp
    dsimp only [zFn]; rw [hp.1, hp.2.1, hp.2.2, hsym, h0]
    exact ⟨rfl, hm, by simp⟩
  have hw_bd : ∀ o (sF : ℝ → ℝ), (∀ t, botTSrc o (sF t) = t) →
      ∀ t ∈ Set.Icc (-2 : ℝ) 2, (1 : ℝ) / 10 < wFn o sF t ∧ wFn o sF t < 200 := fun o sF hgr t ht => by
    have hbd := botPreCurve_bounds o (hs_mem o sF hgr t ht).1
    have h5_lt : Real.sqrt 5 < 3 := by
      rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h5_gt : 2 < Real.sqrt 5 := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hc_lo : (1 : ℝ) / 5 ≤ cScale (botPreCurve o (sF t) 0) := by
      unfold cScale; linarith [le_min (show (2 : ℝ) / 5 ≤ 4 by norm_num) (le_max_left ((2 : ℝ) / 5) |botPreCurve o (sF t) 0|)]
    have hc_hi : cScale (botPreCurve o (sF t) 0) ≤ 2 := by
      unfold cScale; linarith [min_le_left (4 : ℝ) (max ((2 : ℝ) / 5) |botPreCurve o (sF t) 0|)]
    have hZD : 1 + capZ o + capD o < 31 := by
      cases o <;> [linarith [capZ_in_lt_three, capD_in_lt_four]; linarith [capZ_out_lt_ten, capD_out_lt_20]]
    dsimp only [wFn]
    exact ⟨by have h25 : (2 : ℝ) / 3 < 2 / Real.sqrt 5 := (div_lt_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith)
              have h1 : (2 : ℝ) / 3 < (2 / Real.sqrt 5) * (-botPreCurve o (sF t) 1) := by nlinarith [hbd.2.1, h25]
              nlinarith [hc_lo, h1],
           by have h25 : 2 / Real.sqrt 5 < 1 := (div_lt_one (by positivity)).mpr (by linarith)
              have h1 : (2 / Real.sqrt 5) * (-botPreCurve o (sF t) 1) < 31 := by nlinarith [hbd.2.2.1, hbd.2.1, hZD, h25]
              nlinarith [hc_hi, h1]⟩
  have hz_sign : ∀ (o : Bool) (s : ℝ), s ∈ Set.Ioo (0 : ℝ) (3 / 2) →
      if o then botPreCurve o s 2 < 0 else 0 < botPreCurve o s 2 := fun o s hs => by
    have hcrad : 0 < cRad := by unfold cRad; linarith [capX_sep_gt_two]
    have hq := capQ_pos o; have hθ0 := capΘ_pos o; have hθ1 := capΘ_lt_pi_half o
    unfold botPreCurve; by_cases h1 : s ≤ 1
    · simp only [h1, ↓reduceIte]
      have hcos_gt : capCz o < Real.cos ((1 - s) * capΘ o) := by
        rw [show capCz o = Real.cos (capΘ o) from
          (Real.cos_arccos (by linarith [capCz_pos o]) (by linarith [capCz_lt_one o])).symm]
        exact Real.strictAntiOn_cos ⟨by nlinarith [h1], by nlinarith [hs.1, hθ1, Real.pi_pos]⟩
          ⟨hθ0.le, by linarith [hθ1, Real.pi_pos]⟩ (by nlinarith [hs.1])
      cases o <;> simp [step6BotMap, bfPos, capSgnPy]
      · exact div_pos (by nlinarith) hcrad
      · exact div_neg_of_neg_of_pos (by nlinarith) hcrad
    · simp only [h1, show s ≤ 2 by linarith [hs.2], ↓reduceIte]
      have hcp : 0 < Real.cos ((s - 1) * Real.pi) :=
        Real.cos_pos_of_mem_Ioo ⟨by nlinarith [not_le.mp h1, Real.pi_pos], by nlinarith [hs.2, Real.pi_pos]⟩
      cases o <;> simp [step6BotMap, bsPos]
      · exact div_pos (mul_pos hcp capY_in_pos) hcrad
      · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hcp (by linarith [capY_out_lt_neg_five])) hcrad
  have hs_ioo : ∀ o (sF : ℝ → ℝ), (∀ t, botTSrc o (sF t) = t) →
      ∀ t ∈ Set.Ioo (-2 : ℝ) 0, sF t ∈ Set.Ioo (0 : ℝ) (3 / 2) := fun o sF hgr t ht =>
    ⟨(strictMono_botTSrc o).lt_iff_lt.mp (by rw [(hb03 o).1, hgr]; exact ht.1),
     (strictMono_botTSrc o).lt_iff_lt.mp (by rw [(hb03 o).2.1, hgr]; exact ht.2)⟩
  have hsym_s : ∀ o (sF : ℝ → ℝ), (∀ t, botTSrc o (sF t) = t) →
      ∀ t ∈ Set.Icc (-2 : ℝ) 2, sF t = 3 - sF (-t) := fun o sF hgr t ht => by
    have hm := (hs_mem o sF hgr (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    apply (strictMono_botTSrc o).injective; rw [hgr t]
    have h3m : 3 - sF (-t) ∈ Set.Icc (0 : ℝ) 3 := ⟨by linarith [hm.1.2], by linarith [hm.1.1]⟩
    have hcore : botTSrc o (3 - sF (-t)) = botTSrcCore o (3 - sF (-t)) := by
      unfold botTSrc; by_cases h0 : 3 - sF (-t) ≤ 0
      · have heq : 3 - sF (-t) = 0 := le_antisymm h0 h3m.1; rw [heq]; simp [(botTSrcCore_bdy o).1]
      · simp [h0, h3m.2]
    rw [hcore, botTSrcCore_symm o hm.1, hm.2]; ring
  have himg_one : ∀ o (sF : ℝ → ℝ), (∀ s, sF (botTSrc o s) = s) → (∀ t, botTSrc o (sF t) = t) →
      hFan '' (if o then preFanBotOutSet else preFanBotInSet) =
        {q | ∃ t ∈ Set.Icc (-2 : ℝ) 2, q = mkPt (t * wFn o sF t) (-wFn o sF t) (zFn o sF t)} := fun o sF hgl hgr => by
    rw [← botPreCurve_image o, ← Set.image_comp]; ext q; refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩
      have htm : botTSrc o s ∈ Set.Icc (-2 : ℝ) 2 :=
        ⟨(hb03 o).1 ▸ (strictMono_botTSrc o).monotone hs.1, (hb03 o).2.2 ▸ (strictMono_botTSrc o).monotone hs.2⟩
      have hcore : botTSrcCore o s = botTSrc o s := by
        have h := (hs_mem o sF hgr _ htm).2; rwa [hgl s] at h
      exact ⟨botTSrc o s, htm, by dsimp [Function.comp, wFn, zFn]; rw [hgl s, hFan_botPreCurve_eval o hs, hcore]⟩
    · rintro ⟨t, ht, rfl⟩
      have hm := hs_mem o sF hgr t ht
      exact ⟨sF t, hm.1, by dsimp [Function.comp, wFn, zFn]; rw [hFan_botPreCurve_eval o hm.1, hm.2]⟩
  refine ⟨wFn false sIn, wFn true sOut, zFn false sIn, zFn true sOut,
    hw_c false sIn hsIn_c, hw_c true sOut hsOut_c,
    (continuous_proj3 2).comp ((continuous_botPreCurve false).comp hsIn_c),
    (continuous_proj3 2).comp ((continuous_botPreCurve true).comp hsOut_c),
    ⟨(hw_ends false sIn hsIn_l).1, (hw_ends false sIn hsIn_l).2, (hw_ends true sOut hsOut_l).1, (hw_ends true sOut hsOut_l).2⟩,
    ⟨(hz_ends false sIn hsIn_l).1, (hz_ends false sIn hsIn_l).2.1, (hz_ends false sIn hsIn_l).2.2,
     (hz_ends true sOut hsOut_l).1, (hz_ends true sOut hsOut_l).2.1, (hz_ends true sOut hsOut_l).2.2⟩,
    fun t ht => ⟨(hw_bd false sIn hsIn_r t ht).1, (hw_bd false sIn hsIn_r t ht).2,
                 (hw_bd true sOut hsOut_r t ht).1, (hw_bd true sOut hsOut_r t ht).2⟩,
    fun t ht => ⟨(botPreCurve_bounds false (hs_mem false sIn hsIn_r t ht).1).2.2.2,
                 (botPreCurve_bounds true (hs_mem true sOut hsOut_r t ht).1).2.2.2⟩,
    fun t ht => ⟨by simpa using hz_sign false _ (hs_ioo false sIn hsIn_r t ht),
                 by simpa using hz_sign true _ (hs_ioo true sOut hsOut_r t ht)⟩,
    fun t ht => ?_, fun t ht => ?_,
    by simpa using himg_one false sIn hsIn_l hsIn_r, by simpa using himg_one true sOut hsOut_l hsOut_r⟩
  · have hnt : -t ∈ Set.Ioo (-2 : ℝ) 0 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hsi := hs_ioo false sIn hsIn_r (-t) hnt; have hso := hs_ioo true sOut hsOut_r (-t) hnt
    dsimp only [zFn]
    rw [hsym_s false sIn hsIn_r t ⟨by linarith [ht.1], ht.2.le⟩, hsym_s true sOut hsOut_r t ⟨by linarith [ht.1], ht.2.le⟩,
      botPreCurve_symm false ⟨hsi.1.le, by linarith [hsi.2]⟩, botPreCurve_symm true ⟨hso.1.le, by linarith [hso.2]⟩]
    have h1 : 0 < botPreCurve false (sIn (-t)) 2 := by simpa using hz_sign false _ hsi
    have h2 : botPreCurve true (sOut (-t)) 2 < 0 := by simpa using hz_sign true _ hso
    exact ⟨by change -botPreCurve false (sIn (-t)) 2 < 0; linarith, by change 0 < -botPreCurve true (sOut (-t)) 2; linarith⟩
  · have ht2 : t ∈ Set.Icc (-2 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmIn := hs_mem false sIn hsIn_r t ht2; have hmOut := hs_mem true sOut hsOut_r t ht2
    have hbdIn := botPreCurve_bounds false hmIn.1
    have hXIn_lt : |botPreCurve false (sIn t) 0| < (2 : ℝ) / 5 := by
      by_contra hge; push Not at hge
      have hc : cScale (botPreCurve false (sIn t) 0) = |botPreCurve false (sIn t) 0| / 2 := by
        unfold cScale; rw [max_eq_right hge, min_eq_right (by linarith [hbdIn.1])]
      have hypos : 0 < -botPreCurve false (sIn t) 1 := by linarith [hbdIn.2.1]
      have ht_abs : |t| = 2 / (-botPreCurve false (sIn t) 1) := by
        calc |t| = |botTSrcCore false (sIn t)| := congrArg abs hmIn.2.symm
          _ = |botPreCurve false (sIn t) 0| / (-botPreCurve false (sIn t) 1 * (|botPreCurve false (sIn t) 0| / 2)) := by
                unfold botTSrcCore; dsimp only; rw [abs_div, abs_mul, abs_of_pos hypos, abs_of_pos (cScale_pos _), hc]
          _ = 2 / (-botPreCurve false (sIn t) 1) := by
                rw [div_eq_div_iff (mul_ne_zero hypos.ne' (div_ne_zero (by linarith) two_ne_zero)) hypos.ne']; ring
      have ht_gt : (1 : ℝ) / 4 < |t| := by
        rw [ht_abs, div_lt_div_iff₀ (by norm_num) hypos]; linarith [hbdIn.2.2.1, capZ_in_lt_three, capD_in_lt_four]
      linarith [abs_le.mpr ⟨by linarith [ht.1], ht.2⟩]
    have hcIn : cScale (botPreCurve false (sIn t) 0) = (1 : ℝ) / 5 := by
      unfold cScale; rw [max_eq_left hXIn_lt.le, min_eq_right (by norm_num)]; norm_num
    have hwIn_le : wFn false sIn t ≤ (2 / (5 * Real.sqrt 5)) * (1 + capZ false + capD false) := by
      dsimp only [wFn]; rw [hcIn]
      rw [show (2 / Real.sqrt 5) * (-botPreCurve false (sIn t) 1) * ((1 : ℝ) / 5) =
          (2 / (5 * Real.sqrt 5)) * (-botPreCurve false (sIn t) 1) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith [hbdIn.2.2.1]) (by positivity)
    have hfil_big : ∀ s ∈ Set.Icc (0 : ℝ) 3, s ≤ 1 ∨ 2 ≤ s → (1 : ℝ) / 6 < |botTSrcCore true s| := fun s hs hside => by
      have hy_le : -botPreCurve true s 1 ≤ 1 + capZ true := by
        unfold botPreCurve; rcases hside with h1 | h2
        · simp only [h1, ↓reduceIte]
          have hsn : 0 ≤ Real.sin ((1 - s) * capΘ true) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [h1, capΘ_pos true])
              (by nlinarith [hs.1, capΘ_lt_pi_half true, Real.pi_pos])
          change -(-capQ true * (Real.sin (capΘ true) - Real.sin ((1 - s) * capΘ true)) - 1) ≤ 1 + capZ true
          rw [capZ_eq_mul_sin]; nlinarith [capQ_pos true]
        · rcases eq_or_lt_of_le h2 with rfl | hgt
          · simp only [show ¬ (2 : ℝ) ≤ 1 by norm_num, le_rfl, ↓reduceIte, show (2 - 1 : ℝ) * Real.pi = Real.pi by ring]
            change -(-capZ true - capD true * Real.sin Real.pi - 1) ≤ 1 + capZ true; rw [Real.sin_pi]; linarith
          · simp only [show ¬ s ≤ 1 by linarith, show ¬ s ≤ 2 by linarith, ↓reduceIte]
            have hsn : 0 ≤ Real.sin ((s - 2) * capΘ true) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hgt, capΘ_pos true])
                (by nlinarith [hs.2, capΘ_lt_pi_half true, Real.pi_pos])
            change -(-capQ true * (Real.sin (capΘ true) - Real.sin ((s - 2) * capΘ true)) - 1) ≤ 1 + capZ true
            rw [capZ_eq_mul_sin]; nlinarith [capQ_pos true]
      have hx_abs : |botPreCurve true s 0| = 1 := by
        unfold botPreCurve; rcases hside with h1 | h2
        · simp only [h1, ↓reduceIte]; change |phiX (((-1 : Int) : ℝ) * capX true)| = 1
          push_cast; rw [neg_one_mul, phiX_neg, phiX_capX_true]; norm_num
        · rcases eq_or_lt_of_le h2 with rfl | hgt
          · simp only [show ¬ (2 : ℝ) ≤ 1 by norm_num, le_rfl, ↓reduceIte, show (2 - 1 : ℝ) * Real.pi = Real.pi by ring]
            change |phiX (-Real.cos Real.pi * capX true)| = 1; rw [Real.cos_pi]; simp [phiX_capX_true]
          · simp only [show ¬ s ≤ 1 by linarith, show ¬ s ≤ 2 by linarith, ↓reduceIte]
            change |phiX (((1 : Int) : ℝ) * capX true)| = 1; push_cast; rw [one_mul, phiX_capX_true]; norm_num
      have hy_pos : 0 < -botPreCurve true s 1 := by linarith [(botPreCurve_bounds true hs).2.1]
      unfold botTSrcCore; dsimp only
      rw [abs_div, abs_mul, abs_of_pos hy_pos, abs_of_pos (cScale_pos _), hx_abs,
        show cScale (botPreCurve true s 0) = (1 : ℝ) / 2 by unfold cScale; rw [hx_abs]; norm_num,
        div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith [capZ_out_lt_ten]
    have hsOut_mid : 1 < sOut t ∧ sOut t < 2 := by
      constructor <;> (by_contra hc; push Not at hc; have hgt := hfil_big (sOut t) hmOut.1 (by tauto); rw [hmOut.2] at hgt; linarith [abs_le.mpr ⟨by linarith [ht.1], ht.2⟩])
    have hyOut_ge : 1 + capZ true ≤ -botPreCurve true (sOut t) 1 := by
      unfold botPreCurve; simp only [not_le.mpr hsOut_mid.1, hsOut_mid.2.le, ↓reduceIte]
      have hsn : 0 ≤ Real.sin ((sOut t - 1) * Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hsOut_mid.1, Real.pi_pos]) (by nlinarith [hsOut_mid.2, Real.pi_pos])
      change 1 + capZ true ≤ -(-capZ true - capD true * Real.sin ((sOut t - 1) * Real.pi) - 1); nlinarith [capD_pos true]
    have hcOut_ge : (1 : ℝ) / 5 ≤ cScale (botPreCurve true (sOut t) 0) := by
      unfold cScale; linarith [le_min (show (2 : ℝ) / 5 ≤ 4 by norm_num) (le_max_left ((2 : ℝ) / 5) |botPreCurve true (sOut t) 0|)]
    have hwOut_ge : (2 / (5 * Real.sqrt 5)) * (1 + capZ true) ≤ wFn true sOut t := by
      dsimp only [wFn]
      rw [show (2 / (5 * Real.sqrt 5)) * (1 + capZ true) = (2 / Real.sqrt 5) * (1 + capZ true) * ((1 : ℝ) / 5) by ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hyOut_ge (by positivity)) hcOut_ge (by norm_num)
        (mul_nonneg (by positivity) (by linarith [hyOut_ge, capZ_out_pos]))
    have hsep := mul_lt_mul_of_pos_left (show 1 + capZ false + capD false < 1 + capZ true by linarith [capVertSep_gt_two])
      (by positivity : 0 < 2 / (5 * Real.sqrt 5))
    linarith

end TightKnotC22b
