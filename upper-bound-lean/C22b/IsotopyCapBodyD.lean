module

public import C22b.IsotopyCapBodyC
public import C22b.IsotopyTorusModel


@[expose] public section

open Real

namespace TightKnotC22b


noncomputable def phiXPos (x : ℝ) : ℝ :=
  if x ≤ capX false then x / capX false
  else if x ≤ capX true then 1 + 2 * (x - capX false) / (capX true - capX false)
  else 3 + (x - capX true)

noncomputable def phiX (x : ℝ) : ℝ :=
  if 0 ≤ x then phiXPos x else -phiXPos (-x)

lemma phiXPos_zero : phiXPos 0 = 0 := by
  unfold phiXPos; simp [show (0 : ℝ) ≤ capX false by linarith [capX_in_gt_two]]

lemma continuous_phiXPos : Continuous phiXPos := by
  have h1 : 0 < capX false := by linarith [capX_in_gt_two]
  have h2 : 0 < capX true - capX false := by linarith [capX_sep_gt_two]
  unfold phiXPos
  have htail : Continuous (fun x => if x ≤ capX true then
      1 + 2 * (x - capX false) / (capX true - capX false) else 3 + (x - capX true)) :=
    Continuous.if_le
      (continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _))
      (continuous_const.add (continuous_id.sub continuous_const))
      continuous_id continuous_const (fun x hx => by
        rw [hx, mul_div_cancel_right₀ _ h2.ne']; ring)
  exact Continuous.if_le (continuous_id.div_const _) htail continuous_id continuous_const
    (fun x hx => by rw [hx, div_self h1.ne']; simp [show capX false ≤ capX true by linarith])

lemma strictMonoOn_phiXPos : StrictMonoOn phiXPos (Set.Ici 0) := by
  have h1 : 0 < capX false := by linarith [capX_in_gt_two]
  have h2 : 0 < capX true - capX false := by linarith [capX_sep_gt_two]
  intro a _ b _ hab
  unfold phiXPos
  split_ifs with ha1 hb1 hb2 ha2 hb3 hb4
  · exact div_lt_div_of_pos_right hab h1
  · have ha_le : a / capX false ≤ 1 := (div_le_one h1).mpr ha1
    have hb_gt : 1 < 1 + 2 * (b - capX false) / (capX true - capX false) := by
      have := div_pos (mul_pos zero_lt_two (sub_pos.mpr (not_le.mp hb1))) h2; linarith
    linarith
  · have ha_le : a / capX false ≤ 1 := (div_le_one h1).mpr ha1
    linarith [not_le.mp hb2]
  · linarith
  · have hsub : 2 * (a - capX false) < 2 * (b - capX false) := by linarith
    linarith [div_lt_div_of_pos_right hsub h2]
  · have ha_le : 1 + 2 * (a - capX false) / (capX true - capX false) ≤ 3 := by
      have : (a - capX false) / (capX true - capX false) ≤ 1 := (div_le_one h2).mpr (by linarith)
      rw [mul_div_assoc]; linarith
    linarith [not_le.mp hb3]
  · linarith
  · linarith
  · linarith

lemma continuous_phiX : Continuous phiX := by
  unfold phiX
  exact Continuous.if_le continuous_phiXPos (continuous_phiXPos.comp continuous_neg).neg
    continuous_const continuous_id (fun x hx => by simp [← hx, phiXPos_zero])

lemma strictMono_phiX : StrictMono phiX := by
  intro a b hab
  unfold phiX
  by_cases ha : 0 ≤ a
  · have hb : 0 ≤ b := ha.trans hab.le
    simp only [ha, hb, ↓reduceIte]
    exact strictMonoOn_phiXPos ha hb hab
  · by_cases hb : 0 ≤ b
    · simp only [ha, hb, ↓reduceIte]
      have ha_pos : 0 < -a := by linarith
      have h1 : phiXPos 0 < phiXPos (-a) := strictMonoOn_phiXPos le_rfl ha_pos.le ha_pos
      have h2 : phiXPos 0 ≤ phiXPos b := strictMonoOn_phiXPos.monotoneOn le_rfl hb hb
      rw [phiXPos_zero] at h1 h2; linarith
    · simp only [ha, hb, ↓reduceIte]
      have hlt : -b < -a := by linarith
      have := strictMonoOn_phiXPos (show (0 : ℝ) ≤ -b by linarith) (show (0 : ℝ) ≤ -a by linarith) hlt
      linarith

lemma surjective_phiX : Function.Surjective phiX := by
  have h1 : 0 < capX false := by linarith [capX_in_gt_two]
  have h2 : 0 < capX true - capX false := by linarith [capX_sep_gt_two]
  have hpos : ∀ y : ℝ, 0 ≤ y → ∃ x : ℝ, 0 ≤ x ∧ phiXPos x = y := by
    intro y hy
    by_cases hy1 : y ≤ 1
    · refine ⟨y * capX false, mul_nonneg hy h1.le, ?_⟩
      unfold phiXPos; simp only [show y * capX false ≤ capX false by nlinarith, ↓reduceIte,
        mul_div_cancel_right₀ _ h1.ne']
    · by_cases hy3 : y ≤ 3
      · set x := capX false + (y - 1) / 2 * (capX true - capX false)
        have hgt : capX false < x := by dsimp only [x]; nlinarith [not_le.mp hy1]
        have hle : x ≤ capX true := by dsimp only [x]; nlinarith
        refine ⟨x, by linarith, ?_⟩
        unfold phiXPos; simp only [not_le.mpr hgt, hle, ↓reduceIte]
        dsimp only [x]; field_simp [h2.ne']; ring
      · set x := capX true + (y - 3)
        have hgt : capX true < x := by dsimp only [x]; linarith [not_le.mp hy3]
        refine ⟨x, by linarith, ?_⟩
        unfold phiXPos; simp only [show ¬ x ≤ capX false by linarith, not_le.mpr hgt, ↓reduceIte]
        dsimp only [x]; ring
  intro y
  rcases le_total 0 y with hy | hy
  · rcases hpos y hy with ⟨x, hx, hfx⟩
    exact ⟨x, by unfold phiX; simp [hx, hfx]⟩
  · rcases hpos (-y) (by linarith) with ⟨x, hx, hfx⟩
    by_cases hx0 : x = 0
    · subst hx0; rw [phiXPos_zero] at hfx
      exact ⟨0, by unfold phiX; simp [phiXPos_zero]; linarith⟩
    · refine ⟨-x, ?_⟩
      unfold phiX; simp [show ¬ 0 ≤ -x by linarith [lt_of_le_of_ne hx (Ne.symm hx0)], hfx]

lemma phiX_neg (x : ℝ) : phiX (-x) = -phiX x := by
  unfold phiX
  by_cases hx : x = 0
  · subst hx; simp [phiXPos_zero]
  · rcases lt_or_gt_of_ne hx with hlt | hgt
    · simp [show 0 ≤ -x by linarith, show ¬ 0 ≤ x by linarith]
    · simp [show ¬ 0 ≤ -x by linarith, hgt.le]

lemma phiX_mid_band {x : ℝ} (h1 : capX false ≤ x) (h2 : x ≤ capX true) :
    phiX x = 2 + (x - cMid) / cRad := by
  have hx0 : 0 ≤ x := by linarith [capX_in_gt_two]
  have hsep : 0 < capX true - capX false := by linarith [capX_sep_gt_two]
  unfold phiX phiXPos
  simp only [hx0, ↓reduceIte]
  by_cases heq : x ≤ capX false
  · have hxe : x = capX false := le_antisymm heq h1
    subst hxe
    simp only [le_rfl, ↓reduceIte, div_self (by linarith [capX_in_gt_two] : capX false ≠ 0)]
    unfold cMid cRad; field_simp [hsep.ne']; ring
  · simp only [heq, h2, ↓reduceIte]
    unfold cMid cRad; field_simp [hsep.ne']; ring

lemma phiX_capX_false : phiX (capX false) = 1 := by
  rw [phiX_mid_band le_rfl (by linarith [capX_sep_gt_two])]
  unfold cMid cRad; field_simp [(by linarith [capX_sep_gt_two] : capX true - capX false ≠ 0)]; ring

lemma phiX_capX_true : phiX (capX true) = 3 := by
  rw [phiX_mid_band (by linarith [capX_sep_gt_two]) le_rfl]
  unfold cMid cRad; field_simp [(by linarith [capX_sep_gt_two] : capX true - capX false ≠ 0)]; ring

noncomputable def psiZ (n : ℕ) (z : ℝ) : ℝ :=
  if z ≤ 0 then z - 1
  else if z ≤ paramZ n then 2 * z / paramZ n - 1
  else z - paramZ n + 1

lemma continuous_psiZ {n : ℕ} (hn : 1 ≤ n) : Continuous (psiZ n) := by
  have hZ : 0 < paramZ n := by linarith [paramZ_gt_twenty hn]
  unfold psiZ
  have htail : Continuous (fun z => if z ≤ paramZ n then 2 * z / paramZ n - 1 else z - paramZ n + 1) :=
    Continuous.if_le ((continuous_const.mul continuous_id).div_const _ |>.sub continuous_const)
      ((continuous_id.sub continuous_const).add continuous_const)
      continuous_id continuous_const (fun z hz => by
        rw [hz, mul_div_cancel_right₀ _ hZ.ne']; ring)
  exact Continuous.if_le (continuous_id.sub continuous_const) htail continuous_id continuous_const
    (fun z hz => by rw [hz]; simp [hZ.le])

lemma strictMono_psiZ {n : ℕ} (hn : 1 ≤ n) : StrictMono (psiZ n) := by
  have hZ : 0 < paramZ n := by linarith [paramZ_gt_twenty hn]
  intro a b hab; unfold psiZ
  split_ifs with ha1 hb1 hb2 ha2 hb3 hb4
  · linarith
  · have : 0 < 2 * b / paramZ n := div_pos (by linarith [not_le.mp hb1]) hZ
    linarith
  · linarith [not_le.mp hb2]
  · linarith
  · linarith [div_lt_div_of_pos_right (show 2 * a < 2 * b by linarith) hZ]
  · have : 2 * a / paramZ n ≤ 2 := by rw [div_le_iff₀ hZ]; linarith
    linarith [not_le.mp hb3]
  · linarith
  · linarith
  · linarith

lemma surjective_psiZ {n : ℕ} (hn : 1 ≤ n) : Function.Surjective (psiZ n) := by
  have hZ : 0 < paramZ n := by linarith [paramZ_gt_twenty hn]
  intro y
  by_cases h1 : y ≤ -1
  · exact ⟨y + 1, by unfold psiZ; simp [show y + 1 ≤ 0 by linarith]⟩
  · by_cases h2 : y ≤ 1
    · set z := (y + 1) / 2 * paramZ n
      have hz0 : 0 < z := by dsimp only [z]; nlinarith [not_le.mp h1]
      have hzZ : z ≤ paramZ n := by dsimp only [z]; nlinarith
      refine ⟨z, ?_⟩
      unfold psiZ; simp only [not_le.mpr hz0, hzZ, ↓reduceIte]
      dsimp only [z]; field_simp [hZ.ne']; ring
    · refine ⟨y - 1 + paramZ n, ?_⟩
      unfold psiZ
      simp only [show ¬ y - 1 + paramZ n ≤ 0 by linarith [not_le.mp h2],
        show ¬ y - 1 + paramZ n ≤ paramZ n by linarith [not_le.mp h2], ↓reduceIte]
      ring


noncomputable def preFanBodySet (p : ℕ) : Set R3 :=
  {q | ∃ y ∈ Set.Icc (-1 : ℝ) 1, q = WithLp.toLp 2 ![2 + Real.cos (Real.pi * (p : ℝ) * y), y, Real.sin (Real.pi * (p : ℝ) * y)]} ∪
  {q | ∃ y ∈ Set.Icc (-1 : ℝ) 1, q = WithLp.toLp 2 ![2 - Real.cos (Real.pi * (p : ℝ) * y), y, -Real.sin (Real.pi * (p : ℝ) * y)]} ∪
  {q | ∃ y ∈ Set.Icc (-1 : ℝ) 1, q = WithLp.toLp 2 ![-(2 + Real.cos (Real.pi * (p : ℝ) * y)), y, -Real.sin (Real.pi * (p : ℝ) * y)]} ∪
  {q | ∃ y ∈ Set.Icc (-1 : ℝ) 1, q = WithLp.toLp 2 ![-(2 - Real.cos (Real.pi * (p : ℝ) * y)), y, Real.sin (Real.pi * (p : ℝ) * y)]}

noncomputable def step6TopMap (p : R3) : R3 :=
  let q := preBodyMap 0 (reflectY p)
  WithLp.toLp 2 ![phiX (q 0), q 2 + 1, -q 1 / cRad]

noncomputable def step6BotMap (p : R3) : R3 :=
  let q := preBodyMap 0 (reflectY p)
  WithLp.toLp 2 ![phiX (q 0), q 2 - 1, -q 1 / cRad]

noncomputable def preFanTop1Set : Set R3 := step6TopMap '' rawTop1Set 0
noncomputable def preFanTop2Set : Set R3 := step6TopMap '' rawTop2Set 0
noncomputable def preFanBotInSet : Set R3 := step6BotMap '' rawBotInSet
noncomputable def preFanBotOutSet : Set R3 := step6BotMap '' rawBotOutSet

lemma hFan_preFanBodySet (p : ℕ) :
    hFan '' preFanBodySet p = tubeRightIn p ∪ tubeRightOut p ∪ tubeLeftIn p ∪ tubeLeftOut p := by
  unfold preFanBodySet tubeRightIn tubeRightOut tubeLeftIn tubeLeftOut
  simp only [Set.image_union]
  have himg : ∀ f : ℝ → R3, hFan '' {q | ∃ y ∈ Set.Icc (-1 : ℝ) 1, q = f y} =
      {q | ∃ y ∈ Set.Icc (-1 : ℝ) 1, q = hFan (f y)} := fun f => by
    ext q; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  rw [himg, himg, himg, himg]

private lemma paramZ_zero : paramZ 0 = 0 := by unfold paramZ; simp

private lemma preBodyMap_shift_top {n : ℕ} (hn : 1 ≤ n) {p : R3} (hp : 0 ≤ p 2) :
    preBodyMap n (reflectY (WithLp.toLp 2 ![p 0, p 1, p 2 + paramZ n])) =
      WithLp.toLp 2 ![preBodyMap 0 (reflectY p) 0, preBodyMap 0 (reflectY p) 1,
        preBodyMap 0 (reflectY p) 2 + paramZ n] := by
  have hZ : 0 < paramZ n := by linarith [paramZ_gt_twenty hn]
  set kZ : ℤ := -((paramQ * n : ℕ) : ℤ)
  have hθ : -min (paramZ n + z2Off) (max 0 (p 2 + paramZ n)) * cAlpha =
      -min (paramZ 0 + z2Off) (max 0 (p 2)) * cAlpha + (kZ : ℝ) * (2 * Real.pi) := by
    rw [paramZ_zero, zero_add, max_eq_right hp, max_eq_right (by linarith),
      show min (paramZ n + z2Off) (p 2 + paramZ n) = paramZ n + min z2Off (p 2) by rw [add_comm (p 2), min_add_add_left],
      neg_mul, add_mul, paramZ_mul_cAlpha]
    have hk : (kZ : ℝ) = -(((paramQ * n : ℤ) : ℝ)) := by simp [kZ]
    rw [hk]; ring
  have hrot : rotUnwind n (reflectY (WithLp.toLp 2 ![p 0, p 1, p 2 + paramZ n])) =
      WithLp.toLp 2 ![rotUnwind 0 (reflectY p) 0, rotUnwind 0 (reflectY p) 1,
        rotUnwind 0 (reflectY p) 2 + paramZ n] := by
    ext i; fin_cases i
    · change Real.cos (-min (paramZ n + z2Off) (max 0 (p 2 + paramZ n)) * cAlpha) * p 0 -
          Real.sin (-min (paramZ n + z2Off) (max 0 (p 2 + paramZ n)) * cAlpha) * (-p 1) =
        Real.cos (-min (paramZ 0 + z2Off) (max 0 (p 2)) * cAlpha) * p 0 -
          Real.sin (-min (paramZ 0 + z2Off) (max 0 (p 2)) * cAlpha) * (-p 1)
      rw [hθ, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    · change Real.sin (-min (paramZ n + z2Off) (max 0 (p 2 + paramZ n)) * cAlpha) * p 0 +
          Real.cos (-min (paramZ n + z2Off) (max 0 (p 2 + paramZ n)) * cAlpha) * (-p 1) =
        Real.sin (-min (paramZ 0 + z2Off) (max 0 (p 2)) * cAlpha) * p 0 +
          Real.cos (-min (paramZ 0 + z2Off) (max 0 (p 2)) * cAlpha) * (-p 1)
      rw [hθ, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    · rfl
  unfold preBodyMap; rw [hrot]
  ext i; fin_cases i
  · simp [phiShear, shiftZ2, mkPt]
  · simp [phiShear, shiftZ2, mkPt]
  · simp [phiShear, shiftZ2, mkPt]; ring

private lemma preBodyMap_bot_eq {n : ℕ} (hn : 1 ≤ n) {p : R3} (hp : p 2 ≤ z2Off) :
    preBodyMap n (reflectY p) = preBodyMap 0 (reflectY p) := by
  have hZ : 0 < paramZ n := by linarith [paramZ_gt_twenty hn]
  have hmin : min (paramZ n + z2Off) (max 0 (p 2)) = min (paramZ 0 + z2Off) (max 0 (p 2)) := by
    rw [paramZ_zero, zero_add, min_eq_right (max_le (by linarith [z2Off_pos]) (by linarith)),
      min_eq_right (max_le z2Off_pos.le hp)]
  unfold preBodyMap; congr 2; unfold rotUnwind; simp only [reflectY_apply_2, hmin]

private lemma rawTop_shift_eq (n : ℕ) :
    rawTop1Set n = (fun p : R3 => WithLp.toLp 2 ![p 0, p 1, p 2 + paramZ n]) '' rawTop1Set 0 ∧
    rawTop2Set n = (fun p : R3 => WithLp.toLp 2 ![p 0, p 1, p 2 + paramZ n]) '' rawTop2Set 0 := by
  have htf : ∀ o cs φ, tfPos n o cs φ = WithLp.toLp 2 ![tfPos 0 o cs φ 0, tfPos 0 o cs φ 1, tfPos 0 o cs φ 2 + paramZ n] :=
    fun o cs φ => by unfold tfPos tfPos1; split_ifs <;> (ext i; fin_cases i <;> simp [tauTop, screwPi, paramZ_zero]; ring)
  have htv : ∀ o cs s, tvPos n o cs s = WithLp.toLp 2 ![tvPos 0 o cs s 0, tvPos 0 o cs s 1, tvPos 0 o cs s 2 + paramZ n] :=
    fun o cs s => by unfold tvPos; split_ifs <;> (ext i; fin_cases i <;> simp [paramZ_zero]; ring)
  have hts : ∀ sec α, tsPos sec n α = WithLp.toLp 2 ![tsPos sec 0 α 0, tsPos sec 0 α 1, tsPos sec 0 α 2 + paramZ n] :=
    fun sec α => by ext i; fin_cases i <;> simp [tsPos, paramZ_zero]; ring
  have hcomp : ∀ (f0 fn : ℝ → R3) (I : Set ℝ),
      (∀ t, fn t = WithLp.toLp 2 ![f0 t 0, f0 t 1, f0 t 2 + paramZ n]) →
      fn '' I = (fun p : R3 => WithLp.toLp 2 ![p 0, p 1, p 2 + paramZ n]) '' (f0 '' I) := by
    intro f0 fn I h; rw [← Set.image_comp]; ext q; simp [Function.comp, h]
  constructor
  · unfold rawTop1Set; simp only [Set.image_union]
    rw [hcomp _ _ _ (htf true 1), hcomp _ _ _ (htv true 1), hcomp _ _ _ (hts false),
      hcomp _ _ _ (htv false (-1)), hcomp _ _ _ (htf false (-1))]
  · unfold rawTop2Set; simp only [Set.image_union]
    rw [hcomp _ _ _ (htf false 1), hcomp _ _ _ (htv false 1), hcomp _ _ _ (hts true),
      hcomp _ _ _ (htv true (-1)), hcomp _ _ _ (htf true (-1))]

lemma body_step6_preFan (n : ℕ) (hn : 1 ≤ n) :
    AmbientIsotopic (bodyStep5Set n ∪ capsPre n)
      (preFanBodySet (16 * n) ∪ preFanTop1Set ∪ preFanTop2Set ∪ preFanBotInSet ∪ preFanBotOutSet) := by
  have hZ : 0 < paramZ n := by linarith [paramZ_gt_twenty hn]
  let F1 : R3 → R3 := fun p => WithLp.toLp 2 ![phiX (p 0), p 1, p 2]
  let F2 : R3 → R3 := fun p => WithLp.toLp 2 ![p 0, (1 / cRad) * p 1, p 2]
  let F3 : R3 → R3 := fun p => WithLp.toLp 2 ![p 0, p 1, psiZ n (p 2)]
  let F4 : R3 → R3 := fun p => WithLp.toLp 2 ![p 0, p 2, -p 1]
  have h1 := ambientIsotopic_monotoneX continuous_phiX strictMono_phiX surjective_phiX (bodyStep5Set n ∪ capsPre n)
  have h2 := ambientIsotopic_scaleY (div_pos zero_lt_one cRad_pos) (F1 '' (bodyStep5Set n ∪ capsPre n))
  have h3 := ambientIsotopic_monotoneZ (continuous_psiZ hn) (strictMono_psiZ hn) (surjective_psiZ hn)
    (F2 '' (F1 '' (bodyStep5Set n ∪ capsPre n)))
  have h4 := ambientIsotopic_rotX_neg_pi_half (F3 '' (F2 '' (F1 '' (bodyStep5Set n ∪ capsPre n))))
  have htot := ambientIsotopic_trans h1 (ambientIsotopic_trans h2 (ambientIsotopic_trans h3 h4))
  let F : R3 → R3 := fun p => WithLp.toLp 2 ![phiX (p 0), psiZ n (p 2), -p 1 / cRad]
  have hF_eq : F4 '' (F3 '' (F2 '' (F1 '' (bodyStep5Set n ∪ capsPre n)))) =
      F '' (bodyStep5Set n ∪ capsPre n) := by
    rw [← Set.image_comp, ← Set.image_comp, ← Set.image_comp]
    congr 1; ext p i; fin_cases i
    · simp [F, F1, F2, F3, F4]
    · simp [F, F1, F2, F3, F4]
    · simp [F, F1, F2, F3, F4]; ring
  rw [hF_eq] at htot
  have hpsi_Icc : ∀ z ∈ Set.Icc 0 (paramZ n), psiZ n z = 2 * z / paramZ n - 1 := by
    intro z hz; unfold psiZ
    by_cases hz0 : z = 0
    · subst hz0; simp
    · simp only [show ¬ z ≤ 0 by linarith [lt_of_le_of_ne hz.1 (Ne.symm hz0)], hz.2, ↓reduceIte]
  have htrig_y : ∀ y : ℝ,
      Real.cos (paramU n / paramZ n * ((y + 1) / 2 * paramZ n)) = Real.cos (Real.pi * ((16 * n : ℕ) : ℝ) * y) ∧
      Real.sin (paramU n / paramZ n * ((y + 1) / 2 * paramZ n)) = Real.sin (Real.pi * ((16 * n : ℕ) : ℝ) * y) := by
    intro y
    have harg : paramU n / paramZ n * ((y + 1) / 2 * paramZ n) =
        Real.pi * ((16 * n : ℕ) : ℝ) * y + ((8 * n : ℤ) : ℝ) * (2 * Real.pi) := by
      unfold paramU paramP; push_cast; field_simp [hZ.ne']; ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]; exact ⟨rfl, rfl⟩
  have hband : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) → ∀ a : ℝ,
      capX false ≤ cMid + sgn * cRad * Real.cos a ∧ cMid + sgn * cRad * Real.cos a ≤ capX true := by
    intro sgn hsgn a
    have h1 : |sgn * Real.cos a| ≤ 1 := by
      rw [abs_mul]; rcases hsgn with rfl | rfl <;> simp [Real.abs_cos_le_one]
    have h2 : |sgn * cRad * Real.cos a| ≤ cRad := by
      rw [show sgn * cRad * Real.cos a = cRad * (sgn * Real.cos a) by ring, abs_mul, abs_of_pos cRad_pos]
      exact mul_le_of_le_one_right cRad_pos.le h1
    unfold cMid cRad at *; constructor <;> linarith [(abs_le.mp h2).1, (abs_le.mp h2).2]
  have hbody : F '' bodyStep5Set n = preFanBodySet (16 * n) := by
    unfold bodyStep5Set preFanBodySet; simp only [Set.image_union]
    have hstrand : ∀ (s1 s2 s3 : ℝ), (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
        F '' {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z;
          q = WithLp.toLp 2 ![s1 * (cMid + s2 * cRad * Real.cos a), s3 * cRad * Real.sin a, z]} =
        {q | ∃ y ∈ Set.Icc (-1 : ℝ) 1,
          q = WithLp.toLp 2 ![s1 * (2 + s2 * Real.cos (Real.pi * ((16 * n : ℕ) : ℝ) * y)), y,
                              (-s3) * Real.sin (Real.pi * ((16 * n : ℕ) : ℝ) * y)]} := by
      intro s1 s2 s3 hs1 hs2
      ext q; constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        set y := 2 * z / paramZ n - 1
        have hy : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨by dsimp only [y]; have := div_nonneg (mul_nonneg zero_le_two hz.1) hZ.le; linarith,
          by dsimp only [y]; have : 2 * z / paramZ n ≤ 2 := (div_le_iff₀ hZ).mpr (by linarith [hz.2]); linarith⟩
        have hz_eq : z = (y + 1) / 2 * paramZ n := by dsimp only [y]; field_simp [hZ.ne']; ring
        have htr := htrig_y y; rw [← hz_eq] at htr
        have hbx := hband s2 hs2 (paramU n / paramZ n * z)
        have hph : phiX (s1 * (cMid + s2 * cRad * Real.cos (paramU n / paramZ n * z))) =
            s1 * (2 + s2 * Real.cos (paramU n / paramZ n * z)) := by
          have hmid := phiX_mid_band hbx.1 hbx.2
          have hval : 2 + (cMid + s2 * cRad * Real.cos (paramU n / paramZ n * z) - cMid) / cRad =
              2 + s2 * Real.cos (paramU n / paramZ n * z) := by field_simp [cRad_pos.ne']; ring
          rcases hs1 with rfl | rfl
          · rw [one_mul, one_mul, hmid, hval]
          · rw [neg_one_mul, neg_one_mul, phiX_neg, hmid, hval]
        refine ⟨y, hy, ?_⟩
        ext i; fin_cases i
        · change phiX (s1 * (cMid + s2 * cRad * Real.cos (paramU n / paramZ n * z))) =
              s1 * (2 + s2 * Real.cos (Real.pi * ((16 * n : ℕ) : ℝ) * y))
          rw [hph, htr.1]
        · simp [F, hpsi_Icc z hz, y]
        · change -(s3 * cRad * Real.sin (paramU n / paramZ n * z)) / cRad =
              (-s3) * Real.sin (Real.pi * ((16 * n : ℕ) : ℝ) * y)
          rw [htr.2, show -(s3 * cRad * Real.sin (Real.pi * ((16 * n : ℕ) : ℝ) * y)) =
            ((-s3) * Real.sin (Real.pi * ((16 * n : ℕ) : ℝ) * y)) * cRad by ring,
            mul_div_cancel_right₀ _ cRad_pos.ne']
      · rintro ⟨y, hy, rfl⟩
        set z := (y + 1) / 2 * paramZ n
        have hz : z ∈ Set.Icc 0 (paramZ n) := ⟨by dsimp only [z]; nlinarith [hy.1], by dsimp only [z]; nlinarith [hy.2]⟩
        have htr := htrig_y y
        have hbx := hband s2 hs2 (paramU n / paramZ n * z)
        have hph : phiX (s1 * (cMid + s2 * cRad * Real.cos (paramU n / paramZ n * z))) =
            s1 * (2 + s2 * Real.cos (paramU n / paramZ n * z)) := by
          have hmid := phiX_mid_band hbx.1 hbx.2
          have hval : 2 + (cMid + s2 * cRad * Real.cos (paramU n / paramZ n * z) - cMid) / cRad =
              2 + s2 * Real.cos (paramU n / paramZ n * z) := by field_simp [cRad_pos.ne']; ring
          rcases hs1 with rfl | rfl
          · rw [one_mul, one_mul, hmid, hval]
          · rw [neg_one_mul, neg_one_mul, phiX_neg, hmid, hval]
        refine ⟨_, ⟨z, hz, rfl⟩, ?_⟩
        ext i; fin_cases i
        · change phiX (s1 * (cMid + s2 * cRad * Real.cos (paramU n / paramZ n * z))) =
              s1 * (2 + s2 * Real.cos (Real.pi * ((16 * n : ℕ) : ℝ) * y))
          rw [hph, htr.1]
        · simp [F, hpsi_Icc z hz]; dsimp only [z]; field_simp [hZ.ne']; ring
        · change -(s3 * cRad * Real.sin (paramU n / paramZ n * z)) / cRad =
              (-s3) * Real.sin (Real.pi * ((16 * n : ℕ) : ℝ) * y)
          rw [htr.2, show -(s3 * cRad * Real.sin (Real.pi * ((16 * n : ℕ) : ℝ) * y)) =
            ((-s3) * Real.sin (Real.pi * ((16 * n : ℕ) : ℝ) * y)) * cRad by ring,
            mul_div_cancel_right₀ _ cRad_pos.ne']
    have hA := hstrand 1 1 (-1) (Or.inl rfl) (Or.inl rfl)
    have hB := hstrand 1 (-1) 1 (Or.inl rfl) (Or.inr rfl)
    have hC := hstrand (-1) 1 1 (Or.inr rfl) (Or.inl rfl)
    have hD := hstrand (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    simp only [one_mul, neg_mul, neg_neg, sub_eq_add_neg] at hA hB hC hD ⊢
    rw [hA, hB, hC, hD]
  have hcaps : F '' capsPre n =
      preFanTop1Set ∪ preFanTop2Set ∪ preFanBotInSet ∪ preFanBotOutSet := by
    unfold capsPre capsReflected preFanTop1Set preFanTop2Set preFanBotInSet preFanBotOutSet
    simp only [Set.image_union, ← Set.image_comp]
    have hz0 := capsPre_z_bounds 0
    rw [paramZ_zero] at hz0
    have htop_map : ∀ S : Set R3, (∀ p ∈ S, 0 ≤ p 2) → (∀ p ∈ S, 0 ≤ preBodyMap 0 (reflectY p) 2) →
        (F ∘ preBodyMap n ∘ reflectY) '' ((fun p : R3 => WithLp.toLp 2 ![p 0, p 1, p 2 + paramZ n]) '' S) = step6TopMap '' S := by
      intro S hSp hSq; rw [← Set.image_comp]
      have hpt : ∀ p ∈ S, F (preBodyMap n (reflectY (WithLp.toLp 2 ![p 0, p 1, p 2 + paramZ n]))) = step6TopMap p := fun p hp => by
        rw [preBodyMap_shift_top hn (hSp p hp)]
        set q := preBodyMap 0 (reflectY p)
        have hq0 : 0 ≤ q 2 := hSq p hp
        have hpsi : psiZ n (q 2 + paramZ n) = q 2 + 1 := by
          unfold psiZ
          by_cases hp0 : q 2 = 0
          · rw [hp0, zero_add]; simp only [not_le.mpr hZ, le_rfl, ↓reduceIte, mul_div_cancel_right₀ _ hZ.ne']; ring
          · have hp_pos : 0 < q 2 := lt_of_le_of_ne hq0 (Ne.symm hp0)
            simp only [show ¬ q 2 + paramZ n ≤ 0 by linarith, show ¬ q 2 + paramZ n ≤ paramZ n by linarith, ↓reduceIte]; ring
        ext i; fin_cases i <;> simp [F, step6TopMap, q, hpsi]
      exact Set.image_congr hpt
    have hbot_map : ∀ S : Set R3, (∀ p ∈ S, p 2 ≤ z2Off) → (∀ p ∈ S, preBodyMap 0 (reflectY p) 2 ≤ 0) →
        (F ∘ preBodyMap n ∘ reflectY) '' S = step6BotMap '' S := by
      intro S hSp hSq
      have hpt : ∀ p ∈ S, F (preBodyMap n (reflectY p)) = step6BotMap p := fun p hp => by
        rw [preBodyMap_bot_eq hn (hSp p hp)]
        have hpsi : psiZ n (preBodyMap 0 (reflectY p) 2) = preBodyMap 0 (reflectY p) 2 - 1 := by
          unfold psiZ; simp [hSq p hp]
        ext i; fin_cases i <;> simp [F, step6BotMap, hpsi]
      exact Set.image_congr hpt
    rw [(rawTop_shift_eq n).1, (rawTop_shift_eq n).2,
      htop_map _ (fun p hp => rawTop_z_nonneg p (Or.inl hp)) (fun p hp => hz0.1 p (Or.inl hp)),
      htop_map _ (fun p hp => rawTop_z_nonneg p (Or.inr hp)) (fun p hp => hz0.1 p (Or.inr hp)),
      hbot_map _ (fun p hp => rawBot_z_le_z2Off p (Or.inl hp)) (fun p hp => hz0.2 p (Or.inl hp)),
      hbot_map _ (fun p hp => rawBot_z_le_z2Off p (Or.inr hp)) (fun p hp => hz0.2 p (Or.inr hp))]
  have himg : F '' (bodyStep5Set n ∪ capsPre n) =
      preFanBodySet (16 * n) ∪ preFanTop1Set ∪ preFanTop2Set ∪ preFanBotInSet ∪ preFanBotOutSet := by
    rw [Set.image_union, hbody, hcaps]; ext p; simp only [Set.mem_union]; tauto
  exact himg ▸ htot

lemma body_full_to_preFan (n : ℕ) (hn : 1 ≤ n) :
    AmbientIsotopic ((thickKnotCurve n hn).γ '' Set.Ico 0 (rawLoop n hn).len)
      (preFanBodySet (16 * n) ∪ preFanTop1Set ∪ preFanTop2Set ∪ preFanBotInSet ∪ preFanBotOutSet) := by
  rw [thickKnotCurve_image_Ico n hn]
  exact ambientIsotopic_trans (body_step1_unwind n hn)
    (ambientIsotopic_trans (body_step2_straighten_inner n hn)
      (ambientIsotopic_trans (body_step3_sync_z n hn)
        (ambientIsotopic_trans (body_step4a_ang_align n hn)
          (ambientIsotopic_trans (body_step4b_rad_align n hn)
            (ambientIsotopic_trans (body_step5_center_sym n hn) (body_step6_preFan n hn))))))

end TightKnotC22b
