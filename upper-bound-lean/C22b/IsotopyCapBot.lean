module

public import C22b.IsotopyBotModel
public import C22b.IsotopyBotWarps


@[expose] public section

open Real

namespace TightKnotC22b

private noncomputable def gCurve (w z : ℝ → ℝ) : Set R3 :=
  {q | ∃ t ∈ Set.Icc (-2 : ℝ) 2, q = mkPt (t * w t) (-w t) (z t)}

private lemma image_bot_triple {F : R3 → R3} {Sfix : Set R3}
    {w1 w2 z1 z2 w1' w2' z1' z2' : ℝ → ℝ}
    (hfix : ∀ q ∈ Sfix, F q = q)
    (h1 : ∀ t ∈ Set.Icc (-2 : ℝ) 2, F (mkPt (t * w1 t) (-w1 t) (z1 t)) = mkPt (t * w1' t) (-w1' t) (z1' t))
    (h2 : ∀ t ∈ Set.Icc (-2 : ℝ) 2, F (mkPt (t * w2 t) (-w2 t) (z2 t)) = mkPt (t * w2' t) (-w2' t) (z2' t)) :
    F '' (Sfix ∪ gCurve w1 z1 ∪ gCurve w2 z2) = Sfix ∪ gCurve w1' z1' ∪ gCurve w2' z2' := by
  simp only [Set.image_union]; congr 1
  · congr 1
    · ext q; exact ⟨by rintro ⟨x, hx, rfl⟩; rwa [hfix x hx], fun hq => ⟨q, hq, hfix q hq⟩⟩
    · ext q; exact ⟨by rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, h1 t ht⟩, by rintro ⟨t, ht, rfl⟩; exact ⟨_, ⟨t, ht, rfl⟩, h1 t ht⟩⟩
  · ext q; exact ⟨by rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, h2 t ht⟩, by rintro ⟨t, ht, rfl⟩; exact ⟨_, ⟨t, ht, rfl⟩, h2 t ht⟩⟩

private lemma slope_mul_cancel {a b t : ℝ} (ha : a ≠ 0) : b / a * (t * a) = t * b := by
  rw [show b / a * (t * a) = t * (b / a * a) by ring, div_mul_cancel₀ b ha]

lemma tubeAndTop_outside_botWedge (p : ℕ) :
    ∀ q ∈ tubeRightIn p ∪ tubeRightOut p ∪ tubeLeftIn p ∪ tubeLeftOut p ∪ topArc1 ∪ topArc2,
      0 ≤ q 1 ∨ -2 * q 1 ≤ |q 0| := by
  have htube : ∀ x y z : ℝ, 1 ≤ |x| → |x| ≤ 3 → y ∈ Set.Icc (-1 : ℝ) 1 →
      -2 * (hFan (mkPt x y z) 1) ≤ |hFan (mkPt x y z) 0| := fun x y z hx1 hx3 hy => by
    have hcs1 : cScaleS 1 x = |x| / 2 := by unfold cScaleS; simp [cScale_eq_half_abs hx1 hx3]
    have hrf : 0 < rFactorS 1 x (y * cScaleS 1 x) := rFactorS_pos ⟨zero_le_one, le_rfl⟩ _ _
    change -2 * (rFactorS 1 x (y * cScaleS 1 x) * (y * cScaleS 1 x)) ≤ |rFactorS 1 x (y * cScaleS 1 x) * x|
    rw [abs_mul, abs_of_pos hrf, hcs1]; rw [hcs1] at hrf
    rw [show -2 * (rFactorS 1 x (y * (|x| / 2)) * (y * (|x| / 2))) = rFactorS 1 x (y * (|x| / 2)) * |x| * (-y) by ring]
    nlinarith [mul_nonneg hrf.le (abs_nonneg x), hy.1]
  have htop : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ r : ℝ, 0 ≤ r →
      0 ≤ r * Real.sin (thetaWall0 + u * (Real.pi - 2 * thetaWall0)) := fun u hu r hr =>
    mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hu.1, thetaWall0_pos, thetaWall0_lt_pi_fourth])
      (by nlinarith [hu.2, thetaWall0_pos, thetaWall0_lt_pi_fourth]))
  have htube_cos : ∀ (sgn : ℝ) (s : ℝ) (y z : ℝ), (sgn = 1 ∨ sgn = -1) →
      1 ≤ s → s ≤ 3 → y ∈ Set.Icc (-1 : ℝ) 1 →
      -2 * (hFan (mkPt (sgn * s) y z) 1) ≤ |hFan (mkPt (sgn * s) y z) 0| := fun sgn s y z hsgn h1 h3 hy => by
    have habs : |sgn * s| = s := by rcases hsgn with rfl | rfl <;> simp [abs_of_nonneg (by linarith : 0 ≤ s)]
    exact htube (sgn * s) y z (by rw [habs]; exact h1) (by rw [habs]; exact h3) hy
  intro q hq
  rcases hq with (((((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩)
  · right; have h1 := Real.neg_one_le_cos (Real.pi * (p : ℝ) * y); have h2 := Real.cos_le_one (Real.pi * (p : ℝ) * y)
    simpa using htube_cos 1 (2 + Real.cos (Real.pi * (p : ℝ) * y)) y _ (Or.inl rfl) (by linarith) (by linarith) hy
  · right; have h1 := Real.neg_one_le_cos (Real.pi * (p : ℝ) * y); have h2 := Real.cos_le_one (Real.pi * (p : ℝ) * y)
    simpa using htube_cos 1 (2 - Real.cos (Real.pi * (p : ℝ) * y)) y _ (Or.inl rfl) (by linarith) (by linarith) hy
  · right; have h1 := Real.neg_one_le_cos (Real.pi * (p : ℝ) * y); have h2 := Real.cos_le_one (Real.pi * (p : ℝ) * y)
    simpa [neg_mul] using htube_cos (-1) (2 + Real.cos (Real.pi * (p : ℝ) * y)) y _ (Or.inr rfl) (by linarith) (by linarith) hy
  · right; have h1 := Real.neg_one_le_cos (Real.pi * (p : ℝ) * y); have h2 := Real.cos_le_one (Real.pi * (p : ℝ) * y)
    simpa [neg_mul] using htube_cos (-1) (2 - Real.cos (Real.pi * (p : ℝ) * y)) y _ (Or.inr rfl) (by linarith) (by linarith) hy
  · left; exact htop u hu _ (by linarith [Real.cos_le_one (Real.pi * u)])
  · left; exact htop u hu _ (by linarith [Real.neg_one_le_cos (Real.pi * u)])

private lemma tClamp2_eq_pm2_of_outside {q : R3} (hy : q 1 < -(1 : ℝ) / 20)
    (h : 0 ≤ q 1 ∨ -2 * q 1 ≤ |q 0|) : tClamp2 q = -2 ∨ tClamp2 q = 2 := by
  rcases h with h0 | h2
  · linarith
  · have hge : 2 ≤ |tBot q| := by
      unfold tBot; simp only [hy, ↓reduceIte]
      rw [abs_div, abs_of_pos (by linarith : 0 < -q 1), le_div_iff₀ (by linarith)]; linarith
    unfold tClamp2
    rcases le_or_gt 0 (tBot q) with hp | hn
    · rw [abs_of_nonneg hp] at hge
      right; rw [min_eq_left hge, max_eq_right (by norm_num)]
    · rw [abs_of_neg hn] at hge
      left; rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private noncomputable def wFlatIn (t : ℝ) : ℝ := 1 / Real.sqrt (1 + t ^ 2)
private noncomputable def wFlatOut (t : ℝ) : ℝ := 3 / Real.sqrt (1 + t ^ 2)

private lemma arctan_two_eq : Real.arctan 2 = Real.pi / 2 - thetaWall0 := by
  unfold thetaWall0
  have h1 := thetaWall0_pos; unfold thetaWall0 at h1
  have h2 := thetaWall0_lt_pi_fourth; unfold thetaWall0 at h2
  have ht : Real.tan (Real.pi / 2 - Real.arctan (1 / 2)) = 2 := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
        Real.cos_arctan, Real.sin_arctan]
    have hsq : 0 < Real.sqrt (1 + ((1 : ℝ) / 2) ^ 2) := by positivity
    field_simp [hsq.ne']
  conv_lhs => rw [← ht]
  rw [Real.arctan_tan (by linarith) (by linarith)]

private lemma gCurve_botArcFlat (r : ℝ) :
    gCurve (fun t => r / Real.sqrt (1 + t ^ 2)) (fun _ => 0) =
      {q | ∃ u ∈ Set.Icc (0 : ℝ) 1,
        let θ := Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0)
        q = mkPt (r * Real.cos θ) (r * Real.sin θ) 0} := by
  have hθ0 := thetaWall0_pos; have hθ1 := thetaWall0_lt_pi_fourth
  have hspan : 0 < Real.pi - 2 * thetaWall0 := by linarith
  have htrig : ∀ α : ℝ,
      Real.cos (3 * Real.pi / 2 + α) = Real.sin α ∧
      Real.sin (3 * Real.pi / 2 + α) = -Real.cos α := fun α => by
    constructor
    · rw [show 3 * Real.pi / 2 + α = (Real.pi / 2 - (-α)) + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two_sub, Real.sin_neg, neg_neg]
    · rw [show 3 * Real.pi / 2 + α = (Real.pi / 2 - (-α)) + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two_sub, Real.cos_neg]
  ext q; refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    set α := Real.arctan t
    have hα1 : -(Real.pi / 2 - thetaWall0) ≤ α := by
      have := Real.arctan_strictMono.monotone ht.1
      rw [Real.arctan_neg, arctan_two_eq] at this; exact this
    have hα2 : α ≤ Real.pi / 2 - thetaWall0 := by
      have := Real.arctan_strictMono.monotone ht.2
      rwa [arctan_two_eq] at this
    set u := (α + (Real.pi / 2 - thetaWall0)) / (Real.pi - 2 * thetaWall0)
    have hu : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hspan.le, (div_le_one hspan).mpr (by linarith)⟩
    have hθ : Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0) = 3 * Real.pi / 2 + α := by
      dsimp only [u]; rw [div_mul_cancel₀ _ hspan.ne']; ring
    refine ⟨u, hu, ?_⟩
    dsimp only; rw [hθ, (htrig α).1, (htrig α).2, Real.sin_arctan, Real.cos_arctan]
    have hsq : Real.sqrt (1 + t ^ 2) = Real.sqrt (1 + t ^ 2) := rfl
    ext i; fin_cases i
    · change t * (r / Real.sqrt (1 + t ^ 2)) = r * (t / Real.sqrt (1 + t ^ 2)); ring
    · change -(r / Real.sqrt (1 + t ^ 2)) = r * -(1 / Real.sqrt (1 + t ^ 2)); ring
    · rfl
  · rintro ⟨u, hu, rfl⟩
    set θ := Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0)
    set α := θ - 3 * Real.pi / 2
    have hα1 : -(Real.pi / 2 - thetaWall0) ≤ α := by dsimp [α, θ]; nlinarith [hu.1]
    have hα2 : α ≤ Real.pi / 2 - thetaWall0 := by dsimp [α, θ]; nlinarith [hu.2]
    have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    set t := Real.tan α
    have htan_hi : Real.tan (Real.pi / 2 - thetaWall0) = 2 := by
      rw [← arctan_two_eq, Real.tan_arctan]
    have ht : t ∈ Set.Icc (-2 : ℝ) 2 := by
      constructor
      · have h1 := Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hα1
        rwa [Real.tan_neg, htan_hi] at h1
      · have h2 := Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hα2
        rwa [htan_hi] at h2
    have hsq_eq : Real.sqrt (1 + t ^ 2) = 1 / Real.cos α := by
      have h1 : 1 + t ^ 2 = (1 / Real.cos α) ^ 2 := by
        dsimp [t]; rw [Real.tan_eq_sin_div_cos, div_pow, div_pow, one_pow]
        field_simp [hcos_pos.ne']; linear_combination Real.cos_sq_add_sin_sq α
      rw [h1, Real.sqrt_sq (one_div_nonneg.mpr hcos_pos.le)]
    refine ⟨t, ht, ?_⟩
    have hθ_eq : θ = 3 * Real.pi / 2 + α := by dsimp [α]; ring
    dsimp only; rw [hθ_eq, (htrig α).1, (htrig α).2, hsq_eq]
    ext i; fin_cases i
    · change r * Real.sin α = t * (r / (1 / Real.cos α))
      dsimp [t]; rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_pos.ne']
    · change r * -Real.cos α = -(r / (1 / Real.cos α))
      field_simp [hcos_pos.ne']
    · rfl

lemma isotopy_bot_caps (p : ℕ) :
    AmbientIsotopic
      (tubeRightIn p ∪ tubeRightOut p ∪ tubeLeftIn p ∪ tubeLeftOut p ∪
        topArc1 ∪ topArc2 ∪ (hFan '' preFanBotInSet) ∪ (hFan '' preFanBotOutSet))
      (TorusPreGFlat p) := by
  set Sfix := tubeRightIn p ∪ tubeRightOut p ∪ tubeLeftIn p ∪ tubeLeftOut p ∪ topArc1 ∪ topArc2
  have hSfix : ∀ q ∈ Sfix, 0 ≤ q 1 ∨ -2 * q 1 ≤ |q 0| := tubeAndTop_outside_botWedge p
  rcases exists_bot_graphs with ⟨wIn, wOut, zIn, zOut, hwInc, hwOutc, hzInc, hzOutc,
    hwInB, hwOutB, hzIn0, hzOut0, hwb, hSep, hzb, hImgIn, hImgOut⟩
  -- Step 1: Flatten zIn -> 0 and zOut -> 0 simultaneously via botWedge_flattenZ
  let zShift : ℝ → ℝ → ℝ := fun t w =>
    let u := clamp01 ((w - wIn t) / (wOut t - wIn t))
    (1 - u) * zIn t + u * zOut t
  let F1 : R3 → R3 := fun q => mkPt (q 0) (q 1) (q 2 - etaBot (q 1) * zShift (tClamp2 q) (-q 1))
  have h1 := botWedge_flattenZ hwInc hwOutc hzInc hzOutc hSep hzb (Sfix ∪ gCurve wIn zIn ∪ gCurve wOut zOut)
  have hF1_fix : ∀ q ∈ Sfix, F1 q = q := fun q hq => by
    by_cases hy : q 1 < -(1 : ℝ) / 20
    · have htc := tClamp2_eq_pm2_of_outside hy (hSfix q hq)
      have hzs0 : zShift (tClamp2 q) (-q 1) = 0 := by
        dsimp [zShift]
        rcases htc with h | h
        · rw [h, hzIn0.1, hzOut0.1]; ring
        · rw [h, hzIn0.2, hzOut0.2]; ring
      dsimp [F1]; rw [hzs0, mul_zero, sub_zero]; ext i; fin_cases i <;> rfl
    · dsimp [F1]; rw [etaBot_ge_neg20 (not_lt.mp hy), zero_mul, sub_zero]; ext i; fin_cases i <;> rfl
  have hF1_in : ∀ t ∈ Set.Icc (-2 : ℝ) 2,
      F1 (mkPt (t * wIn t) (-wIn t) (zIn t)) = mkPt (t * wIn t) (-wIn t) 0 := fun t ht => by
    have hw := (hwb t ht).1
    have htc : tClamp2 (mkPt (t * wIn t) (-wIn t) (zIn t)) = t := by
      unfold tClamp2; rw [tBot_of_slope hw.le, min_eq_right ht.2, max_eq_right ht.1]
    have he1 : etaBot (-wIn t) = 1 := etaBot_le_neg10 (by linarith)
    ext i; fin_cases i
    · rfl
    · rfl
    · change zIn t - etaBot (-wIn t) * zShift (tClamp2 (mkPt (t * wIn t) (-wIn t) (zIn t))) (-(-wIn t)) = 0
      rw [he1, htc, neg_neg]; dsimp [zShift]; rw [sub_self, zero_div, clamp01_le_zero le_rfl]; ring
  have hF1_out : ∀ t ∈ Set.Icc (-2 : ℝ) 2,
      F1 (mkPt (t * wOut t) (-wOut t) (zOut t)) = mkPt (t * wOut t) (-wOut t) 0 := fun t ht => by
    have hw := (hwb t ht).2.2.1; have hsep := hSep t ht
    have htc : tClamp2 (mkPt (t * wOut t) (-wOut t) (zOut t)) = t := by
      unfold tClamp2; rw [tBot_of_slope hw.le, min_eq_right ht.2, max_eq_right ht.1]
    have he1 : etaBot (-wOut t) = 1 := etaBot_le_neg10 (by linarith)
    ext i; fin_cases i
    · rfl
    · rfl
    · change zOut t - etaBot (-wOut t) * zShift (tClamp2 (mkPt (t * wOut t) (-wOut t) (zOut t))) (-(-wOut t)) = 0
      rw [he1, htc, neg_neg]; dsimp [zShift]
      rw [div_self (sub_ne_zero.mpr hsep.ne'), clamp01_ge_one le_rfl]; ring
  have hStep1 : AmbientIsotopic (Sfix ∪ gCurve wIn zIn ∪ gCurve wOut zOut)
      (Sfix ∪ gCurve wIn (fun _ => 0) ∪ gCurve wOut (fun _ => 0)) :=
    (image_bot_triple hF1_fix hF1_in hF1_out) ▸ h1
  -- Step 2: Radial warp (wIn, wOut) -> (wFlatIn, wFlatOut) via botWedge_warpW_full
  have hwFIn_c : Continuous wFlatIn :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)).sqrt fun t => (Real.sqrt_pos.mpr (by positivity)).ne'
  have hwFOut_c : Continuous wFlatOut :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)).sqrt fun t => (Real.sqrt_pos.mpr (by positivity)).ne'
  have ha_ord : ∀ t ∈ Set.Icc (-2 : ℝ) 2, (1 : ℝ) / 10 < wIn t ∧ wIn t < wOut t ∧ wOut t < 200 := fun t ht =>
    ⟨(hwb t ht).1, hSep t ht, (hwb t ht).2.2.2⟩
  have hb_ord : ∀ t ∈ Set.Icc (-2 : ℝ) 2, (1 : ℝ) / 10 < wFlatIn t ∧ wFlatIn t < wFlatOut t ∧ wFlatOut t < 200 := fun t ht => by
    have hsq_lo : (1 : ℝ) ≤ Real.sqrt (1 + t ^ 2) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
    have hsq_hi : Real.sqrt (1 + t ^ 2) ≤ 3 := by
      have h1 : 1 + t ^ 2 ≤ 9 := by nlinarith [ht.1, ht.2]
      calc Real.sqrt (1 + t ^ 2) ≤ Real.sqrt 9 := Real.sqrt_le_sqrt h1
        _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq_pos : 0 < Real.sqrt (1 + t ^ 2) := by linarith
    unfold wFlatIn wFlatOut
    refine ⟨(lt_div_iff₀ hsq_pos).mpr (by linarith), div_lt_div_of_pos_right (by norm_num) hsq_pos,
      (div_lt_iff₀ hsq_pos).mpr (by linarith)⟩
  let F2 : R3 → R3 := fun q =>
    let tc := tClamp2 q; let w' := pwl2 ((1 : ℝ) / 10) 200 (wIn tc) (wOut tc) (wFlatIn tc) (wFlatOut tc) (-q 1)
    if q 1 < -(1 : ℝ) / 20 then mkPt ((w' / (-q 1)) * q 0) (-w') (q 2) else q
  have h2 := botWedge_warpW_full hwInc hwOutc hwFIn_c hwFOut_c ha_ord hb_ord
    (Sfix ∪ gCurve wIn (fun _ => 0) ∪ gCurve wOut (fun _ => 0))
  have hwF_pm2 : wFlatIn (-2) = 1 / Real.sqrt 5 ∧ wFlatIn 2 = 1 / Real.sqrt 5 ∧
      wFlatOut (-2) = 3 / Real.sqrt 5 ∧ wFlatOut 2 = 3 / Real.sqrt 5 := by
    unfold wFlatIn wFlatOut; norm_num
  have hF2_fix : ∀ q ∈ Sfix, F2 q = q := fun q hq => by
    dsimp [F2]; by_cases hy : q 1 < -(1 : ℝ) / 20
    · simp only [hy, ↓reduceIte]
      have htc := tClamp2_eq_pm2_of_outside hy (hSfix q hq)
      have ho := ha_ord (tClamp2 q) (tClamp2_mem q)
      have heq1 : wFlatIn (tClamp2 q) = wIn (tClamp2 q) := by
        rcases htc with h | h <;> rw [h]
        · rw [hwF_pm2.1, hwInB.1]
        · rw [hwF_pm2.2.1, hwInB.2]
      have heq2 : wFlatOut (tClamp2 q) = wOut (tClamp2 q) := by
        rcases htc with h | h <;> rw [h]
        · rw [hwF_pm2.2.2.1, hwOutB.1]
        · rw [hwF_pm2.2.2.2, hwOutB.2]
      rw [heq1, heq2, pwl2_self ho.1 ho.2.1 ho.2.2, div_self (by linarith : -q 1 ≠ 0), one_mul, neg_neg]
      ext i; fin_cases i <;> rfl
    · simp [hy]
  have hF2_in : ∀ t ∈ Set.Icc (-2 : ℝ) 2,
      F2 (mkPt (t * wIn t) (-wIn t) 0) = mkPt (t * wFlatIn t) (-wFlatIn t) 0 := fun t ht => by
    have ho := ha_ord t ht
    have htc : tClamp2 (mkPt (t * wIn t) (-wIn t) 0) = t := by
      unfold tClamp2; rw [tBot_of_slope ho.1.le, min_eq_right ht.2, max_eq_right ht.1]
    dsimp [F2]; simp only [show -wIn t < -(1 : ℝ) / 20 by linarith [ho.1], ↓reduceIte, htc, neg_neg,
      pwl2_at_a1 ho.1]
    ext i; fin_cases i <;> [exact slope_mul_cancel (by linarith [ho.1]); rfl; rfl]
  have hF2_out : ∀ t ∈ Set.Icc (-2 : ℝ) 2,
      F2 (mkPt (t * wOut t) (-wOut t) 0) = mkPt (t * wFlatOut t) (-wFlatOut t) 0 := fun t ht => by
    have ho := ha_ord t ht
    have htc : tClamp2 (mkPt (t * wOut t) (-wOut t) 0) = t := by
      unfold tClamp2; rw [tBot_of_slope (ho.1.trans ho.2.1).le, min_eq_right ht.2, max_eq_right ht.1]
    dsimp [F2]; simp only [show -wOut t < -(1 : ℝ) / 20 by linarith [ho.1, ho.2.1], ↓reduceIte, htc, neg_neg,
      pwl2_at_a2 ho.1 ho.2.1]
    ext i; fin_cases i <;> [exact slope_mul_cancel (by linarith [ho.1, ho.2.1]); rfl; rfl]
  have hStep2 : AmbientIsotopic (Sfix ∪ gCurve wIn (fun _ => 0) ∪ gCurve wOut (fun _ => 0))
      (Sfix ∪ gCurve wFlatIn (fun _ => 0) ∪ gCurve wFlatOut (fun _ => 0)) :=
    (image_bot_triple hF2_fix hF2_in hF2_out) ▸ h2
  have hSrc_eq : tubeRightIn p ∪ tubeRightOut p ∪ tubeLeftIn p ∪ tubeLeftOut p ∪
      topArc1 ∪ topArc2 ∪ (hFan '' preFanBotInSet) ∪ (hFan '' preFanBotOutSet) =
      Sfix ∪ gCurve wIn zIn ∪ gCurve wOut zOut := by
    rw [hImgIn, hImgOut]; rfl
  have hDst_eq : Sfix ∪ gCurve wFlatIn (fun _ => 0) ∪ gCurve wFlatOut (fun _ => 0) = TorusPreGFlat p := by
    have hIn : gCurve wFlatIn (fun _ => 0) = botArcOutFlat := by
      have h := gCurve_botArcFlat 1
      change gCurve wFlatIn (fun _ => 0) = _ at h
      rw [h]; unfold botArcOutFlat; ext q; simp [mkPt]
    have hOut : gCurve wFlatOut (fun _ => 0) = botArcInFlat := by
      have h := gCurve_botArcFlat 3
      change gCurve wFlatOut (fun _ => 0) = _ at h
      rw [h]; unfold botArcInFlat; rfl
    rw [hIn, hOut]; dsimp only [Sfix]; unfold TorusPreGFlat
    ext q; simp only [Set.mem_union]; tauto
  rw [hSrc_eq, ← hDst_eq]
  exact ambientIsotopic_trans hStep1 hStep2

end TightKnotC22b
