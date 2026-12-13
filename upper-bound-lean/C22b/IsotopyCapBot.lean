module

public import C22b.IsotopyBotModel
public import C22b.IsotopyBotWarpsW


@[expose] public section

open Real

namespace TightKnotC22b

private noncomputable def gCurve (w z : ℝ → ℝ) : Set R3 :=
  {q | ∃ t ∈ Set.Icc (-2 : ℝ) 2, q = mkPt (t * w t) (-w t) (z t)}

private lemma negZ_gCurve (w z : ℝ → ℝ) : negZ '' gCurve w z = gCurve w (fun t => -z t) := by
  ext q; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, by ext i; fin_cases i <;> simp [negZ]⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨_, ⟨t, ht, rfl⟩, by ext i; fin_cases i <;> simp [negZ]⟩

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

private lemma not_in_botWedge {q : R3} (h : 0 ≤ q 1 ∨ -2 * q 1 ≤ |q 0|) :
    ¬ (q 1 < -(1 : ℝ) / 20 ∧ tBot q ∈ Set.Ioo (-2 : ℝ) 2) := by
  rintro ⟨hy, ht1, ht2⟩; rcases h with h1 | h2
  · linarith
  · unfold tBot at ht1 ht2; simp only [hy, ↓reduceIte] at ht1 ht2
    have habs := abs_lt.mpr ⟨ht1, ht2⟩
    rw [abs_div, abs_of_pos (by linarith : 0 < -q 1), div_lt_iff₀ (by linarith)] at habs; linarith

private lemma isotopy_bot_z_half (Sfix : Set R3)
    (hfix : ∀ q ∈ Sfix, 0 ≤ q 1 ∨ -2 * q 1 ≤ |q 0|)
    {wA wB zA1 zB1 zA2 zB2 : ℝ → ℝ}
    (hzA1c : Continuous zA1) (hzB1c : Continuous zB1) (hzA2c : Continuous zA2) (hzB2c : Continuous zB2)
    (hwBd : ∀ t ∈ Set.Icc (-2 : ℝ) 2, (1 : ℝ) / 10 < wA t ∧ (1 : ℝ) / 10 < wB t)
    (hz0 : zA1 (-2) = 0 ∧ zA1 0 = 0 ∧ zB1 0 = 0 ∧ zB1 2 = 0 ∧ zA2 (-2) = 0 ∧ zA2 0 = 0 ∧ zB2 0 = 0 ∧ zB2 2 = 0)
    (hA_neg : ∀ t ∈ Set.Ioo (-2 : ℝ) 0, 0 < zA1 t ∧ zA1 t < 50 ∧ 0 < zA2 t ∧ zA2 t < 50 ∧ zB1 t ≤ 0)
    (hB_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 2, 0 < zB1 t ∧ zB1 t < 50 ∧ 0 < zB2 t ∧ zB2 t < 50 ∧ zA1 t ≤ 0) :
    AmbientIsotopic (Sfix ∪ gCurve wA zA1 ∪ gCurve wB zB1)
      (Sfix ∪ gCurve wA (fun t => if t ≤ 0 then zA2 t else zA1 t) ∪ gCurve wB (fun t => if t ≤ 0 then zB1 t else zB2 t)) := by
  let z1 : ℝ → ℝ := fun t => if t ≤ 0 then zA1 t else zB1 t
  let z2 : ℝ → ℝ := fun t => if t ≤ 0 then zA2 t else zB2 t
  have hz1c : Continuous z1 := Continuous.if_le hzA1c hzB1c continuous_id continuous_const fun t ht => by rw [ht, hz0.2.1, hz0.2.2.1]
  have hz2c : Continuous z2 := Continuous.if_le hzA2c hzB2c continuous_id continuous_const fun t ht => by rw [ht, hz0.2.2.2.2.2.1, hz0.2.2.2.2.2.2.1]
  have hz1_0 : z1 (-2) = 0 ∧ z1 0 = 0 ∧ z1 2 = 0 := by dsimp [z1]; exact ⟨by simp [hz0.1], by simp [hz0.2.1], by simp [hz0.2.2.2.1]⟩
  have hz2_0 : z2 (-2) = 0 ∧ z2 0 = 0 ∧ z2 2 = 0 := by dsimp [z2]; exact ⟨by simp [hz0.2.2.2.2.1], by simp [hz0.2.2.2.2.2.1], by simp [hz0.2.2.2.2.2.2.2]⟩
  have hz1_in : ∀ t ∈ Set.Ioo (-2 : ℝ) 2, t ≠ 0 → 0 < z1 t ∧ z1 t < 50 := fun t ht hne => by
    dsimp [z1]; split_ifs with h0
    · have h := hA_neg t ⟨ht.1, lt_of_le_of_ne h0 hne⟩; exact ⟨h.1, h.2.1⟩
    · have h := hB_pos t ⟨not_le.mp h0, ht.2⟩; exact ⟨h.1, h.2.1⟩
  have hz2_in : ∀ t ∈ Set.Ioo (-2 : ℝ) 2, t ≠ 0 → 0 < z2 t ∧ z2 t < 50 := fun t ht hne => by
    dsimp [z2]; split_ifs with h0
    · have h := hA_neg t ⟨ht.1, lt_of_le_of_ne h0 hne⟩; exact ⟨h.2.2.1, h.2.2.2.1⟩
    · have h := hB_pos t ⟨not_le.mp h0, ht.2⟩; exact ⟨h.2.2.1, h.2.2.2.1⟩
  let F : R3 → R3 := fun q =>
    let act := q 1 < -(1 : ℝ) / 20 ∧ tBot q ∈ Set.Ioo (-2 : ℝ) 2 ∧ tBot q ≠ 0
    let a := if act then z1 (tBot q) else 0
    let b := a + etaBot (q 1) * (if act then z2 (tBot q) - z1 (tBot q) else 0)
    mkPt (q 0) (q 1) (pwl1 0 50 a b (q 2))
  have hstep := botWedge_warpZ_pos hz1c hz2c hz1_0 hz2_0 hz1_in hz2_in (Sfix ∪ gCurve wA zA1 ∪ gCurve wB zB1)
  have hF_fix : ∀ q ∈ Sfix, F q = q := fun q hq => by
    have hn : ¬ (q 1 < -(1 : ℝ) / 20 ∧ tBot q ∈ Set.Ioo (-2 : ℝ) 2 ∧ tBot q ≠ 0) :=
      fun h => not_in_botWedge (hfix q hq) ⟨h.1, h.2.1⟩
    dsimp [F]; simp only [hn, ↓reduceIte, mul_zero, add_zero, pwl1_self]; ext i; fin_cases i <;> rfl
  have hF_eval : ∀ (isB : Bool) (w z z' : ℝ → ℝ),
      (∀ t ∈ Set.Icc (-2 : ℝ) 2, (1 : ℝ) / 10 < w t) →
      (∀ t ∈ Set.Icc (-2 : ℝ) 2, (t = -2 ∨ t = 0 ∨ t = 2) → z t = z' t) →
      (∀ t ∈ Set.Ioo (-2 : ℝ) 0, if isB then z t ≤ 0 ∧ z' t = z t else 0 < z t ∧ z t = z1 t ∧ z' t = z2 t) →
      (∀ t ∈ Set.Ioo (0 : ℝ) 2, if isB then 0 < z t ∧ z t = z1 t ∧ z' t = z2 t else z t ≤ 0 ∧ z' t = z t) →
      ∀ t ∈ Set.Icc (-2 : ℝ) 2, F (mkPt (t * w t) (-w t) (z t)) = mkPt (t * w t) (-w t) (z' t) :=
    fun isB w z z' hwb heq_end hNeg hPos t ht => by
      have hw := hwb t ht; have htb := tBot_of_slope (t := t) (z := z t) hw.le
      have he1 : etaBot (-w t) = 1 := etaBot_le_neg10 (by linarith)
      ext i; fin_cases i
      · rfl
      · rfl
      · change pwl1 0 50
          (if -w t < -(1 : ℝ) / 20 ∧ tBot (mkPt (t * w t) (-w t) (z t)) ∈ Set.Ioo (-2 : ℝ) 2 ∧ tBot (mkPt (t * w t) (-w t) (z t)) ≠ 0
            then z1 (tBot (mkPt (t * w t) (-w t) (z t))) else 0)
          ((if -w t < -(1 : ℝ) / 20 ∧ tBot (mkPt (t * w t) (-w t) (z t)) ∈ Set.Ioo (-2 : ℝ) 2 ∧ tBot (mkPt (t * w t) (-w t) (z t)) ≠ 0
            then z1 (tBot (mkPt (t * w t) (-w t) (z t))) else 0) +
           etaBot (-w t) * (if -w t < -(1 : ℝ) / 20 ∧ tBot (mkPt (t * w t) (-w t) (z t)) ∈ Set.Ioo (-2 : ℝ) 2 ∧ tBot (mkPt (t * w t) (-w t) (z t)) ≠ 0
            then z2 (tBot (mkPt (t * w t) (-w t) (z t))) - z1 (tBot (mkPt (t * w t) (-w t) (z t))) else 0)) (z t) = z' t
        rw [htb, he1]
        by_cases hact : -w t < -(1 : ℝ) / 20 ∧ t ∈ Set.Ioo (-2 : ℝ) 2 ∧ t ≠ 0
        · have hact_t : (-w t < -(1 : ℝ) / 20 ∧ t ∈ Set.Ioo (-2 : ℝ) 2 ∧ t ≠ 0) = True := propext ⟨fun _ => trivial, fun _ => hact⟩
          simp only [hact_t, ↓reduceIte, one_mul]
          rw [show z1 t + (z2 t - z1 t) = z2 t by ring]
          by_cases h0 : t ≤ 0
          · have hlt : t < 0 := lt_of_le_of_ne h0 hact.2.2; have h := hNeg t ⟨hact.2.1.1, hlt⟩
            cases isB
            · dsimp at h; rw [← h.2.1, h.2.2]
              exact pwl1_at_a h.1.le (fun hz0 => by linarith [h.1])
            · dsimp at h; rw [h.2]; exact pwl1_le_lo h.1
          · have h := hPos t ⟨not_le.mp h0, hact.2.1.2⟩
            cases isB
            · dsimp at h; rw [h.2]; exact pwl1_le_lo h.1
            · dsimp at h; rw [← h.2.1, h.2.2]
              exact pwl1_at_a h.1.le (fun hz0 => by linarith [h.1])
        · have heq : t = -2 ∨ t = 0 ∨ t = 2 := by
            by_cases h0 : t = 0; · exact Or.inr (Or.inl h0)
            by_cases hm : t = -2; · exact Or.inl hm
            by_cases hp : t = 2; · exact Or.inr (Or.inr hp)
            exact absurd ⟨by linarith, ⟨lt_of_le_of_ne ht.1 (Ne.symm hm), lt_of_le_of_ne ht.2 hp⟩, h0⟩ hact
          simp only [hact, ↓reduceIte, mul_zero, add_zero, pwl1_self]; exact heq_end t ht heq
  have himg := image_bot_triple hF_fix
    (hF_eval false wA zA1 (fun t => if t ≤ 0 then zA2 t else zA1 t) (fun t ht => (hwBd t ht).1)
      (fun t _ h => by rcases h with rfl | rfl | rfl <;> simp [hz0.1, hz0.2.1, hz0.2.2.2.2.1, hz0.2.2.2.2.2.1])
      (fun t ht => by dsimp [z1, z2]; simp [ht.2.le, (hA_neg t ht).1])
      (fun t ht => by simp [not_le.mpr ht.1, (hB_pos t ht).2.2.2.2]))
    (hF_eval true wB zB1 (fun t => if t ≤ 0 then zB1 t else zB2 t) (fun t ht => (hwBd t ht).2)
      (fun t _ h => by rcases h with rfl | rfl | rfl <;> simp [hz0.2.2.2.1, hz0.2.2.2.2.2.2.2])
      (fun t ht => by simp [ht.2.le, (hA_neg t ht).2.2.2.2])
      (fun t ht => by dsimp [z1, z2]; simp [not_le.mpr ht.1, (hB_pos t ht).1]))
  exact himg ▸ hstep

private noncomputable def betaBot (t : ℝ) : ℝ := clamp01 (12 * ((1 : ℝ) / 6 - |t|))

private lemma continuous_betaBot : Continuous betaBot :=
  continuous_clamp01.comp (continuous_const.mul (continuous_const.sub continuous_abs))

private lemma bot_cvx_bounds {s lo hi x y : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hx1 : lo < x) (hx2 : x < hi) (hy1 : lo < y) (hy2 : y < hi) :
    lo < (1 - s) * x + s * y ∧ (1 - s) * x + s * y < hi := by
  rcases eq_or_lt_of_le hs0 with rfl | hs'
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by nlinarith, by nlinarith⟩

private lemma isotopy_bot_w_center (Sfix : Set R3)
    (hfix : ∀ q ∈ Sfix, 0 ≤ q 1 ∨ -2 * q 1 ≤ |q 0|)
    {wIn wOut : ℝ → ℝ} (hwInc : Continuous wIn) (hwOutc : Continuous wOut)
    (hwBd : ∀ t ∈ Set.Icc (-2 : ℝ) 2, (1 : ℝ) / 10 < wIn t ∧ wIn t < 200 ∧ (1 : ℝ) / 10 < wOut t ∧ wOut t < 200)
    (hwSep : ∀ t ∈ Set.Icc (-(1 : ℝ) / 6) ((1 : ℝ) / 6), wIn t < wOut t) :
    AmbientIsotopic (Sfix ∪ gCurve wIn (botZTor false) ∪ gCurve wOut (botZTor true))
      (Sfix ∪ gCurve (fun t => (1 - betaBot t) * wIn t + betaBot t * botWTor false t) (botZTor false) ∪
        gCurve (fun t => (1 - betaBot t) * wOut t + betaBot t * botWTor true t) (botZTor true)) := by
  let wInM : ℝ → ℝ := fun t => (1 - betaBot t) * wIn t + betaBot t * botWTor false t
  let wOutM : ℝ → ℝ := fun t => (1 - betaBot t) * wOut t + betaBot t * botWTor true t
  have ha_ord : ∀ t ∈ Set.Icc (-(1 : ℝ) / 6) ((1 : ℝ) / 6), (1 : ℝ) / 10 < wIn t ∧ wIn t < wOut t ∧ wOut t < 200 := fun t ht =>
    ⟨(hwBd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1, hwSep t ht, (hwBd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2.2⟩
  have hb_ord : ∀ t ∈ Set.Icc (-(1 : ℝ) / 6) ((1 : ℝ) / 6), (1 : ℝ) / 10 < wInM t ∧ wInM t < wOutM t ∧ wOutM t < 200 := fun t ht => by
    have hb := clamp01_bounds (12 * ((1 : ℝ) / 6 - |t|)); have ht2 : t ∈ Set.Icc (-2 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := bot_cvx_bounds hb.1 hb.2 (hwBd t ht2).1 (hwBd t ht2).2.1 (botWTor_bounds false ht2).1 (botWTor_bounds false ht2).2
    have h2 := bot_cvx_bounds hb.1 hb.2 (hwBd t ht2).2.2.1 (hwBd t ht2).2.2.2 (botWTor_bounds true ht2).1 (botWTor_bounds true ht2).2
    have hsp := (bot_cvx_bounds hb.1 hb.2 (show (0 : ℝ) < wOut t - wIn t by linarith [hwSep t ht]) (show wOut t - wIn t < 400 by linarith [(hwBd t ht2).1, (hwBd t ht2).2.2.2])
      (show (0 : ℝ) < botWTor true t - botWTor false t by linarith [botWTor_sep_center (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)])
      (show botWTor true t - botWTor false t < 400 by linarith [(botWTor_bounds false ht2).1, (botWTor_bounds true ht2).2])).1
    exact ⟨h1.1, by dsimp [wInM, wOutM, betaBot]; linarith, h2.2⟩
  let F : R3 → R3 := fun q =>
    let tc := tClamp6 q; let w' := pwl2 ((1 : ℝ) / 10) 200 (wIn tc) (wOut tc) (wInM tc) (wOutM tc) (-q 1)
    if q 1 < -(1 : ℝ) / 20 then mkPt ((w' / (-q 1)) * q 0) (-w') (q 2) else q
  have hstep := botWedge_warpW_center hwInc hwOutc
    (((continuous_const.sub continuous_betaBot).mul hwInc).add (continuous_betaBot.mul (continuous_botWTor false)))
    (((continuous_const.sub continuous_betaBot).mul hwOutc).add (continuous_betaBot.mul (continuous_botWTor true)))
    ha_ord hb_ord (Sfix ∪ gCurve wIn (botZTor false) ∪ gCurve wOut (botZTor true))
  have hF_far : ∀ q : R3, (1 : ℝ) / 6 ≤ |tBot q| → F q = q := fun q hfar => by
    dsimp [F]; by_cases hy : q 1 < -(1 : ℝ) / 20
    · simp only [hy, ↓reduceIte]
      have htc : |tClamp6 q| = (1 : ℝ) / 6 := by
        unfold tClamp6; rcases le_or_gt 0 (tBot q) with hp | hn
        · rw [abs_of_nonneg hp] at hfar; rw [min_eq_left hfar, max_eq_right (by norm_num)]; norm_num
        · rw [abs_of_neg hn] at hfar; rw [min_eq_right (by linarith), max_eq_left (by linarith)]; norm_num
      have hbe : betaBot (tClamp6 q) = 0 := clamp01_le_zero (by linarith [htc])
      have ho := ha_ord (tClamp6 q) (tClamp6_mem q)
      rw [show wInM (tClamp6 q) = wIn (tClamp6 q) by dsimp [wInM]; rw [hbe]; ring,
          show wOutM (tClamp6 q) = wOut (tClamp6 q) by dsimp [wOutM]; rw [hbe]; ring,
          pwl2_self ho.1 ho.2.1 ho.2.2, div_self (by linarith : -q 1 ≠ 0), one_mul, neg_neg]
      ext i; fin_cases i <;> rfl
    · simp [hy]
  have hF_fix : ∀ q ∈ Sfix, F q = q := fun q hq => by
    by_cases hy : q 1 < -(1 : ℝ) / 20
    · apply hF_far q
      have hge2 : 2 ≤ |tBot q| := by by_contra hlt; push Not at hlt; exact not_in_botWedge (hfix q hq) ⟨hy, abs_lt.mp hlt⟩
      linarith
    · simp [F, hy]
  have hF_curve : ∀ (o : Bool) (w wM : ℝ → ℝ),
      (∀ t ∈ Set.Icc (-2 : ℝ) 2, (1 : ℝ) / 10 < w t) →
      (∀ t, |t| ≤ (1 : ℝ) / 6 → pwl2 ((1 : ℝ) / 10) 200 (wIn t) (wOut t) (wInM t) (wOutM t) (w t) = wM t) →
      (∀ t, (1 : ℝ) / 6 < |t| → wM t = w t) →
      ∀ t ∈ Set.Icc (-2 : ℝ) 2, F (mkPt (t * w t) (-w t) (botZTor o t)) = mkPt (t * wM t) (-wM t) (botZTor o t) :=
    fun o w wM hwb hpwl hfar t ht => by
      have hw := hwb t ht; have htb := tBot_of_slope (t := t) (z := botZTor o t) hw.le
      by_cases hin : |t| ≤ (1 : ℝ) / 6
      · have htc : tClamp6 (mkPt (t * w t) (-w t) (botZTor o t)) = t := by
          unfold tClamp6; rw [htb, min_eq_right (abs_le.mp hin).2, max_eq_right (by linarith [(abs_le.mp hin).1])]
        dsimp [F]; simp only [show -w t < -(1 : ℝ) / 20 by linarith, ↓reduceIte, htc, neg_neg, hpwl t hin]
        ext i; fin_cases i <;> [exact slope_mul_cancel (by linarith); rfl; rfl]
      · rw [hfar t (not_le.mp hin), hF_far _ (by rw [htb]; exact (not_le.mp hin).le)]
  have himg := image_bot_triple hF_fix
    (hF_curve false wIn wInM (fun t ht => (hwBd t ht).1)
      (fun t ht => pwl2_at_a1 (ha_ord t ⟨by linarith [(abs_le.mp ht).1], (abs_le.mp ht).2⟩).1)
      (fun t h => by dsimp [wInM, betaBot]; rw [clamp01_le_zero (by linarith)]; ring))
    (hF_curve true wOut wOutM (fun t ht => (hwBd t ht).2.2.1)
      (fun t ht => pwl2_at_a2 (ha_ord t ⟨by linarith [(abs_le.mp ht).1], (abs_le.mp ht).2⟩).1 (ha_ord t ⟨by linarith [(abs_le.mp ht).1], (abs_le.mp ht).2⟩).2.1)
      (fun t h => by dsimp [wOutM, betaBot]; rw [clamp01_le_zero (by linarith)]; ring))
  exact himg ▸ hstep

private lemma isotopy_bot_w_wing_core (Sfix : Set R3)
    (hfix : ∀ q ∈ Sfix, 0 ≤ q 1 ∨ -2 * q 1 ≤ |q 0|)
    {wL1 wR1 wL2 wR2 zL zR : ℝ → ℝ}
    (hwL1c : Continuous wL1) (hwR1c : Continuous wR1) (hwL2c : Continuous wL2) (hwR2c : Continuous wR2)
    (hzLc : Continuous zL) (hzRc : Continuous zR)
    (hz0 : zL 0 = 0 ∧ zR 0 = 0)
    (hw1_bd : ∀ t ∈ Set.Icc (-2 : ℝ) 2, (1 : ℝ) / 10 < wL1 t ∧ wL1 t < 200 ∧ (1 : ℝ) / 10 < wR1 t ∧ wR1 t < 200)
    (hw2_bd : ∀ t ∈ Set.Icc (-2 : ℝ) 2, (1 : ℝ) / 10 < wL2 t ∧ wL2 t < 200 ∧ (1 : ℝ) / 10 < wR2 t ∧ wR2 t < 200)
    (hmatch_L : wL1 (-2) = wL2 (-2) ∧ ∀ t, |t| ≤ (1 : ℝ) / 12 → wL1 t = wL2 t)
    (hmatch_R : wR1 2 = wR2 2 ∧ ∀ t, |t| ≤ (1 : ℝ) / 12 → wR1 t = wR2 t)
    (hz_neg : ∀ t ∈ Set.Ioo (-2 : ℝ) 0, 0 < zL t ∧ zR t ≤ 0)
    (hz_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 2, zL t ≤ 0 ∧ 0 < zR t) :
    AmbientIsotopic (Sfix ∪ gCurve wL1 zL ∪ gCurve wR1 zR)
      (Sfix ∪ gCurve (fun t => if t ≤ 0 then wL2 t else wL1 t) zL ∪ gCurve (fun t => if t ≤ 0 then wR1 t else wR2 t) zR) := by
  let lam : ℝ → ℝ := fun t => clamp01 ((t + (1 : ℝ) / 12) * 6)
  have hlamc : Continuous lam := continuous_clamp01.comp ((continuous_id.add continuous_const).mul continuous_const)
  have hlam0 : ∀ t, t ≤ -(1 : ℝ) / 12 → lam t = 0 := fun t ht => clamp01_le_zero (by linarith)
  have hlam1 : ∀ t, (1 : ℝ) / 12 ≤ t → lam t = 1 := fun t ht => clamp01_ge_one (by linarith)
  let w1 : ℝ → ℝ := fun t => (1 - lam t) * wL1 t + lam t * wR1 t
  let w2 : ℝ → ℝ := fun t => (1 - lam t) * wL2 t + lam t * wR2 t
  let zRef : ℝ → ℝ := fun t => if t ≤ 0 then zL t else zR t
  have hw_bdy : w1 (-2) = w2 (-2) ∧ w1 (-(1 : ℝ) / 12) = w2 (-(1 : ℝ) / 12) ∧ w1 ((1 : ℝ) / 12) = w2 ((1 : ℝ) / 12) ∧ w1 2 = w2 2 :=
    ⟨by dsimp [w1, w2]; rw [hlam0 _ (by norm_num), hmatch_L.1]; ring,
     by dsimp [w1, w2]; rw [hlam0 _ le_rfl, hmatch_L.2 _ (by norm_num)]; ring,
     by dsimp [w1, w2]; rw [hlam1 _ le_rfl, hmatch_R.2 _ (by norm_num)]; ring,
     by dsimp [w1, w2]; rw [hlam1 _ (by norm_num), hmatch_R.1]; ring⟩
  let F : R3 → R3 := fun q =>
    let act := q 1 < -(1 : ℝ) / 20 ∧ inBotWing (tBot q) ∧ 0 < q 2
    let a := if act then w1 (tBot q) else (1 : ℝ) / 10
    let u := if act then clamp01 (q 2 / zRef (tBot q)) else 0
    let b := a + u * (if act then w2 (tBot q) - w1 (tBot q) else 0)
    let w' := pwl1 ((1 : ℝ) / 10) 200 a b (-q 1)
    if q 1 < -(1 : ℝ) / 20 then mkPt ((w' / (-q 1)) * q 0) (-w') (q 2) else q
  have hzRefc : Continuous zRef :=
    Continuous.if_le hzLc hzRc continuous_id continuous_const fun t ht => by rw [ht, hz0.1, hz0.2]
  have hstep := botWedge_warpW_pos
    (((continuous_const.sub hlamc).mul hwL1c).add (hlamc.mul hwR1c))
    (((continuous_const.sub hlamc).mul hwL2c).add (hlamc.mul hwR2c))
    hzRefc hw_bdy
    (fun t ht => ht.elim (fun h => by dsimp [w1]; rw [hlam0 t h.2.le]; simp only [sub_zero, one_mul, zero_mul, add_zero]; exact ⟨(hw1_bd t ⟨h.1.le, by linarith [h.2]⟩).1, (hw1_bd t ⟨h.1.le, by linarith [h.2]⟩).2.1⟩)
      (fun h => by dsimp [w1]; rw [hlam1 t h.1.le]; simp only [sub_self, zero_mul, one_mul, zero_add]; exact ⟨(hw1_bd t ⟨by linarith [h.1], h.2.le⟩).2.2.1, (hw1_bd t ⟨by linarith [h.1], h.2.le⟩).2.2.2⟩))
    (fun t ht => ht.elim (fun h => by dsimp [w2]; rw [hlam0 t h.2.le]; simp only [sub_zero, one_mul, zero_mul, add_zero]; exact ⟨(hw2_bd t ⟨h.1.le, by linarith [h.2]⟩).1, (hw2_bd t ⟨h.1.le, by linarith [h.2]⟩).2.1⟩)
      (fun h => by dsimp [w2]; rw [hlam1 t h.1.le]; simp only [sub_self, zero_mul, one_mul, zero_add]; exact ⟨(hw2_bd t ⟨by linarith [h.1], h.2.le⟩).2.2.1, (hw2_bd t ⟨by linarith [h.1], h.2.le⟩).2.2.2⟩))
    (fun t ht => ht.elim (fun h => by dsimp only [zRef]; simp only [show t ≤ 0 by linarith [h.2], ↓reduceIte]; exact (hz_neg t ⟨h.1, by linarith [h.2]⟩).1)
      (fun h => by dsimp only [zRef]; simp only [show ¬ t ≤ 0 by linarith [h.1], ↓reduceIte]; exact (hz_pos t ⟨by linarith [h.1], h.2⟩).2))
    (Sfix ∪ gCurve wL1 zL ∪ gCurve wR1 zR)
  have hF_inact : ∀ q : R3, ¬ (q 1 < -(1 : ℝ) / 20 ∧ inBotWing (tBot q) ∧ 0 < q 2) → F q = q := fun q hn => by
    dsimp only [F]
    simp only [hn, ↓reduceIte, zero_mul, add_zero, pwl1_self]
    by_cases hy : q 1 < -(1 : ℝ) / 20
    · simp only [hy, ↓reduceIte, div_self (by linarith : -q 1 ≠ 0), one_mul, neg_neg]
      ext i; fin_cases i <;> rfl
    · simp only [hy, ↓reduceIte]
  have hF_fix : ∀ q ∈ Sfix, F q = q := fun q hq => hF_inact q fun h =>
    not_in_botWedge (hfix q hq) ⟨h.1, h.2.1.elim (fun h1 => ⟨h1.1, by linarith [h1.2]⟩) (fun h2 => ⟨by linarith [h2.1], h2.2⟩)⟩
  have himg : F '' (Sfix ∪ gCurve wL1 zL ∪ gCurve wR1 zR) =
      Sfix ∪ gCurve (fun t => if t ≤ 0 then wL2 t else wL1 t) zL ∪ gCurve (fun t => if t ≤ 0 then wR1 t else wR2 t) zR :=
    image_bot_triple hF_fix
    (fun t ht => by
      have hw := (hw1_bd t ht).1; have htb := tBot_of_slope (t := t) (z := zL t) hw.le
      by_cases hwing : t ∈ Set.Ioo (-2 : ℝ) (-(1 : ℝ) / 12)
      · have hact : -wL1 t < -(1 : ℝ) / 20 ∧ inBotWing t ∧ 0 < zL t := ⟨by linarith, Or.inl hwing, (hz_neg t ⟨hwing.1, by linarith [hwing.2]⟩).1⟩
        have hu1 : clamp01 (zL t / zRef t) = 1 := by
          rw [show zRef t = zL t by dsimp only [zRef]; simp only [show t ≤ 0 by linarith [hwing.2], ↓reduceIte], div_self hact.2.2.ne']; exact clamp01_ge_one le_rfl
        have hw1e : w1 t = wL1 t := by dsimp [w1]; rw [hlam0 t hwing.2.le]; ring
        have hw2e : w2 t = wL2 t := by dsimp [w2]; rw [hlam0 t hwing.2.le]; ring
        have hpwl : pwl1 ((1 : ℝ) / 10) 200 (wL1 t) (wL1 t + (wL2 t - wL1 t)) (wL1 t) = wL2 t := by
          rw [show wL1 t + (wL2 t - wL1 t) = wL2 t by ring]; exact pwl1_at_a hw.le (fun h => by linarith)
        have hF_eval : F (mkPt (t * wL1 t) (-wL1 t) (zL t)) = mkPt ((wL2 t / wL1 t) * (t * wL1 t)) (-wL2 t) (zL t) := by
          change (if -wL1 t < -(1 : ℝ) / 20 then
            let act := -wL1 t < -(1 : ℝ) / 20 ∧ inBotWing (tBot (mkPt (t * wL1 t) (-wL1 t) (zL t))) ∧ 0 < zL t
            let a := if act then w1 (tBot (mkPt (t * wL1 t) (-wL1 t) (zL t))) else (1 : ℝ) / 10
            let u := if act then clamp01 (zL t / zRef (tBot (mkPt (t * wL1 t) (-wL1 t) (zL t)))) else 0
            let b := a + u * (if act then w2 (tBot (mkPt (t * wL1 t) (-wL1 t) (zL t))) - w1 (tBot (mkPt (t * wL1 t) (-wL1 t) (zL t))) else 0)
            let w' := pwl1 ((1 : ℝ) / 10) 200 a b (-(-wL1 t))
            mkPt ((w' / (-(-wL1 t))) * (t * wL1 t)) (-w') (zL t) else _) = _
          dsimp only; rw [htb]
          have hact_t : (-wL1 t < -(1 : ℝ) / 20 ∧ inBotWing t ∧ 0 < zL t) = True := propext ⟨fun _ => trivial, fun _ => hact⟩
          simp only [hact_t, ↓reduceIte, hu1, one_mul, neg_neg, hw1e, hw2e, hpwl]
          simp only [hact.1, ↓reduceIte]
        rw [hF_eval]; simp only [show t ≤ 0 by linarith [hwing.2], ↓reduceIte]
        ext i; fin_cases i
        · change wL2 t / wL1 t * (t * wL1 t) = t * wL2 t; exact slope_mul_cancel (by linarith)
        · rfl
        · rfl
      · have heq : (if t ≤ 0 then wL2 t else wL1 t) = wL1 t := by
          split_ifs with h0
          · rcases eq_or_lt_of_le ht.1 with rfl | hgt
            · exact hmatch_L.1.symm
            · exact (hmatch_L.2 t (abs_le.mpr ⟨by by_contra hc; push Not at hc; exact hwing ⟨hgt, by linarith⟩, by linarith⟩)).symm
          · rfl
        rw [heq]; refine hF_inact _ ?_
        change ¬ (-wL1 t < -(1 : ℝ) / 20 ∧ inBotWing (tBot (mkPt (t * wL1 t) (-wL1 t) (zL t))) ∧ 0 < zL t)
        rw [htb]
        rintro ⟨_, hwng, hzp⟩; rcases hwng with h1 | h2
        · exact hwing h1
        · linarith [(hz_pos t ⟨by linarith [h2.1], h2.2⟩).1])
    (fun t ht => by
      have hw := (hw1_bd t ht).2.2.1; have htb := tBot_of_slope (t := t) (z := zR t) hw.le
      by_cases hwing : t ∈ Set.Ioo ((1 : ℝ) / 12) 2
      · have hact : -wR1 t < -(1 : ℝ) / 20 ∧ inBotWing t ∧ 0 < zR t := ⟨by linarith, Or.inr hwing, (hz_pos t ⟨by linarith [hwing.1], hwing.2⟩).2⟩
        have hu1 : clamp01 (zR t / zRef t) = 1 := by
          rw [show zRef t = zR t by dsimp only [zRef]; simp only [show ¬ t ≤ 0 by linarith [hwing.1], ↓reduceIte], div_self hact.2.2.ne']; exact clamp01_ge_one le_rfl
        have hw1e : w1 t = wR1 t := by dsimp [w1]; rw [hlam1 t hwing.1.le]; ring
        have hw2e : w2 t = wR2 t := by dsimp [w2]; rw [hlam1 t hwing.1.le]; ring
        have hpwl : pwl1 ((1 : ℝ) / 10) 200 (wR1 t) (wR1 t + (wR2 t - wR1 t)) (wR1 t) = wR2 t := by
          rw [show wR1 t + (wR2 t - wR1 t) = wR2 t by ring]; exact pwl1_at_a hw.le (fun h => by linarith)
        have hF_eval : F (mkPt (t * wR1 t) (-wR1 t) (zR t)) = mkPt ((wR2 t / wR1 t) * (t * wR1 t)) (-wR2 t) (zR t) := by
          change (if -wR1 t < -(1 : ℝ) / 20 then
            let act := -wR1 t < -(1 : ℝ) / 20 ∧ inBotWing (tBot (mkPt (t * wR1 t) (-wR1 t) (zR t))) ∧ 0 < zR t
            let a := if act then w1 (tBot (mkPt (t * wR1 t) (-wR1 t) (zR t))) else (1 : ℝ) / 10
            let u := if act then clamp01 (zR t / zRef (tBot (mkPt (t * wR1 t) (-wR1 t) (zR t)))) else 0
            let b := a + u * (if act then w2 (tBot (mkPt (t * wR1 t) (-wR1 t) (zR t))) - w1 (tBot (mkPt (t * wR1 t) (-wR1 t) (zR t))) else 0)
            let w' := pwl1 ((1 : ℝ) / 10) 200 a b (-(-wR1 t))
            mkPt ((w' / (-(-wR1 t))) * (t * wR1 t)) (-w') (zR t) else _) = _
          dsimp only; rw [htb]
          have hact_t : (-wR1 t < -(1 : ℝ) / 20 ∧ inBotWing t ∧ 0 < zR t) = True := propext ⟨fun _ => trivial, fun _ => hact⟩
          simp only [hact_t, ↓reduceIte, hu1, one_mul, neg_neg, hw1e, hw2e, hpwl]
          simp only [hact.1, ↓reduceIte]
        rw [hF_eval]; simp only [show ¬ t ≤ 0 by linarith [hwing.1], ↓reduceIte]
        ext i; fin_cases i
        · change wR2 t / wR1 t * (t * wR1 t) = t * wR2 t; exact slope_mul_cancel (by linarith)
        · rfl
        · rfl
      · have heq : (if t ≤ 0 then wR1 t else wR2 t) = wR1 t := by
          split_ifs with h0
          · rfl
          · rcases eq_or_lt_of_le ht.2 with rfl | hlt
            · exact hmatch_R.1.symm
            · exact (hmatch_R.2 t (abs_le.mpr ⟨by linarith, by by_contra hc; push Not at hc; exact hwing ⟨hc, hlt⟩⟩)).symm
        rw [heq]; refine hF_inact _ ?_
        change ¬ (-wR1 t < -(1 : ℝ) / 20 ∧ inBotWing (tBot (mkPt (t * wR1 t) (-wR1 t) (zR t))) ∧ 0 < zR t)
        rw [htb]
        rintro ⟨_, hwng, hzp⟩; rcases hwng with h1 | h2
        · linarith [(hz_neg t ⟨h1.1, by linarith [h1.2]⟩).2]
        · exact hwing h2)
  exact himg ▸ hstep

lemma isotopy_bot_caps (p : ℕ) :
    AmbientIsotopic
      (tubeRightIn p ∪ tubeRightOut p ∪ tubeLeftIn p ∪ tubeLeftOut p ∪ topArc1 ∪ topArc2 ∪
        (hFan '' preFanBotInSet) ∪ (hFan '' preFanBotOutSet))
      (TorusPreG p) := by
  set Sfix : Set R3 := tubeRightIn p ∪ tubeRightOut p ∪ tubeLeftIn p ∪ tubeLeftOut p ∪ topArc1 ∪ topArc2
  have hfix := tubeAndTop_outside_botWedge p; have hzt := botZTor_bdy_and_signs
  rcases exists_botSrc_graphs with
    ⟨wIn, wOut, zIn, zOut, hwInc, hwOutc, hzInc, hzOutc, hwBdy, hzBdy, hwBd, hzBd, hzNegSide, hzPosSide, hwSep, hImgIn, hImgOut⟩
  let zInM : ℝ → ℝ := fun t => if t ≤ 0 then botZTor false t else zIn t
  let zOutM : ℝ → ℝ := fun t => if t ≤ 0 then zOut t else botZTor true t
  have hB1a := isotopy_bot_z_half Sfix hfix hzInc hzOutc (continuous_botZTor false) (continuous_botZTor true)
    (fun t ht => ⟨(hwBd t ht).1, (hwBd t ht).2.2.1⟩)
    ⟨hzBdy.1, hzBdy.2.1, hzBdy.2.2.2.2.1, hzBdy.2.2.2.2.2, (hzt.1 false).1, (hzt.1 false).2.1, (hzt.1 true).2.1, (hzt.1 true).2.2⟩
    (fun t ht => ⟨(hzNegSide t ht).1, (abs_lt.mp (hzBd t ⟨ht.1.le, by linarith [ht.2]⟩).1).2,
                  (hzt.2.1 t ht).1, (abs_lt.mp (hzt.2.2.2 false t)).2, (hzNegSide t ht).2.le⟩)
    (fun t ht => ⟨(hzPosSide t ht).2, (abs_lt.mp (hzBd t ⟨by linarith [ht.1], ht.2.le⟩).2).2,
                  (hzt.2.2.1 t ht).2, (abs_lt.mp (hzt.2.2.2 true t)).2, (hzPosSide t ht).1.le⟩)
  have hB1b : AmbientIsotopic (Sfix ∪ gCurve wIn zInM ∪ gCurve wOut zOutM)
      (Sfix ∪ gCurve wIn (botZTor false) ∪ gCurve wOut (botZTor true)) := by
    apply ambientIsotopic_conj continuous_negZ continuous_negZ negZ_invol negZ_invol
    simp only [Set.image_union, negZ_gCurve]
    have hsw1 : negZ '' Sfix ∪ gCurve wIn (fun t => -zInM t) ∪ gCurve wOut (fun t => -zOutM t) =
        negZ '' Sfix ∪ gCurve wOut (fun t => -zOutM t) ∪ gCurve wIn (fun t => -zInM t) := by ext q; simp only [Set.mem_union]; tauto
    have hsw2 : negZ '' Sfix ∪ gCurve wOut (fun t => if t ≤ 0 then -botZTor true t else -zOutM t) ∪
          gCurve wIn (fun t => if t ≤ 0 then -zInM t else -botZTor false t) =
        negZ '' Sfix ∪ gCurve wIn (fun t => -botZTor false t) ∪ gCurve wOut (fun t => -botZTor true t) := by
      have h1 : (fun t => if t ≤ 0 then -botZTor true t else -zOutM t) = fun t => -botZTor true t := by
        funext t; dsimp [zOutM]; split_ifs <;> rfl
      have h2 : (fun t => if t ≤ 0 then -zInM t else -botZTor false t) = fun t => -botZTor false t := by
        funext t; dsimp [zInM]; split_ifs <;> rfl
      rw [h1, h2]; ext q; simp only [Set.mem_union]; tauto
    rw [hsw1, ← hsw2]
    have hzOutMc : Continuous zOutM := Continuous.if_le hzOutc (continuous_botZTor true) continuous_id continuous_const fun t ht => by rw [ht, hzBdy.2.2.2.2.1, (hzt.1 true).2.1]
    have hzInMc : Continuous zInM := Continuous.if_le (continuous_botZTor false) hzInc continuous_id continuous_const fun t ht => by rw [ht, hzBdy.2.1, (hzt.1 false).2.1]
    exact isotopy_bot_z_half (negZ '' Sfix) (by rintro _ ⟨x, hx, rfl⟩; exact hfix x hx)
      hzOutMc.neg hzInMc.neg
      (continuous_botZTor true).neg (continuous_botZTor false).neg
      (fun t ht => ⟨(hwBd t ht).2.2.1, (hwBd t ht).1⟩)
      ⟨by dsimp [zOutM]; simp [hzBdy.2.2.2.1], by dsimp [zOutM]; simp [hzBdy.2.2.2.2.1],
       by dsimp [zInM]; simp [(hzt.1 false).2.1], by dsimp [zInM]; simp [hzBdy.2.2.1],
       by simp [(hzt.1 true).1], by simp [(hzt.1 true).2.1], by simp [(hzt.1 false).2.1], by simp [(hzt.1 false).2.2]⟩
      (fun t ht => by dsimp [zOutM, zInM]; simp only [ht.2.le, ↓reduceIte]
                      exact ⟨by linarith [(hzNegSide t ht).2], by linarith [(abs_lt.mp (hzBd t ⟨ht.1.le, by linarith [ht.2]⟩).2).1],
                             by linarith [(hzt.2.1 t ht).2], by linarith [(abs_lt.mp (hzt.2.2.2 true t)).1], by linarith [(hzt.2.1 t ht).1]⟩)
      (fun t ht => by dsimp [zOutM, zInM]; simp only [not_le.mpr ht.1, ↓reduceIte]
                      exact ⟨by linarith [(hzPosSide t ht).1], by linarith [(abs_lt.mp (hzBd t ⟨by linarith [ht.1], ht.2.le⟩).1).1],
                             by linarith [(hzt.2.2.1 t ht).1], by linarith [(abs_lt.mp (hzt.2.2.2 false t)).1], by linarith [(hzt.2.2.1 t ht).2]⟩)
  let wInM : ℝ → ℝ := fun t => (1 - betaBot t) * wIn t + betaBot t * botWTor false t
  let wOutM : ℝ → ℝ := fun t => (1 - betaBot t) * wOut t + betaBot t * botWTor true t
  have hwInMc : Continuous wInM := ((continuous_const.sub continuous_betaBot).mul hwInc).add (continuous_betaBot.mul (continuous_botWTor false))
  have hwOutMc : Continuous wOutM := ((continuous_const.sub continuous_betaBot).mul hwOutc).add (continuous_betaBot.mul (continuous_botWTor true))
  have hwM_bd : ∀ t ∈ Set.Icc (-2 : ℝ) 2, (1 : ℝ) / 10 < wInM t ∧ wInM t < 200 ∧ (1 : ℝ) / 10 < wOutM t ∧ wOutM t < 200 := fun t ht => by
    have hb := clamp01_bounds (12 * ((1 : ℝ) / 6 - |t|))
    have h1 := bot_cvx_bounds hb.1 hb.2 (hwBd t ht).1 (hwBd t ht).2.1 (botWTor_bounds false ht).1 (botWTor_bounds false ht).2
    have h2 := bot_cvx_bounds hb.1 hb.2 (hwBd t ht).2.2.1 (hwBd t ht).2.2.2 (botWTor_bounds true ht).1 (botWTor_bounds true ht).2
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  have hmid : (∀ t, |t| ≤ (1 : ℝ) / 12 → wInM t = botWTor false t) ∧ (∀ t, |t| ≤ (1 : ℝ) / 12 → wOutM t = botWTor true t) :=
    ⟨fun t ht => by dsimp [wInM, betaBot]; rw [clamp01_ge_one (by linarith)]; ring,
     fun t ht => by dsimp [wOutM, betaBot]; rw [clamp01_ge_one (by linarith)]; ring⟩
  have hbdyM : wInM (-2) = botWTor false (-2) ∧ wInM 2 = botWTor false 2 ∧ wOutM (-2) = botWTor true (-2) ∧ wOutM 2 = botWTor true 2 :=
    ⟨by dsimp [wInM, betaBot]; rw [clamp01_le_zero (by norm_num), hwBdy.1]; ring,
     by dsimp [wInM, betaBot]; rw [clamp01_le_zero (by norm_num), hwBdy.2.1]; ring,
     by dsimp [wOutM, betaBot]; rw [clamp01_le_zero (by norm_num), hwBdy.2.2.1]; ring,
     by dsimp [wOutM, betaBot]; rw [clamp01_le_zero (by norm_num), hwBdy.2.2.2]; ring⟩
  have hB2a := isotopy_bot_w_center Sfix hfix hwInc hwOutc hwBd hwSep
  have hB2b1 := isotopy_bot_w_wing_core Sfix hfix hwInMc hwOutMc (continuous_botWTor false) (continuous_botWTor true)
    (continuous_botZTor false) (continuous_botZTor true) ⟨(hzt.1 false).2.1, (hzt.1 true).2.1⟩ hwM_bd
    (fun t ht => ⟨(botWTor_bounds false ht).1, (botWTor_bounds false ht).2, (botWTor_bounds true ht).1, (botWTor_bounds true ht).2⟩)
    ⟨hbdyM.1, hmid.1⟩ ⟨hbdyM.2.2.2, hmid.2⟩
    (fun t ht => ⟨(hzt.2.1 t ht).1, (hzt.2.1 t ht).2.le⟩) (fun t ht => ⟨(hzt.2.2.1 t ht).1.le, (hzt.2.2.1 t ht).2⟩)
  let wInH : ℝ → ℝ := fun t => if t ≤ 0 then botWTor false t else wInM t
  let wOutH : ℝ → ℝ := fun t => if t ≤ 0 then wOutM t else botWTor true t
  have hB2b2 : AmbientIsotopic (Sfix ∪ gCurve wInH (botZTor false) ∪ gCurve wOutH (botZTor true))
      (Sfix ∪ gCurve (botWTor false) (botZTor false) ∪ gCurve (botWTor true) (botZTor true)) := by
    apply ambientIsotopic_conj continuous_negZ continuous_negZ negZ_invol negZ_invol
    simp only [Set.image_union, negZ_gCurve]
    have hsw1 : negZ '' Sfix ∪ gCurve wInH (fun t => -botZTor false t) ∪ gCurve wOutH (fun t => -botZTor true t) =
        negZ '' Sfix ∪ gCurve wOutH (fun t => -botZTor true t) ∪ gCurve wInH (fun t => -botZTor false t) := by ext q; simp only [Set.mem_union]; tauto
    have hsw2 : negZ '' Sfix ∪ gCurve (fun t => if t ≤ 0 then botWTor true t else wOutH t) (fun t => -botZTor true t) ∪
          gCurve (fun t => if t ≤ 0 then wInH t else botWTor false t) (fun t => -botZTor false t) =
        negZ '' Sfix ∪ gCurve (botWTor false) (fun t => -botZTor false t) ∪ gCurve (botWTor true) (fun t => -botZTor true t) := by
      have h1 : (fun t => if t ≤ 0 then botWTor true t else wOutH t) = botWTor true := by funext t; dsimp [wOutH]; split_ifs <;> rfl
      have h2 : (fun t => if t ≤ 0 then wInH t else botWTor false t) = botWTor false := by funext t; dsimp [wInH]; split_ifs <;> rfl
      rw [h1, h2]; ext q; simp only [Set.mem_union]; tauto
    rw [hsw1, ← hsw2]
    exact isotopy_bot_w_wing_core (negZ '' Sfix) (by rintro _ ⟨x, hx, rfl⟩; exact hfix x hx)
      (Continuous.if_le hwOutMc (continuous_botWTor true) continuous_id continuous_const fun t ht => by rw [ht]; exact hmid.2 0 (by norm_num))
      (Continuous.if_le (continuous_botWTor false) hwInMc continuous_id continuous_const fun t ht => by rw [ht]; exact (hmid.1 0 (by norm_num)).symm)
      (continuous_botWTor true) (continuous_botWTor false) (continuous_botZTor true).neg (continuous_botZTor false).neg
      ⟨by simp [(hzt.1 true).2.1], by simp [(hzt.1 false).2.1]⟩
      (fun t ht => ⟨by dsimp [wOutH]; split_ifs; exact (hwM_bd t ht).2.2.1; exact (botWTor_bounds true ht).1,
                    by dsimp [wOutH]; split_ifs; exact (hwM_bd t ht).2.2.2; exact (botWTor_bounds true ht).2,
                    by dsimp [wInH]; split_ifs; exact (botWTor_bounds false ht).1; exact (hwM_bd t ht).1,
                    by dsimp [wInH]; split_ifs; exact (botWTor_bounds false ht).2; exact (hwM_bd t ht).2.1⟩)
      (fun t ht => ⟨(botWTor_bounds true ht).1, (botWTor_bounds true ht).2, (botWTor_bounds false ht).1, (botWTor_bounds false ht).2⟩)
      ⟨by dsimp [wOutH]; simp [hbdyM.2.2.1], fun t ht => by dsimp [wOutH]; split_ifs; exact hmid.2 t ht; rfl⟩
      ⟨by dsimp [wInH]; simp [hbdyM.2.1], fun t ht => by dsimp [wInH]; split_ifs; rfl; exact hmid.1 t ht⟩
      (fun t ht => ⟨by linarith [(hzt.2.1 t ht).2], by linarith [(hzt.2.1 t ht).1]⟩)
      (fun t ht => ⟨by linarith [(hzt.2.2.1 t ht).2], by linarith [(hzt.2.2.1 t ht).1]⟩)
  have hstart : (tubeRightIn p ∪ tubeRightOut p ∪ tubeLeftIn p ∪ tubeLeftOut p ∪ topArc1 ∪ topArc2 ∪
      (hFan '' preFanBotInSet) ∪ (hFan '' preFanBotOutSet)) = Sfix ∪ gCurve wIn zIn ∪ gCurve wOut zOut := by
    rw [hImgIn, hImgOut]; rfl
  have hend : Sfix ∪ gCurve (botWTor false) (botZTor false) ∪ gCurve (botWTor true) (botZTor true) = TorusPreG p := by
    have hIn : botArcIn = gCurve (botWTor false) (botZTor false) := by simpa [gCurve] using botArc_eq_slope_graph false
    have hOut : botArcOut = gCurve (botWTor true) (botZTor true) := by simpa [gCurve] using botArc_eq_slope_graph true
    rw [← hIn, ← hOut]
    dsimp only [Sfix]; unfold TorusPreG; ext q; simp only [Set.mem_union]; tauto
  rw [hstart, ← hend]
  exact ambientIsotopic_trans hB1a (ambientIsotopic_trans hB1b (ambientIsotopic_trans hB2a (ambientIsotopic_trans hB2b1 hB2b2)))

end TightKnotC22b
