module

public import C22b.IsotopyCapTopGraph


@[expose] public section

open Real

namespace TightKnotC22b

noncomputable def rotYPi (p : R3) : R3 := mkPt (-p 0) (p 1) (-p 2)

private lemma rotYPi_invol (p : R3) : rotYPi (rotYPi p) = p := by ext i; fin_cases i <;> simp [rotYPi]

private lemma continuous_rotYPi : Continuous rotYPi :=
  continuous_toLp3 (continuous_proj3 0).neg (continuous_proj3 1) (continuous_proj3 2).neg

private lemma rotYPi_gFanTop2 : rotYPi '' (gFan '' topArc2) = gFan '' topArc1 := by
  have hcomm : ∀ q : R3, rotYPi (gFan q) = gFan (rotYPi q) := fun q => by
    have hrf : rFactorS 1 (-q 0) (q 1) = rFactorS 1 (q 0) (q 1) := by unfold rFactorS rFactor; simp [abs_neg]
    have hcs : cScaleS 1 (-q 0 / rFactorS 1 (q 0) (q 1)) = cScaleS 1 (q 0 / rFactorS 1 (q 0) (q 1)) := by
      unfold cScaleS cScale; rw [neg_div, abs_neg]
    unfold rotYPi gFan gFanS; ext i; fin_cases i
    · change -(q 0 / rFactorS 1 (q 0) (q 1)) = (-q 0) / rFactorS 1 (-q 0) (q 1)
      rw [hrf, neg_div]
    · change q 1 / rFactorS 1 (q 0) (q 1) / cScaleS 1 (q 0 / rFactorS 1 (q 0) (q 1)) =
        q 1 / rFactorS 1 (-q 0) (q 1) / cScaleS 1 (-q 0 / rFactorS 1 (-q 0) (q 1))
      rw [hrf, hcs]
    · rfl
  have hpt : ∀ u : ℝ, rotYPi (mkPt ((2 + Real.cos (Real.pi * u)) * Real.cos (thetaWall0 + u * (Real.pi - 2 * thetaWall0)))
      ((2 + Real.cos (Real.pi * u)) * Real.sin (thetaWall0 + u * (Real.pi - 2 * thetaWall0))) (Real.sin (Real.pi * u))) =
      mkPt ((2 - Real.cos (Real.pi * (1 - u))) * Real.cos (thetaWall0 + (1 - u) * (Real.pi - 2 * thetaWall0)))
        ((2 - Real.cos (Real.pi * (1 - u))) * Real.sin (thetaWall0 + (1 - u) * (Real.pi - 2 * thetaWall0)))
        (-Real.sin (Real.pi * (1 - u))) := fun u => by
    have hth : thetaWall0 + (1 - u) * (Real.pi - 2 * thetaWall0) = Real.pi - (thetaWall0 + u * (Real.pi - 2 * thetaWall0)) := by ring
    have hpi : Real.pi * (1 - u) = Real.pi - Real.pi * u := by ring
    ext i; fin_cases i
    · change -((2 + Real.cos (Real.pi * u)) * Real.cos (thetaWall0 + u * (Real.pi - 2 * thetaWall0))) =
        (2 - Real.cos (Real.pi * (1 - u))) * Real.cos (thetaWall0 + (1 - u) * (Real.pi - 2 * thetaWall0))
      rw [hth, hpi, Real.cos_pi_sub, Real.cos_pi_sub]; ring
    · change (2 + Real.cos (Real.pi * u)) * Real.sin (thetaWall0 + u * (Real.pi - 2 * thetaWall0)) =
        (2 - Real.cos (Real.pi * (1 - u))) * Real.sin (thetaWall0 + (1 - u) * (Real.pi - 2 * thetaWall0))
      rw [hth, hpi, Real.cos_pi_sub, Real.sin_pi_sub]; ring
    · change -Real.sin (Real.pi * u) = -Real.sin (Real.pi * (1 - u))
      rw [hpi, Real.sin_pi_sub]
  rw [← Set.image_comp, show rotYPi ∘ gFan = gFan ∘ rotYPi by funext q; exact hcomm q, Set.image_comp]; congr 1
  unfold topArc1 topArc2; ext q; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, hpt u⟩
  · rintro ⟨u, hu, rfl⟩; refine ⟨_, ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩, ?_⟩
    simpa [sub_sub_cancel] using hpt (1 - u)

lemma isotopy_top_caps_and_hFan (n : ℕ) :
    AmbientIsotopic
      (preFanBodySet (16 * n) ∪ preFanTop1Set ∪ preFanTop2Set ∪ preFanBotInSet ∪ preFanBotOutSet)
      (tubeRightIn (16 * n) ∪ tubeRightOut (16 * n) ∪ tubeLeftIn (16 * n) ∪ tubeLeftOut (16 * n) ∪
        topArc1 ∪ topArc2 ∪ (hFan '' preFanBotInSet) ∪ (hFan '' preFanBotOutSet)) := by
  have hz0 := capsPre_z_bounds 0
  have hBase_le1 : ∀ p ∈ preFanBodySet (16 * n) ∪ preFanBotInSet ∪ preFanBotOutSet, p 1 ≤ 1 := fun p hp => by
    unfold preFanBodySet at hp
    rcases hp with (((((⟨_, hy, rfl⟩ | ⟨_, hy, rfl⟩) | ⟨_, hy, rfl⟩) | ⟨_, hy, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩)
    · exact hy.2
    · exact hy.2
    · exact hy.2
    · exact hy.2
    · change preBodyMap 0 (reflectY q) 2 - 1 ≤ 1; linarith [hz0.2 q (Or.inl hq)]
    · change preBodyMap 0 (reflectY q) 2 - 1 ≤ 1; linarith [hz0.2 q (Or.inr hq)]
  set Bset := preFanBodySet (16 * n) ∪ preFanBotInSet ∪ preFanBotOutSet
  have hshrink_fix : shrinkTopMap '' Bset = Bset := by
    have hpt : ∀ p ∈ Bset, shrinkTopMap p = p := fun p hp => by
      ext i; fin_cases i <;> simp [shrinkTopMap, lamY_le_one (hBase_le1 p hp)]
    ext q; exact ⟨by rintro ⟨p, hp, rfl⟩; rwa [hpt p hp], fun hq => ⟨q, hq, hpt q hq⟩⟩
  have hT1 := ambientIsotopic_shrinkTop (preFanBodySet (16 * n) ∪ preFanTop1Set ∪ preFanTop2Set ∪ preFanBotInSet ∪ preFanBotOutSet)
  have hT1_img : shrinkTopMap '' (preFanBodySet (16 * n) ∪ preFanTop1Set ∪ preFanTop2Set ∪ preFanBotInSet ∪ preFanBotOutSet) =
      (shrinkTopMap '' preFanTop2Set) ∪ ((shrinkTopMap '' preFanTop1Set) ∪ Bset) := by
    have hu : preFanBodySet (16 * n) ∪ preFanTop1Set ∪ preFanTop2Set ∪ preFanBotInSet ∪ preFanBotOutSet =
        preFanTop2Set ∪ (preFanTop1Set ∪ Bset) := by
      ext p; simp only [Bset, Set.mem_union]; tauto
    rw [hu, Set.image_union, Set.image_union, hshrink_fix]
  rw [hT1_img] at hT1
  rcases exists_shrinkTop1_graph with ⟨y1, z1, hy1c, hz1c, hy1m1, hy13, hz1m1, hz13, hy1in, hz1in, hImg1⟩
  rcases exists_shrinkTop2_graph with ⟨y2, z2, hy2c, hz2c, hy2m3, hy21, hz2m3, hz21, hy2in, hz2in, hImg2⟩
  rcases exists_topArc1_graph with ⟨yT, zT, hyTc, hzTc, hyTm3, hyT1, hzTm3, hzT1, hyTin, hzTin, hgT1⟩
  -- Step 2a: Deform shrinkTopMap '' preFanTop2Set -> gFan '' topArc1 in {y > 1, z < 0}
  have hT2a : AmbientIsotopic ((shrinkTopMap '' preFanTop2Set) ∪ ((shrinkTopMap '' preFanTop1Set) ∪ Bset))
      ((gFan '' topArc1) ∪ ((shrinkTopMap '' preFanTop1Set) ∪ Bset)) := by
    rw [hImg2, hgT1]
    exact ambientIsotopic_graph_halfspace (by norm_num) (by norm_num) (by norm_num)
      hy2c hyTc hz2c hzTc ⟨hy2m3, hy21⟩ ⟨hyTm3, hyT1⟩ ⟨hz2m3, hz21⟩ ⟨hzTm3, hzT1⟩
      hy2in hyTin hz2in hzTin _ fun p hp => hp.elim (fun h1 => Or.inr (by
        rw [hImg1] at h1; rcases h1 with ⟨x, hx, rfl⟩
        change 0 ≤ z1 x
        rcases eq_or_lt_of_le hx.1 with rfl | hL
        · linarith
        · rcases eq_or_lt_of_le hx.2 with rfl | hR
          · linarith
          · linarith [(hz1in x ⟨hL, hR⟩).1])) (fun hb => Or.inl (hBase_le1 p hb))
  -- Step 2b: Deform shrinkTopMap '' preFanTop1Set -> gFan '' topArc2 via rotYPi conjugation
  have hRot1_img : rotYPi '' (shrinkTopMap '' preFanTop1Set) =
      {q | ∃ x ∈ Set.Icc (-3 : ℝ) 1, q = mkPt x (y1 (-x)) (-z1 (-x))} := by
    rw [hImg1]; ext q; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
      ext i; fin_cases i <;> simp [rotYPi]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨mkPt (-x) (y1 (-x)) (z1 (-x)), ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, rfl⟩, ?_⟩
      ext i; fin_cases i <;> simp [rotYPi]
  have hT2b : AmbientIsotopic ((shrinkTopMap '' preFanTop1Set) ∪ ((gFan '' topArc1) ∪ Bset))
      ((gFan '' topArc2) ∪ ((gFan '' topArc1) ∪ Bset)) := by
    apply ambientIsotopic_conj continuous_rotYPi continuous_rotYPi rotYPi_invol rotYPi_invol
    simp only [Set.image_union, hRot1_img, rotYPi_gFanTop2]
    rw [hgT1]
    exact ambientIsotopic_graph_halfspace (by norm_num) (by norm_num) (by norm_num)
      (hy1c.comp continuous_neg) hyTc (hz1c.comp continuous_neg).neg hzTc
      ⟨by simpa using hy13, by simpa using hy1m1⟩ ⟨hyTm3, hyT1⟩
      ⟨by simpa using hz13, by simpa using hz1m1⟩ ⟨hzTm3, hzT1⟩
      (fun x hx => hy1in (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩) hyTin
      (fun x hx => by have h := hz1in (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩; change -200 < -z1 (-x) ∧ -z1 (-x) < 0; exact ⟨by linarith [h.2], by linarith [h.1]⟩) hzTin
      _ fun p hp => by
        rcases hp with ⟨q, ⟨x, hx, rfl⟩, rfl⟩ | ⟨q, hq, rfl⟩
        · right; change 0 ≤ -zT x
          rcases eq_or_lt_of_le hx.1 with rfl | hL
          · linarith
          · rcases eq_or_lt_of_le hx.2 with rfl | hR
            · linarith
            · linarith [(hzTin x ⟨hL, hR⟩).2]
        · left; change q 1 ≤ 1; exact hBase_le1 q hq
  have hFanImg : hFan '' ((gFan '' topArc2) ∪ ((gFan '' topArc1) ∪ Bset)) =
      tubeRightIn (16 * n) ∪ tubeRightOut (16 * n) ∪ tubeLeftIn (16 * n) ∪ tubeLeftOut (16 * n) ∪
        topArc1 ∪ topArc2 ∪ (hFan '' preFanBotInSet) ∪ (hFan '' preFanBotOutSet) := by
    have hhg : ∀ S : Set R3, hFan '' (gFan '' S) = S := fun S => by
      ext q; exact ⟨by rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; rwa [hFan_gFan], fun hq => ⟨gFan q, ⟨q, hq, rfl⟩, hFan_gFan q⟩⟩
    dsimp only [Bset]; simp only [Set.image_union, hhg, hFan_preFanBodySet]
    ext q; simp only [Set.mem_union]; tauto
  exact ambientIsotopic_trans hT1 (ambientIsotopic_trans hT2a
    ((Set.union_left_comm _ _ _) ▸ ambientIsotopic_trans hT2b (hFanImg ▸ ambientIsotopic_hFan _)))

end TightKnotC22b
