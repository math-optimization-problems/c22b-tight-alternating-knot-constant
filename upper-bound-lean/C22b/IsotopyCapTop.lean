module

public import C22b.IsotopyCapTopGraph
import C22b.IsotopyBotWarpsW


@[expose] public section

open Real

namespace TightKnotC22b

noncomputable def rotYPi (p : R3) : R3 := mkPt (-p 0) (p 1) (-p 2)

private lemma rotYPi_invol (p : R3) : rotYPi (rotYPi p) = p := by ext i; fin_cases i <;> simp [rotYPi]

private lemma continuous_rotYPi : Continuous rotYPi :=
  continuous_toLp3 (continuous_proj3 0).neg (continuous_proj3 1) (continuous_proj3 2).neg

private lemma rotYPi_shrinkTop2 : rotYPi '' (shrinkTopMap '' preFanTop2Set) = shrinkTopMap '' preFanTop1Set := by
  have hraw : rawTop2Set 0 = rotZPi '' rawTop1Set 0 := by
    have htf : ∀ o cs φ, tfPos 0 o (-cs) φ = rotZPi (tfPos 0 o cs φ) := fun o cs φ => by ext i; fin_cases i <;> simp [tfPos, tauTop, rotZPi, bfPos]
    have htv : ∀ o cs s, tvPos 0 o (-cs) s = rotZPi (tvPos 0 o cs s) := fun o cs s => by ext i; fin_cases i <;> simp [tvPos, rotZPi]
    have hts : ∀ α, tsPos true 0 α = rotZPi (tsPos false 0 α) := fun _ => by simp [tsPos]
    unfold rawTop1Set rawTop2Set; simp only [Set.image_union, ← Set.image_comp]; ext q; refine ⟨?_, ?_⟩
    · rintro ((((⟨φ, hφ, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨α, hα, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨φ, hφ, rfl⟩)
      · exact Or.inr ⟨φ, hφ, by simpa [Function.comp] using (htf false (-1) φ).symm⟩
      · exact Or.inl (Or.inr ⟨s, hs, by simpa [Function.comp] using (htv false (-1) s).symm⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨α, hα, by simpa [Function.comp] using (hts α).symm⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨s, hs, by simpa [Function.comp] using (htv true 1 s).symm⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨φ, hφ, by simpa [Function.comp] using (htf true 1 φ).symm⟩)))
    · rintro ((((⟨φ, hφ, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨α, hα, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨φ, hφ, rfl⟩)
      · exact Or.inr ⟨φ, hφ, by simpa [Function.comp] using htf true 1 φ⟩
      · exact Or.inl (Or.inr ⟨s, hs, by simpa [Function.comp] using htv true 1 s⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨α, hα, by simpa [Function.comp] using hts α⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨s, hs, by simpa [Function.comp] using htv false (-1) s⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨φ, hφ, by simpa [Function.comp] using htf false (-1) φ⟩)))
  unfold preFanTop1Set preFanTop2Set
  rw [hraw, ← Set.image_comp, ← Set.image_comp, ← Set.image_comp, ← Set.image_comp]
  congr 1; ext p i; fin_cases i <;> simp [rotYPi, shrinkTopMap, step6TopMap, rotZPi, phiX_neg, neg_div]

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

private lemma zTopSrc_fillet_bounds (o : Bool) {s : ℝ} (hs0 : 0 ≤ s) (hs_lt : s < Real.sin (capΘ o)) :
    -200 < capQ o * (capCz o - Real.sqrt (max 0 (1 - s ^ 2))) / cRad ∧
    capQ o * (capCz o - Real.sqrt (max 0 (1 - s ^ 2))) / cRad < 0 := by
  have h1s : capCz o ^ 2 + Real.sin (capΘ o) ^ 2 = 1 := by
    have h := Real.cos_sq_add_sin_sq (capΘ o)
    rwa [capΘ, Real.cos_arccos (by linarith [capCz_pos o]) (by linarith [capCz_lt_one o])] at h
  have hsq_gt : capCz o ^ 2 < 1 - s ^ 2 := by
    nlinarith [Real.sin_pos_of_pos_of_lt_pi (capΘ_pos o) (by linarith [capΘ_lt_pi_half o, Real.pi_pos])]
  have hrt_gt : capCz o < Real.sqrt (max 0 (1 - s ^ 2)) := by
    rw [max_eq_right (by nlinarith [sq_nonneg (capCz o)]), Real.lt_sqrt (capCz_pos o).le]; exact hsq_gt
  have hrt_le1 : Real.sqrt (max 0 (1 - s ^ 2)) ≤ 1 := Real.sqrt_le_one.mpr (max_le zero_le_one (by nlinarith [sq_nonneg s]))
  have hneg : capQ o * (capCz o - Real.sqrt (max 0 (1 - s ^ 2))) < 0 := by nlinarith [capQ_pos o]
  have hlb : -10 < capQ o * (capCz o - Real.sqrt (max 0 (1 - s ^ 2))) := by
    cases o
    · have : -capY false ≤ capQ false * (capCz false - Real.sqrt (max 0 (1 - s ^ 2))) := by unfold capY capSgnPy; simp; nlinarith [capQ_pos false]
      linarith [capY_in_lt_tenth]
    · have : capY true ≤ capQ true * (capCz true - Real.sqrt (max 0 (1 - s ^ 2))) := by unfold capY capSgnPy; simp; nlinarith [capQ_pos true]
      linarith [capY_out_gt_neg_eight_top]
  have hcRad1 : 1 < cRad := by unfold cRad; linarith [capX_sep_gt_two]
  exact ⟨(lt_div_iff₀ cRad_pos).mpr (by linarith), div_neg_of_neg_of_pos hneg cRad_pos⟩

lemma isotopy_top_caps_and_hFan (n : ℕ) :
    AmbientIsotopic
      (preFanBodySet (1220 * n) ∪ preFanTop1Set ∪ preFanTop2Set ∪ preFanBotInSet ∪ preFanBotOutSet)
      (tubeRightIn (1220 * n) ∪ tubeRightOut (1220 * n) ∪ tubeLeftIn (1220 * n) ∪ tubeLeftOut (1220 * n) ∪
        topArc1 ∪ topArc2 ∪ (hFan '' preFanBotInSet) ∪ (hFan '' preFanBotOutSet)) := by
  have hord := xB_order_top; have hzs : 0 < capZstar := by linarith [capZstar_gt_nine]
  have hzs_lt := capZstar_lt_ten; have hnu_lt := capNormUp_lt_fifty_top
  have hcRad1 : 1 < cRad := by unfold cRad; linarith [capX_sep_gt_two]
  have hcz_rt : ∀ o, Real.sqrt (max 0 (1 - Real.sin (capΘ o) ^ 2)) = capCz o := fun o => by
    have h1 : 1 - Real.sin (capΘ o) ^ 2 = capCz o ^ 2 := by
      rw [show capCz o = Real.cos (capΘ o) from (Real.cos_arccos (by linarith [capCz_pos o]) (by linarith [capCz_lt_one o])).symm]
      linear_combination -Real.cos_sq_add_sin_sq (capΘ o)
    rw [h1, max_eq_right (sq_nonneg _), Real.sqrt_sq (capCz_pos o).le]
  have hSrc_bdy : yTopSrc (-3) = 1 ∧ yTopSrc 1 = 1 ∧ zTopSrc (-3) = 0 ∧ zTopSrc 1 = 0 :=
    ⟨by unfold yTopSrc; norm_num, by unfold yTopSrc; norm_num,
     by unfold zTopSrc; simp only [hord.1.le, ↓reduceIte,
          show (capZ false - 2 * capZstar * (1 + (-3 : ℝ) / 3)) / capQ false = Real.sin (capΘ false) by rw [capZ_eq_mul_sin]; field_simp [(capQ_pos false).ne']; ring,
          hcz_rt false, sub_self, mul_zero, zero_div],
     by unfold zTopSrc; simp only [show ¬ (1 : ℝ) ≤ xB1 by linarith, show ¬ (1 : ℝ) ≤ -((3 : ℝ) / 2) by norm_num,
          show ¬ (1 : ℝ) ≤ (1 : ℝ) / 2 by norm_num, show ¬ (1 : ℝ) ≤ xB4 by linarith, ↓reduceIte]
        rw [show (capZ true - 2 * capZstar * (1 - (1 : ℝ))) / capQ true = Real.sin (capΘ true) by rw [capZ_eq_mul_sin]; field_simp [(capQ_pos true).ne']; ring,
          hcz_rt true]; ring⟩
  have hSrc_y : ∀ x ∈ Set.Ioo (-3 : ℝ) 1, 1 < yTopSrc x ∧ yTopSrc x < 200 := fun x hx => by
    unfold yTopSrc; split_ifs with h1 h2
    · exact ⟨by nlinarith [hx.1], by nlinarith [hx.1]⟩
    · have hsq : Real.sqrt (max 0 (1 - cTsOfX x ^ 2)) ≤ 1 :=
        Real.sqrt_le_one.mpr (max_le zero_le_one (by nlinarith [sq_nonneg (cTsOfX x)]))
      exact ⟨by nlinarith [Real.sqrt_nonneg (max 0 (1 - cTsOfX x ^ 2)), capNormUp_pos], by nlinarith [hzs_lt, hnu_lt, hsq, capNormUp_pos]⟩
    · exact ⟨by nlinarith [hx.2], by nlinarith [hx.2]⟩
  have hSrc_z : ∀ x ∈ Set.Ioo (-3 : ℝ) 1, -200 < zTopSrc x ∧ zTopSrc x < 0 := fun x hx => by
    unfold zTopSrc; split_ifs with h1 h2 h3 h4
    · have hxB1_eq : 2 * capZstar * (1 + xB1 / 3) = capZ false := by unfold xB1; field_simp [hzs.ne']; ring
      exact zTopSrc_fillet_bounds false (div_nonneg (by nlinarith [h1, hxB1_eq, hzs]) (capQ_pos false).le)
        ((div_lt_iff₀ (capQ_pos false)).mpr (by rw [mul_comm (Real.sin (capΘ false)), ← capZ_eq_mul_sin]; nlinarith [hx.1, hzs]))
    · exact ⟨(lt_div_iff₀ cRad_pos).mpr (by linarith [capY_in_lt_tenth]), div_neg_of_neg_of_pos (by linarith [capY_in_pos]) cRad_pos⟩
    · have hxpos : 0 < (capX true + capX false) / 2 := by linarith [capX_out_gt_one, capX_in_gt_two]
      have hc1 : -1 ≤ cTsOfX x := (le_div_iff₀ hxpos).mpr (by
        have h := monotone_phiXInv (show (-3 : ℝ) ≤ 2 * x by linarith); rw [← phiX_capX_false, ← phiX_neg, phiXInv_phiX] at h; linarith)
      have hc2 : cTsOfX x ≤ 1 := (div_le_iff₀ hxpos).mpr (by
        have h := monotone_phiXInv (show 2 * x ≤ 1 by linarith); rw [← phiX_capX_true, phiXInv_phiX] at h; linarith)
      rw [show (capY true - capY false) / 2 + cTsOfX x * ((capY true + capY false) / 2) =
          (1 + cTsOfX x) / 2 * capY true + (1 - cTsOfX x) / 2 * (-capY false) by ring]
      have hneg : (1 + cTsOfX x) / 2 * capY true + (1 - cTsOfX x) / 2 * (-capY false) < 0 := by
        rcases eq_or_lt_of_le hc1 with heq | hlt
        · rw [← heq]; linarith [capY_in_pos]
        · nlinarith [capY_out_lt_neg_five, capY_in_pos, hc2]
      exact ⟨(lt_div_iff₀ cRad_pos).mpr (by nlinarith [capY_out_gt_neg_eight_top, capY_in_lt_tenth, capY_in_pos]),
        div_neg_of_neg_of_pos hneg cRad_pos⟩
    · exact ⟨(lt_div_iff₀ cRad_pos).mpr (by linarith [capY_out_gt_neg_eight_top]), div_neg_of_neg_of_pos (by linarith [capY_out_lt_neg_five]) cRad_pos⟩
    · have hxB4_eq : 2 * capZstar * (1 - xB4) = capZ true := by unfold xB4; field_simp [hzs.ne']; ring
      exact zTopSrc_fillet_bounds true (div_nonneg (by nlinarith [not_le.mp h4, hxB4_eq, hzs]) (capQ_pos true).le)
        ((div_lt_iff₀ (capQ_pos true)).mpr (by rw [mul_comm (Real.sin (capΘ true)), ← capZ_eq_mul_sin]; nlinarith [hx.2, hzs]))
  have hBase_le1 : ∀ p ∈ preFanBodySet (1220 * n) ∪ preFanBotInSet ∪ preFanBotOutSet, p 1 ≤ 1 := fun p hp => by
    unfold preFanBodySet at hp
    rcases hp with (((((⟨_, hy, rfl⟩ | ⟨_, hy, rfl⟩) | ⟨_, hy, rfl⟩) | ⟨_, hy, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩)
    · exact hy.2
    · exact hy.2
    · exact hy.2
    · exact hy.2
    · change q 2 - 1 ≤ 1; linarith [(rawCaps_z_bounds (n := 0)).1 q (Or.inl hq)]
    · change q 2 - 1 ≤ 1; linarith [(rawCaps_z_bounds (n := 0)).1 q (Or.inr hq)]
  set Bset := preFanBodySet (1220 * n) ∪ preFanBotInSet ∪ preFanBotOutSet
  have hshrink_fix : shrinkTopMap '' Bset = Bset := by
    have hpt : ∀ p ∈ Bset, shrinkTopMap p = p := fun p hp => by ext i; fin_cases i <;> simp [shrinkTopMap, lamY_le_one (hBase_le1 p hp)]
    ext q; exact ⟨by rintro ⟨p, hp, rfl⟩; rwa [hpt p hp], fun hq => ⟨q, hq, hpt q hq⟩⟩
  have hT1 := ambientIsotopic_shrinkTop (preFanBodySet (1220 * n) ∪ preFanTop1Set ∪ preFanTop2Set ∪ preFanBotInSet ∪ preFanBotOutSet)
  have hT1_img : shrinkTopMap '' (preFanBodySet (1220 * n) ∪ preFanTop1Set ∪ preFanTop2Set ∪ preFanBotInSet ∪ preFanBotOutSet) =
      (shrinkTopMap '' preFanTop1Set) ∪ ((shrinkTopMap '' preFanTop2Set) ∪ Bset) := by
    have hu : preFanBodySet (1220 * n) ∪ preFanTop1Set ∪ preFanTop2Set ∪ preFanBotInSet ∪ preFanBotOutSet =
        preFanTop1Set ∪ (preFanTop2Set ∪ Bset) := by
      ext p; simp only [Bset, Set.mem_union]; tauto
    rw [hu, Set.image_union, Set.image_union, hshrink_fix]
  rw [hT1_img] at hT1
  rcases exists_topArc1_graph with ⟨yT, zT, hyTc, hzTc, hyTm3, hyT1, hzTm3, hzT1, hyTin, hzTin, hgT1⟩
  have hT2a : AmbientIsotopic ((shrinkTopMap '' preFanTop1Set) ∪ ((shrinkTopMap '' preFanTop2Set) ∪ Bset))
      ((gFan '' topArc1) ∪ ((shrinkTopMap '' preFanTop2Set) ∪ Bset)) := by
    rw [shrinkTop_preFanTop1_eq_top, hgT1]
    exact ambientIsotopic_graph_halfspace (by norm_num) (by norm_num) (by norm_num)
      continuous_yTopSrc_top hyTc continuous_zTopSrc_top hzTc
      ⟨hSrc_bdy.1, hSrc_bdy.2.1⟩ ⟨hyTm3, hyT1⟩ ⟨hSrc_bdy.2.2.1, hSrc_bdy.2.2.2⟩ ⟨hzTm3, hzT1⟩
      hSrc_y hyTin hSrc_z hzTin _ fun p hp => hp.elim (fun h2 => Or.inr (by
        have hm : rotYPi p ∈ shrinkTopMap '' preFanTop1Set := rotYPi_shrinkTop2 ▸ ⟨p, h2, rfl⟩
        rw [shrinkTop_preFanTop1_eq_top] at hm; rcases hm with ⟨x, hx, hxeq⟩
        have h2p : -p 2 = zTopSrc x := by simpa [rotYPi] using congrArg (fun v : R3 => v 2) hxeq
        rcases eq_or_lt_of_le hx.1 with rfl | hL
        · linarith [hSrc_bdy.2.2.1]
        · rcases eq_or_lt_of_le hx.2 with rfl | hR
          · linarith [hSrc_bdy.2.2.2]
          · linarith [(hSrc_z x ⟨hL, hR⟩).2])) (fun hb => Or.inl (hBase_le1 p hb))
  have hT2b : AmbientIsotopic ((shrinkTopMap '' preFanTop2Set) ∪ ((gFan '' topArc1) ∪ Bset))
      ((gFan '' topArc2) ∪ ((gFan '' topArc1) ∪ Bset)) := by
    apply ambientIsotopic_conj continuous_rotYPi continuous_rotYPi rotYPi_invol rotYPi_invol
    simp only [Set.image_union, rotYPi_shrinkTop2, rotYPi_gFanTop2]
    rw [shrinkTop_preFanTop1_eq_top, hgT1]
    exact ambientIsotopic_graph_halfspace (by norm_num) (by norm_num) (by norm_num)
      continuous_yTopSrc_top hyTc continuous_zTopSrc_top hzTc
      ⟨hSrc_bdy.1, hSrc_bdy.2.1⟩ ⟨hyTm3, hyT1⟩ ⟨hSrc_bdy.2.2.1, hSrc_bdy.2.2.2⟩ ⟨hzTm3, hzT1⟩
      hSrc_y hyTin hSrc_z hzTin _ fun p hp => by
        rcases hp with ⟨q, ⟨x, hx, rfl⟩, rfl⟩ | ⟨q, hq, rfl⟩
        · right; change 0 ≤ -zT x
          rcases eq_or_lt_of_le hx.1 with rfl | hL
          · linarith
          · rcases eq_or_lt_of_le hx.2 with rfl | hR
            · linarith
            · linarith [(hzTin x ⟨hL, hR⟩).2]
        · left; change q 1 ≤ 1; exact hBase_le1 q hq
  have hFanImg : hFan '' ((gFan '' topArc2) ∪ ((gFan '' topArc1) ∪ Bset)) =
      tubeRightIn (1220 * n) ∪ tubeRightOut (1220 * n) ∪ tubeLeftIn (1220 * n) ∪ tubeLeftOut (1220 * n) ∪
        topArc1 ∪ topArc2 ∪ (hFan '' preFanBotInSet) ∪ (hFan '' preFanBotOutSet) := by
    have hhg : ∀ S : Set R3, hFan '' (gFan '' S) = S := fun S => by
      ext q; exact ⟨by rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; rwa [hFan_gFan], fun hq => ⟨gFan q, ⟨q, hq, rfl⟩, hFan_gFan q⟩⟩
    dsimp only [Bset]; simp only [Set.image_union, hhg, hFan_preFanBodySet]
    ext q; simp only [Set.mem_union]; tauto
  exact ambientIsotopic_trans hT1 (ambientIsotopic_trans hT2a
    ((Set.union_left_comm _ _ _) ▸ ambientIsotopic_trans hT2b (hFanImg ▸ ambientIsotopic_hFan _)))

end TightKnotC22b
