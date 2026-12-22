module

public import C22b.IsotopyCapBodyD
public import C22b.IsotopyGraph
public import C22b.IsotopyTopModel
public import Mathlib.Analysis.Calculus.MeanValue


@[expose] public section

open Real

namespace TightKnotC22b

private lemma mkPt_0 (x y z : ℝ) : (mkPt x y z) 0 = x := rfl
private lemma mkPt_1 (x y z : ℝ) : (mkPt x y z) 1 = y := rfl
private lemma mkPt_2 (x y z : ℝ) : (mkPt x y z) 2 = z := rfl

noncomputable def lamY (y : ℝ) : ℝ :=
  1 / (1 + (1 / 4 : ℝ) * max 0 (y - 1))

lemma continuous_lamY : Continuous lamY := by
  unfold lamY
  exact continuous_const.div
    (continuous_const.add (continuous_const.mul (continuous_const.max (continuous_id.sub continuous_const))))
    (fun y => by linarith [le_max_left (0 : ℝ) (y - 1)])

lemma lamY_pos (y : ℝ) : 0 < lamY y := by
  unfold lamY
  exact div_pos zero_lt_one (by linarith [le_max_left (0 : ℝ) (y - 1)])

lemma lamY_le_one {y : ℝ} (hy : y ≤ 1) : lamY y = 1 := by
  unfold lamY
  rw [max_eq_left (by linarith : y - 1 ≤ 0)]
  norm_num

lemma lamY_ge_one {y : ℝ} (hy : 1 ≤ y) : lamY y = 1 / (1 + (1 / 4 : ℝ) * (y - 1)) := by
  unfold lamY
  rw [max_eq_right (by linarith : 0 ≤ y - 1)]

noncomputable def shrinkTopMap (p : R3) : R3 :=
  mkPt (lamY (p 1) * p 0) (p 1) (p 2)

lemma ambientIsotopic_shrinkTop (S : Set R3) : AmbientIsotopic S (shrinkTopMap '' S) := by
  let sc : ℝ → ℝ → ℝ := fun s y => (1 - s) + s * lamY y
  let H : ℝ → R3 → R3 := fun s p => mkPt (sc s (p 1) * p 0) (p 1) (p 2)
  let G : ℝ → R3 → R3 := fun s p => mkPt (p 0 / sc s (p 1)) (p 1) (p 2)
  have hpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y, 0 < sc s y := fun s hs y => by
    have hl := lamY_pos y
    dsimp [sc]
    rcases eq_or_lt_of_le hs.1 with rfl | hsp
    · linarith
    · nlinarith [hs.2]
  have hHc : Continuous (Function.uncurry H) :=
    continuous_toLp3
      (((continuous_const.sub continuous_fst).add
        (continuous_fst.mul (continuous_lamY.comp ((continuous_proj3 1).comp continuous_snd)))).mul
        ((continuous_proj3 0).comp continuous_snd))
      ((continuous_proj3 1).comp continuous_snd)
      ((continuous_proj3 2).comp continuous_snd)
  have hGc : ∀ s ∈ Set.Icc (0 : ℝ) 1, Continuous (G s) := fun s hs =>
    continuous_toLp3
      ((continuous_proj3 0).div
        (continuous_const.add (continuous_const.mul (continuous_lamY.comp (continuous_proj3 1))))
        fun p => (hpos s hs (p 1)).ne')
      (continuous_proj3 1) (continuous_proj3 2)
  have h1 : H 1 = shrinkTopMap := by ext p i; fin_cases i <;> simp [H, shrinkTopMap, sc]
  exact h1 ▸ ambientIsotopic_of_family H G hHc hGc
    (fun p => by ext i; fin_cases i <;> simp [H, sc])
    (fun s hs p => by ext i; fin_cases i <;> simp [H, G, mul_div_cancel_left₀ _ (hpos s hs (p 1)).ne'])
    (fun s hs p => by ext i; fin_cases i <;> simp [H, G, mul_div_cancel₀ _ (hpos s hs (p 1)).ne']) S

private lemma top_cap_cert :
    (274 * SCALE < (evCap0 false).px.lo * 100) ∧ ((evCap0 false).px.hi * 100 < 275 * SCALE) ∧
    (475 * SCALE < (evCap0 true).px.lo * 100) ∧ ((evCap0 true).px.hi * 100 < 476 * SCALE) ∧
    (-(92 : Int) * SCALE < (capY_iv false).lo * 100) ∧ ((capY_iv false).hi * 100 < -(91 : Int) * SCALE) ∧
    (472 * SCALE < (capY_iv true).lo * 100) ∧ ((capY_iv true).hi * 100 < 473 * SCALE) ∧
    (215 * SCALE < (capZ_iv false).lo * 100) ∧ ((capZ_iv false).hi * 100 < 216 * SCALE) ∧
    (1092 * SCALE < (capZ_iv true).lo * 100) ∧ ((capZ_iv true).hi * 100 < 1093 * SCALE) ∧
    (695 * SCALE < (capCz_iv false).lo * 1000) ∧ ((capCz_iv false).hi * 1000 < 697 * SCALE) ∧
    (685 * SCALE < (capCz_iv true).lo * 1000) ∧ ((capCz_iv true).hi * 1000 < 686 * SCALE) ∧
    (-(719 : Int) * SCALE < (capPy_iv false).lo * 1000) ∧ ((capPy_iv false).hi * 1000 < -(717 : Int) * SCALE) ∧
    (728 * SCALE < (capPy_iv true).lo * 1000) ∧ ((capPy_iv true).hi * 1000 < 729 * SCALE) ∧
    (99 * SCALE < z2Off_iv.lo * 100) ∧
    (504 * SCALE < (fmul lam_iv_lit h_iv_lit).lo * 100) ∧ ((fmul lam_iv_lit h_iv_lit).hi * 100 < 506 * SCALE) ∧
    (980 * SCALE < capCosDelta_iv.lo * 1000) ∧ (capCosDelta_iv.hi * 1000 < 982 * SCALE) ∧
    (195 * SCALE < capSinDelta_iv.lo * 1000) ∧ (capSinDelta_iv.hi * 1000 < 196 * SCALE) ∧
    (-(252 : Int) * SCALE < (capX2Top_iv false).lo * 100) ∧ ((capX2Top_iv false).hi * 100 < -(251 : Int) * SCALE) ∧
    (143 * SCALE < (capY2Top_iv false).lo * 100) ∧ ((capY2Top_iv false).hi * 100 < 144 * SCALE) ∧
    (-(559 : Int) * SCALE < (capX2Top_iv true).lo * 100) ∧ ((capX2Top_iv true).hi * 100 < -(558 : Int) * SCALE) ∧
    (-(371 : Int) * SCALE < (capY2Top_iv true).lo * 100) ∧ ((capY2Top_iv true).hi * 100 < -(370 : Int) * SCALE) ∧
    (1401 * SCALE < capZstar_iv.lo * 100) ∧ (capZstar_iv.hi * 100 < 1402 * SCALE) ∧
    (797 * SCALE < (capNormUp_iv false).lo * 100) ∧ ((capNormUp_iv false).hi * 100 < 799 * SCALE) ∧
    (878 * SCALE < (capNormUp_iv true).lo * 100) ∧ ((capNormUp_iv true).hi * 100 < 879 * SCALE) := by
  decide +kernel

private lemma top_trig_cert :
    (92 * SCALE < (fcosSinIv (Iv.ofRat 39 100)).1.lo * 100) ∧
    (38 * SCALE < (fcosSinIv (Iv.ofRat 39 100)).2.lo * 100) ∧
    ((fcosSinIv (Iv.ofRat 39 100)).2.hi * 100 < 39 * SCALE) ∧
    (89 * SCALE < (fcosSinIv (Iv.ofRat 47 100)).1.lo * 100) ∧
    (45 * SCALE < (fcosSinIv (Iv.ofRat 47 100)).2.lo * 100) ∧
    (852 * SCALE < (fcosSinIv (Iv.ofRat 55 100)).1.lo * 1000) ∧
    ((fcosSinIv (Iv.ofRat 55 100)).1.hi * 1000 < 854 * SCALE) ∧
    (52 * SCALE < (fcosSinIv (Iv.ofRat 55 100)).2.lo * 100) ∧
    ((fcosSinIv (Iv.ofRat 55 100)).2.hi * 100 < 53 * SCALE) ∧
    (80 * SCALE < (capθ_iv false).lo * 100) ∧ ((capθ_iv false).hi * 100 < 81 * SCALE) ∧
    (81 * SCALE < (capθ_iv true).lo * 100) ∧ ((capθ_iv true).hi * 100 < 82 * SCALE) := by
  decide +kernel

private lemma iv_gt_rat_top {x : ℝ} {I : Iv} {p q : Int} (hq : (0 : ℝ) < (q : ℝ))
    (hm : I.Mem x) (h : p * SCALE < I.lo * q) : (p : ℝ) / (q : ℝ) < x := by
  have hr : (p : ℝ) * scaleR < (I.lo : ℝ) * (q : ℝ) := by unfold scaleR; exact_mod_cast h
  exact ((div_lt_div_iff₀ hq scaleR_pos).mpr hr).trans_le hm.1

private lemma iv_lt_rat_top {x : ℝ} {I : Iv} {p q : Int} (hq : (0 : ℝ) < (q : ℝ))
    (hm : I.Mem x) (h : I.hi * q < p * SCALE) : x < (p : ℝ) / (q : ℝ) := by
  have hr : (I.hi : ℝ) * (q : ℝ) < (p : ℝ) * scaleR := by unfold scaleR; exact_mod_cast h
  exact hm.2.trans_lt ((div_lt_div_iff₀ scaleR_pos hq).mpr hr)

private lemma top_trig_bounds :
    ((92 : ℝ) / 100 < Real.cos (39 / 100) ∧ (38 : ℝ) / 100 < Real.sin (39 / 100) ∧ Real.sin (39 / 100) < 39 / 100) ∧
    ((89 : ℝ) / 100 < Real.cos (47 / 100) ∧ (45 : ℝ) / 100 < Real.sin (47 / 100)) ∧
    ((852 : ℝ) / 1000 < Real.cos (55 / 100) ∧ Real.cos (55 / 100) < 854 / 1000 ∧
      (52 : ℝ) / 100 < Real.sin (55 / 100) ∧ Real.sin (55 / 100) < 53 / 100) ∧
    ((80 : ℝ) / 100 < capΘ false ∧ capΘ false < 81 / 100 ∧
      (81 : ℝ) / 100 < capΘ true ∧ capΘ true < 82 / 100) := by
  have hc := top_trig_cert
  have h100 : (0 : ℝ) < ((100 : Int) : ℝ) := by norm_num
  have h1000 : (0 : ℝ) < ((1000 : Int) : ℝ) := by norm_num
  have hcs : ∀ (a : Int) (b : Nat), (hb : 0 < b) →
      (fcosSinIv (Iv.ofRat a b)).1.Mem (Real.cos ((a : ℝ) / (b : ℝ))) ∧
      (fcosSinIv (Iv.ofRat a b)).2.Mem (Real.sin ((a : ℝ) / (b : ℝ))) := fun a b hb => by
    rw [fcosSinIv_eq]; exact mem_cosSinIv (Iv.mem_ofRat a hb)
  have h39 := hcs 39 100 (by decide)
  have h47 := hcs 47 100 (by decide)
  have h55 := hcs 55 100 (by decide)
  refine ⟨⟨by simpa using iv_gt_rat_top h100 h39.1 hc.1,
           by simpa using iv_gt_rat_top h100 h39.2 hc.2.1,
           by simpa using iv_lt_rat_top h100 h39.2 hc.2.2.1⟩,
          ⟨by simpa using iv_gt_rat_top h100 h47.1 hc.2.2.2.1,
           by simpa using iv_gt_rat_top h100 h47.2 hc.2.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat_top h1000 h55.1 hc.2.2.2.2.2.1,
           by simpa using iv_lt_rat_top h1000 h55.1 hc.2.2.2.2.2.2.1,
           by simpa using iv_gt_rat_top h100 h55.2 hc.2.2.2.2.2.2.2.1,
           by simpa using iv_lt_rat_top h100 h55.2 hc.2.2.2.2.2.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat_top h100 (mem_capθ false) hc.2.2.2.2.2.2.2.2.2.1,
           by simpa using iv_lt_rat_top h100 (mem_capθ false) hc.2.2.2.2.2.2.2.2.2.2.1,
           by simpa using iv_gt_rat_top h100 (mem_capθ true) hc.2.2.2.2.2.2.2.2.2.2.2.1,
           by simpa using iv_lt_rat_top h100 (mem_capθ true) hc.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

private lemma top_cap_bounds_a :
    ((274 : ℝ) / 100 < capX false ∧ capX false < 275 / 100) ∧
    ((475 : ℝ) / 100 < capX true ∧ capX true < 476 / 100) ∧
    (-(92 : ℝ) / 100 < capY false ∧ capY false < -(91 : ℝ) / 100) ∧
    ((472 : ℝ) / 100 < capY true ∧ capY true < 473 / 100) ∧
    ((215 : ℝ) / 100 < capZ false ∧ capZ false < 216 / 100) ∧
    ((1092 : ℝ) / 100 < capZ true ∧ capZ true < 1093 / 100) ∧
    ((695 : ℝ) / 1000 < capCz false ∧ capCz false < 697 / 1000) ∧
    ((685 : ℝ) / 1000 < capCz true ∧ capCz true < 686 / 1000) ∧
    ((717 : ℝ) / 1000 < Real.sin (capΘ false) ∧ Real.sin (capΘ false) < 719 / 1000) ∧
    ((728 : ℝ) / 1000 < Real.sin (capΘ true) ∧ Real.sin (capΘ true) < 729 / 1000) := by
  have hc := top_cap_cert
  have h100 : (0 : ℝ) < ((100 : Int) : ℝ) := by norm_num
  have h1000 : (0 : ℝ) < ((1000 : Int) : ℝ) := by norm_num
  have hsf : Real.sin (capΘ false) = -capPy false := by rw [sin_capΘ]; simp [capSgnPy]
  have hst : Real.sin (capΘ true) = capPy true := by rw [sin_capΘ]; simp [capSgnPy]
  refine ⟨⟨by simpa using iv_gt_rat_top h100 (mem_capX false) hc.1,
           by simpa using iv_lt_rat_top h100 (mem_capX false) hc.2.1⟩,
          ⟨by simpa using iv_gt_rat_top h100 (mem_capX true) hc.2.2.1,
           by simpa using iv_lt_rat_top h100 (mem_capX true) hc.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat_top h100 (mem_capY false) hc.2.2.2.2.1,
           by simpa using iv_lt_rat_top h100 (mem_capY false) hc.2.2.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat_top h100 (mem_capY true) hc.2.2.2.2.2.2.1,
           by simpa using iv_lt_rat_top h100 (mem_capY true) hc.2.2.2.2.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat_top h100 (mem_capZ false) hc.2.2.2.2.2.2.2.2.1,
           by simpa using iv_lt_rat_top h100 (mem_capZ false) hc.2.2.2.2.2.2.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat_top h100 (mem_capZ true) hc.2.2.2.2.2.2.2.2.2.2.1,
           by simpa using iv_lt_rat_top h100 (mem_capZ true) hc.2.2.2.2.2.2.2.2.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat_top h1000 (mem_capCz false) hc.2.2.2.2.2.2.2.2.2.2.2.2.1,
           by simpa using iv_lt_rat_top h1000 (mem_capCz false) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat_top h1000 (mem_capCz true) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           by simpa using iv_lt_rat_top h1000 (mem_capCz true) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
          ⟨by rw [hsf]; have := iv_lt_rat_top h1000 (mem_capPy false) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; norm_num at this; linarith,
           by rw [hsf]; have := iv_gt_rat_top h1000 (mem_capPy false) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; norm_num at this; linarith⟩,
          ⟨by rw [hst]; simpa using iv_gt_rat_top h1000 (mem_capPy true) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           by rw [hst]; simpa using iv_lt_rat_top h1000 (mem_capPy true) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩

private lemma top_cap_bounds_b :
    ((99 : ℝ) / 100 < z2Off ∧ z2Off < 1) ∧
    ((100 : ℝ) / 506 < cAlpha ∧ cAlpha < 100 / 504) ∧
    ((980 : ℝ) / 1000 < Real.cos capDelta ∧ Real.cos capDelta < 982 / 1000) ∧
    ((195 : ℝ) / 1000 < Real.sin capDelta ∧ Real.sin capDelta < 196 / 1000) ∧
    (-(252 : ℝ) / 100 < capX2Top false ∧ capX2Top false < -(251 : ℝ) / 100) ∧
    ((143 : ℝ) / 100 < capY2Top false ∧ capY2Top false < 144 / 100) ∧
    (-(559 : ℝ) / 100 < capX2Top true ∧ capX2Top true < -(558 : ℝ) / 100) ∧
    (-(371 : ℝ) / 100 < capY2Top true ∧ capY2Top true < -(370 : ℝ) / 100) ∧
    ((1401 : ℝ) / 100 < capZstar ∧ capZstar < 1402 / 100) ∧
    ((797 : ℝ) / 100 < capNormUp false ∧ capNormUp false < 799 / 100) ∧
    ((878 : ℝ) / 100 < capNormUp true ∧ capNormUp true < 879 / 100) := by
  have hc := top_cap_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h100 : (0 : ℝ) < ((100 : Int) : ℝ) := by norm_num
  have h1000 : (0 : ℝ) < ((1000 : Int) : ℝ) := by norm_num
  have hmh : (fmul lam_iv_lit h_iv_lit).Mem (clam * ch) := by
    rw [fmul_eq]
    exact Iv.mem_mul (by rw [scalar_iv_lit_eq.2.1]; exact mem_lam_iv)
      (by rw [scalar_iv_lit_eq.2.2.1]; exact mem_h_iv)
  have hlh_lo : (504 : ℝ) / 100 < clam * ch := by simpa using iv_gt_rat_top h100 hmh hc.2.1
  have hlh_hi : clam * ch < (506 : ℝ) / 100 := by simpa using iv_lt_rat_top h100 hmh hc.2.2.1
  have hca_lo : (100 : ℝ) / 506 < cAlpha := by
    unfold cAlpha; rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hca_hi : cAlpha < (100 : ℝ) / 504 := by
    unfold cAlpha; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  refine ⟨⟨by simpa using iv_gt_rat_top h100 mem_z2Off hc.1, z2Off_lt_one⟩,
          ⟨hca_lo, hca_hi⟩,
          ⟨by simpa using iv_gt_rat_top h1000 mem_capCosSinDelta.1 hc.2.2.2.1,
           by simpa using iv_lt_rat_top h1000 mem_capCosSinDelta.1 hc.2.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat_top h1000 mem_capCosSinDelta.2 hc.2.2.2.2.2.1,
           by simpa using iv_lt_rat_top h1000 mem_capCosSinDelta.2 hc.2.2.2.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat_top h100 (mem_capX2Top false) hc.2.2.2.2.2.2.2.1,
           by simpa using iv_lt_rat_top h100 (mem_capX2Top false) hc.2.2.2.2.2.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat_top h100 (mem_capY2Top false) hc.2.2.2.2.2.2.2.2.2.1,
           by simpa using iv_lt_rat_top h100 (mem_capY2Top false) hc.2.2.2.2.2.2.2.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat_top h100 (mem_capX2Top true) hc.2.2.2.2.2.2.2.2.2.2.2.1,
           by simpa using iv_lt_rat_top h100 (mem_capX2Top true) hc.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat_top h100 (mem_capY2Top true) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           by simpa using iv_lt_rat_top h100 (mem_capY2Top true) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat_top h100 mem_capZstar hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           by simpa using iv_lt_rat_top h100 mem_capZstar hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat_top h100 (mem_capNormUp false) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           by simpa using iv_lt_rat_top h100 (mem_capNormUp false) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
          ⟨by simpa using iv_gt_rat_top h100 (mem_capNormUp true) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           by simpa using iv_lt_rat_top h100 (mem_capNormUp true) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

private lemma tt39_tbd : ((92 : ℝ) / 100 < Real.cos (39 / 100) ∧ (38 : ℝ) / 100 < Real.sin (39 / 100) ∧ Real.sin (39 / 100) < 39 / 100) := top_trig_bounds.1
private lemma tt47_tbd : ((89 : ℝ) / 100 < Real.cos (47 / 100) ∧ (45 : ℝ) / 100 < Real.sin (47 / 100)) := top_trig_bounds.2.1
private lemma tt55_tbd : ((852 : ℝ) / 1000 < Real.cos (55 / 100) ∧ Real.cos (55 / 100) < 854 / 1000 ∧ (52 : ℝ) / 100 < Real.sin (55 / 100) ∧ Real.sin (55 / 100) < 53 / 100) := top_trig_bounds.2.2.1
private lemma ttTh_tbd : ((80 : ℝ) / 100 < capΘ false ∧ capΘ false < 81 / 100 ∧ (81 : ℝ) / 100 < capΘ true ∧ capΘ true < 82 / 100) := top_trig_bounds.2.2.2
private lemma taXf_tbd : ((274 : ℝ) / 100 < capX false ∧ capX false < 275 / 100) := top_cap_bounds_a.1
private lemma taXt_tbd : ((475 : ℝ) / 100 < capX true ∧ capX true < 476 / 100) := top_cap_bounds_a.2.1
private lemma taYf_tbd : (-(92 : ℝ) / 100 < capY false ∧ capY false < -(91 : ℝ) / 100) := top_cap_bounds_a.2.2.1
private lemma taYt_tbd : ((472 : ℝ) / 100 < capY true ∧ capY true < 473 / 100) := top_cap_bounds_a.2.2.2.1
private lemma taZf_tbd : ((215 : ℝ) / 100 < capZ false ∧ capZ false < 216 / 100) := top_cap_bounds_a.2.2.2.2.1
private lemma taZt_tbd : ((1092 : ℝ) / 100 < capZ true ∧ capZ true < 1093 / 100) := top_cap_bounds_a.2.2.2.2.2.1
private lemma taCzf_tbd : ((695 : ℝ) / 1000 < capCz false ∧ capCz false < 697 / 1000) := top_cap_bounds_a.2.2.2.2.2.2.1
private lemma taCzt_tbd : ((685 : ℝ) / 1000 < capCz true ∧ capCz true < 686 / 1000) := top_cap_bounds_a.2.2.2.2.2.2.2.1
private lemma taSinf_tbd : ((717 : ℝ) / 1000 < Real.sin (capΘ false) ∧ Real.sin (capΘ false) < 719 / 1000) := top_cap_bounds_a.2.2.2.2.2.2.2.2.1
private lemma taSint_tbd : ((728 : ℝ) / 1000 < Real.sin (capΘ true) ∧ Real.sin (capΘ true) < 729 / 1000) := top_cap_bounds_a.2.2.2.2.2.2.2.2.2
private lemma tbZ2_tbd : ((99 : ℝ) / 100 < z2Off ∧ z2Off < 1) := top_cap_bounds_b.1
private lemma tbAlp_tbd : ((100 : ℝ) / 506 < cAlpha ∧ cAlpha < 100 / 504) := top_cap_bounds_b.2.1
private lemma tbCosD_tbd : ((980 : ℝ) / 1000 < Real.cos capDelta ∧ Real.cos capDelta < 982 / 1000) := top_cap_bounds_b.2.2.1
private lemma tbSinD_tbd : ((195 : ℝ) / 1000 < Real.sin capDelta ∧ Real.sin capDelta < 196 / 1000) := top_cap_bounds_b.2.2.2.1
private lemma tbX2f_tbd : (-(252 : ℝ) / 100 < capX2Top false ∧ capX2Top false < -(251 : ℝ) / 100) := top_cap_bounds_b.2.2.2.2.1
private lemma tbY2f_tbd : ((143 : ℝ) / 100 < capY2Top false ∧ capY2Top false < 144 / 100) := top_cap_bounds_b.2.2.2.2.2.1
private lemma tbX2t_tbd : (-(559 : ℝ) / 100 < capX2Top true ∧ capX2Top true < -(558 : ℝ) / 100) := top_cap_bounds_b.2.2.2.2.2.2.1
private lemma tbY2t_tbd : (-(371 : ℝ) / 100 < capY2Top true ∧ capY2Top true < -(370 : ℝ) / 100) := top_cap_bounds_b.2.2.2.2.2.2.2.1
private lemma tbZst_tbd : ((1401 : ℝ) / 100 < capZstar ∧ capZstar < 1402 / 100) := top_cap_bounds_b.2.2.2.2.2.2.2.2.1
private lemma tbNuf_tbd : ((797 : ℝ) / 100 < capNormUp false ∧ capNormUp false < 799 / 100) := top_cap_bounds_b.2.2.2.2.2.2.2.2.2.1
private lemma tbNut_tbd : ((878 : ℝ) / 100 < capNormUp true ∧ capNormUp true < 879 / 100) := top_cap_bounds_b.2.2.2.2.2.2.2.2.2.2

private lemma cRad_bounds_top : (1 : ℝ) < cRad ∧ cRad < 101 / 100 := by
  have ha := top_cap_bounds_a; unfold cRad; constructor <;> linarith [taXf_tbd.1, taXf_tbd.2, taXt_tbd.1, taXt_tbd.2]

private lemma capDelta_lt_pi_half : capDelta < Real.pi / 2 := by
  have hb := top_cap_bounds_b
  rw [← z2Off_mul_cAlpha]
  nlinarith only [z2Off_pos, tbZ2_tbd.2, tbAlp_tbd.1, tbAlp_tbd.2, Real.pi_gt_three]

private lemma phiX_small_band_top {x : ℝ} (hx : |x| ≤ capX false) : phiX x = x / capX false := by
  rcases abs_le.mp hx with ⟨hlo, hhi⟩
  unfold phiX
  by_cases hp : 0 ≤ x
  · simp only [hp, ↓reduceIte]; unfold phiXPos; simp [hhi]
  · simp only [hp, ↓reduceIte]; unfold phiXPos; simp only [show -x ≤ capX false by linarith, ↓reduceIte]; ring

private lemma phiX_neg_mid_band {x : ℝ} (h1 : -capX true ≤ x) (h2 : x ≤ -capX false) :
    phiX x = -2 + (x + cMid) / cRad := by
  have h := phiX_mid_band (x := -x) (by linarith) (by linarith)
  rw [phiX_neg] at h
  rw [show (x + cMid) / cRad = -((-x - cMid) / cRad) by ring]
  linarith

private lemma strictMonoOn_union_Icc_top {f : ℝ → ℝ} {a b c : ℝ}
    (h1 : StrictMonoOn f (Set.Icc a b)) (h2 : StrictMonoOn f (Set.Icc b c)) :
    StrictMonoOn f (Set.Icc a c) := by
  intro x hx y hy hxy
  by_cases hxb : x ≤ b
  · by_cases hyb : y ≤ b
    · exact h1 ⟨hx.1, hxb⟩ ⟨hy.1, hyb⟩ hxy
    · push Not at hyb
      rcases eq_or_lt_of_le hxb with rfl | hlt
      · exact h2 ⟨le_rfl, by linarith [hx.2]⟩ ⟨hyb.le, hy.2⟩ hyb
      · exact (h1 ⟨hx.1, hxb⟩ ⟨by linarith [hx.1], le_rfl⟩ hlt).trans (h2 ⟨le_rfl, by linarith [hy.2]⟩ ⟨hyb.le, hy.2⟩ hyb)
  · push Not at hxb
    exact h2 ⟨hxb.le, by linarith [hx.2]⟩ ⟨by linarith [hxb, hxy], hy.2⟩ hxy

private lemma strictAntiOn_union_Icc_top {f : ℝ → ℝ} {a b c : ℝ}
    (h1 : StrictAntiOn f (Set.Icc a b)) (h2 : StrictAntiOn f (Set.Icc b c)) :
    StrictAntiOn f (Set.Icc a c) := by
  intro x hx y hy hxy
  have := strictMonoOn_union_Icc_top (f := fun t => -f t) (fun u hu v hv huv => by linarith [h1 hu hv huv])
    (fun u hu v hv huv => by linarith [h2 hu hv huv]) hx hy hxy
  linarith

private lemma strictMonoOn_of_hasDerivAt_pos {f g f' : ℝ → ℝ} {a b : ℝ}
    (hfg : ∀ t ∈ Set.Icc a b, f t = g t)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt g (f' t) t)
    (hp : ∀ t ∈ Set.Ioo a b, 0 < f' t) :
    StrictMonoOn f (Set.Icc a b) := by
  have hg : StrictMonoOn g (Set.Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => by rw [interior_Icc] at ht; rw [(hd t ⟨ht.1.le, ht.2.le⟩).deriv]; exact hp t ht)
  intro x hx y hy hxy; rw [hfg x hx, hfg y hy]; exact hg hx hy hxy

private lemma strictAntiOn_of_hasDerivAt_neg {f g f' : ℝ → ℝ} {a b : ℝ}
    (hfg : ∀ t ∈ Set.Icc a b, f t = g t)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt g (f' t) t)
    (hn : ∀ t ∈ Set.Ioo a b, f' t < 0) :
    StrictAntiOn f (Set.Icc a b) := by
  have hg : StrictAntiOn g (Set.Icc a b) :=
    strictAntiOn_of_deriv_neg (convex_Icc a b) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => by rw [interior_Icc] at ht; rw [(hd t ⟨ht.1.le, ht.2.le⟩).deriv]; exact hn t ht)
  intro x hx y hy hxy; rw [hfg x hx, hfg y hy]; exact hg hx hy hxy

private lemma hasDerivAt_div_lamY {u v u' v' : ℝ → ℝ} {t : ℝ}
    (hu : HasDerivAt u (u' t) t) (hv : HasDerivAt v (v' t) t) (hv0 : 0 < 1 + (1 / 4 : ℝ) * v t) :
    HasDerivAt (fun s => u s / (1 + (1 / 4 : ℝ) * v s))
      ((u' t * (1 + (1 / 4 : ℝ) * v t) - (1 / 4 : ℝ) * u t * v' t) / (1 + (1 / 4 : ℝ) * v t) ^ 2) t := by
  have hd : HasDerivAt (fun s => 1 + (1 / 4 : ℝ) * v s) ((1 / 4 : ℝ) * v' t) t := by
    convert (hasDerivAt_const t (1 : ℝ)).add (hv.const_mul (1 / 4 : ℝ)) using 1; ring
  convert hu.div hd hv0.ne' using 1; ring

private lemma preBody_tf_neg_eq (o : Bool) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (capΘ o)) :
    let d := capQ o * (Real.sin (capΘ o) - Real.sin φ)
    let y0 := -capSgnPy o * capQ o * (capCz o - Real.cos φ)
    preBodyMap 0 (reflectY (tfPos 0 o (-1) φ)) =
      mkPt (-capX o) y0 (d - (11 : ℝ) / 25 * y0) := by
  intro d y0
  have ha := top_cap_bounds_a
  have hsn : 0 ≤ d := mul_nonneg (capQ_pos o).le (sub_nonneg.mpr
    (Real.strictMonoOn_sin.monotoneOn ⟨by linarith only [hφ.1, Real.pi_pos], by linarith [hφ.2, capΘ_lt_pi_half o]⟩
      ⟨by linarith [capΘ_pos o, Real.pi_pos], (capΘ_lt_pi_half o).le⟩ hφ.2))
  have hpz0 : paramZ 0 = 0 := by unfold paramZ; simp
  have hz2 : (reflectY (tfPos 0 o (-1) φ)) 2 = d + z2Off := by
    simp [reflectY, tfPos, tfPos1, tauTop, bfPos1, screwPi, hpz0, d]
  have hθ : -min (paramZ 0 + z2Off) (max 0 ((reflectY (tfPos 0 o (-1) φ)) 2)) * cAlpha = -capDelta := by
    rw [hz2, hpz0, zero_add, max_eq_right (by linarith [z2Off_pos]), min_eq_left (by linarith), neg_mul, z2Off_mul_cAlpha]
  have hcs := Real.cos_sq_add_sin_sq capDelta
  have hrot : rotUnwind 0 (reflectY (tfPos 0 o (-1) φ)) = mkPt (-capX o) y0 (d + z2Off) := by
    ext i; fin_cases i
    · change Real.cos (-min (paramZ 0 + z2Off) (max 0 ((reflectY (tfPos 0 o (-1) φ)) 2)) * cAlpha) *
          (reflectY (tfPos 0 o (-1) φ)) 0 -
          Real.sin (-min (paramZ 0 + z2Off) (max 0 ((reflectY (tfPos 0 o (-1) φ)) 2)) * cAlpha) *
          (reflectY (tfPos 0 o (-1) φ)) 1 = -capX o
      rw [hθ, Real.cos_neg, Real.sin_neg]
      simp only [reflectY, tfPos, tfPos1, tauTop, bfPos1, screwPi, hpz0, Matrix.cons_val_zero, Matrix.cons_val_one,
        show ¬((-1 : Int) = 1) by decide, ↓reduceIte]
      rw [show Real.pi * cinvN = capDelta from rfl]
      linear_combination -capX o * hcs
    · change Real.sin (-min (paramZ 0 + z2Off) (max 0 ((reflectY (tfPos 0 o (-1) φ)) 2)) * cAlpha) *
          (reflectY (tfPos 0 o (-1) φ)) 0 +
          Real.cos (-min (paramZ 0 + z2Off) (max 0 ((reflectY (tfPos 0 o (-1) φ)) 2)) * cAlpha) *
          (reflectY (tfPos 0 o (-1) φ)) 1 = y0
      rw [hθ, Real.cos_neg, Real.sin_neg]
      simp only [reflectY, tfPos, tfPos1, tauTop, bfPos1, screwPi, hpz0, Matrix.cons_val_zero, Matrix.cons_val_one,
        show ¬((-1 : Int) = 1) by decide, ↓reduceIte]
      rw [show Real.pi * cinvN = capDelta from rfl]
      dsimp only [y0]; linear_combination (-capSgnPy o * capQ o * (capCz o - Real.cos φ)) * hcs
    · exact hz2
  have hxlt : capX o > 1 := by cases o <;> linarith [taXf_tbd.1, taXt_tbd.1]
  unfold preBodyMap; rw [hrot]
  have hsh : shiftZ2 (mkPt (-capX o) y0 (d + z2Off)) = mkPt (-capX o) y0 d := by
    ext i; fin_cases i <;> [rfl; rfl; skip]
    change (d + z2Off) - min 1 (max 0 (-2 * (-capX o))) * z2Off = d
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring
  rw [hsh]
  ext i; fin_cases i <;> [simp [phiShear]; simp [phiShear]; skip]
  change d + (11 : ℝ) / 25 * min 1 (max (-1) (2 * (-capX o))) * y0 = d - (11 : ℝ) / 25 * y0
  rw [max_eq_left (by linarith), min_eq_right (by norm_num)]; ring

private lemma preBody_tv_neg_eq (o : Bool) {s : ℝ} (hs : 0 ≤ s) :
    preBodyMap 0 (reflectY (tvPos 0 o (-1) s)) =
      mkPt (-capX o) (capY o) (capZ o + s - (11 : ℝ) / 25 * capY o) := by
  have ha := top_cap_bounds_a
  have hpz0 : paramZ 0 = 0 := by unfold paramZ; simp
  have hzc : 0 < capZ o := by cases o <;> linarith [taZf_tbd.1, taZt_tbd.1]
  have hz2 : (reflectY (tvPos 0 o (-1) s)) 2 = capZ o + z2Off + s := by
    simp [reflectY, tvPos, hpz0]
  have hθ : -min (paramZ 0 + z2Off) (max 0 ((reflectY (tvPos 0 o (-1) s)) 2)) * cAlpha = -capDelta := by
    rw [hz2, hpz0, zero_add, max_eq_right (by linarith [z2Off_pos]), min_eq_left (by linarith), neg_mul, z2Off_mul_cAlpha]
  have hcs := Real.cos_sq_add_sin_sq capDelta
  have hrot : rotUnwind 0 (reflectY (tvPos 0 o (-1) s)) = mkPt (-capX o) (capY o) (capZ o + z2Off + s) := by
    ext i; fin_cases i
    · change Real.cos (-min (paramZ 0 + z2Off) (max 0 ((reflectY (tvPos 0 o (-1) s)) 2)) * cAlpha) *
          (reflectY (tvPos 0 o (-1) s)) 0 -
          Real.sin (-min (paramZ 0 + z2Off) (max 0 ((reflectY (tvPos 0 o (-1) s)) 2)) * cAlpha) *
          (reflectY (tvPos 0 o (-1) s)) 1 = -capX o
      rw [hθ, Real.cos_neg, Real.sin_neg]
      simp only [reflectY, tvPos, capX2Top, capY2Top, rotPiDX, rotPiDY, show ¬((-1 : Int) = 1) by decide, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -capX o * hcs
    · change Real.sin (-min (paramZ 0 + z2Off) (max 0 ((reflectY (tvPos 0 o (-1) s)) 2)) * cAlpha) *
          (reflectY (tvPos 0 o (-1) s)) 0 +
          Real.cos (-min (paramZ 0 + z2Off) (max 0 ((reflectY (tvPos 0 o (-1) s)) 2)) * cAlpha) *
          (reflectY (tvPos 0 o (-1) s)) 1 = capY o
      rw [hθ, Real.cos_neg, Real.sin_neg]
      simp only [reflectY, tvPos, capX2Top, capY2Top, rotPiDX, rotPiDY, show ¬((-1 : Int) = 1) by decide, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination capY o * hcs
    · exact hz2
  have hxlt : capX o > 1 := by cases o <;> linarith [taXf_tbd.1, taXt_tbd.1]
  unfold preBodyMap; rw [hrot]
  have hsh : shiftZ2 (mkPt (-capX o) (capY o) (capZ o + z2Off + s)) = mkPt (-capX o) (capY o) (capZ o + s) := by
    ext i; fin_cases i <;> [rfl; rfl; skip]
    change (capZ o + z2Off + s) - min 1 (max 0 (-2 * (-capX o))) * z2Off = capZ o + s
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring
  rw [hsh]
  ext i; fin_cases i <;> [simp [phiShear]; simp [phiShear]; skip]
  change capZ o + s + (11 : ℝ) / 25 * min 1 (max (-1) (2 * (-capX o))) * capY o =
    capZ o + s - (11 : ℝ) / 25 * capY o
  rw [max_eq_left (by linarith), min_eq_right (by norm_num)]; ring

private lemma preBody_tv_pos_eq (o : Bool) {s : ℝ} (hs : 0 ≤ s) :
    let x1 := capX o * Real.cos capDelta - capY o * Real.sin capDelta
    let y1 := -(capX o * Real.sin capDelta + capY o * Real.cos capDelta)
    preBodyMap 0 (reflectY (tvPos 0 o 1 s)) =
      mkPt x1 y1 (capZ o + s + (11 : ℝ) / 25 * y1) := by
  intro x1 y1
  have ha := top_cap_bounds_a; have hb := top_cap_bounds_b
  have hpz0 : paramZ 0 = 0 := by unfold paramZ; simp
  have hzc : z2Off < capZ o := by cases o <;> linarith [taZf_tbd.1, taZt_tbd.1, tbZ2_tbd.2]
  have hz2 : (reflectY (tvPos 0 o 1 s)) 2 = capZ o + s := by simp [reflectY, tvPos, hpz0]
  have hθ : -min (paramZ 0 + z2Off) (max 0 ((reflectY (tvPos 0 o 1 s)) 2)) * cAlpha = -capDelta := by
    rw [hz2, hpz0, zero_add, max_eq_right (by linarith [z2Off_pos]), min_eq_left (by linarith), neg_mul, z2Off_mul_cAlpha]
  have hrot : rotUnwind 0 (reflectY (tvPos 0 o 1 s)) = mkPt x1 y1 (capZ o + s) := by
    ext i; fin_cases i
    · change Real.cos (-min (paramZ 0 + z2Off) (max 0 ((reflectY (tvPos 0 o 1 s)) 2)) * cAlpha) *
          (reflectY (tvPos 0 o 1 s)) 0 -
          Real.sin (-min (paramZ 0 + z2Off) (max 0 ((reflectY (tvPos 0 o 1 s)) 2)) * cAlpha) *
          (reflectY (tvPos 0 o 1 s)) 1 = x1
      rw [hθ, Real.cos_neg, Real.sin_neg]
      simp only [reflectY, tvPos, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp [x1]; ring
    · change Real.sin (-min (paramZ 0 + z2Off) (max 0 ((reflectY (tvPos 0 o 1 s)) 2)) * cAlpha) *
          (reflectY (tvPos 0 o 1 s)) 0 +
          Real.cos (-min (paramZ 0 + z2Off) (max 0 ((reflectY (tvPos 0 o 1 s)) 2)) * cAlpha) *
          (reflectY (tvPos 0 o 1 s)) 1 = y1
      rw [hθ, Real.cos_neg, Real.sin_neg]
      simp only [reflectY, tvPos, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp [y1]; ring
    · exact hz2
  have hx1_gt : (1 : ℝ) < x1 := by
    dsimp [x1]; cases o <;> nlinarith [taXf_tbd.1, taXf_tbd.2, taXt_tbd.1, taXt_tbd.2, taYf_tbd.1, taYf_tbd.2,
      taYt_tbd.1, taYt_tbd.2, tbCosD_tbd.1, tbCosD_tbd.2, tbSinD_tbd.1, tbSinD_tbd.2]
  unfold preBodyMap; rw [hrot]
  have hsh : shiftZ2 (mkPt x1 y1 (capZ o + s)) = mkPt x1 y1 (capZ o + s) := by
    ext i; fin_cases i <;> [rfl; rfl; skip]
    change (capZ o + s) - min 1 (max 0 (-2 * x1)) * z2Off = capZ o + s
    rw [max_eq_left (by linarith), min_eq_right zero_le_one]; ring
  rw [hsh]
  ext i; fin_cases i <;> [simp [phiShear]; simp [phiShear]; skip]
  change capZ o + s + (11 : ℝ) / 25 * min 1 (max (-1) (2 * x1)) * y1 = capZ o + s + (11 : ℝ) / 25 * y1
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring

private lemma tf_pos_y1_sign_false {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (capΘ false)) :
    let d := capQ false * (Real.sin (capΘ false) - Real.sin φ)
    let β := min z2Off d * cAlpha
    let yraw := capQ false * (Real.cos φ - capCz false)
    let y1 := Real.cos β * yraw - Real.sin β * capX false
    (φ < capΘ false → 0 < y1) ∧ (φ = capΘ false → y1 = 0) ∧ 0 ≤ y1 := by
  intro d β yraw y1
  have ha := top_cap_bounds_a; have hb := top_cap_bounds_b; have ht := top_trig_bounds
  have hq : capQ false = 3 := by unfold capQ cQin Qin_num; norm_num
  have hth_eq : Real.cos (capΘ false) = capCz false :=
    Real.cos_arccos (by linarith [capCz_pos false]) (by linarith [capCz_lt_one false])
  have hθ_lt : capΘ false < Real.pi / 2 := capΘ_lt_pi_half false
  have hsn : 0 ≤ d := mul_nonneg (capQ_pos false).le (sub_nonneg.mpr
    (Real.strictMonoOn_sin.monotoneOn ⟨by linarith only [hφ.1, Real.pi_pos], by linarith only [hφ.2, hθ_lt]⟩
      ⟨by linarith only [capΘ_pos false, Real.pi_pos], hθ_lt.le⟩ hφ.2))
  have hβ0 : 0 ≤ β := mul_nonneg (le_min z2Off_pos.le hsn) (by linarith [tbAlp_tbd.1])
  have hβ_le : β ≤ capDelta := by
    dsimp [β]; rw [← z2Off_mul_cAlpha]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith [tbAlp_tbd.1])
  have hβ_le_d : β ≤ d * cAlpha := mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith [tbAlp_tbd.1])
  have hcosβ_ge : Real.cos capDelta ≤ Real.cos β :=
    Real.strictAntiOn_cos.antitoneOn ⟨hβ0, by linarith [tbZ2_tbd.2, hβ_le, capDelta_lt_pi_half]⟩
      ⟨by linarith [hβ0, hβ_le], (capDelta_lt_pi_half).le.trans (by linarith only [Real.pi_pos])⟩ hβ_le
  have hsinβ_le : Real.sin β ≤ Real.sin capDelta :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hβ0, Real.pi_pos], by linarith [hβ_le, capDelta_lt_pi_half]⟩
      ⟨by linarith [hβ0, hβ_le, Real.pi_pos], (capDelta_lt_pi_half).le⟩ hβ_le
  have hsinβ_le_β : Real.sin β ≤ β := Real.sin_le hβ0
  have hpos : φ < capΘ false → 0 < y1 := fun hlt => by
    by_cases h1 : φ ≤ (39 : ℝ) / 100
    · have hcf : Real.cos (39 / 100) ≤ Real.cos φ :=
        Real.strictAntiOn_cos.antitoneOn ⟨hφ.1, by linarith only [hφ.2, hθ_lt, Real.pi_gt_three]⟩
          ⟨by norm_num, by linarith only [Real.pi_gt_three]⟩ h1
      dsimp [y1, yraw]; rw [hq]
      nlinarith only [hcf, tt39_tbd.1, taXf_tbd.1, taXf_tbd.2, taCzf_tbd.2, tbCosD_tbd.1, tbSinD_tbd.2, hcosβ_ge, hsinβ_le]
    · push Not at h1
      have hg_th : (98 : ℝ) / 100 * capCz false + (55 : ℝ) / 100 * Real.sin (capΘ false) < 1079 / 1000 := by
        nlinarith only [taCzf_tbd.2, taSinf_tbd.2]
      have hkey : (98 : ℝ) / 100 * Real.cos φ + (55 : ℝ) / 100 * Real.sin φ >
          (98 : ℝ) / 100 * capCz false + (55 : ℝ) / 100 * Real.sin (capΘ false) := by
        by_cases h2 : φ ≤ (47 : ℝ) / 100
        · have hcf : Real.cos (47 / 100) ≤ Real.cos φ :=
            Real.strictAntiOn_cos.antitoneOn ⟨hφ.1, by linarith only [h2, Real.pi_gt_three]⟩
              ⟨by norm_num, by linarith only [Real.pi_gt_three]⟩ h2
          have hsf : Real.sin (39 / 100) ≤ Real.sin φ :=
            Real.strictMonoOn_sin.monotoneOn ⟨by linarith only [Real.pi_gt_three], by linarith only [Real.pi_gt_three]⟩
              ⟨by linarith only [hφ.1, Real.pi_gt_three], by linarith only [h2, Real.pi_gt_three]⟩ h1.le
          nlinarith only [hcf, hsf, tt39_tbd.2.1, tt47_tbd.1, hg_th]
        · push Not at h2
          by_cases h3 : φ ≤ (55 : ℝ) / 100
          · have hcf : Real.cos (55 / 100) ≤ Real.cos φ :=
              Real.strictAntiOn_cos.antitoneOn ⟨hφ.1, by linarith only [h3, Real.pi_gt_three]⟩
                ⟨by norm_num, by linarith only [Real.pi_gt_three]⟩ h3
            have hsf : Real.sin (47 / 100) ≤ Real.sin φ :=
              Real.strictMonoOn_sin.monotoneOn ⟨by linarith only [Real.pi_gt_three], by linarith only [Real.pi_gt_three]⟩
                ⟨by linarith only [hφ.1, Real.pi_gt_three], by linarith only [h3, Real.pi_gt_three]⟩ h2.le
            nlinarith only [hcf, hsf, tt47_tbd.2, tt55_tbd.1, hg_th]
          · push Not at h3
            let g : ℝ → ℝ := fun t => (98 : ℝ) / 100 * Real.cos t + (55 : ℝ) / 100 * Real.sin t
            have hgd : ∀ t ∈ Set.Icc ((55 : ℝ) / 100) (capΘ false),
                HasDerivAt g (-(98 : ℝ) / 100 * Real.sin t + (55 : ℝ) / 100 * Real.cos t) t := fun t _ => by
              convert ((Real.hasDerivAt_cos t).const_mul ((98 : ℝ) / 100)).add
                ((Real.hasDerivAt_sin t).const_mul ((55 : ℝ) / 100)) using 1; ring
            have hanti : StrictAntiOn g (Set.Icc ((55 : ℝ) / 100) (capΘ false)) :=
              strictAntiOn_of_hasDerivAt_neg (fun _ _ => rfl) hgd fun t htI => by
                have hst : Real.sin (55 / 100) ≤ Real.sin t :=
                  Real.strictMonoOn_sin.monotoneOn ⟨by linarith only [Real.pi_gt_three], by linarith only [Real.pi_gt_three]⟩
                    ⟨by linarith only [htI.1, Real.pi_gt_three], by linarith only [htI.2, hθ_lt]⟩ htI.1.le
                have hct : Real.cos t ≤ Real.cos (55 / 100) :=
                  Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith only [Real.pi_gt_three]⟩
                    ⟨by linarith only [htI.1], by linarith only [htI.2, hθ_lt, Real.pi_gt_three]⟩ htI.1.le
                nlinarith only [hst, hct, tt55_tbd.2.1, tt55_tbd.2.2.1]
            have hgt := hanti ⟨h3.le, hφ.2⟩ ⟨by linarith only [ttTh_tbd.1], le_rfl⟩ hlt
            simpa [g, hth_eq] using hgt
      have hcr : 0 ≤ Real.cos φ - capCz false := by
        rw [← hth_eq]
        exact sub_nonneg.mpr (Real.strictAntiOn_cos.antitoneOn ⟨hφ.1, by linarith only [hφ.2, hθ_lt, Real.pi_pos]⟩
          ⟨(capΘ_pos false).le, by linarith only [hθ_lt, Real.pi_pos]⟩ hφ.2)
      have hsr : 0 < Real.sin (capΘ false) - Real.sin φ :=
        sub_pos.mpr (Real.strictMonoOn_sin ⟨by linarith only [hφ.1, Real.pi_pos], by linarith only [hφ.2, hθ_lt]⟩
          ⟨by linarith only [capΘ_pos false, Real.pi_pos], hθ_lt.le⟩ hlt)
      dsimp [y1, yraw, d]; dsimp [d] at hβ_le_d; rw [hq] at hβ_le_d ⊢
      have hcx : cAlpha * capX false < (55 : ℝ) / 100 := by nlinarith only [taXf_tbd.1, taXf_tbd.2, tbAlp_tbd.1, tbAlp_tbd.2]
      have h1_ge : (98 : ℝ) / 100 * (3 * (Real.cos φ - capCz false)) ≤ Real.cos β * (3 * (Real.cos φ - capCz false)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hcosβ_ge, tbCosD_tbd.1]) (by linarith only [hcr])
      have h2_le : Real.sin β * capX false ≤ 3 * (cAlpha * capX false) * (Real.sin (capΘ false) - Real.sin φ) := by
        have hsb : Real.sin β ≤ 3 * (Real.sin (capΘ false) - Real.sin φ) * cAlpha := hsinβ_le_β.trans hβ_le_d
        nlinarith only [hsb, taXf_tbd.1]
      have h2_lt : 3 * (cAlpha * capX false) * (Real.sin (capΘ false) - Real.sin φ) <
          3 * ((55 : ℝ) / 100) * (Real.sin (capΘ false) - Real.sin φ) := by nlinarith only [hcx, hsr]
      linarith only [h1_ge, h2_le, h2_lt, hkey]
  have heq0 : φ = capΘ false → y1 = 0 := fun heq => by
    subst heq; dsimp [y1, yraw, β, d]; rw [sub_self, mul_zero, min_eq_right z2Off_pos.le, zero_mul, hth_eq, sub_self, mul_zero, Real.sin_zero]; ring
  refine ⟨hpos, heq0, ?_⟩
  rcases eq_or_lt_of_le hφ.2 with rfl | hlt
  · rw [heq0 rfl]
  · exact (hpos hlt).le

private lemma preBody_tf_pos_eq (o : Bool) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (capΘ o)) :
    let d := capQ o * (Real.sin (capΘ o) - Real.sin φ)
    let β := min z2Off d * cAlpha
    let yt := capSgnPy o * capQ o * (Real.cos φ - capCz o)
    let x1 := capX o * Real.cos β - yt * Real.sin β
    let y1 := -(capX o * Real.sin β + yt * Real.cos β)
    preBodyMap 0 (reflectY (tfPos 0 o 1 φ)) = mkPt x1 y1 (d + (11 : ℝ) / 25 * y1) ∧
    capX false ≤ x1 ∧ x1 ≤ capX true ∧
    (o = true → (φ < capΘ true → y1 < 0) ∧ (φ = capΘ true → y1 = 0) ∧ -6 < y1 ∧ y1 ≤ 0) ∧
    (o = false → (φ < capΘ false → 0 < y1) ∧ (φ = capΘ false → y1 = 0) ∧ 0 ≤ y1 ∧ y1 < 1) := by
  intro d β yt x1 y1
  have ha := top_cap_bounds_a; have hb := top_cap_bounds_b
  have hθ_lt : capΘ o < Real.pi / 2 := capΘ_lt_pi_half o
  have hth_eq : Real.cos (capΘ o) = capCz o :=
    Real.cos_arccos (by linarith [capCz_pos o]) (by linarith [capCz_lt_one o])
  have hsn : 0 ≤ d := mul_nonneg (capQ_pos o).le (sub_nonneg.mpr
    (Real.strictMonoOn_sin.monotoneOn ⟨by linarith only [hφ.1, Real.pi_pos], by linarith only [hφ.2, hθ_lt]⟩
      ⟨by linarith [capΘ_pos o, Real.pi_pos], hθ_lt.le⟩ hφ.2))
  have hcr : 0 ≤ Real.cos φ - capCz o := by
    rw [← hth_eq]
    exact sub_nonneg.mpr (Real.strictAntiOn_cos.antitoneOn ⟨hφ.1, by linarith [hφ.2, hθ_lt, Real.pi_pos]⟩
      ⟨(capΘ_pos o).le, by linarith [hθ_lt, Real.pi_pos]⟩ hφ.2)
  have hβ0 : 0 ≤ β := mul_nonneg (le_min z2Off_pos.le hsn) (by linarith [tbAlp_tbd.1])
  have hβ_le : β ≤ capDelta := by
    dsimp [β]; rw [← z2Off_mul_cAlpha]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith [tbAlp_tbd.1])
  have hcosβ_ge : Real.cos capDelta ≤ Real.cos β :=
    Real.strictAntiOn_cos.antitoneOn ⟨hβ0, by linarith [hβ_le, capDelta_lt_pi_half]⟩
      ⟨by linarith [hβ0, hβ_le], (capDelta_lt_pi_half).le.trans (by linarith only [Real.pi_pos])⟩ hβ_le
  have hsinβ_nn : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ0 (by linarith [hβ_le, capDelta_lt_pi_half, Real.pi_pos])
  have hsinβ_le : Real.sin β ≤ Real.sin capDelta :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hβ0, Real.pi_pos], by linarith [hβ_le, capDelta_lt_pi_half]⟩
      ⟨by linarith [hβ0, hβ_le, Real.pi_pos], (capDelta_lt_pi_half).le⟩ hβ_le
  have hpz0 : paramZ 0 = 0 := by unfold paramZ; simp
  have hz2 : (reflectY (tfPos 0 o 1 φ)) 2 = d := by
    simp [reflectY, tfPos, tfPos1, tauTop, bfPos1, hpz0, d]
  have hθ : -min (paramZ 0 + z2Off) (max 0 ((reflectY (tfPos 0 o 1 φ)) 2)) * cAlpha = -β := by
    rw [hz2, hpz0, zero_add, max_eq_right hsn]; dsimp [β]; ring
  have hrot : rotUnwind 0 (reflectY (tfPos 0 o 1 φ)) = mkPt x1 y1 d := by
    ext i; fin_cases i
    · change Real.cos (-min (paramZ 0 + z2Off) (max 0 ((reflectY (tfPos 0 o 1 φ)) 2)) * cAlpha) *
          (reflectY (tfPos 0 o 1 φ)) 0 -
          Real.sin (-min (paramZ 0 + z2Off) (max 0 ((reflectY (tfPos 0 o 1 φ)) 2)) * cAlpha) *
          (reflectY (tfPos 0 o 1 φ)) 1 = x1
      rw [hθ, Real.cos_neg, Real.sin_neg]
      simp only [reflectY, tfPos, tfPos1, tauTop, bfPos1, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp [x1, yt]; ring
    · change Real.sin (-min (paramZ 0 + z2Off) (max 0 ((reflectY (tfPos 0 o 1 φ)) 2)) * cAlpha) *
          (reflectY (tfPos 0 o 1 φ)) 0 +
          Real.cos (-min (paramZ 0 + z2Off) (max 0 ((reflectY (tfPos 0 o 1 φ)) 2)) * cAlpha) *
          (reflectY (tfPos 0 o 1 φ)) 1 = y1
      rw [hθ, Real.cos_neg, Real.sin_neg]
      simp only [reflectY, tfPos, tfPos1, tauTop, bfPos1, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp [y1, yt]; ring
    · exact hz2
  have hx1_band : capX false ≤ x1 ∧ x1 ≤ capX true := by
    cases o
    · have hyf := tf_pos_y1_sign_false hφ
      have hy1_eq : y1 = Real.cos β * (capQ false * (Real.cos φ - capCz false)) - Real.sin β * capX false := by
        dsimp [y1, yt, capSgnPy]; ring
      have hy1_nn : 0 ≤ y1 := hy1_eq ▸ hyf.2.2
      have hcosβ_pos : 0 < Real.cos β := by linarith [tbCosD_tbd.1, hcosβ_ge]
      have hlo : capX false ≤ x1 := by
        have hmul : 0 ≤ Real.cos β * (x1 - capX false) := by
          have h1 : Real.cos β * (x1 - capX false) =
              y1 * Real.sin β + capX false * (1 - Real.cos β) := by
            have hcs := Real.cos_sq_add_sin_sq β
            dsimp [x1, y1, yt, capSgnPy]; linear_combination capX false * hcs
          rw [h1]
          have hc1 : Real.cos β ≤ 1 := Real.cos_le_one β
          nlinarith only [taXf_tbd.1, hy1_nn, hsinβ_nn, hc1]
        nlinarith only [hcosβ_pos, hmul]
      have hhi : x1 ≤ capX true := by
        have hq : capQ false = 3 := by unfold capQ cQin Qin_num; norm_num
        dsimp [x1, yt, capSgnPy]; rw [hq]
        nlinarith only [Real.cos_le_one β, Real.cos_le_one φ, taXf_tbd.1, taXf_tbd.2, taXt_tbd.1, taCzf_tbd.1, hcr, hsinβ_nn, hsinβ_le, tbSinD_tbd.2]
      exact ⟨hlo, hhi⟩
    · have hq : capQ true = 15 := by unfold capQ cQout Qout_num Qout_den; norm_num
      have hyt_le : yt ≤ 473 / 100 := by
        dsimp [yt, capSgnPy]; rw [hq]; nlinarith only [Real.cos_le_one φ, taCzt_tbd.1]
      have hyt_nn : 0 ≤ yt := by dsimp [yt, capSgnPy]; rw [hq]; nlinarith only [hcr]
      have hlo : capX false ≤ x1 := by
        dsimp [x1]; nlinarith only [taXf_tbd.2, taXt_tbd.1, tbCosD_tbd.1, tbSinD_tbd.2, hcosβ_ge, hsinβ_le, hyt_nn, hyt_le, hsinβ_nn]
      have hhi : x1 ≤ capX true := by
        dsimp [x1]; nlinarith only [Real.cos_le_one β, taXt_tbd.1, hyt_nn, hsinβ_nn]
      exact ⟨hlo, hhi⟩
  have hx_gt : (1 : ℝ) < x1 := by linarith [hx1_band.1, taXf_tbd.1]
  have hpre : preBodyMap 0 (reflectY (tfPos 0 o 1 φ)) = mkPt x1 y1 (d + (11 : ℝ) / 25 * y1) := by
    unfold preBodyMap; rw [hrot]
    have hsh : shiftZ2 (mkPt x1 y1 d) = mkPt x1 y1 d := by
      ext i; fin_cases i <;> [rfl; rfl; skip]
      change d - min 1 (max 0 (-2 * x1)) * z2Off = d
      rw [max_eq_left (by linarith), min_eq_right zero_le_one]; ring
    rw [hsh]
    ext i; fin_cases i <;> [simp [phiShear]; simp [phiShear]; skip]
    change d + (11 : ℝ) / 25 * min 1 (max (-1) (2 * x1)) * y1 = d + (11 : ℝ) / 25 * y1
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring
  refine ⟨hpre, hx1_band.1, hx1_band.2, ?_, ?_⟩
  · rintro rfl
    have hq : capQ true = 15 := by unfold capQ cQout Qout_num Qout_den; norm_num
    have hyt_le : yt ≤ 473 / 100 := by dsimp [yt, capSgnPy]; rw [hq]; nlinarith only [Real.cos_le_one φ, taCzt_tbd.1]
    have hyt_nn : 0 ≤ yt := by dsimp [yt, capSgnPy]; rw [hq]; nlinarith only [hcr]
    have hcosβ_pos : 0 < Real.cos β := by linarith [tbCosD_tbd.1, hcosβ_ge]
    refine ⟨fun hlt => ?_, fun heq => ?_, ?_, ?_⟩
    · have hyt_pos : 0 < yt := by
        dsimp [yt, capSgnPy]; rw [hq]
        have hltc : capCz true < Real.cos φ := by
          rw [← hth_eq]; exact Real.strictAntiOn_cos ⟨hφ.1, by linarith [hφ.2, hθ_lt, Real.pi_pos]⟩ ⟨(capΘ_pos true).le, by linarith [hθ_lt, Real.pi_pos]⟩ hlt
        nlinarith only [hltc]
      dsimp [y1]; nlinarith only [hyt_pos, hcosβ_pos, hsinβ_nn, taXt_tbd.1]
    · subst heq; dsimp [y1, yt, β, d]; rw [sub_self, mul_zero, min_eq_right z2Off_pos.le, zero_mul, hth_eq, sub_self, mul_zero, Real.sin_zero]; ring
    · dsimp [y1]; nlinarith only [Real.cos_le_one β, taXt_tbd.2, hyt_le, hyt_nn, hsinβ_nn, hsinβ_le, tbSinD_tbd.2, hcosβ_pos]
    · dsimp [y1]; nlinarith only [taXt_tbd.1, hyt_nn, hsinβ_nn, hcosβ_pos]
  · rintro rfl
    have hyf := tf_pos_y1_sign_false hφ
    have hy1_eq : y1 = Real.cos β * (capQ false * (Real.cos φ - capCz false)) - Real.sin β * capX false := by
      dsimp [y1, yt, capSgnPy]; ring
    rw [hy1_eq]
    refine ⟨hyf.1, hyf.2.1, hyf.2.2, ?_⟩
    have hq : capQ false = 3 := by unfold capQ cQin Qin_num; norm_num
    rw [hq]; nlinarith only [Real.cos_le_one β, Real.cos_le_one φ, taXf_tbd.1, taCzf_tbd.1, hcr, hsinβ_nn, hcosβ_ge, tbCosD_tbd.1]

private lemma strictMonoOn_tf_pos_true :
    StrictMonoOn (fun φ => shrinkTopMap (step6TopMap (tfPos 0 true 1 φ)) 0) (Set.Icc 0 (capΘ true)) := by
  have ha := top_cap_bounds_a; have hb := top_cap_bounds_b; have hcr := cRad_bounds_top
  have hq : capQ true = 15 := by unfold capQ cQout Qout_num Qout_den; norm_num
  have hθ_lt : capΘ true < Real.pi / 2 := capΘ_lt_pi_half true
  have hcut_val : Real.sin (capΘ true) - z2Off / 15 ∈ Set.Icc (0 : ℝ) (Real.sin (capΘ true)) :=
    ⟨by linarith [taSint_tbd.1, tbZ2_tbd.2], by linarith [z2Off_pos]⟩
  set φc := Real.arcsin (Real.sin (capΘ true) - z2Off / 15)
  have hsin_c : Real.sin φc = Real.sin (capΘ true) - z2Off / 15 :=
    Real.sin_arcsin (by linarith [hcut_val.1]) (hcut_val.2.trans (Real.sin_le_one _))
  have hφc_mem : φc ∈ Set.Icc 0 (capΘ true) := ⟨Real.arcsin_nonneg.mpr hcut_val.1,
    (Real.arcsin_sin (by linarith only [capΘ_pos true, Real.pi_pos]) hθ_lt.le) ▸ Real.arcsin_le_arcsin hcut_val.2⟩
  let d : ℝ → ℝ := fun φ => 15 * (Real.sin (capΘ true) - Real.sin φ)
  let yt : ℝ → ℝ := fun φ => 15 * (Real.cos φ - capCz true)
  let βf : ℝ → ℝ := fun φ => min z2Off (d φ) * cAlpha
  let x1 : ℝ → ℝ := fun φ => capX true * Real.cos (βf φ) - yt φ * Real.sin (βf φ)
  let y1 : ℝ → ℝ := fun φ => -(capX true * Real.sin (βf φ) + yt φ * Real.cos (βf φ))
  let z3 : ℝ → ℝ := fun φ => d φ + (11 : ℝ) / 25 * y1 φ
  have heval : ∀ φ ∈ Set.Icc 0 (capΘ true),
      shrinkTopMap (step6TopMap (tfPos 0 true 1 φ)) 0 =
        phiX (x1 φ) / (1 + (1 / 4 : ℝ) * z3 φ) ∧ 0 ≤ z3 φ ∧ 0 < phiX (x1 φ) := fun φ hφ => by
    have hpre := preBody_tf_pos_eq true hφ
    have hq_eq : preBodyMap 0 (reflectY (tfPos 0 true 1 φ)) = mkPt (x1 φ) (y1 φ) (z3 φ) := by
      simpa [d, yt, βf, x1, y1, z3, hq, capSgnPy] using hpre.1
    have hz0 : 0 ≤ z3 φ := by
      have hz := (capsPre_z_bounds 0).1 (tfPos 0 true 1 φ) (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨φ, hφ, rfl⟩)))))
      rw [show paramZ 0 = 0 by unfold paramZ; simp, hq_eq] at hz; exact hz
    have hpx : 0 < phiX (x1 φ) := by
      have hx1 : capX false ≤ x1 φ := by simpa [d, yt, βf, x1, hq, capSgnPy] using hpre.2.1
      have := strictMono_phiX.monotone hx1; rw [phiX_capX_false] at this; linarith
    refine ⟨?_, hz0, hpx⟩
    simp only [shrinkTopMap, step6TopMap, hq_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [lamY_ge_one (by linarith), show z3 φ + 1 - 1 = z3 φ by ring]; ring
  have hpiece : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ capΘ true →
      MonotoneOn x1 (Set.Icc a b) → StrictAntiOn z3 (Set.Icc a b) →
      StrictMonoOn (fun φ => shrinkTopMap (step6TopMap (tfPos 0 true 1 φ)) 0) (Set.Icc a b) :=
    fun a b ha0 _ hb1 hxM hzA u hu v hv huv => by
      have huE := heval u ⟨ha0.trans hu.1, hu.2.trans hb1⟩
      have hvE := heval v ⟨ha0.trans hv.1, hv.2.trans hb1⟩
      dsimp only; rw [huE.1, hvE.1]
      have h1 : phiX (x1 u) ≤ phiX (x1 v) := strictMono_phiX.monotone (hxM hu hv huv.le)
      have h2 : 1 + (1 / 4 : ℝ) * z3 v < 1 + (1 / 4 : ℝ) * z3 u := by linarith [hzA hu hv huv]
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right h1 (by linarith [huE.2.1]))
        (div_lt_div_of_pos_left hvE.2.2 (by linarith [hvE.2.1]) h2)
  have hcos_ge : ∀ φ ∈ Set.Icc 0 (capΘ true), capCz true ≤ Real.cos φ := fun φ hφ => by
    have hth_eq : Real.cos (capΘ true) = capCz true :=
      Real.cos_arccos (by linarith [capCz_pos true]) (by linarith [capCz_lt_one true])
    rw [← hth_eq]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hφ.1, by linarith [hφ.2, hθ_lt, Real.pi_pos]⟩ ⟨(capΘ_pos true).le, by linarith [hθ_lt, Real.pi_pos]⟩ hφ.2
  have hsin_le : ∀ φ ∈ Set.Icc 0 (capΘ true), 0 ≤ Real.sin φ ∧ Real.sin φ ≤ Real.sin (capΘ true) := fun φ hφ =>
    ⟨Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, Real.pi_pos]),
     Real.strictMonoOn_sin.monotoneOn ⟨by linarith only [hφ.1, Real.pi_pos], by linarith only [hφ.2, hθ_lt]⟩
       ⟨by linarith only [capΘ_pos true, Real.pi_pos], hθ_lt.le⟩ hφ.2⟩
  -- Left subinterval [0, φc]: βf = capDelta constant
  have hL : StrictMonoOn (fun φ => shrinkTopMap (step6TopMap (tfPos 0 true 1 φ)) 0) (Set.Icc 0 φc) := by
    have hβ_eq : ∀ φ ∈ Set.Icc 0 φc, βf φ = capDelta := fun φ hφ => by
      have hle : Real.sin φ ≤ Real.sin φc :=
        Real.strictMonoOn_sin.monotoneOn ⟨by linarith only [hφ.1, Real.pi_pos], by linarith [hφ.2, hφc_mem.2]⟩
          ⟨by linarith [hφc_mem.1, Real.pi_pos], by linarith [hφc_mem.2]⟩ hφ.2
      have hd_ge : z2Off ≤ d φ := by dsimp [d]; rw [hsin_c] at hle; linarith
      dsimp [βf]; rw [min_eq_left hd_ge, z2Off_mul_cAlpha]
    let x1L : ℝ → ℝ := fun φ => capX true * Real.cos capDelta - yt φ * Real.sin capDelta
    let z3L : ℝ → ℝ := fun φ => d φ - (11 : ℝ) / 25 * (capX true * Real.sin capDelta + yt φ * Real.cos capDelta)
    have hxM : MonotoneOn x1 (Set.Icc 0 φc) := by
      have hdx : ∀ φ ∈ Set.Icc 0 φc, HasDerivAt x1L (15 * Real.sin φ * Real.sin capDelta) φ := fun φ _ => by
        have hytd : HasDerivAt yt (-15 * Real.sin φ) φ := by
          convert ((Real.hasDerivAt_cos φ).sub (hasDerivAt_const φ (capCz true))).const_mul 15 using 1; ring
        convert (hasDerivAt_const φ _).sub (hytd.mul_const (Real.sin capDelta)) using 1; ring
      have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 φc)
        (fun t ht => (hdx t ht).continuousAt.continuousWithinAt)
        (fun t ht => by rw [interior_Icc] at ht; exact (hdx t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht; rw [(hdx t ⟨ht.1.le, ht.2.le⟩).deriv]
          exact mul_nonneg (mul_nonneg (by norm_num) (hsin_le t ⟨ht.1.le, ht.2.le.trans hφc_mem.2⟩).1) (by linarith [tbSinD_tbd.1]))
      intro u hu v hv huv; dsimp [x1]; rw [hβ_eq u hu, hβ_eq v hv]; exact hm hu hv huv
    have hzA : StrictAntiOn z3 (Set.Icc 0 φc) := by
      have hdz : ∀ φ ∈ Set.Icc 0 φc, HasDerivAt z3L (-15 * Real.cos φ + (11 : ℝ) / 25 * (15 * Real.sin φ * Real.cos capDelta)) φ := fun φ _ => by
        have hdd : HasDerivAt d (-15 * Real.cos φ) φ := by
          convert ((hasDerivAt_const φ _).sub (Real.hasDerivAt_sin φ)).const_mul 15 using 1; ring
        have hytd : HasDerivAt yt (-15 * Real.sin φ) φ := by
          convert ((Real.hasDerivAt_cos φ).sub (hasDerivAt_const φ (capCz true))).const_mul 15 using 1; ring
        convert hdd.sub (((hasDerivAt_const φ _).add (hytd.mul_const (Real.cos capDelta))).const_mul ((11 : ℝ) / 25)) using 1; ring
      exact strictAntiOn_of_hasDerivAt_neg (fun φ hφ => by dsimp [z3, z3L, y1]; rw [hβ_eq φ hφ]; ring) hdz fun φ hφ => by
        have hcm := hcos_ge φ ⟨hφ.1.le, hφ.2.le.trans hφc_mem.2⟩
        have hsm := hsin_le φ ⟨hφ.1.le, hφ.2.le.trans hφc_mem.2⟩
        nlinarith only [hcm, hsm, taCzt_tbd.1, taSint_tbd.2, tbCosD_tbd.2]
    exact hpiece 0 φc le_rfl hφc_mem.1 hφc_mem.2 hxM hzA
  -- Right subinterval [φc, capΘ true]: βf = d * cAlpha
  have hR : StrictMonoOn (fun φ => shrinkTopMap (step6TopMap (tfPos 0 true 1 φ)) 0) (Set.Icc φc (capΘ true)) := by
    have hβ_eq : ∀ φ ∈ Set.Icc φc (capΘ true), βf φ = d φ * cAlpha := fun φ hφ => by
      have hge : Real.sin φc ≤ Real.sin φ :=
        Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hφc_mem.1, Real.pi_pos], by linarith [hφc_mem.2]⟩
          ⟨by linarith [hφc_mem.1, hφ.1, Real.pi_pos], by linarith only [hφ.2, hθ_lt]⟩ hφ.1
      have hd_le : d φ ≤ z2Off := by dsimp [d]; rw [hsin_c] at hge; linarith
      dsimp [βf]; rw [min_eq_right hd_le]
    let βR : ℝ → ℝ := fun φ => d φ * cAlpha
    let x1R : ℝ → ℝ := fun φ => capX true * Real.cos (βR φ) - yt φ * Real.sin (βR φ)
    let y1R : ℝ → ℝ := fun φ => -(capX true * Real.sin (βR φ) + yt φ * Real.cos (βR φ))
    let z3R : ℝ → ℝ := fun φ => d φ + (11 : ℝ) / 25 * y1R φ
    have hdβ : ∀ φ, HasDerivAt βR (-15 * cAlpha * Real.cos φ) φ := fun φ => by
      have hdd : HasDerivAt d (-15 * Real.cos φ) φ := by
        convert ((hasDerivAt_const φ _).sub (Real.hasDerivAt_sin φ)).const_mul 15 using 1; ring
      convert hdd.mul_const cAlpha using 1; ring
    have hdyt : ∀ φ, HasDerivAt yt (-15 * Real.sin φ) φ := fun φ => by
      convert ((Real.hasDerivAt_cos φ).sub (hasDerivAt_const φ (capCz true))).const_mul 15 using 1; ring
    have hdx : ∀ φ, HasDerivAt x1R
        (15 * cAlpha * Real.cos φ * (capX true * Real.sin (βR φ) + yt φ * Real.cos (βR φ)) +
          15 * Real.sin φ * Real.sin (βR φ)) φ := fun φ => by
      have h1 := ((Real.hasDerivAt_cos (βR φ)).comp φ (hdβ φ)).const_mul (capX true)
      have h2 := (hdyt φ).mul ((Real.hasDerivAt_sin (βR φ)).comp φ (hdβ φ))
      have hcomb : HasDerivAt x1R _ φ := h1.sub h2
      convert hcomb using 1; dsimp only [Function.comp_apply]; ring
    have hdy : ∀ φ, HasDerivAt y1R
        (15 * cAlpha * Real.cos φ * x1R φ + 15 * Real.sin φ * Real.cos (βR φ)) φ := fun φ => by
      have h1 := ((Real.hasDerivAt_sin (βR φ)).comp φ (hdβ φ)).const_mul (capX true)
      have h2 := (hdyt φ).mul ((Real.hasDerivAt_cos (βR φ)).comp φ (hdβ φ))
      have hcomb : HasDerivAt y1R _ φ := (h1.add h2).neg
      convert hcomb using 1; dsimp only [x1R, Function.comp_apply]; ring
    have hxM : MonotoneOn x1 (Set.Icc φc (capΘ true)) := by
      have hm := monotoneOn_of_deriv_nonneg (convex_Icc φc (capΘ true))
        (fun t _ => (hdx t).continuousAt.continuousWithinAt)
        (fun t _ => (hdx t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht; rw [(hdx t).deriv]
          have htI : t ∈ Set.Icc 0 (capΘ true) := ⟨hφc_mem.1.trans ht.1.le, ht.2.le⟩
          have hpre := preBody_tf_pos_eq true htI
          have hy1_np : y1R t ≤ 0 := by
            have := hpre.2.2.2.1 rfl |>.2.2.2
            simpa [d, yt, βf, y1, y1R, βR, hβ_eq t ⟨ht.1.le, ht.2.le⟩, hq, capSgnPy] using this
          have hβ0 : 0 ≤ βR t := mul_nonneg (by dsimp [d]; nlinarith only [(hsin_le t htI).2]) (by linarith only [tbAlp_tbd.1])
          have hβ_le : βR t ≤ capDelta := by
            have hbeq : βf t = βR t := hβ_eq t ⟨ht.1.le, ht.2.le⟩
            rw [← hbeq]; dsimp [βf]; rw [← z2Off_mul_cAlpha]
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith [tbAlp_tbd.1])
          have hsinβ : 0 ≤ Real.sin (βR t) := Real.sin_nonneg_of_nonneg_of_le_pi hβ0 (by linarith [hβ_le, capDelta_lt_pi_half, Real.pi_pos])
          have hsum_nn : 0 ≤ capX true * Real.sin (βR t) + yt t * Real.cos (βR t) := by dsimp [y1R] at hy1_np; linarith
          have h1 : 0 ≤ 15 * cAlpha * Real.cos t := by nlinarith only [hcos_ge t htI, taCzt_tbd.1, tbAlp_tbd.1]
          nlinarith only [h1, hsum_nn, (hsin_le t htI).1, hsinβ])
      intro u hu v hv huv; dsimp [x1]; rw [hβ_eq u hu, hβ_eq v hv]; exact hm hu hv huv
    have hzA : StrictAntiOn z3 (Set.Icc φc (capΘ true)) := by
      have hdz : ∀ φ, HasDerivAt z3R (-15 * Real.cos φ + (11 : ℝ) / 25 * (15 * cAlpha * Real.cos φ * x1R φ + 15 * Real.sin φ * Real.cos (βR φ))) φ := fun φ => by
        have hdd : HasDerivAt d (-15 * Real.cos φ) φ := by
          convert ((hasDerivAt_const φ _).sub (Real.hasDerivAt_sin φ)).const_mul 15 using 1; ring
        exact hdd.add ((hdy φ).const_mul ((11 : ℝ) / 25))
      exact strictAntiOn_of_hasDerivAt_neg (fun φ hφ => by dsimp [z3, z3R, y1, y1R]; rw [hβ_eq φ hφ]) (fun φ _ => hdz φ) fun φ hφ => by
        have hφI : φ ∈ Set.Icc 0 (capΘ true) := ⟨hφc_mem.1.trans hφ.1.le, hφ.2.le⟩
        have hpre := preBody_tf_pos_eq true hφI
        have hx_le : x1R φ ≤ capX true := by simpa [d, yt, βf, x1, x1R, βR, hβ_eq φ ⟨hφ.1.le, hφ.2.le⟩, hq, capSgnPy] using hpre.2.2.1
        have hcm := hcos_ge φ hφI; have hsm := hsin_le φ hφI
        have hc1 : Real.cos (βR φ) ≤ 1 := Real.cos_le_one _
        have hca_x : cAlpha * x1R φ < 1 := by nlinarith only [hx_le, taXt_tbd.2, tbAlp_tbd.1, tbAlp_tbd.2]
        have hcp : 0 ≤ Real.cos φ := by linarith only [hcm, taCzt_tbd.1]
        have ht1 : 15 * cAlpha * Real.cos φ * x1R φ ≤ 15 * Real.cos φ := by nlinarith only [hca_x, hcp]
        nlinarith only [ht1, hcm, hsm.1, hsm.2, hc1, taCzt_tbd.1, taSint_tbd.2]
    exact hpiece φc (capΘ true) hφc_mem.1 hφc_mem.2 le_rfl hxM hzA
  exact strictMonoOn_union_Icc_top hL hR

private lemma strictMonoOn_tf_pos_false :
    StrictMonoOn (fun φ => shrinkTopMap (step6TopMap (tfPos 0 false 1 φ)) 0) (Set.Icc 0 (capΘ false)) := by
  have ha := top_cap_bounds_a; have hb := top_cap_bounds_b; have ht := top_trig_bounds; have hcr := cRad_bounds_top
  have hq : capQ false = 3 := by unfold capQ cQin Qin_num; norm_num
  have hθ_lt : capΘ false < Real.pi / 2 := capΘ_lt_pi_half false
  have hcut_val : Real.sin (capΘ false) - z2Off / 3 ∈ Set.Icc (0 : ℝ) (Real.sin (capΘ false)) :=
    ⟨by linarith only [taSinf_tbd.1, tbZ2_tbd.2], by linarith only [z2Off_pos]⟩
  set φc := Real.arcsin (Real.sin (capΘ false) - z2Off / 3)
  have hsin_c : Real.sin φc = Real.sin (capΘ false) - z2Off / 3 :=
    Real.sin_arcsin (by linarith only [hcut_val.1]) (hcut_val.2.trans (Real.sin_le_one _))
  have hφc_mem : φc ∈ Set.Icc 0 (capΘ false) := ⟨Real.arcsin_nonneg.mpr hcut_val.1,
    (Real.arcsin_sin (by linarith only [capΘ_pos false, Real.pi_pos]) hθ_lt.le) ▸ Real.arcsin_le_arcsin hcut_val.2⟩
  have hφc_lt_55 : φc < (55 : ℝ) / 100 := by
    by_contra hge; push Not at hge
    have h1 := Real.strictMonoOn_sin.monotoneOn ⟨by linarith only [Real.pi_gt_three], by linarith only [Real.pi_gt_three]⟩
      ⟨by linarith only [hφc_mem.1, Real.pi_gt_three], by linarith only [hφc_mem.2, hθ_lt, Real.pi_gt_three]⟩ hge
    rw [hsin_c] at h1; linarith only [h1, tt55_tbd.2.2.1, taSinf_tbd.2, tbZ2_tbd.1]
  let d : ℝ → ℝ := fun φ => 3 * (Real.sin (capΘ false) - Real.sin φ)
  let yr : ℝ → ℝ := fun φ => 3 * (Real.cos φ - capCz false)
  let βf : ℝ → ℝ := fun φ => min z2Off (d φ) * cAlpha
  let x1 : ℝ → ℝ := fun φ => capX false * Real.cos (βf φ) + yr φ * Real.sin (βf φ)
  let y1 : ℝ → ℝ := fun φ => yr φ * Real.cos (βf φ) - capX false * Real.sin (βf φ)
  let z3 : ℝ → ℝ := fun φ => d φ + (11 : ℝ) / 25 * y1 φ
  have hcos_ge : ∀ φ ∈ Set.Icc 0 (capΘ false), capCz false ≤ Real.cos φ := fun φ hφ => by
    have hth_eq : Real.cos (capΘ false) = capCz false :=
      Real.cos_arccos (by linarith only [capCz_pos false]) (by linarith only [capCz_lt_one false])
    rw [← hth_eq]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hφ.1, by linarith only [hφ.2, hθ_lt, Real.pi_pos]⟩ ⟨(capΘ_pos false).le, by linarith only [hθ_lt, Real.pi_pos]⟩ hφ.2
  have hsin_le : ∀ φ ∈ Set.Icc 0 (capΘ false), 0 ≤ Real.sin φ ∧ Real.sin φ ≤ Real.sin (capΘ false) := fun φ hφ =>
    ⟨Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith only [hφ.2, hθ_lt, Real.pi_pos]),
     Real.strictMonoOn_sin.monotoneOn ⟨by linarith only [hφ.1, Real.pi_pos], by linarith only [hφ.2, hθ_lt]⟩
       ⟨by linarith only [capΘ_pos false, Real.pi_pos], hθ_lt.le⟩ hφ.2⟩
  have heval : ∀ φ ∈ Set.Icc 0 (capΘ false),
      shrinkTopMap (step6TopMap (tfPos 0 false 1 φ)) 0 =
        (2 + (x1 φ - cMid) / cRad) / (1 + (1 / 4 : ℝ) * z3 φ) ∧
        1 ≤ 2 + (x1 φ - cMid) / cRad ∧ 0 ≤ z3 φ ∧ 0 ≤ y1 φ ∧ y1 φ < 1 ∧ x1 φ ≤ capX true := fun φ hφ => by
    have hpre := preBody_tf_pos_eq false hφ
    have hq_eq : preBodyMap 0 (reflectY (tfPos 0 false 1 φ)) = mkPt (x1 φ) (y1 φ) (z3 φ) := by
      have h1 := hpre.1
      convert h1 using 2 <;> (dsimp [d, yr, βf, x1, y1, z3, capSgnPy]; rw [hq]; ring)
    have hx_lo : capX false ≤ x1 φ := by convert hpre.2.1 using 1; dsimp [d, yr, βf, x1, capSgnPy]; rw [hq]; ring
    have hx_hi : x1 φ ≤ capX true := by convert hpre.2.2.1 using 1; dsimp [d, yr, βf, x1, capSgnPy]; rw [hq]; ring
    have hyb := hpre.2.2.2.2 rfl
    have hy0 : 0 ≤ y1 φ := by convert hyb.2.2.1 using 1; dsimp [d, yr, βf, y1, capSgnPy]; rw [hq]; ring
    have hy1 : y1 φ < 1 := by convert hyb.2.2.2 using 1; dsimp [d, yr, βf, y1, capSgnPy]; rw [hq]; ring
    have hz0 : 0 ≤ z3 φ := by dsimp [z3, d]; nlinarith only [(hsin_le φ hφ).2, hy0]
    have hpx : phiX (x1 φ) = 2 + (x1 φ - cMid) / cRad := phiX_mid_band hx_lo hx_hi
    have hpx1 : 1 ≤ 2 + (x1 φ - cMid) / cRad := by rw [← hpx, ← phiX_capX_false]; exact strictMono_phiX.monotone hx_lo
    refine ⟨?_, hpx1, hz0, hy0, hy1, hx_hi⟩
    simp only [shrinkTopMap, step6TopMap, hq_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [hpx, lamY_ge_one (by linarith only [hz0]), show z3 φ + 1 - 1 = z3 φ by ring]; ring
  -- Piece 1: [0, φc] where βf = capDelta constant
  have hP1 : StrictMonoOn (fun φ => shrinkTopMap (step6TopMap (tfPos 0 false 1 φ)) 0) (Set.Icc 0 φc) := by
    have hβ_eq : ∀ φ ∈ Set.Icc 0 φc, βf φ = capDelta := fun φ hφ => by
      have hle : Real.sin φ ≤ Real.sin φc :=
        Real.strictMonoOn_sin.monotoneOn ⟨by linarith only [hφ.1, Real.pi_pos], by linarith only [hφ.2, hφc_mem.2, hθ_lt]⟩
          ⟨by linarith only [hφc_mem.1, Real.pi_pos], by linarith only [hφc_mem.2, hθ_lt]⟩ hφ.2
      dsimp [βf]; rw [min_eq_left (by dsimp [d]; rw [hsin_c] at hle; linarith only [hle]), z2Off_mul_cAlpha]
    let x1L : ℝ → ℝ := fun φ => capX false * Real.cos capDelta + yr φ * Real.sin capDelta
    let z3L : ℝ → ℝ := fun φ => d φ + (11 : ℝ) / 25 * (yr φ * Real.cos capDelta - capX false * Real.sin capDelta)
    let gL : ℝ → ℝ := fun φ => (2 + (x1L φ - cMid) / cRad) / (1 + (1 / 4 : ℝ) * z3L φ)
    have hdx : ∀ φ, HasDerivAt (fun t => 2 + (x1L t - cMid) / cRad) ((-3 * Real.sin φ * Real.sin capDelta) / cRad) φ := fun φ => by
      have hyr : HasDerivAt yr (-3 * Real.sin φ) φ := by
        convert ((Real.hasDerivAt_cos φ).sub (hasDerivAt_const φ _)).const_mul 3 using 1; ring
      have hx : HasDerivAt x1L (-3 * Real.sin φ * Real.sin capDelta) φ := by
        convert (hasDerivAt_const φ _).add (hyr.mul_const (Real.sin capDelta)) using 1; ring
      convert (hasDerivAt_const φ (2 : ℝ)).add ((hx.sub (hasDerivAt_const φ cMid)).div_const cRad) using 1; ring
    have hdz : ∀ φ, HasDerivAt z3L (-3 * Real.cos φ - (33 : ℝ) / 25 * Real.sin φ * Real.cos capDelta) φ := fun φ => by
      have hdd : HasDerivAt d (-3 * Real.cos φ) φ := by
        convert ((hasDerivAt_const φ _).sub (Real.hasDerivAt_sin φ)).const_mul 3 using 1; ring
      have hyr : HasDerivAt yr (-3 * Real.sin φ) φ := by
        convert ((Real.hasDerivAt_cos φ).sub (hasDerivAt_const φ _)).const_mul 3 using 1; ring
      convert hdd.add (((hyr.mul_const (Real.cos capDelta)).sub (hasDerivAt_const φ _)).const_mul ((11 : ℝ) / 25)) using 1; ring
    exact strictMonoOn_of_hasDerivAt_pos (g := gL)
      (fun φ hφ => by rw [(heval φ ⟨hφ.1, hφ.2.trans hφc_mem.2⟩).1]; dsimp [gL, x1L, z3L, x1, z3, y1]; rw [hβ_eq φ hφ])
      (fun φ hφ => by
        have hE := heval φ ⟨hφ.1, hφ.2.trans hφc_mem.2⟩
        have hz0 : 0 ≤ z3L φ := by simpa [z3L, z3, y1, hβ_eq φ hφ] using hE.2.2.1
        dsimp only [gL]
        exact hasDerivAt_div_lamY
          (u' := fun t => (-3 * Real.sin t * Real.sin capDelta) / cRad)
          (v' := fun t => -3 * Real.cos t - (33 : ℝ) / 25 * Real.sin t * Real.cos capDelta)
          (hdx φ) (hdz φ) (by linarith only [hz0]))
      (fun φ hφ => by
        have hφI : φ ∈ Set.Icc 0 (capΘ false) := ⟨hφ.1.le, hφ.2.le.trans hφc_mem.2⟩
        have hE := heval φ hφI
        have hz0 : 0 ≤ z3L φ := by simpa [z3L, z3, y1, hβ_eq φ ⟨hφ.1.le, hφ.2.le⟩] using hE.2.2.1
        have hpx1 : 1 ≤ 2 + (x1L φ - cMid) / cRad := by simpa [x1L, x1, hβ_eq φ ⟨hφ.1.le, hφ.2.le⟩] using hE.2.1
        have hsin_hi : Real.sin φ ≤ Real.sin φc :=
          Real.strictMonoOn_sin.monotoneOn ⟨by linarith only [hφ.1, Real.pi_pos], by linarith only [hφ.2, hφc_mem.2, hθ_lt]⟩
            ⟨by linarith only [hφc_mem.1, Real.pi_pos], by linarith only [hφc_mem.2, hθ_lt]⟩ hφ.2.le
        have hsin_lt : Real.sin φ < 39 / 100 := by rw [hsin_c] at hsin_hi; linarith only [hsin_hi, taSinf_tbd.2, tbZ2_tbd.1]
        have hcos_gt : (9 : ℝ) / 10 < Real.cos φ := by
          have hcs := Real.cos_sq_add_sin_sq φ
          have hcp : 0 ≤ Real.cos φ := by linarith only [hcos_ge φ hφI, taCzf_tbd.1]
          nlinarith only [hcs, hcp, hsin_lt, (hsin_le φ hφI).1]
        have hz_le : z3L φ < 3 := by
          have hy1 : y1 φ < 1 := hE.2.2.2.2.1
          have hzeq : z3L φ = d φ + (11 : ℝ) / 25 * y1 φ := by dsimp [z3L, y1]; rw [hβ_eq φ ⟨hφ.1.le, hφ.2.le⟩]
          rw [hzeq]; dsimp [d]; nlinarith only [(hsin_le φ hφI).1, taSinf_tbd.2, hy1]
        refine div_pos ?_ (sq_pos_of_pos (by linarith only [hz0]))
        have hterm1 : -(3 : ℝ) * Real.sin φ * Real.sin capDelta / cRad > -(24 : ℝ) / 100 := by
          rw [gt_iff_lt, lt_div_iff₀ (by linarith only [hcr.1])]
          nlinarith only [(hsin_le φ hφI).1, hsin_lt, tbSinD_tbd.2, hcr.1]
        have hcosD_nn : 0 ≤ Real.cos capDelta := by linarith only [tbCosD_tbd.1]
        have hdz_neg : -3 * Real.cos φ - (33 : ℝ) / 25 * Real.sin φ * Real.cos capDelta < -(27 : ℝ) / 10 := by
          nlinarith only [hcos_gt, (hsin_le φ hφI).1, hcosD_nn]
        nlinarith only [hterm1, hz0, hz_le, hpx1, hdz_neg])
  -- Shared smooth helpers on [φc, capΘ false] where βf = d * cAlpha
  have hβR_eq : ∀ φ ∈ Set.Icc φc (capΘ false), βf φ = d φ * cAlpha := fun φ hφ => by
    have hge : Real.sin φc ≤ Real.sin φ :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith only [hφc_mem.1, Real.pi_pos], by linarith only [hφc_mem.2, hθ_lt]⟩
        ⟨by linarith only [hφc_mem.1, hφ.1, Real.pi_pos], by linarith only [hφ.2, hθ_lt]⟩ hφ.1
    dsimp [βf]; rw [min_eq_right (by dsimp [d]; rw [hsin_c] at hge; linarith only [hge])]
  let βR : ℝ → ℝ := fun φ => d φ * cAlpha
  let x1R : ℝ → ℝ := fun φ => capX false * Real.cos (βR φ) + yr φ * Real.sin (βR φ)
  let y1R : ℝ → ℝ := fun φ => yr φ * Real.cos (βR φ) - capX false * Real.sin (βR φ)
  let z3R : ℝ → ℝ := fun φ => d φ + (11 : ℝ) / 25 * y1R φ
  let gR : ℝ → ℝ := fun φ => (2 + (x1R φ - cMid) / cRad) / (1 + (1 / 4 : ℝ) * z3R φ)
  have hdβ : ∀ φ, HasDerivAt βR (-3 * cAlpha * Real.cos φ) φ := fun φ => by
    have hdd : HasDerivAt d (-3 * Real.cos φ) φ := by
      convert ((hasDerivAt_const φ _).sub (Real.hasDerivAt_sin φ)).const_mul 3 using 1; ring
    convert hdd.mul_const cAlpha using 1; ring
  have hdyr : ∀ φ, HasDerivAt yr (-3 * Real.sin φ) φ := fun φ => by
    convert ((Real.hasDerivAt_cos φ).sub (hasDerivAt_const φ _)).const_mul 3 using 1; ring
  have hdxR : ∀ φ, HasDerivAt (fun t => 2 + (x1R t - cMid) / cRad)
      ((-(3 * cAlpha * Real.cos φ * y1R φ + 3 * Real.sin φ * Real.sin (βR φ))) / cRad) φ := fun φ => by
    have h1 : HasDerivAt (fun t => capX false * Real.cos (βR t))
        (capX false * (-Real.sin (βR φ) * (-3 * cAlpha * Real.cos φ))) φ :=
      ((Real.hasDerivAt_cos (βR φ)).comp φ (hdβ φ)).const_mul (capX false)
    have h2 : HasDerivAt (fun t => yr t * Real.sin (βR t))
        ((-3 * Real.sin φ) * Real.sin (βR φ) + yr φ * (Real.cos (βR φ) * (-3 * cAlpha * Real.cos φ))) φ :=
      (hdyr φ).mul ((Real.hasDerivAt_sin (βR φ)).comp φ (hdβ φ))
    have hx : HasDerivAt x1R (-(3 * cAlpha * Real.cos φ * y1R φ + 3 * Real.sin φ * Real.sin (βR φ))) φ := by
      convert h1.add h2 using 1; dsimp only [y1R]; ring
    convert (hasDerivAt_const φ (2 : ℝ)).add ((hx.sub (hasDerivAt_const φ cMid)).div_const cRad) using 1; ring
  have hdzR : ∀ φ, HasDerivAt z3R
      (-3 * Real.cos φ + (11 : ℝ) / 25 * (3 * cAlpha * Real.cos φ * x1R φ - 3 * Real.sin φ * Real.cos (βR φ))) φ := fun φ => by
    have hdd : HasDerivAt d (-3 * Real.cos φ) φ := by
      convert ((hasDerivAt_const φ _).sub (Real.hasDerivAt_sin φ)).const_mul 3 using 1; ring
    have h1 : HasDerivAt (fun t => yr t * Real.cos (βR t))
        ((-3 * Real.sin φ) * Real.cos (βR φ) + yr φ * (-Real.sin (βR φ) * (-3 * cAlpha * Real.cos φ))) φ :=
      (hdyr φ).mul ((Real.hasDerivAt_cos (βR φ)).comp φ (hdβ φ))
    have h2 : HasDerivAt (fun t => capX false * Real.sin (βR t))
        (capX false * (Real.cos (βR φ) * (-3 * cAlpha * Real.cos φ))) φ :=
      ((Real.hasDerivAt_sin (βR φ)).comp φ (hdβ φ)).const_mul (capX false)
    have hy : HasDerivAt y1R (3 * cAlpha * Real.cos φ * x1R φ - 3 * Real.sin φ * Real.cos (βR φ)) φ := by
      convert h1.sub h2 using 1; dsimp only [x1R]; ring
    exact hdd.add (hy.const_mul ((11 : ℝ) / 25))
  have hP23 : ∀ a b : ℝ, φc ≤ a → a ≤ b → b ≤ capΘ false →
      (∀ φ ∈ Set.Ioo a b,
        (-(3 * cAlpha * Real.cos φ * y1R φ + 3 * Real.sin φ * Real.sin (βR φ))) / cRad *
          (1 + (1 / 4 : ℝ) * z3R φ) -
        (1 / 4 : ℝ) * (2 + (x1R φ - cMid) / cRad) *
          (-3 * Real.cos φ + (11 : ℝ) / 25 * (3 * cAlpha * Real.cos φ * x1R φ - 3 * Real.sin φ * Real.cos (βR φ))) > 0) →
      StrictMonoOn (fun φ => shrinkTopMap (step6TopMap (tfPos 0 false 1 φ)) 0) (Set.Icc a b) :=
    fun a b ha1 _ hb1 hnum =>
      strictMonoOn_of_hasDerivAt_pos (g := gR)
        (fun φ hφ => by
          have hI : φ ∈ Set.Icc φc (capΘ false) := ⟨ha1.trans hφ.1, hφ.2.trans hb1⟩
          rw [(heval φ ⟨hφc_mem.1.trans hI.1, hI.2⟩).1]; dsimp only [gR, x1R, z3R, y1R, x1, z3, y1]; rw [hβR_eq φ hI])
        (fun φ hφ => by
          have hI : φ ∈ Set.Icc φc (capΘ false) := ⟨ha1.trans hφ.1, hφ.2.trans hb1⟩
          have hz0 : 0 ≤ z3R φ := by simpa [z3R, y1R, z3, y1, hβR_eq φ hI] using (heval φ ⟨hφc_mem.1.trans hI.1, hI.2⟩).2.2.1
          dsimp only [gR]
          exact hasDerivAt_div_lamY
            (u' := fun t => (-(3 * cAlpha * Real.cos t * y1R t + 3 * Real.sin t * Real.sin (βR t))) / cRad)
            (v' := fun t => -3 * Real.cos t + (11 : ℝ) / 25 * (3 * cAlpha * Real.cos t * x1R t - 3 * Real.sin t * Real.cos (βR t)))
            (hdxR φ) (hdzR φ) (by linarith only [hz0]))
        (fun φ hφ => by
          have hI : φ ∈ Set.Icc φc (capΘ false) := ⟨ha1.trans hφ.1.le, hφ.2.le.trans hb1⟩
          have hz0 : 0 ≤ z3R φ := by simpa [z3R, y1R, z3, y1, hβR_eq φ hI] using (heval φ ⟨hφc_mem.1.trans hI.1, hI.2⟩).2.2.1
          exact div_pos (hnum φ hφ) (sq_pos_of_pos (by linarith only [hz0])))
  have hβR_bds : ∀ φ ∈ Set.Icc φc (capΘ false),
      0 ≤ βR φ ∧ βR φ ≤ capDelta ∧ Real.sin (βR φ) ≤ βR φ ∧ (98 : ℝ) / 100 ≤ Real.cos (βR φ) := fun φ hφ => by
    have hI : φ ∈ Set.Icc 0 (capΘ false) := ⟨hφc_mem.1.trans hφ.1, hφ.2⟩
    have h0 : 0 ≤ βR φ := mul_nonneg (by dsimp [d]; nlinarith only [(hsin_le φ hI).2]) (by linarith only [tbAlp_tbd.1])
    have hle : βR φ ≤ capDelta := by
      dsimp only [βR]; rw [← hβR_eq φ hφ]; dsimp [βf]; rw [← z2Off_mul_cAlpha]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith only [tbAlp_tbd.1])
    have hc : Real.cos capDelta ≤ Real.cos (βR φ) :=
      Real.strictAntiOn_cos.antitoneOn ⟨h0, by linarith only [hle, capDelta_lt_pi_half, Real.pi_pos]⟩
        ⟨by linarith only [h0, hle, capDelta_lt_pi_half], (capDelta_lt_pi_half).le.trans (by linarith only [Real.pi_pos])⟩ hle
    exact ⟨h0, hle, Real.sin_le h0, by linarith only [hc, tbCosD_tbd.1]⟩
  have hx1R_lt : ∀ φ ∈ Set.Icc φc (capΘ false), x1R φ < 290 / 100 := fun φ hφ => by
    have hI : φ ∈ Set.Icc 0 (capΘ false) := ⟨hφc_mem.1.trans hφ.1, hφ.2⟩
    have hbb := hβR_bds φ hφ
    have hsinβ_le : Real.sin (βR φ) ≤ Real.sin capDelta :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith only [hbb.1, Real.pi_pos], by linarith only [hbb.2.1, capDelta_lt_pi_half]⟩
        ⟨by linarith only [hbb.1, hbb.2.1, Real.pi_pos], (capDelta_lt_pi_half).le⟩ hbb.2.1
    have hsinβ_nn : 0 ≤ Real.sin (βR φ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hbb.1 (by linarith only [hbb.2.1, capDelta_lt_pi_half, Real.pi_pos])
    have hcos_lb := hcos_ge φ hI
    have hsin_ge : Real.sin φc ≤ Real.sin φ :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith only [hφc_mem.1, Real.pi_pos], by linarith only [hφc_mem.2, hθ_lt]⟩
        ⟨by linarith only [hI.1, Real.pi_pos], by linarith only [hI.2, hθ_lt]⟩ hφ.1
    have hs38 : (38 : ℝ) / 100 < Real.sin φ := by linarith only [hsin_ge, hsin_c, taSinf_tbd.1, tbZ2_tbd.2]
    have hcos_lt : Real.cos φ < 926 / 1000 := by
      have hcs := Real.cos_sq_add_sin_sq φ
      have hcp : 0 ≤ Real.cos φ := by linarith only [hcos_lb, taCzf_tbd.1]
      nlinarith only [hcs, hcp, hs38]
    have hsinβ_ub : Real.sin (βR φ) < 196 / 1000 := by linarith only [hsinβ_le, tbSinD_tbd.2]
    have hdiff_nn : 0 ≤ Real.cos φ - capCz false := by linarith only [hcos_lb]
    have hdiff_ub : Real.cos φ - capCz false < 231 / 1000 := by linarith only [hcos_lt, taCzf_tbd.1]
    have ht1 : capX false * Real.cos (βR φ) < 275 / 100 := by
      nlinarith only [Real.cos_le_one (βR φ), taXf_tbd.1, taXf_tbd.2]
    have ht2 : 3 * (Real.cos φ - capCz false) * Real.sin (βR φ) < 14 / 100 := by
      have h1 := mul_le_mul_of_nonneg_right hdiff_ub.le hsinβ_nn
      nlinarith only [h1, hsinβ_ub]
    dsimp [x1R, yr]
    linarith only [ht1, ht2]
  have h55_le : (55 : ℝ) / 100 ≤ capΘ false := by linarith only [ttTh_tbd.1]
  have hcos55_lo := tt55_tbd.1; have hcos55_hi := tt55_tbd.2.1
  have hsin55_lo := tt55_tbd.2.2.1; have hsin55_hi := tt55_tbd.2.2.2
  have hcapXf_lo := taXf_tbd.1; have hczf_lo := taCzf_tbd.1
  have hsinTh_lo := taSinf_tbd.1; have hsinTh_hi := taSinf_tbd.2
  have hz2_hi := tbZ2_tbd.2; have hca_lo := tbAlp_tbd.1; have hca_hi := tbAlp_tbd.2
  have hcr_lo := hcr.1
  clear ha hb ht hcr
  -- Piece 2: [φc, 55/100]
  have hP2 : StrictMonoOn (fun φ => shrinkTopMap (step6TopMap (tfPos 0 false 1 φ)) 0) (Set.Icc φc (55 / 100)) :=
    hP23 φc (55 / 100) le_rfl hφc_lt_55.le h55_le fun φ hφ => by
      have hI : φ ∈ Set.Icc φc (capΘ false) := ⟨hφ.1.le, hφ.2.le.trans h55_le⟩
      have h0I : φ ∈ Set.Icc 0 (capΘ false) := ⟨hφc_mem.1.trans hI.1, hI.2⟩
      have hE := heval φ h0I; have hbb := hβR_bds φ hI
      have hpx1 : 1 ≤ 2 + (x1R φ - cMid) / cRad := by simpa [x1R, x1, hβR_eq φ hI] using hE.2.1
      have hsin_ge : Real.sin φc ≤ Real.sin φ :=
        Real.strictMonoOn_sin.monotoneOn ⟨by linarith only [hφc_mem.1, Real.pi_pos], by linarith only [hφc_mem.2, hθ_lt]⟩
          ⟨by linarith only [h0I.1, Real.pi_pos], by linarith only [h0I.2, hθ_lt]⟩ hφ.1.le
      have hsin_le55 : Real.sin φ ≤ Real.sin (55 / 100) :=
        Real.strictMonoOn_sin.monotoneOn ⟨by linarith only [h0I.1, Real.pi_pos], by linarith only [h0I.2, hθ_lt]⟩
          ⟨by linarith only [Real.pi_gt_three], by linarith only [Real.pi_gt_three]⟩ hφ.2.le
      have hcos_ge55 : Real.cos (55 / 100) ≤ Real.cos φ :=
        Real.strictAntiOn_cos.antitoneOn ⟨h0I.1, by linarith only [h0I.2, hθ_lt, Real.pi_pos]⟩ ⟨by norm_num, by linarith only [Real.pi_gt_three]⟩ hφ.2.le
      have hs38 : (38 : ℝ) / 100 < Real.sin φ := by linarith only [hsin_ge, hsin_c, hsinTh_lo, hz2_hi]
      have hcos_le : Real.cos φ < 926 / 1000 := by
        have hcs := Real.cos_sq_add_sin_sq φ
        have hcp : 0 ≤ Real.cos φ := by linarith only [hcos_ge55, hcos55_lo]
        nlinarith only [hcs, hcp, hs38]
      have hd_ge : (561 : ℝ) / 1000 < d φ := by dsimp [d]; linarith only [hsinTh_lo, hsin_le55, hsin55_hi]
      have hd_le : d φ ≤ z2Off := by dsimp [d]; linarith only [hsin_ge, hsin_c]
      have hsinβ_ge : (109 : ℝ) / 1000 < Real.sin (βR φ) := by
        have hβ_lo : (1108 : ℝ) / 10000 < βR φ := by dsimp [βR]; nlinarith only [hd_ge, hca_lo]
        have hsin_quad : βR φ - βR φ ^ 3 / 6 < Real.sin (βR φ) :=
          Real.sin_gt_sub_cube (by linarith only [hβ_lo])
        have hβ_hi : βR φ < 20 / 100 := by dsimp [βR]; nlinarith only [hd_le, hz2_hi, hca_hi, hd_ge]
        have hcube : βR φ ^ 3 < 8 / 1000 := by nlinarith only [hβ_lo, hβ_hi, sq_nonneg (βR φ)]
        linarith only [hβ_lo, hsin_quad, hcube]
      have hy1_le : y1R φ < 3945 / 10000 := by
        have hcos_lb := hcos_ge φ h0I
        have hd_nn : 0 ≤ Real.cos φ - capCz false := by linarith only [hcos_lb]
        have hd_ub : Real.cos φ - capCz false < 231 / 1000 := by linarith only [hcos_le, hczf_lo]
        dsimp [y1R, yr]
        nlinarith only [Real.cos_le_one (βR φ), hd_nn, hd_ub, hcapXf_lo, hsinβ_ge]
      have hy1_nn : 0 ≤ y1R φ := by simpa [y1R, y1, hβR_eq φ hI] using hE.2.2.2.1
      have hz_le : z3R φ < 118 / 100 := by dsimp [z3R]; linarith only [hd_le, hz2_hi, hy1_le]
      have hsin_prod : Real.sin φ * (Real.sin (capΘ false) - Real.sin φ) ≤ (1293 : ℝ) / 10000 := by
        have hsq : 0 ≤ (Real.sin φ - 719 / 2000) ^ 2 := sq_nonneg _
        nlinarith only [hsq, hs38, hsinTh_hi]
      have hx_der : -(449 : ℝ) / 1000 < -(3 * cAlpha * Real.cos φ * y1R φ + 3 * Real.sin φ * Real.sin (βR φ)) / cRad := by
        rw [lt_div_iff₀ (by linarith only [hcr_lo])]
        have h1 : 3 * cAlpha * Real.cos φ * y1R φ < 218 / 1000 := by
          have hc_a : 3 * cAlpha * Real.cos φ < 552 / 1000 := by nlinarith only [hca_hi, hcos_le, hcos_ge55, hcos55_lo, hca_lo]
          have hmul := mul_le_mul_of_nonneg_right hc_a.le hy1_nn
          nlinarith only [hmul, hy1_le]
        have h2 : 3 * Real.sin φ * Real.sin (βR φ) ≤ 3 * Real.sin φ * (3 * (Real.sin (capΘ false) - Real.sin φ) * cAlpha) := by
          have hle := hbb.2.2.1; dsimp [βR, d] at hle; nlinarith only [hle, hs38]
        have h3 : 3 * Real.sin φ * (3 * (Real.sin (capΘ false) - Real.sin φ) * cAlpha) < 231 / 1000 := by
          have hsp_nn : 0 ≤ Real.sin φ * (Real.sin (capΘ false) - Real.sin φ) := mul_nonneg (by linarith only [hs38]) (by linarith only [(hsin_le φ h0I).2])
          have heq : 3 * Real.sin φ * (3 * (Real.sin (capΘ false) - Real.sin φ) * cAlpha) =
              9 * cAlpha * (Real.sin φ * (Real.sin (capΘ false) - Real.sin φ)) := by ring
          rw [heq]; nlinarith only [hca_hi, hca_lo, hsin_prod, hsp_nn]
        nlinarith only [hcr_lo, h1, h2, h3]
      have hdz_le : -3 * Real.cos φ + (11 : ℝ) / 25 * (3 * cAlpha * Real.cos φ * x1R φ - 3 * Real.sin φ * Real.cos (βR φ)) < -(233 : ℝ) / 100 := by
        have hxt := hx1R_lt φ hI
        have h1 : 3 * cAlpha * Real.cos φ < 552 / 1000 := by nlinarith only [hca_hi, hcos_le, hcos_ge55, hcos55_lo, hca_lo]
        have h2 : 0 ≤ 3 * cAlpha * Real.cos φ := by nlinarith only [hca_lo, hcos_ge55, hcos55_lo]
        have h3 : 3 * cAlpha * Real.cos φ * x1R φ < 1623 / 1000 := by nlinarith only [h1, h2, hxt]
        have h4 : 3 * Real.sin φ * Real.cos (βR φ) > 1117 / 1000 := by nlinarith only [hs38, hbb.2.2.2]
        linarith only [hcos_ge55, hcos55_lo, h3, h4]
      have hz0 : 0 ≤ z3R φ := by simpa [z3R, y1R, z3, y1, hβR_eq φ hI] using hE.2.2.1
      nlinarith only [hx_der, hdz_le, hz0, hz_le, hpx1]
  -- Piece 3: [55/100, capΘ false]
  have hP3 : StrictMonoOn (fun φ => shrinkTopMap (step6TopMap (tfPos 0 false 1 φ)) 0) (Set.Icc (55 / 100) (capΘ false)) :=
    hP23 (55 / 100) (capΘ false) hφc_lt_55.le h55_le le_rfl fun φ hφ => by
      have hI : φ ∈ Set.Icc φc (capΘ false) := ⟨hφc_lt_55.le.trans hφ.1.le, hφ.2.le⟩
      have h0I : φ ∈ Set.Icc 0 (capΘ false) := ⟨hφc_mem.1.trans hI.1, hI.2⟩
      have hE := heval φ h0I; have hbb := hβR_bds φ hI
      have hpx1 : 1 ≤ 2 + (x1R φ - cMid) / cRad := by simpa [x1R, x1, hβR_eq φ hI] using hE.2.1
      have hsin_ge55 : Real.sin (55 / 100) ≤ Real.sin φ :=
        Real.strictMonoOn_sin.monotoneOn ⟨by linarith only [Real.pi_gt_three], by linarith only [Real.pi_gt_three]⟩
          ⟨by linarith only [h0I.1, Real.pi_pos], by linarith only [h0I.2, hθ_lt]⟩ hφ.1.le
      have hcos_le55 : Real.cos φ ≤ Real.cos (55 / 100) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith only [Real.pi_gt_three]⟩ ⟨h0I.1, by linarith only [h0I.2, hθ_lt, Real.pi_pos]⟩ hφ.1.le
      have hy1_le : y1R φ < 478 / 1000 := by
        have hsinβ_nn : 0 ≤ Real.sin (βR φ) := Real.sin_nonneg_of_nonneg_of_le_pi hbb.1 (by linarith only [hbb.2.1, capDelta_lt_pi_half, Real.pi_pos])
        have hcos_lb := hcos_ge φ h0I
        have hd_nn : 0 ≤ Real.cos φ - capCz false := by linarith only [hcos_lb]
        have hd_ub : Real.cos φ - capCz false < 159 / 1000 := by linarith only [hcos_le55, hcos55_hi, hczf_lo]
        dsimp [y1R, yr]
        nlinarith only [Real.cos_le_one (βR φ), hd_nn, hd_ub, hcapXf_lo, hsinβ_nn]
      have hy1_nn : 0 ≤ y1R φ := by simpa [y1R, y1, hβR_eq φ hI] using hE.2.2.2.1
      have hd_le : d φ < 60 / 100 := by dsimp [d]; linarith only [hsinTh_hi, hsin_ge55, hsin55_lo]
      have hz_le : z3R φ < 812 / 1000 := by dsimp [z3R]; linarith only [hd_le, hy1_le]
      have hsin_prod : Real.sin φ * (Real.sin (capΘ false) - Real.sin φ) ≤ (1035 : ℝ) / 10000 := by
        have h52 : (52 : ℝ) / 100 < Real.sin φ := by linarith only [hsin_ge55, hsin55_lo]
        have hmul_nn : 0 ≤ (Real.sin φ - 52 / 100) * (Real.sin φ - 199 / 1000) :=
          mul_nonneg (by linarith only [h52]) (by linarith only [h52])
        nlinarith only [h52, hsinTh_hi, hmul_nn]
      have hx_der : -(429 : ℝ) / 1000 < -(3 * cAlpha * Real.cos φ * y1R φ + 3 * Real.sin φ * Real.sin (βR φ)) / cRad := by
        rw [lt_div_iff₀ (by linarith only [hcr_lo])]
        have hcos_lb := hcos_ge φ h0I
        have h1 : 3 * cAlpha * Real.cos φ * y1R φ < 244 / 1000 := by
          have hc_a : 3 * cAlpha * Real.cos φ < 509 / 1000 := by nlinarith only [hca_hi, hca_lo, hcos_le55, hcos55_hi, hcos_lb, hczf_lo]
          have hc_nn : 0 ≤ 3 * cAlpha * Real.cos φ := by nlinarith only [hca_lo, hcos_lb, hczf_lo]
          nlinarith only [hc_a, hc_nn, hy1_le, hy1_nn]
        have h2 : 3 * Real.sin φ * Real.sin (βR φ) ≤ 3 * Real.sin φ * (3 * (Real.sin (capΘ false) - Real.sin φ) * cAlpha) := by
          have hle := hbb.2.2.1; dsimp [βR, d] at hle; nlinarith only [hle, hsin_ge55, hsin55_lo]
        have h3 : 3 * Real.sin φ * (3 * (Real.sin (capΘ false) - Real.sin φ) * cAlpha) < 185 / 1000 := by
          have hsp_nn : 0 ≤ Real.sin φ * (Real.sin (capΘ false) - Real.sin φ) := mul_nonneg (by linarith only [hsin_ge55, hsin55_lo]) (by linarith only [(hsin_le φ h0I).2])
          have heq : 3 * Real.sin φ * (3 * (Real.sin (capΘ false) - Real.sin φ) * cAlpha) =
              9 * cAlpha * (Real.sin φ * (Real.sin (capΘ false) - Real.sin φ)) := by ring
          rw [heq]; nlinarith only [hca_hi, hca_lo, hsin_prod, hsp_nn]
        nlinarith only [hcr_lo, h1, h2, h3]
      have hdz_le : -3 * Real.cos φ + (11 : ℝ) / 25 * (3 * cAlpha * Real.cos φ * x1R φ - 3 * Real.sin φ * Real.cos (βR φ)) < -(209 : ℝ) / 100 := by
        have hxt := hx1R_lt φ hI
        have hcos_lb := hcos_ge φ h0I
        have h1 : 3 * cAlpha * Real.cos φ < 509 / 1000 := by nlinarith only [hca_hi, hca_lo, hcos_le55, hcos55_hi, hcos_lb, hczf_lo]
        have h2 : 0 ≤ 3 * cAlpha * Real.cos φ := by nlinarith only [hca_lo, hcos_lb, hczf_lo]
        have h3 : 3 * cAlpha * Real.cos φ * x1R φ < 150 / 100 := by nlinarith only [h1, h2, hxt]
        have h4 : 3 * Real.sin φ * Real.cos (βR φ) > 152 / 100 := by nlinarith only [hsin_ge55, hsin55_lo, hbb.2.2.2]
        linarith only [hcos_lb, hczf_lo, h3, h4]
      have hz0 : 0 ≤ z3R φ := by simpa [z3R, y1R, z3, y1, hβR_eq φ hI] using hE.2.2.1
      nlinarith only [hx_der, hdz_le, hz0, hz_le, hpx1]
  exact strictMonoOn_union_Icc_top (strictMonoOn_union_Icc_top hP1 hP2) hP3

private lemma rotUnwind_ts_eq (sec : Bool) {α : ℝ} (hα : α ∈ Set.Icc 0 Real.pi) :
    let a := tsEnd0 sec; let b := tsEndPi sec
    let ax := a.1 * Real.cos capDelta - a.2 * Real.sin capDelta
    let ay := -(a.1 * Real.sin capDelta + a.2 * Real.cos capDelta)
    let bx := b.1 * Real.cos capDelta - b.2 * Real.sin capDelta
    let by_ := -(b.1 * Real.sin capDelta + b.2 * Real.cos capDelta)
    rotUnwind 0 (reflectY (tsPos sec 0 α)) =
      mkPt ((ax + bx) / 2 + Real.cos α * ((ax - bx) / 2))
           ((ay + by_) / 2 + Real.cos α * ((ay - by_) / 2))
           (capZstar + (capNormUp sec / 2) * Real.sin α) := by
  intro a b ax ay bx by_
  have hpz0 : paramZ 0 = 0 := by unfold paramZ; simp
  have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2
  have hz2 : (reflectY (tsPos sec 0 α)) 2 = capZstar + (capNormUp sec / 2) * Real.sin α := by
    simp [reflectY, tsPos, hpz0]
  have hθ : -min (paramZ 0 + z2Off) (max 0 ((reflectY (tsPos sec 0 α)) 2)) * cAlpha = -capDelta := by
    rw [hz2, hpz0, zero_add, max_eq_right (by nlinarith [capZstar_gt_thirteen, capNormUp_pos sec]),
      min_eq_left (by nlinarith [capZstar_gt_thirteen, z2Off_lt_one, capNormUp_pos sec]), neg_mul, z2Off_mul_cAlpha]
  ext i; fin_cases i
  · change Real.cos (-min (paramZ 0 + z2Off) (max 0 ((reflectY (tsPos sec 0 α)) 2)) * cAlpha) *
        (reflectY (tsPos sec 0 α)) 0 -
        Real.sin (-min (paramZ 0 + z2Off) (max 0 ((reflectY (tsPos sec 0 α)) 2)) * cAlpha) *
        (reflectY (tsPos sec 0 α)) 1 = (ax + bx) / 2 + Real.cos α * ((ax - bx) / 2)
    rw [hθ, Real.cos_neg, Real.sin_neg]
    simp only [reflectY, tsPos, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp [ax, bx, a, b]; ring
  · change Real.sin (-min (paramZ 0 + z2Off) (max 0 ((reflectY (tsPos sec 0 α)) 2)) * cAlpha) *
        (reflectY (tsPos sec 0 α)) 0 +
        Real.cos (-min (paramZ 0 + z2Off) (max 0 ((reflectY (tsPos sec 0 α)) 2)) * cAlpha) *
        (reflectY (tsPos sec 0 α)) 1 = (ay + by_) / 2 + Real.cos α * ((ay - by_) / 2)
    rw [hθ, Real.cos_neg, Real.sin_neg]
    simp only [reflectY, tsPos, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp [ay, by_, a, b]; ring
  · exact hz2

private lemma ts_end_rot_eq :
    (capX2Top false * Real.cos capDelta - capY2Top false * Real.sin capDelta = -capX false) ∧
    (-(capX2Top false * Real.sin capDelta + capY2Top false * Real.cos capDelta) = capY false) ∧
    (capX2Top true * Real.cos capDelta - capY2Top true * Real.sin capDelta = -capX true) ∧
    (-(capX2Top true * Real.sin capDelta + capY2Top true * Real.cos capDelta) = capY true) := by
  have hcs := Real.cos_sq_add_sin_sq capDelta
  refine ⟨by unfold capX2Top capY2Top rotPiDX rotPiDY; linear_combination -capX false * hcs,
          by unfold capX2Top capY2Top rotPiDX rotPiDY; linear_combination capY false * hcs,
          by unfold capX2Top capY2Top rotPiDX rotPiDY; linear_combination -capX true * hcs,
          by unfold capX2Top capY2Top rotPiDX rotPiDY; linear_combination capY true * hcs⟩

private lemma tsFalse_p1 {mx hx my hy R a b : ℝ}
    (hhx : (323 : ℝ) / 100 < hx ∧ hx < 326 / 100)
    (hhy : -(234 : ℝ) / 100 < hy ∧ hy < -(230 : ℝ) / 100)
    (hR : (398 : ℝ) / 100 < R ∧ R < 400 / 100)
    (hI : ∀ α ∈ Set.Icc a b, α ∈ Set.Icc 0 Real.pi)
    (hx_b : ∀ α ∈ Set.Icc a b, capX false ≤ mx + Real.cos α * hx ∧ mx + Real.cos α * hx ≤ capX true)
    (hcs : ∀ α ∈ Set.Ioo a b, (6 : ℝ) / 10 < Real.cos α ∧ 0 < Real.sin α)
    (hval : ∀ α ∈ Set.Icc 0 Real.pi,
      shrinkTopMap (step6TopMap (tsPos false 0 α)) 0 =
        phiX (mx + Real.cos α * hx) / (1 + (1 / 4 : ℝ) * (capZstar + R * Real.sin α -
          min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off +
          (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * (my + Real.cos α * hy))) ∧
      (10 : ℝ) < capZstar + R * Real.sin α - min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off +
        (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * (my + Real.cos α * hy)) :
    StrictAntiOn (fun α => shrinkTopMap (step6TopMap (tsPos false 0 α)) 0) (Set.Icc a b) := by
  have hcapXf_lo := taXf_tbd.1; have hcr := cRad_bounds_top
  let x1 : ℝ → ℝ := fun α => mx + Real.cos α * hx
  let y1 : ℝ → ℝ := fun α => my + Real.cos α * hy
  let u1 : ℝ → ℝ := fun α => 2 + (x1 α - cMid) / cRad
  let v1 : ℝ → ℝ := fun α => capZstar + R * Real.sin α + (11 : ℝ) / 25 * y1 α
  have hdu : ∀ α, HasDerivAt u1 ((-hx * Real.sin α) / cRad) α := fun α => by
    have h1 : HasDerivAt x1 (-hx * Real.sin α) α := by
      convert (hasDerivAt_const α mx).add ((Real.hasDerivAt_cos α).mul_const hx) using 1; ring
    convert (hasDerivAt_const α (2 : ℝ)).add ((h1.sub (hasDerivAt_const α cMid)).div_const cRad) using 1; ring
  have hdv : ∀ α, HasDerivAt v1 (R * Real.cos α - (11 : ℝ) / 25 * hy * Real.sin α) α := fun α => by
    have h1 : HasDerivAt y1 (-hy * Real.sin α) α := by
      convert (hasDerivAt_const α my).add ((Real.hasDerivAt_cos α).mul_const hy) using 1; ring
    convert ((hasDerivAt_const α capZstar).add ((Real.hasDerivAt_sin α).const_mul R)).add (h1.const_mul ((11 : ℝ) / 25)) using 1; ring
  have hv_eq : ∀ α ∈ Set.Icc a b,
      capZstar + R * Real.sin α - min 1 (max 0 (-2 * x1 α)) * z2Off +
        (11 : ℝ) / 25 * min 1 (max (-1) (2 * x1 α)) * y1 α = v1 α := fun α hα => by
    have hxlo := (hx_b α hα).1
    dsimp only [v1]
    rw [max_eq_left (by linarith only [hxlo, hcapXf_lo] : -2 * x1 α ≤ 0), min_eq_right zero_le_one,
      max_eq_right (by linarith only [hxlo, hcapXf_lo] : (-1 : ℝ) ≤ 2 * x1 α), min_eq_left (by linarith only [hxlo, hcapXf_lo] : 1 ≤ 2 * x1 α)]
    simp only [zero_mul, sub_zero, mul_one]
  exact strictAntiOn_of_hasDerivAt_neg (g := fun α => u1 α / (1 + (1 / 4 : ℝ) * v1 α))
    (fun α hα => by
      rw [(hval α (hI α hα)).1, hv_eq α hα, phiX_mid_band (hx_b α hα).1 (hx_b α hα).2])
    (fun α hα => by
      have hvgt : (10 : ℝ) < v1 α := hv_eq α hα ▸ (hval α (hI α hα)).2
      exact hasDerivAt_div_lamY (u' := fun t => (-hx * Real.sin t) / cRad)
        (v' := fun t => R * Real.cos t - (11 : ℝ) / 25 * hy * Real.sin t) (hdu α) (hdv α) (by linarith only [hvgt]))
    (fun α hα => by
      have hαc : α ∈ Set.Icc a b := ⟨hα.1.le, hα.2.le⟩
      have hαI := hI α hαc
      have hcs' := hcs α hα
      have hv_gt : (10 : ℝ) < v1 α := hv_eq α hαc ▸ (hval α hαI).2
      have hu_ge : (1 : ℝ) ≤ u1 α := by
        rw [show u1 α = phiX (x1 α) from (phiX_mid_band (hx_b α hαc).1 (hx_b α hαc).2).symm, ← phiX_capX_false]
        exact strictMono_phiX.monotone (hx_b α hαc).1
      refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos (by linarith only [hv_gt]))
      have hterm1 : (-hx * Real.sin α) / cRad < 0 := div_neg_of_neg_of_pos (by nlinarith only [hhx.1, hcs'.2]) (by linarith only [hcr.1])
      have hdv_pos : 0 < R * Real.cos α - (11 : ℝ) / 25 * hy * Real.sin α := by
        nlinarith only [hR.1, hcs'.1, hhy.2, hcs'.2]
      nlinarith only [hterm1, hv_gt, hu_ge, hdv_pos])

private lemma tsFalse_p2 {mx hx my hy R a b : ℝ}
    (hhx : (323 : ℝ) / 100 < hx ∧ hx < 326 / 100)
    (hhy : -(234 : ℝ) / 100 < hy ∧ hy < -(230 : ℝ) / 100)
    (hR : (398 : ℝ) / 100 < R ∧ R < 400 / 100)
    (hI : ∀ α ∈ Set.Icc a b, α ∈ Set.Icc 0 Real.pi)
    (hx_b : ∀ α ∈ Set.Icc a b, (1 : ℝ) / 2 ≤ mx + Real.cos α * hx ∧ mx + Real.cos α * hx ≤ capX false)
    (hcos : ∀ α ∈ Set.Ioo a b, -(1 : ℝ) / 100 < Real.cos α ∧ Real.cos α < 71 / 100)
    (hval : ∀ α ∈ Set.Icc 0 Real.pi,
      shrinkTopMap (step6TopMap (tsPos false 0 α)) 0 =
        phiX (mx + Real.cos α * hx) / (1 + (1 / 4 : ℝ) * (capZstar + R * Real.sin α -
          min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off +
          (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * (my + Real.cos α * hy))) ∧
      (10 : ℝ) < capZstar + R * Real.sin α - min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off +
        (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * (my + Real.cos α * hy)) :
    StrictAntiOn (fun α => shrinkTopMap (step6TopMap (tsPos false 0 α)) 0) (Set.Icc a b) := by
  have hcapXf_lo := taXf_tbd.1; have hcapXf_hi := taXf_tbd.2
  let x1 : ℝ → ℝ := fun α => mx + Real.cos α * hx
  let y1 : ℝ → ℝ := fun α => my + Real.cos α * hy
  let u2 : ℝ → ℝ := fun α => x1 α / capX false
  let v2 : ℝ → ℝ := fun α => capZstar + R * Real.sin α + (11 : ℝ) / 25 * y1 α
  have hdu : ∀ α, HasDerivAt u2 ((-hx * Real.sin α) / capX false) α := fun α => by
    have h1 : HasDerivAt x1 (-hx * Real.sin α) α := by
      convert (hasDerivAt_const α mx).add ((Real.hasDerivAt_cos α).mul_const hx) using 1; ring
    exact h1.div_const (capX false)
  have hdv : ∀ α, HasDerivAt v2 (R * Real.cos α - (11 : ℝ) / 25 * hy * Real.sin α) α := fun α => by
    have h1 : HasDerivAt y1 (-hy * Real.sin α) α := by
      convert (hasDerivAt_const α my).add ((Real.hasDerivAt_cos α).mul_const hy) using 1; ring
    convert ((hasDerivAt_const α capZstar).add ((Real.hasDerivAt_sin α).const_mul R)).add (h1.const_mul ((11 : ℝ) / 25)) using 1; ring
  have hv_eq : ∀ α ∈ Set.Icc a b,
      capZstar + R * Real.sin α - min 1 (max 0 (-2 * x1 α)) * z2Off +
        (11 : ℝ) / 25 * min 1 (max (-1) (2 * x1 α)) * y1 α = v2 α := fun α hα => by
    have hxlo := (hx_b α hα).1
    dsimp only [v2]
    rw [max_eq_left (by linarith only [hxlo] : -2 * x1 α ≤ 0), min_eq_right zero_le_one,
      max_eq_right (by linarith only [hxlo] : (-1 : ℝ) ≤ 2 * x1 α), min_eq_left (by linarith only [hxlo] : 1 ≤ 2 * x1 α)]
    simp only [zero_mul, sub_zero, mul_one]
  exact strictAntiOn_of_hasDerivAt_neg (g := fun α => u2 α / (1 + (1 / 4 : ℝ) * v2 α))
    (fun α hα => by
      rw [(hval α (hI α hα)).1, hv_eq α hα]
      rw [phiX_small_band_top (abs_le.mpr ⟨by linarith only [hcapXf_lo, (hx_b α hα).1], (hx_b α hα).2⟩)])
    (fun α hα => by
      have hvgt : (10 : ℝ) < v2 α := hv_eq α hα ▸ (hval α (hI α hα)).2
      exact hasDerivAt_div_lamY (u' := fun t => (-hx * Real.sin t) / capX false)
        (v' := fun t => R * Real.cos t - (11 : ℝ) / 25 * hy * Real.sin t) (hdu α) (hdv α) (by linarith only [hvgt]))
    (fun α hα => by
      have hαc : α ∈ Set.Icc a b := ⟨hα.1.le, hα.2.le⟩
      have hαI := hI α hαc
      have hc := hcos α hα
      have hsin_gt : (7 : ℝ) / 10 < Real.sin α := by
        have hcs := Real.cos_sq_add_sin_sq α; have hsp := Real.sin_nonneg_of_nonneg_of_le_pi hαI.1 hαI.2
        nlinarith only [hcs, hsp, hc.1, hc.2]
      have hv_gt : (10 : ℝ) < v2 α := hv_eq α hαc ▸ (hval α hαI).2
      have hu_pos : 0 < u2 α ∧ u2 α ≤ 1 :=
        ⟨div_pos (by linarith only [(hx_b α hαc).1]) (by linarith only [hcapXf_lo]),
         (div_le_one (by linarith only [hcapXf_lo])).mpr (hx_b α hαc).2⟩
      refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos (by linarith only [hv_gt]))
      have hterm1 : (-hx * Real.sin α) / capX false < -(8 : ℝ) / 10 := by
        rw [div_lt_iff₀ (by linarith only [hcapXf_lo])]; nlinarith only [hhx.1, hcapXf_hi, hsin_gt]
      have hdv_lb : -(1 : ℝ) < R * Real.cos α - (11 : ℝ) / 25 * hy * Real.sin α := by
        nlinarith only [hR.1, hR.2, hc.1, hhy.2, hsin_gt]
      nlinarith only [hterm1, hv_gt, hu_pos.1, hu_pos.2, hdv_lb])

private lemma tsFalse_p3 {mx hx my hy R a b : ℝ}
    (hhx : (323 : ℝ) / 100 < hx ∧ hx < 326 / 100)
    (hhy : -(234 : ℝ) / 100 < hy ∧ hy < -(230 : ℝ) / 100)
    (hR : (398 : ℝ) / 100 < R ∧ R < 400 / 100)
    (hI : ∀ α ∈ Set.Icc a b, α ∈ Set.Icc 0 Real.pi)
    (hx_b : ∀ α ∈ Set.Icc a b, 0 ≤ mx + Real.cos α * hx ∧ mx + Real.cos α * hx ≤ 1 / 2)
    (hcos : ∀ α ∈ Set.Ioo a b, -(2 : ℝ) / 10 < Real.cos α ∧ Real.cos α < 1 / 10)
    (hval : ∀ α ∈ Set.Icc 0 Real.pi,
      shrinkTopMap (step6TopMap (tsPos false 0 α)) 0 =
        phiX (mx + Real.cos α * hx) / (1 + (1 / 4 : ℝ) * (capZstar + R * Real.sin α -
          min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off +
          (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * (my + Real.cos α * hy))) ∧
      (10 : ℝ) < capZstar + R * Real.sin α - min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off +
        (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * (my + Real.cos α * hy) ∧
      my + Real.cos α * hy < -(9 : ℝ) / 10) :
    StrictAntiOn (fun α => shrinkTopMap (step6TopMap (tsPos false 0 α)) 0) (Set.Icc a b) := by
  have hcapXf_lo := taXf_tbd.1; have hcapXf_hi := taXf_tbd.2
  let x1 : ℝ → ℝ := fun α => mx + Real.cos α * hx
  let y1 : ℝ → ℝ := fun α => my + Real.cos α * hy
  let u3 : ℝ → ℝ := fun α => x1 α / capX false
  let v3 : ℝ → ℝ := fun α => capZstar + R * Real.sin α + (22 : ℝ) / 25 * x1 α * y1 α
  have hdu : ∀ α, HasDerivAt u3 ((-hx * Real.sin α) / capX false) α := fun α => by
    have h1 : HasDerivAt x1 (-hx * Real.sin α) α := by
      convert (hasDerivAt_const α mx).add ((Real.hasDerivAt_cos α).mul_const hx) using 1; ring
    exact h1.div_const (capX false)
  have hdv : ∀ α, HasDerivAt v3 (R * Real.cos α + (22 : ℝ) / 25 * (-hx * Real.sin α * y1 α + x1 α * (-hy * Real.sin α))) α := fun α => by
    have h1 : HasDerivAt x1 (-hx * Real.sin α) α := by
      convert (hasDerivAt_const α mx).add ((Real.hasDerivAt_cos α).mul_const hx) using 1; ring
    have h2 : HasDerivAt y1 (-hy * Real.sin α) α := by
      convert (hasDerivAt_const α my).add ((Real.hasDerivAt_cos α).mul_const hy) using 1; ring
    convert ((hasDerivAt_const α capZstar).add ((Real.hasDerivAt_sin α).const_mul R)).add ((h1.const_mul ((22 : ℝ) / 25)).mul h2) using 1; ring
  have hv_eq : ∀ α ∈ Set.Icc a b,
      capZstar + R * Real.sin α - min 1 (max 0 (-2 * x1 α)) * z2Off +
        (11 : ℝ) / 25 * min 1 (max (-1) (2 * x1 α)) * y1 α = v3 α := fun α hα => by
    have hxlo := (hx_b α hα).1; have hxhi := (hx_b α hα).2
    dsimp only [v3]
    rw [max_eq_left (by linarith only [hxlo] : -2 * x1 α ≤ 0), min_eq_right zero_le_one,
      max_eq_right (by linarith only [hxlo] : (-1 : ℝ) ≤ 2 * x1 α), min_eq_right (by linarith only [hxhi] : 2 * x1 α ≤ 1)]
    ring
  exact strictAntiOn_of_hasDerivAt_neg (g := fun α => u3 α / (1 + (1 / 4 : ℝ) * v3 α))
    (fun α hα => by
      rw [(hval α (hI α hα)).1, hv_eq α hα]
      rw [phiX_small_band_top (abs_le.mpr ⟨by linarith only [hcapXf_lo, (hx_b α hα).1], by linarith only [hcapXf_lo, (hx_b α hα).2]⟩)])
    (fun α hα => by
      have hvgt : (10 : ℝ) < v3 α := hv_eq α hα ▸ (hval α (hI α hα)).2.1
      exact hasDerivAt_div_lamY (u' := fun t => (-hx * Real.sin t) / capX false)
        (v' := fun t => R * Real.cos t + (22 : ℝ) / 25 * (-hx * Real.sin t * y1 t + x1 t * (-hy * Real.sin t)))
        (hdu α) (hdv α) (by linarith only [hvgt]))
    (fun α hα => by
      have hαc : α ∈ Set.Icc a b := ⟨hα.1.le, hα.2.le⟩
      have hαI := hI α hαc
      have hc := hcos α hα
      have hsin_gt : (9 : ℝ) / 10 < Real.sin α := by
        have hcs := Real.cos_sq_add_sin_sq α; have hsp := Real.sin_nonneg_of_nonneg_of_le_pi hαI.1 hαI.2
        nlinarith only [hcs, hsp, hc.1, hc.2]
      have hv_gt : (10 : ℝ) < v3 α := hv_eq α hαc ▸ (hval α hαI).2.1
      have hu_b : 0 ≤ u3 α ∧ u3 α < 1 / 5 :=
        ⟨div_nonneg (hx_b α hαc).1 (by linarith only [hcapXf_lo]),
         (div_lt_iff₀ (by linarith only [hcapXf_lo])).mpr (by linarith only [(hx_b α hαc).2, hcapXf_lo])⟩
      have hy_ub : y1 α < -(9 : ℝ) / 10 := (hval α hαI).2.2
      refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos (by linarith only [hv_gt]))
      have hterm1 : (-hx * Real.sin α) / capX false < -(1 : ℝ) := by
        rw [div_lt_iff₀ (by linarith only [hcapXf_lo])]; nlinarith only [hhx.1, hcapXf_hi, hsin_gt]
      have hxy1 : 0 ≤ -hx * Real.sin α * y1 α := by
        have h1 : -hx * Real.sin α < 0 := by nlinarith only [hhx.1, hsin_gt]
        nlinarith only [h1, hy_ub]
      have hxy2 : 0 ≤ x1 α * (-hy * Real.sin α) := by
        have h1 : 0 < -hy * Real.sin α := by nlinarith only [hhy.2, hsin_gt]
        nlinarith only [h1, (hx_b α hαc).1]
      have hdv_lb : -(1 : ℝ) < R * Real.cos α + (22 : ℝ) / 25 * (-hx * Real.sin α * y1 α + x1 α * (-hy * Real.sin α)) := by
        nlinarith only [hR.1, hR.2, hc.1, hxy1, hxy2]
      nlinarith only [hterm1, hv_gt, hu_b.1, hu_b.2, hdv_lb])

private lemma tsFalse_p4 {mx hx my hy R a b : ℝ}
    (hhx : (323 : ℝ) / 100 < hx ∧ hx < 326 / 100)
    (hhy : -(234 : ℝ) / 100 < hy ∧ hy < -(230 : ℝ) / 100)
    (hR : (398 : ℝ) / 100 < R ∧ R < 400 / 100)
    (hI : ∀ α ∈ Set.Icc a b, α ∈ Set.Icc 0 Real.pi)
    (hx_b : ∀ α ∈ Set.Icc a b, -(1 : ℝ) / 2 ≤ mx + Real.cos α * hx ∧ mx + Real.cos α * hx ≤ 0)
    (hcos : ∀ α ∈ Set.Ioo a b, -(35 : ℝ) / 100 < Real.cos α ∧ Real.cos α < 0)
    (hval : ∀ α ∈ Set.Icc 0 Real.pi,
      shrinkTopMap (step6TopMap (tsPos false 0 α)) 0 =
        phiX (mx + Real.cos α * hx) / (1 + (1 / 4 : ℝ) * (capZstar + R * Real.sin α -
          min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off +
          (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * (my + Real.cos α * hy))) ∧
      (10 : ℝ) < capZstar + R * Real.sin α - min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off +
        (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * (my + Real.cos α * hy) ∧
      -6 < my + Real.cos α * hy ∧ my + Real.cos α * hy < -(9 : ℝ) / 10) :
    StrictAntiOn (fun α => shrinkTopMap (step6TopMap (tsPos false 0 α)) 0) (Set.Icc a b) := by
  have hcapXf_lo := taXf_tbd.1; have hcapXf_hi := taXf_tbd.2; have hz2_lo := tbZ2_tbd.1
  let x1 : ℝ → ℝ := fun α => mx + Real.cos α * hx
  let y1 : ℝ → ℝ := fun α => my + Real.cos α * hy
  let u4 : ℝ → ℝ := fun α => x1 α / capX false
  let v4 : ℝ → ℝ := fun α => capZstar + R * Real.sin α + 2 * x1 α * z2Off + (22 : ℝ) / 25 * x1 α * y1 α
  have hdu : ∀ α, HasDerivAt u4 ((-hx * Real.sin α) / capX false) α := fun α => by
    have h1 : HasDerivAt x1 (-hx * Real.sin α) α := by
      convert (hasDerivAt_const α mx).add ((Real.hasDerivAt_cos α).mul_const hx) using 1; ring
    exact h1.div_const (capX false)
  have hdv : ∀ α, HasDerivAt v4 (R * Real.cos α + 2 * (-hx * Real.sin α) * z2Off +
      (22 : ℝ) / 25 * (-hx * Real.sin α * y1 α + x1 α * (-hy * Real.sin α))) α := fun α => by
    have h1 : HasDerivAt x1 (-hx * Real.sin α) α := by
      convert (hasDerivAt_const α mx).add ((Real.hasDerivAt_cos α).mul_const hx) using 1; ring
    have h2 : HasDerivAt y1 (-hy * Real.sin α) α := by
      convert (hasDerivAt_const α my).add ((Real.hasDerivAt_cos α).mul_const hy) using 1; ring
    convert (((hasDerivAt_const α capZstar).add ((Real.hasDerivAt_sin α).const_mul R)).add
      ((h1.const_mul 2).mul_const z2Off)).add ((h1.const_mul ((22 : ℝ) / 25)).mul h2) using 1; ring
  have hv_eq : ∀ α ∈ Set.Icc a b,
      capZstar + R * Real.sin α - min 1 (max 0 (-2 * x1 α)) * z2Off +
        (11 : ℝ) / 25 * min 1 (max (-1) (2 * x1 α)) * y1 α = v4 α := fun α hα => by
    have hxlo := (hx_b α hα).1; have hxhi := (hx_b α hα).2
    dsimp only [v4]
    rw [max_eq_right (by linarith only [hxhi] : 0 ≤ -2 * x1 α), min_eq_right (by linarith only [hxlo] : -2 * x1 α ≤ 1),
      max_eq_right (by linarith only [hxlo] : (-1 : ℝ) ≤ 2 * x1 α), min_eq_right (by linarith only [hxhi] : 2 * x1 α ≤ 1)]
    ring
  exact strictAntiOn_of_hasDerivAt_neg (g := fun α => u4 α / (1 + (1 / 4 : ℝ) * v4 α))
    (fun α hα => by
      rw [(hval α (hI α hα)).1, hv_eq α hα]
      rw [phiX_small_band_top (abs_le.mpr ⟨by linarith only [hcapXf_lo, (hx_b α hα).1], by linarith only [hcapXf_lo, (hx_b α hα).2]⟩)])
    (fun α hα => by
      have hvgt : (10 : ℝ) < v4 α := hv_eq α hα ▸ (hval α (hI α hα)).2.1
      exact hasDerivAt_div_lamY (u' := fun t => (-hx * Real.sin t) / capX false)
        (v' := fun t => R * Real.cos t + 2 * (-hx * Real.sin t) * z2Off + (22 : ℝ) / 25 * (-hx * Real.sin t * y1 t + x1 t * (-hy * Real.sin t)))
        (hdu α) (hdv α) (by linarith only [hvgt]))
    (fun α hα => by
      have hαc : α ∈ Set.Icc a b := ⟨hα.1.le, hα.2.le⟩
      have hαI := hI α hαc
      have hc := hcos α hα
      have hsin_gt : (9 : ℝ) / 10 < Real.sin α := by
        have hcs := Real.cos_sq_add_sin_sq α; have hsp := Real.sin_nonneg_of_nonneg_of_le_pi hαI.1 hαI.2
        nlinarith only [hcs, hsp, hc.1, hc.2]
      have hsin1 := Real.sin_le_one α
      have hv_gt : (10 : ℝ) < v4 α := hv_eq α hαc ▸ (hval α hαI).2.1
      have hu_b : -(1 : ℝ) / 5 < u4 α ∧ u4 α ≤ 0 :=
        ⟨(lt_div_iff₀ (by linarith only [hcapXf_lo])).mpr (by linarith only [(hx_b α hαc).1, hcapXf_lo]),
         div_nonpos_of_nonpos_of_nonneg (hx_b α hαc).2 (by linarith only [hcapXf_lo])⟩
      have hy_b := (hval α hαI).2.2
      refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos (by linarith only [hv_gt]))
      have hterm1 : (-hx * Real.sin α) / capX false < -(1 : ℝ) := by
        rw [div_lt_iff₀ (by linarith only [hcapXf_lo])]; nlinarith only [hhx.1, hcapXf_hi, hsin_gt]
      have hrc : R * Real.cos α < 0 := by nlinarith only [hR.1, hc.2]
      have hxz : 2 * (-hx * Real.sin α) * z2Off < 0 := by
        have h1 : -hx * Real.sin α < 0 := by nlinarith only [hhx.1, hsin_gt]
        nlinarith only [h1, hz2_lo]
      have hxy1 : -hx * Real.sin α * y1 α < 20 := by
        have h1 : -hx * Real.sin α > -33 / 10 := by nlinarith only [hhx.2, hsin1, hsin_gt]
        have h2 : -hx * Real.sin α < 0 := by nlinarith only [hhx.1, hsin_gt]
        nlinarith only [h1, h2, hy_b.1, hy_b.2]
      have hxy2 : x1 α * (-hy * Real.sin α) ≤ 0 := by
        have h1 : 0 < -hy * Real.sin α := by nlinarith only [hhy.2, hsin_gt]
        nlinarith only [h1, (hx_b α hαc).2]
      have hdv_ub : R * Real.cos α + 2 * (-hx * Real.sin α) * z2Off +
          (22 : ℝ) / 25 * (-hx * Real.sin α * y1 α + x1 α * (-hy * Real.sin α)) < 20 := by
        linarith only [hrc, hxz, hxy1, hxy2]
      nlinarith only [hterm1, hv_gt, hu_b.1, hu_b.2, hdv_ub])

private lemma tsFalse_p5 {mx hx my hy R a b : ℝ}
    (hhx : (323 : ℝ) / 100 < hx ∧ hx < 326 / 100)
    (hhy : -(234 : ℝ) / 100 < hy ∧ hy < -(230 : ℝ) / 100)
    (hR : (398 : ℝ) / 100 < R ∧ R < 400 / 100)
    (hI : ∀ α ∈ Set.Icc a b, α ∈ Set.Icc 0 Real.pi)
    (hx_b : ∀ α ∈ Set.Icc a b, -capX false ≤ mx + Real.cos α * hx ∧ mx + Real.cos α * hx ≤ -(1 : ℝ) / 2)
    (hcs : ∀ α ∈ Set.Ioo a b, Real.cos α < -(25 : ℝ) / 100 ∧ 0 < Real.sin α)
    (hval : ∀ α ∈ Set.Icc 0 Real.pi,
      shrinkTopMap (step6TopMap (tsPos false 0 α)) 0 =
        phiX (mx + Real.cos α * hx) / (1 + (1 / 4 : ℝ) * (capZstar + R * Real.sin α -
          min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off +
          (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * (my + Real.cos α * hy))) ∧
      (10 : ℝ) < capZstar + R * Real.sin α - min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off +
        (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * (my + Real.cos α * hy)) :
    StrictAntiOn (fun α => shrinkTopMap (step6TopMap (tsPos false 0 α)) 0) (Set.Icc a b) := by
  have hcapXf_lo := taXf_tbd.1
  let x1 : ℝ → ℝ := fun α => mx + Real.cos α * hx
  let y1 : ℝ → ℝ := fun α => my + Real.cos α * hy
  let u5 : ℝ → ℝ := fun α => x1 α / capX false
  let v5 : ℝ → ℝ := fun α => capZstar + R * Real.sin α - z2Off - (11 : ℝ) / 25 * y1 α
  have hdu : ∀ α, HasDerivAt u5 ((-hx * Real.sin α) / capX false) α := fun α => by
    have h1 : HasDerivAt x1 (-hx * Real.sin α) α := by
      convert (hasDerivAt_const α mx).add ((Real.hasDerivAt_cos α).mul_const hx) using 1; ring
    exact h1.div_const (capX false)
  have hdv : ∀ α, HasDerivAt v5 (R * Real.cos α + (11 : ℝ) / 25 * hy * Real.sin α) α := fun α => by
    have h1 : HasDerivAt y1 (-hy * Real.sin α) α := by
      convert (hasDerivAt_const α my).add ((Real.hasDerivAt_cos α).mul_const hy) using 1; ring
    convert (((hasDerivAt_const α capZstar).add ((Real.hasDerivAt_sin α).const_mul R)).sub (hasDerivAt_const α z2Off)).sub
      (h1.const_mul ((11 : ℝ) / 25)) using 1; ring
  have hv_eq : ∀ α ∈ Set.Icc a b,
      capZstar + R * Real.sin α - min 1 (max 0 (-2 * x1 α)) * z2Off +
        (11 : ℝ) / 25 * min 1 (max (-1) (2 * x1 α)) * y1 α = v5 α := fun α hα => by
    have hxhi := (hx_b α hα).2
    dsimp only [v5]
    rw [max_eq_right (by linarith only [hxhi] : 0 ≤ -2 * x1 α), min_eq_left (by linarith only [hxhi] : 1 ≤ -2 * x1 α),
      max_eq_left (by linarith only [hxhi] : 2 * x1 α ≤ -1), min_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    ring
  exact strictAntiOn_of_hasDerivAt_neg (g := fun α => u5 α / (1 + (1 / 4 : ℝ) * v5 α))
    (fun α hα => by
      rw [(hval α (hI α hα)).1, hv_eq α hα]
      rw [phiX_small_band_top (abs_le.mpr ⟨(hx_b α hα).1, by linarith only [hcapXf_lo, (hx_b α hα).2]⟩)])
    (fun α hα => by
      have hvgt : (10 : ℝ) < v5 α := hv_eq α hα ▸ (hval α (hI α hα)).2
      exact hasDerivAt_div_lamY (u' := fun t => (-hx * Real.sin t) / capX false)
        (v' := fun t => R * Real.cos t + (11 : ℝ) / 25 * hy * Real.sin t) (hdu α) (hdv α) (by linarith only [hvgt]))
    (fun α hα => by
      have hαc : α ∈ Set.Icc a b := ⟨hα.1.le, hα.2.le⟩
      have hαI := hI α hαc
      have hcs' := hcs α hα
      have hv_gt : (10 : ℝ) < v5 α := hv_eq α hαc ▸ (hval α hαI).2
      have hu_neg : u5 α < 0 := div_neg_of_neg_of_pos (by linarith only [(hx_b α hαc).2]) (by linarith only [hcapXf_lo])
      refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos (by linarith only [hv_gt]))
      have hterm1 : (-hx * Real.sin α) / capX false < 0 := div_neg_of_neg_of_pos (by nlinarith only [hhx.1, hcs'.2]) (by linarith only [hcapXf_lo])
      have hdv_neg : R * Real.cos α + (11 : ℝ) / 25 * hy * Real.sin α < 0 := by
        nlinarith only [hR.1, hcs'.1, hhy.2, hcs'.2]
      nlinarith only [hterm1, hv_gt, hu_neg, hdv_neg])

private noncomputable def tsF_ax : ℝ := capX true * Real.cos capDelta - capY true * Real.sin capDelta
private noncomputable def tsF_ay : ℝ := -(capX true * Real.sin capDelta + capY true * Real.cos capDelta)
private noncomputable def tsF_mx : ℝ := (tsF_ax - capX false) / 2
private noncomputable def tsF_hx : ℝ := (tsF_ax + capX false) / 2
private noncomputable def tsF_my : ℝ := (tsF_ay + capY false) / 2
private noncomputable def tsF_hy : ℝ := (tsF_ay - capY false) / 2
private noncomputable def tsF_R : ℝ := capNormUp false / 2
private noncomputable def tsF_x1 (α : ℝ) : ℝ := tsF_mx + Real.cos α * tsF_hx
private noncomputable def tsF_y1 (α : ℝ) : ℝ := tsF_my + Real.cos α * tsF_hy
private noncomputable def tsF_z3 (α : ℝ) : ℝ :=
  capZstar + tsF_R * Real.sin α - min 1 (max 0 (-2 * tsF_x1 α)) * z2Off +
    (11 : ℝ) / 25 * min 1 (max (-1) (2 * tsF_x1 α)) * tsF_y1 α
private noncomputable def tsF_c1 : ℝ := (capX false - tsF_mx) / tsF_hx
private noncomputable def tsF_c2 : ℝ := ((1 : ℝ) / 2 - tsF_mx) / tsF_hx
private noncomputable def tsF_c3 : ℝ := (0 - tsF_mx) / tsF_hx
private noncomputable def tsF_c4 : ℝ := (-(1 : ℝ) / 2 - tsF_mx) / tsF_hx
private noncomputable def tsF_a1 : ℝ := Real.arccos tsF_c1
private noncomputable def tsF_a2 : ℝ := Real.arccos tsF_c2
private noncomputable def tsF_a3 : ℝ := Real.arccos tsF_c3
private noncomputable def tsF_a4 : ℝ := Real.arccos tsF_c4

private lemma tsF_hax : (372 : ℝ) / 100 < tsF_ax ∧ tsF_ax < 376 / 100 := by
  unfold tsF_ax; constructor <;> nlinarith only [taXt_tbd.1, taXt_tbd.2, taYt_tbd.1, taYt_tbd.2, tbCosD_tbd.1, tbCosD_tbd.2, tbSinD_tbd.1, tbSinD_tbd.2]

private lemma tsF_hay : -(558 : ℝ) / 100 < tsF_ay ∧ tsF_ay < -(553 : ℝ) / 100 := by
  unfold tsF_ay; constructor <;> nlinarith only [taXt_tbd.1, taXt_tbd.2, taYt_tbd.1, taYt_tbd.2, tbCosD_tbd.1, tbCosD_tbd.2, tbSinD_tbd.1, tbSinD_tbd.2]

private lemma tsF_hmx : (48 : ℝ) / 100 < tsF_mx ∧ tsF_mx < 51 / 100 := by
  unfold tsF_mx; constructor <;> linarith only [tsF_hax.1, tsF_hax.2, taXf_tbd.1, taXf_tbd.2]

private lemma tsF_hhx : (323 : ℝ) / 100 < tsF_hx ∧ tsF_hx < 326 / 100 := by
  unfold tsF_hx; constructor <;> linarith only [tsF_hax.1, tsF_hax.2, taXf_tbd.1, taXf_tbd.2]

private lemma tsF_hmy : -(325 : ℝ) / 100 < tsF_my ∧ tsF_my < -(322 : ℝ) / 100 := by
  unfold tsF_my; constructor <;> linarith only [tsF_hay.1, tsF_hay.2, taYf_tbd.1, taYf_tbd.2]

private lemma tsF_hhy : -(234 : ℝ) / 100 < tsF_hy ∧ tsF_hy < -(230 : ℝ) / 100 := by
  unfold tsF_hy; constructor <;> linarith only [tsF_hay.1, tsF_hay.2, taYf_tbd.1, taYf_tbd.2]

private lemma tsF_hR : (398 : ℝ) / 100 < tsF_R ∧ tsF_R < 400 / 100 := by
  unfold tsF_R; constructor <;> linarith only [tbNuf_tbd.1, tbNuf_tbd.2]

private lemma tsF_hval : ∀ α ∈ Set.Icc 0 Real.pi,
    shrinkTopMap (step6TopMap (tsPos false 0 α)) 0 = phiX (tsF_x1 α) / (1 + (1 / 4 : ℝ) * tsF_z3 α) ∧
    (10 : ℝ) < tsF_z3 α ∧ tsF_z3 α < 22 ∧ -6 < tsF_y1 α ∧ tsF_y1 α < -(9 : ℝ) / 10 := fun α hα => by
  have hrot := rotUnwind_ts_eq false hα
  simp only [tsEnd0, tsEndPi, Bool.false_eq_true, ↓reduceIte, ts_end_rot_eq.1, ts_end_rot_eq.2.1] at hrot
  have hpre : preBodyMap 0 (reflectY (tsPos false 0 α)) = mkPt (tsF_x1 α) (tsF_y1 α) (tsF_z3 α) := by
    unfold preBodyMap; rw [hrot]; ext i; fin_cases i <;>
      simp [phiShear, shiftZ2, tsF_x1, tsF_y1, tsF_z3, tsF_mx, tsF_hx, tsF_my, tsF_hy, tsF_R, tsF_ax, tsF_ay] <;> ring
  have hc1 := Real.neg_one_le_cos α; have hc2 := Real.cos_le_one α
  have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2; have hsn1 := Real.sin_le_one α
  have hyb : -6 < tsF_y1 α ∧ tsF_y1 α < -(9 : ℝ) / 10 := by
    have hy_conv : tsF_y1 α = ((1 + Real.cos α) / 2) * tsF_ay + ((1 - Real.cos α) / 2) * capY false := by
      unfold tsF_y1 tsF_my tsF_hy; ring
    rw [hy_conv]; constructor <;> nlinarith only [hc1, hc2, tsF_hay.1, tsF_hay.2, taYf_tbd.1, taYf_tbd.2]
  have hsh1 : 0 ≤ min 1 (max 0 (-2 * tsF_x1 α)) ∧ min 1 (max 0 (-2 * tsF_x1 α)) ≤ 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hsh2 : -1 ≤ min 1 (max (-1) (2 * tsF_x1 α)) ∧ min 1 (max (-1) (2 * tsF_x1 α)) ≤ 1 := ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  have hzb : (10 : ℝ) < tsF_z3 α ∧ tsF_z3 α < 22 := by
    unfold tsF_z3; constructor <;>
      nlinarith only [tbZst_tbd.1, tbZst_tbd.2, tbZ2_tbd.1, tbZ2_tbd.2, tsF_hR.1, tsF_hR.2, hsn, hsn1, hsh1.1, hsh1.2, hsh2.1, hsh2.2, hyb.1, hyb.2]
  refine ⟨?_, hzb.1, hzb.2, hyb.1, hyb.2⟩
  simp only [shrinkTopMap, step6TopMap, hpre, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [lamY_ge_one (by linarith only [hzb.1]), show tsF_z3 α + 1 - 1 = tsF_z3 α by ring]; ring

private lemma tsF_hc_ord : -1 < tsF_c4 ∧ tsF_c4 < tsF_c3 ∧ tsF_c3 < tsF_c2 ∧ tsF_c2 < tsF_c1 ∧ tsF_c1 < 1 := by
  unfold tsF_c1 tsF_c2 tsF_c3 tsF_c4
  refine ⟨(lt_div_iff₀ (by linarith only [tsF_hhx.1])).mpr (by linarith only [tsF_hmx.2, tsF_hhx.1]),
          div_lt_div_of_pos_right (by linarith) (by linarith only [tsF_hhx.1]),
          div_lt_div_of_pos_right (by linarith) (by linarith only [tsF_hhx.1]),
          div_lt_div_of_pos_right (by linarith only [taXf_tbd.1]) (by linarith only [tsF_hhx.1]),
          (div_lt_one (by linarith only [tsF_hhx.1])).mpr (by linarith only [tsF_hmx.1, tsF_hhx.1, taXf_tbd.2])⟩

private lemma tsF_ha_ord : 0 < tsF_a1 ∧ tsF_a1 < tsF_a2 ∧ tsF_a2 < tsF_a3 ∧ tsF_a3 < tsF_a4 ∧ tsF_a4 < Real.pi := by
  unfold tsF_a1 tsF_a2 tsF_a3 tsF_a4
  refine ⟨Real.arccos_pos.mpr tsF_hc_ord.2.2.2.2,
          Real.arccos_lt_arccos (by linarith only [tsF_hc_ord.1, tsF_hc_ord.2.1, tsF_hc_ord.2.2.1]) tsF_hc_ord.2.2.2.1 (by linarith only [tsF_hc_ord.2.2.2.2]),
          Real.arccos_lt_arccos (by linarith only [tsF_hc_ord.1, tsF_hc_ord.2.1]) tsF_hc_ord.2.2.1 (by linarith only [tsF_hc_ord.2.2.2.1, tsF_hc_ord.2.2.2.2]),
          Real.arccos_lt_arccos (by linarith only [tsF_hc_ord.1]) tsF_hc_ord.2.1 (by linarith only [tsF_hc_ord.2.2.1, tsF_hc_ord.2.2.2.1, tsF_hc_ord.2.2.2.2]),
          Real.arccos_lt_pi.mpr tsF_hc_ord.1⟩

private lemma tsF_hcos_at : Real.cos tsF_a1 = tsF_c1 ∧ Real.cos tsF_a2 = tsF_c2 ∧ Real.cos tsF_a3 = tsF_c3 ∧ Real.cos tsF_a4 = tsF_c4 :=
  ⟨Real.cos_arccos (by linarith [tsF_hc_ord.1, tsF_hc_ord.2.1, tsF_hc_ord.2.2.1, tsF_hc_ord.2.2.2.1]) tsF_hc_ord.2.2.2.2.le,
   Real.cos_arccos (by linarith [tsF_hc_ord.1, tsF_hc_ord.2.1, tsF_hc_ord.2.2.1]) (by linarith [tsF_hc_ord.2.2.2.1, tsF_hc_ord.2.2.2.2]),
   Real.cos_arccos (by linarith [tsF_hc_ord.1, tsF_hc_ord.2.1]) (by linarith [tsF_hc_ord.2.2.1, tsF_hc_ord.2.2.2.1, tsF_hc_ord.2.2.2.2]),
   Real.cos_arccos tsF_hc_ord.1.le (by linarith [tsF_hc_ord.2.1, tsF_hc_ord.2.2.1, tsF_hc_ord.2.2.2.1, tsF_hc_ord.2.2.2.2])⟩

private lemma tsF_hx1_mono {u v : ℝ} (hu : u ∈ Set.Icc 0 Real.pi) (hv : v ∈ Set.Icc 0 Real.pi) (huv : u ≤ v) :
    tsF_x1 v ≤ tsF_x1 u := by
  unfold tsF_x1; nlinarith only [Real.strictAntiOn_cos.antitoneOn hu hv huv, tsF_hhx.1]

private lemma tsF_hx1_vals : tsF_x1 0 = tsF_ax ∧ tsF_x1 tsF_a1 = capX false ∧ tsF_x1 tsF_a2 = 1 / 2 ∧
    tsF_x1 tsF_a3 = 0 ∧ tsF_x1 tsF_a4 = -(1 : ℝ) / 2 ∧ tsF_x1 Real.pi = -capX false := by
  have hne : tsF_hx ≠ 0 := by linarith only [tsF_hhx.1]
  refine ⟨by unfold tsF_x1 tsF_mx tsF_hx; rw [Real.cos_zero]; ring,
          by unfold tsF_x1; rw [tsF_hcos_at.1]; unfold tsF_c1; rw [div_mul_cancel₀ _ hne]; ring,
          by unfold tsF_x1; rw [tsF_hcos_at.2.1]; unfold tsF_c2; rw [div_mul_cancel₀ _ hne]; ring,
          by unfold tsF_x1; rw [tsF_hcos_at.2.2.1]; unfold tsF_c3; rw [div_mul_cancel₀ _ hne]; ring,
          by unfold tsF_x1; rw [tsF_hcos_at.2.2.2]; unfold tsF_c4; rw [div_mul_cancel₀ _ hne]; ring,
          by unfold tsF_x1 tsF_mx tsF_hx; rw [Real.cos_pi]; ring⟩

private lemma tsF_hP1 : StrictAntiOn (fun α => shrinkTopMap (step6TopMap (tsPos false 0 α)) 0) (Set.Icc 0 tsF_a1) := by
  have hc1_gt : (6 : ℝ) / 10 < tsF_c1 := by unfold tsF_c1; rw [lt_div_iff₀ (by linarith only [tsF_hhx.1])]; linarith only [taXf_tbd.1, tsF_hmx.2, tsF_hhx.2]
  have ha1I : tsF_a1 ∈ Set.Icc 0 Real.pi := ⟨tsF_ha_ord.1.le, by linarith only [tsF_ha_ord.2.1, tsF_ha_ord.2.2.1, tsF_ha_ord.2.2.2.1, tsF_ha_ord.2.2.2.2]⟩
  refine tsFalse_p1 tsF_hhx tsF_hhy tsF_hR
    (fun α hα => ⟨hα.1, by linarith only [hα.2, ha1I.2]⟩)
    (fun α hα => ⟨tsF_hx1_vals.2.1.symm.trans_le (tsF_hx1_mono ⟨hα.1, by linarith only [hα.2, ha1I.2]⟩ ha1I hα.2),
                  (tsF_hx1_mono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hα.1, by linarith only [hα.2, ha1I.2]⟩ hα.1).trans
                    (by rw [tsF_hx1_vals.1]; linarith only [tsF_hax.2, taXt_tbd.1])⟩)
    (fun α hα => by
      have hI : α ∈ Set.Icc 0 Real.pi := ⟨hα.1.le, by linarith only [hα.2, ha1I.2]⟩
      exact ⟨lt_of_lt_of_le hc1_gt (tsF_hcos_at.1.symm.trans_le (Real.strictAntiOn_cos.antitoneOn hI ha1I hα.2.le)),
             Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith only [hα.2, tsF_ha_ord.2.1, tsF_ha_ord.2.2.1, tsF_ha_ord.2.2.2.1, tsF_ha_ord.2.2.2.2])⟩)
    (fun α hα => ⟨(tsF_hval α hα).1, (tsF_hval α hα).2.1⟩)

private lemma tsF_hP2 : StrictAntiOn (fun α => shrinkTopMap (step6TopMap (tsPos false 0 α)) 0) (Set.Icc tsF_a1 tsF_a2) := by
  have hc2_gt : -(1 : ℝ) / 100 < tsF_c2 := by unfold tsF_c2; rw [lt_div_iff₀ (by linarith only [tsF_hhx.1])]; linarith only [tsF_hmx.2, tsF_hhx.1]
  have hc1_lt : tsF_c1 < 71 / 100 := by unfold tsF_c1; rw [div_lt_iff₀ (by linarith only [tsF_hhx.1])]; linarith only [taXf_tbd.2, tsF_hmx.1, tsF_hhx.1]
  have ha1I : tsF_a1 ∈ Set.Icc 0 Real.pi := ⟨tsF_ha_ord.1.le, by linarith only [tsF_ha_ord.2.1, tsF_ha_ord.2.2.1, tsF_ha_ord.2.2.2.1, tsF_ha_ord.2.2.2.2]⟩
  have ha2I : tsF_a2 ∈ Set.Icc 0 Real.pi := ⟨by linarith only [tsF_ha_ord.1, tsF_ha_ord.2.1], by linarith only [tsF_ha_ord.2.2.1, tsF_ha_ord.2.2.2.1, tsF_ha_ord.2.2.2.2]⟩
  refine tsFalse_p2 tsF_hhx tsF_hhy tsF_hR
    (fun α hα => ⟨by linarith only [tsF_ha_ord.1, hα.1], by linarith only [ha2I.2, hα.2]⟩)
    (fun α hα => ⟨tsF_hx1_vals.2.2.1.symm.trans_le (tsF_hx1_mono ⟨by linarith only [tsF_ha_ord.1, hα.1], by linarith only [ha2I.2, hα.2]⟩ ha2I hα.2),
                  (tsF_hx1_mono ha1I ⟨by linarith only [tsF_ha_ord.1, hα.1], by linarith only [ha2I.2, hα.2]⟩ hα.1).trans_eq tsF_hx1_vals.2.1⟩)
    (fun α hα => by
      have hI : α ∈ Set.Icc 0 Real.pi := ⟨by linarith only [tsF_ha_ord.1, hα.1], by linarith only [ha2I.2, hα.2]⟩
      exact ⟨lt_of_lt_of_le hc2_gt (tsF_hcos_at.2.1.symm.trans_le (Real.strictAntiOn_cos.antitoneOn hI ha2I hα.2.le)),
             lt_of_le_of_lt ((Real.strictAntiOn_cos.antitoneOn ha1I hI hα.1.le).trans_eq tsF_hcos_at.1) hc1_lt⟩)
    (fun α hα => ⟨(tsF_hval α hα).1, (tsF_hval α hα).2.1⟩)

private lemma tsF_hP3 : StrictAntiOn (fun α => shrinkTopMap (step6TopMap (tsPos false 0 α)) 0) (Set.Icc tsF_a2 tsF_a3) := by
  have hc3_gt : -(2 : ℝ) / 10 < tsF_c3 := by unfold tsF_c3; rw [lt_div_iff₀ (by linarith only [tsF_hhx.1])]; linarith only [tsF_hmx.2, tsF_hhx.1]
  have hc2_lt : tsF_c2 < 1 / 10 := by unfold tsF_c2; rw [div_lt_iff₀ (by linarith only [tsF_hhx.1])]; linarith only [tsF_hmx.1, tsF_hhx.1]
  have ha2I : tsF_a2 ∈ Set.Icc 0 Real.pi := ⟨by linarith only [tsF_ha_ord.1, tsF_ha_ord.2.1], by linarith only [tsF_ha_ord.2.2.1, tsF_ha_ord.2.2.2.1, tsF_ha_ord.2.2.2.2]⟩
  have ha3I : tsF_a3 ∈ Set.Icc 0 Real.pi := ⟨by linarith only [tsF_ha_ord.1, tsF_ha_ord.2.1, tsF_ha_ord.2.2.1], by linarith only [tsF_ha_ord.2.2.2.1, tsF_ha_ord.2.2.2.2]⟩
  refine tsFalse_p3 tsF_hhx tsF_hhy tsF_hR
    (fun α hα => ⟨by linarith only [ha2I.1, hα.1], by linarith only [ha3I.2, hα.2]⟩)
    (fun α hα => ⟨tsF_hx1_vals.2.2.2.1.symm.trans_le (tsF_hx1_mono ⟨by linarith only [ha2I.1, hα.1], by linarith only [ha3I.2, hα.2]⟩ ha3I hα.2),
                  (tsF_hx1_mono ha2I ⟨by linarith only [ha2I.1, hα.1], by linarith only [ha3I.2, hα.2]⟩ hα.1).trans_eq tsF_hx1_vals.2.2.1⟩)
    (fun α hα => by
      have hI : α ∈ Set.Icc 0 Real.pi := ⟨by linarith only [ha2I.1, hα.1], by linarith only [ha3I.2, hα.2]⟩
      exact ⟨lt_of_lt_of_le hc3_gt (tsF_hcos_at.2.2.1.symm.trans_le (Real.strictAntiOn_cos.antitoneOn hI ha3I hα.2.le)),
             lt_of_le_of_lt ((Real.strictAntiOn_cos.antitoneOn ha2I hI hα.1.le).trans_eq tsF_hcos_at.2.1) hc2_lt⟩)
    (fun α hα => ⟨(tsF_hval α hα).1, (tsF_hval α hα).2.1, (tsF_hval α hα).2.2.2.2⟩)

private lemma tsF_hP4 : StrictAntiOn (fun α => shrinkTopMap (step6TopMap (tsPos false 0 α)) 0) (Set.Icc tsF_a3 tsF_a4) := by
  have hc4_gt : -(35 : ℝ) / 100 < tsF_c4 := by unfold tsF_c4; rw [lt_div_iff₀ (by linarith only [tsF_hhx.1])]; linarith only [tsF_hmx.2, tsF_hhx.1]
  have hc3_lt : tsF_c3 < 0 := div_neg_of_neg_of_pos (by linarith only [tsF_hmx.1]) (by linarith only [tsF_hhx.1])
  have ha3I : tsF_a3 ∈ Set.Icc 0 Real.pi := ⟨by linarith only [tsF_ha_ord.1, tsF_ha_ord.2.1, tsF_ha_ord.2.2.1], by linarith only [tsF_ha_ord.2.2.2.1, tsF_ha_ord.2.2.2.2]⟩
  have ha4I : tsF_a4 ∈ Set.Icc 0 Real.pi := ⟨by linarith only [tsF_ha_ord.1, tsF_ha_ord.2.1, tsF_ha_ord.2.2.1, tsF_ha_ord.2.2.2.1], tsF_ha_ord.2.2.2.2.le⟩
  refine tsFalse_p4 tsF_hhx tsF_hhy tsF_hR
    (fun α hα => ⟨by linarith only [ha3I.1, hα.1], by linarith only [ha4I.2, hα.2]⟩)
    (fun α hα => ⟨tsF_hx1_vals.2.2.2.2.1.symm.trans_le (tsF_hx1_mono ⟨by linarith only [ha3I.1, hα.1], by linarith only [ha4I.2, hα.2]⟩ ha4I hα.2),
                  (tsF_hx1_mono ha3I ⟨by linarith only [ha3I.1, hα.1], by linarith only [ha4I.2, hα.2]⟩ hα.1).trans_eq tsF_hx1_vals.2.2.2.1⟩)
    (fun α hα => by
      have hI : α ∈ Set.Icc 0 Real.pi := ⟨by linarith only [ha3I.1, hα.1], by linarith only [ha4I.2, hα.2]⟩
      exact ⟨lt_of_lt_of_le hc4_gt (tsF_hcos_at.2.2.2.symm.trans_le (Real.strictAntiOn_cos.antitoneOn hI ha4I hα.2.le)),
             lt_of_le_of_lt ((Real.strictAntiOn_cos.antitoneOn ha3I hI hα.1.le).trans_eq tsF_hcos_at.2.2.1) hc3_lt⟩)
    (fun α hα => ⟨(tsF_hval α hα).1, (tsF_hval α hα).2.1, (tsF_hval α hα).2.2.2.1, (tsF_hval α hα).2.2.2.2⟩)

private lemma tsF_hP5 : StrictAntiOn (fun α => shrinkTopMap (step6TopMap (tsPos false 0 α)) 0) (Set.Icc tsF_a4 Real.pi) := by
  have hc4_lt : tsF_c4 < -(25 : ℝ) / 100 := by unfold tsF_c4; rw [div_lt_iff₀ (by linarith only [tsF_hhx.1])]; linarith only [tsF_hmx.1, tsF_hhx.2]
  have ha4I : tsF_a4 ∈ Set.Icc 0 Real.pi := ⟨by linarith only [tsF_ha_ord.1, tsF_ha_ord.2.1, tsF_ha_ord.2.2.1, tsF_ha_ord.2.2.2.1], tsF_ha_ord.2.2.2.2.le⟩
  refine tsFalse_p5 tsF_hhx tsF_hhy tsF_hR
    (fun α hα => ⟨by linarith only [ha4I.1, hα.1], hα.2⟩)
    (fun α hα => ⟨tsF_hx1_vals.2.2.2.2.2.symm.trans_le (tsF_hx1_mono ⟨by linarith only [ha4I.1, hα.1], hα.2⟩ ⟨Real.pi_pos.le, le_rfl⟩ hα.2),
                  (tsF_hx1_mono ha4I ⟨by linarith only [ha4I.1, hα.1], hα.2⟩ hα.1).trans_eq tsF_hx1_vals.2.2.2.2.1⟩)
    (fun α hα => by
      have hI : α ∈ Set.Icc 0 Real.pi := ⟨by linarith only [ha4I.1, hα.1], hα.2.le⟩
      exact ⟨lt_of_le_of_lt ((Real.strictAntiOn_cos.antitoneOn ha4I hI hα.1.le).trans_eq tsF_hcos_at.2.2.2) hc4_lt,
             Real.sin_pos_of_pos_of_lt_pi (by linarith only [tsF_ha_ord.1, tsF_ha_ord.2.1, tsF_ha_ord.2.2.1, tsF_ha_ord.2.2.2.1, hα.1]) hα.2⟩)
    (fun α hα => ⟨(tsF_hval α hα).1, (tsF_hval α hα).2.1⟩)

private lemma strictAntiOn_ts_false :
    StrictAntiOn (fun α => shrinkTopMap (step6TopMap (tsPos false 0 α)) 0) (Set.Icc 0 Real.pi) :=
  strictAntiOn_union_Icc_top (strictAntiOn_union_Icc_top (strictAntiOn_union_Icc_top (strictAntiOn_union_Icc_top tsF_hP1 tsF_hP2) tsF_hP3) tsF_hP4) tsF_hP5

private lemma tsTrue_p1 {mx hx my hy R a b : ℝ}
    (hhx : -(383 : ℝ) / 100 < hx ∧ hx < -(380 : ℝ) / 100)
    (hhy : (217 : ℝ) / 100 < hy ∧ hy < 219 / 100)
    (hR : (439 : ℝ) / 100 < R ∧ R < 440 / 100)
    (hI : ∀ α ∈ Set.Icc a b, α ∈ Set.Icc 0 Real.pi)
    (hx_b : ∀ α ∈ Set.Icc a b, -capX true ≤ mx + Real.cos α * hx ∧ mx + Real.cos α * hx ≤ -capX false)
    (hcs : ∀ α ∈ Set.Ioo a b, (4 : ℝ) / 10 < Real.cos α ∧ 0 < Real.sin α)
    (hval : ∀ α ∈ Set.Icc 0 Real.pi,
      shrinkTopMap (step6TopMap (tsPos true 0 α)) 0 =
        phiX (mx + Real.cos α * hx) / (1 + (1 / 4 : ℝ) * (capZstar + R * Real.sin α -
          min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off +
          (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * (my + Real.cos α * hy))) ∧
      (10 : ℝ) < capZstar + R * Real.sin α - min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off +
        (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * (my + Real.cos α * hy)) :
    StrictMonoOn (fun α => shrinkTopMap (step6TopMap (tsPos true 0 α)) 0) (Set.Icc a b) := by
  have hcapXf_lo := taXf_tbd.1; have hcr := cRad_bounds_top
  let x1 : ℝ → ℝ := fun α => mx + Real.cos α * hx
  let y1 : ℝ → ℝ := fun α => my + Real.cos α * hy
  let u1 : ℝ → ℝ := fun α => -2 + (x1 α + cMid) / cRad
  let v1 : ℝ → ℝ := fun α => capZstar + R * Real.sin α - z2Off - (11 : ℝ) / 25 * y1 α
  have hdu : ∀ α, HasDerivAt u1 ((-hx * Real.sin α) / cRad) α := fun α => by
    have h1 : HasDerivAt x1 (-hx * Real.sin α) α := by
      convert (hasDerivAt_const α mx).add ((Real.hasDerivAt_cos α).mul_const hx) using 1; ring
    convert (hasDerivAt_const α (-2 : ℝ)).add ((h1.add (hasDerivAt_const α cMid)).div_const cRad) using 1; ring
  have hdv : ∀ α, HasDerivAt v1 (R * Real.cos α + (11 : ℝ) / 25 * hy * Real.sin α) α := fun α => by
    have h1 : HasDerivAt y1 (-hy * Real.sin α) α := by
      convert (hasDerivAt_const α my).add ((Real.hasDerivAt_cos α).mul_const hy) using 1; ring
    convert (((hasDerivAt_const α capZstar).add ((Real.hasDerivAt_sin α).const_mul R)).sub (hasDerivAt_const α z2Off)).sub
      (h1.const_mul ((11 : ℝ) / 25)) using 1; ring
  have hv_eq : ∀ α ∈ Set.Icc a b,
      capZstar + R * Real.sin α - min 1 (max 0 (-2 * x1 α)) * z2Off +
        (11 : ℝ) / 25 * min 1 (max (-1) (2 * x1 α)) * y1 α = v1 α := fun α hα => by
    have hxhi := (hx_b α hα).2
    dsimp only [v1]
    rw [max_eq_right (by linarith only [hxhi, hcapXf_lo] : 0 ≤ -2 * x1 α), min_eq_left (by linarith only [hxhi, hcapXf_lo] : 1 ≤ -2 * x1 α),
      max_eq_left (by linarith only [hxhi, hcapXf_lo] : 2 * x1 α ≤ -1), min_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    ring
  exact strictMonoOn_of_hasDerivAt_pos (g := fun α => u1 α / (1 + (1 / 4 : ℝ) * v1 α))
    (fun α hα => by
      rw [(hval α (hI α hα)).1, hv_eq α hα, phiX_neg_mid_band (hx_b α hα).1 (hx_b α hα).2])
    (fun α hα => by
      have hvgt : (10 : ℝ) < v1 α := hv_eq α hα ▸ (hval α (hI α hα)).2
      exact hasDerivAt_div_lamY (u' := fun t => (-hx * Real.sin t) / cRad)
        (v' := fun t => R * Real.cos t + (11 : ℝ) / 25 * hy * Real.sin t) (hdu α) (hdv α) (by linarith only [hvgt]))
    (fun α hα => by
      have hαc : α ∈ Set.Icc a b := ⟨hα.1.le, hα.2.le⟩
      have hαI := hI α hαc
      have hcs' := hcs α hα
      have hv_gt : (10 : ℝ) < v1 α := hv_eq α hαc ▸ (hval α hαI).2
      have hu_le : u1 α ≤ -1 := by
        rw [show u1 α = phiX (x1 α) from (phiX_neg_mid_band (hx_b α hαc).1 (hx_b α hαc).2).symm,
          show (-1 : ℝ) = phiX (-capX false) by rw [phiX_neg, phiX_capX_false]]
        exact strictMono_phiX.monotone (hx_b α hαc).2
      refine div_pos ?_ (sq_pos_of_pos (by linarith only [hv_gt]))
      have hterm1 : 0 < (-hx * Real.sin α) / cRad := div_pos (by nlinarith only [hhx.2, hcs'.2]) (by linarith only [hcr.1])
      have hdv_pos : 0 < R * Real.cos α + (11 : ℝ) / 25 * hy * Real.sin α := by
        nlinarith only [hR.1, hcs'.1, hhy.1, hcs'.2]
      nlinarith only [hterm1, hv_gt, hu_le, hdv_pos])

private lemma tsTrue_p2 {mx hx my hy R a b : ℝ}
    (hhx : -(383 : ℝ) / 100 < hx ∧ hx < -(380 : ℝ) / 100)
    (hhy : (217 : ℝ) / 100 < hy ∧ hy < 219 / 100)
    (hR : (439 : ℝ) / 100 < R ∧ R < 440 / 100)
    (hI : ∀ α ∈ Set.Icc a b, α ∈ Set.Icc 0 Real.pi)
    (hx_b : ∀ α ∈ Set.Icc a b, -capX false ≤ mx + Real.cos α * hx ∧ mx + Real.cos α * hx ≤ -(1 : ℝ) / 2)
    (hcos : ∀ α ∈ Set.Ioo a b, -(15 : ℝ) / 100 < Real.cos α ∧ Real.cos α < 50 / 100)
    (hval : ∀ α ∈ Set.Icc 0 Real.pi,
      shrinkTopMap (step6TopMap (tsPos true 0 α)) 0 =
        phiX (mx + Real.cos α * hx) / (1 + (1 / 4 : ℝ) * (capZstar + R * Real.sin α -
          min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off +
          (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * (my + Real.cos α * hy))) ∧
      (10 : ℝ) < capZstar + R * Real.sin α - min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off +
        (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * (my + Real.cos α * hy)) :
    StrictMonoOn (fun α => shrinkTopMap (step6TopMap (tsPos true 0 α)) 0) (Set.Icc a b) := by
  have hcapXf_lo := taXf_tbd.1; have hcapXf_hi := taXf_tbd.2
  let x1 : ℝ → ℝ := fun α => mx + Real.cos α * hx
  let y1 : ℝ → ℝ := fun α => my + Real.cos α * hy
  let u2 : ℝ → ℝ := fun α => x1 α / capX false
  let v2 : ℝ → ℝ := fun α => capZstar + R * Real.sin α - z2Off - (11 : ℝ) / 25 * y1 α
  have hdu : ∀ α, HasDerivAt u2 ((-hx * Real.sin α) / capX false) α := fun α => by
    have h1 : HasDerivAt x1 (-hx * Real.sin α) α := by
      convert (hasDerivAt_const α mx).add ((Real.hasDerivAt_cos α).mul_const hx) using 1; ring
    exact h1.div_const (capX false)
  have hdv : ∀ α, HasDerivAt v2 (R * Real.cos α + (11 : ℝ) / 25 * hy * Real.sin α) α := fun α => by
    have h1 : HasDerivAt y1 (-hy * Real.sin α) α := by
      convert (hasDerivAt_const α my).add ((Real.hasDerivAt_cos α).mul_const hy) using 1; ring
    convert (((hasDerivAt_const α capZstar).add ((Real.hasDerivAt_sin α).const_mul R)).sub (hasDerivAt_const α z2Off)).sub
      (h1.const_mul ((11 : ℝ) / 25)) using 1; ring
  have hv_eq : ∀ α ∈ Set.Icc a b,
      capZstar + R * Real.sin α - min 1 (max 0 (-2 * x1 α)) * z2Off +
        (11 : ℝ) / 25 * min 1 (max (-1) (2 * x1 α)) * y1 α = v2 α := fun α hα => by
    have hxhi := (hx_b α hα).2
    dsimp only [v2]
    rw [max_eq_right (by linarith only [hxhi] : 0 ≤ -2 * x1 α), min_eq_left (by linarith only [hxhi] : 1 ≤ -2 * x1 α),
      max_eq_left (by linarith only [hxhi] : 2 * x1 α ≤ -1), min_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    ring
  exact strictMonoOn_of_hasDerivAt_pos (g := fun α => u2 α / (1 + (1 / 4 : ℝ) * v2 α))
    (fun α hα => by
      rw [(hval α (hI α hα)).1, hv_eq α hα]
      rw [phiX_small_band_top (abs_le.mpr ⟨(hx_b α hα).1, by linarith only [hcapXf_lo, (hx_b α hα).2]⟩)])
    (fun α hα => by
      have hvgt : (10 : ℝ) < v2 α := hv_eq α hα ▸ (hval α (hI α hα)).2
      exact hasDerivAt_div_lamY (u' := fun t => (-hx * Real.sin t) / capX false)
        (v' := fun t => R * Real.cos t + (11 : ℝ) / 25 * hy * Real.sin t) (hdu α) (hdv α) (by linarith only [hvgt]))
    (fun α hα => by
      have hαc : α ∈ Set.Icc a b := ⟨hα.1.le, hα.2.le⟩
      have hαI := hI α hαc
      have hc := hcos α hα
      have hsin_gt : (85 : ℝ) / 100 < Real.sin α := by
        have hcs := Real.cos_sq_add_sin_sq α; have hsp := Real.sin_nonneg_of_nonneg_of_le_pi hαI.1 hαI.2
        nlinarith only [hcs, hsp, hc.1, hc.2]
      have hv_gt : (10 : ℝ) < v2 α := hv_eq α hαc ▸ (hval α hαI).2
      have hu_b : -1 ≤ u2 α ∧ u2 α < 0 :=
        ⟨(le_div_iff₀ (by linarith only [hcapXf_lo])).mpr (by linarith only [(hx_b α hαc).1]),
         div_neg_of_neg_of_pos (by linarith only [(hx_b α hαc).2]) (by linarith only [hcapXf_lo])⟩
      refine div_pos ?_ (sq_pos_of_pos (by linarith only [hv_gt]))
      have hterm1 : (11 : ℝ) / 10 < (-hx * Real.sin α) / capX false := by
        rw [lt_div_iff₀ (by linarith only [hcapXf_lo])]; nlinarith only [hhx.2, hcapXf_hi, hsin_gt]
      have hdv_pos : 0 < R * Real.cos α + (11 : ℝ) / 25 * hy * Real.sin α := by
        nlinarith only [hR.1, hR.2, hc.1, hhy.1, hsin_gt]
      nlinarith only [hterm1, hv_gt, hu_b.1, hu_b.2, hdv_pos])

private lemma tsTrue_p3 {mx hx my hy R a b : ℝ}
    (hhx : -(383 : ℝ) / 100 < hx ∧ hx < -(380 : ℝ) / 100)
    (hhy : (217 : ℝ) / 100 < hy ∧ hy < 219 / 100)
    (hR : (439 : ℝ) / 100 < R ∧ R < 440 / 100)
    (hI : ∀ α ∈ Set.Icc a b, α ∈ Set.Icc 0 Real.pi)
    (hx_b : ∀ α ∈ Set.Icc a b, -(1 : ℝ) / 2 ≤ mx + Real.cos α * hx ∧ mx + Real.cos α * hx ≤ 0)
    (hcos : ∀ α ∈ Set.Ioo a b, -(3 : ℝ) / 10 < Real.cos α ∧ Real.cos α < 0)
    (hval : ∀ α ∈ Set.Icc 0 Real.pi,
      shrinkTopMap (step6TopMap (tsPos true 0 α)) 0 =
        phiX (mx + Real.cos α * hx) / (1 + (1 / 4 : ℝ) * (capZstar + R * Real.sin α -
          min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off +
          (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * (my + Real.cos α * hy))) ∧
      (10 : ℝ) < capZstar + R * Real.sin α - min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off +
        (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * (my + Real.cos α * hy) ∧
      (3 : ℝ) / 10 < my + Real.cos α * hy) :
    StrictMonoOn (fun α => shrinkTopMap (step6TopMap (tsPos true 0 α)) 0) (Set.Icc a b) := by
  have hcapXf_lo := taXf_tbd.1; have hcapXf_hi := taXf_tbd.2; have hz2_lo := tbZ2_tbd.1
  let x1 : ℝ → ℝ := fun α => mx + Real.cos α * hx
  let y1 : ℝ → ℝ := fun α => my + Real.cos α * hy
  let u3 : ℝ → ℝ := fun α => x1 α / capX false
  let v3 : ℝ → ℝ := fun α => capZstar + R * Real.sin α + 2 * x1 α * z2Off + (22 : ℝ) / 25 * x1 α * y1 α
  have hdu : ∀ α, HasDerivAt u3 ((-hx * Real.sin α) / capX false) α := fun α => by
    have h1 : HasDerivAt x1 (-hx * Real.sin α) α := by
      convert (hasDerivAt_const α mx).add ((Real.hasDerivAt_cos α).mul_const hx) using 1; ring
    exact h1.div_const (capX false)
  have hdv : ∀ α, HasDerivAt v3 (R * Real.cos α + 2 * (-hx * Real.sin α) * z2Off +
      (22 : ℝ) / 25 * (-hx * Real.sin α * y1 α + x1 α * (-hy * Real.sin α))) α := fun α => by
    have h1 : HasDerivAt x1 (-hx * Real.sin α) α := by
      convert (hasDerivAt_const α mx).add ((Real.hasDerivAt_cos α).mul_const hx) using 1; ring
    have h2 : HasDerivAt y1 (-hy * Real.sin α) α := by
      convert (hasDerivAt_const α my).add ((Real.hasDerivAt_cos α).mul_const hy) using 1; ring
    convert (((hasDerivAt_const α capZstar).add ((Real.hasDerivAt_sin α).const_mul R)).add
      ((h1.const_mul 2).mul_const z2Off)).add ((h1.const_mul ((22 : ℝ) / 25)).mul h2) using 1; ring
  have hv_eq : ∀ α ∈ Set.Icc a b,
      capZstar + R * Real.sin α - min 1 (max 0 (-2 * x1 α)) * z2Off +
        (11 : ℝ) / 25 * min 1 (max (-1) (2 * x1 α)) * y1 α = v3 α := fun α hα => by
    have hxlo := (hx_b α hα).1; have hxhi := (hx_b α hα).2
    dsimp only [v3]
    rw [max_eq_right (by linarith only [hxhi] : 0 ≤ -2 * x1 α), min_eq_right (by linarith only [hxlo] : -2 * x1 α ≤ 1),
      max_eq_right (by linarith only [hxlo] : (-1 : ℝ) ≤ 2 * x1 α), min_eq_right (by linarith only [hxhi] : 2 * x1 α ≤ 1)]
    ring
  exact strictMonoOn_of_hasDerivAt_pos (g := fun α => u3 α / (1 + (1 / 4 : ℝ) * v3 α))
    (fun α hα => by
      rw [(hval α (hI α hα)).1, hv_eq α hα]
      rw [phiX_small_band_top (abs_le.mpr ⟨by linarith only [hcapXf_lo, (hx_b α hα).1], by linarith only [hcapXf_lo, (hx_b α hα).2]⟩)])
    (fun α hα => by
      have hvgt : (10 : ℝ) < v3 α := hv_eq α hα ▸ (hval α (hI α hα)).2.1
      exact hasDerivAt_div_lamY (u' := fun t => (-hx * Real.sin t) / capX false)
        (v' := fun t => R * Real.cos t + 2 * (-hx * Real.sin t) * z2Off + (22 : ℝ) / 25 * (-hx * Real.sin t * y1 t + x1 t * (-hy * Real.sin t)))
        (hdu α) (hdv α) (by linarith only [hvgt]))
    (fun α hα => by
      have hαc : α ∈ Set.Icc a b := ⟨hα.1.le, hα.2.le⟩
      have hαI := hI α hαc
      have hc := hcos α hα
      have hsin_gt : (9 : ℝ) / 10 < Real.sin α := by
        have hcs := Real.cos_sq_add_sin_sq α; have hsp := Real.sin_nonneg_of_nonneg_of_le_pi hαI.1 hαI.2
        nlinarith only [hcs, hsp, hc.1, hc.2]
      have hv_gt : (10 : ℝ) < v3 α := hv_eq α hαc ▸ (hval α hαI).2.1
      have hu_b : -(1 : ℝ) / 5 < u3 α ∧ u3 α ≤ 0 :=
        ⟨(lt_div_iff₀ (by linarith only [hcapXf_lo])).mpr (by linarith only [(hx_b α hαc).1, hcapXf_lo]),
         div_nonpos_of_nonpos_of_nonneg (hx_b α hαc).2 (by linarith only [hcapXf_lo])⟩
      have hy_lb : (3 : ℝ) / 10 < y1 α := (hval α hαI).2.2
      refine div_pos ?_ (sq_pos_of_pos (by linarith only [hv_gt]))
      have hterm1 : (12 : ℝ) / 10 < (-hx * Real.sin α) / capX false := by
        rw [lt_div_iff₀ (by linarith only [hcapXf_lo])]; nlinarith only [hhx.2, hcapXf_hi, hsin_gt]
      have hrc : -(2 : ℝ) < R * Real.cos α := by nlinarith only [hR.1, hR.2, hc.1]
      have hxz : 0 < 2 * (-hx * Real.sin α) * z2Off := by
        have h1 : 0 < -hx * Real.sin α := by nlinarith only [hhx.2, hsin_gt]
        nlinarith only [h1, hz2_lo]
      have hxy1 : 0 < -hx * Real.sin α * y1 α := by
        have h1 : 0 < -hx * Real.sin α := by nlinarith only [hhx.2, hsin_gt]
        nlinarith only [h1, hy_lb]
      have hxy2 : 0 ≤ x1 α * (-hy * Real.sin α) := by
        have h1 : -hy * Real.sin α < 0 := by nlinarith only [hhy.1, hsin_gt]
        nlinarith only [h1, (hx_b α hαc).2]
      have hdv_lb : -(2 : ℝ) < R * Real.cos α + 2 * (-hx * Real.sin α) * z2Off +
          (22 : ℝ) / 25 * (-hx * Real.sin α * y1 α + x1 α * (-hy * Real.sin α)) := by
        linarith only [hrc, hxz, hxy1, hxy2]
      nlinarith only [hterm1, hv_gt, hu_b.1, hu_b.2, hdv_lb])

private lemma tsTrue_p4 {mx hx my hy R a b : ℝ}
    (hhx : -(383 : ℝ) / 100 < hx ∧ hx < -(380 : ℝ) / 100)
    (hhy : (217 : ℝ) / 100 < hy ∧ hy < 219 / 100)
    (hR : (439 : ℝ) / 100 < R ∧ R < 440 / 100)
    (hI : ∀ α ∈ Set.Icc a b, α ∈ Set.Icc 0 Real.pi)
    (hx_b : ∀ α ∈ Set.Icc a b, 0 ≤ mx + Real.cos α * hx ∧ mx + Real.cos α * hx ≤ 1 / 2)
    (hcos : ∀ α ∈ Set.Ioo a b, -(4 : ℝ) / 10 < Real.cos α ∧ Real.cos α < 0)
    (hval : ∀ α ∈ Set.Icc 0 Real.pi,
      shrinkTopMap (step6TopMap (tsPos true 0 α)) 0 =
        phiX (mx + Real.cos α * hx) / (1 + (1 / 4 : ℝ) * (capZstar + R * Real.sin α -
          min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off +
          (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * (my + Real.cos α * hy))) ∧
      (10 : ℝ) < capZstar + R * Real.sin α - min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off +
        (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * (my + Real.cos α * hy) ∧
      (3 : ℝ) / 10 < my + Real.cos α * hy ∧ my + Real.cos α * hy < 5) :
    StrictMonoOn (fun α => shrinkTopMap (step6TopMap (tsPos true 0 α)) 0) (Set.Icc a b) := by
  have hcapXf_lo := taXf_tbd.1; have hcapXf_hi := taXf_tbd.2
  let x1 : ℝ → ℝ := fun α => mx + Real.cos α * hx
  let y1 : ℝ → ℝ := fun α => my + Real.cos α * hy
  let u4 : ℝ → ℝ := fun α => x1 α / capX false
  let v4 : ℝ → ℝ := fun α => capZstar + R * Real.sin α + (22 : ℝ) / 25 * x1 α * y1 α
  have hdu : ∀ α, HasDerivAt u4 ((-hx * Real.sin α) / capX false) α := fun α => by
    have h1 : HasDerivAt x1 (-hx * Real.sin α) α := by
      convert (hasDerivAt_const α mx).add ((Real.hasDerivAt_cos α).mul_const hx) using 1; ring
    exact h1.div_const (capX false)
  have hdv : ∀ α, HasDerivAt v4 (R * Real.cos α + (22 : ℝ) / 25 * (-hx * Real.sin α * y1 α + x1 α * (-hy * Real.sin α))) α := fun α => by
    have h1 : HasDerivAt x1 (-hx * Real.sin α) α := by
      convert (hasDerivAt_const α mx).add ((Real.hasDerivAt_cos α).mul_const hx) using 1; ring
    have h2 : HasDerivAt y1 (-hy * Real.sin α) α := by
      convert (hasDerivAt_const α my).add ((Real.hasDerivAt_cos α).mul_const hy) using 1; ring
    convert ((hasDerivAt_const α capZstar).add ((Real.hasDerivAt_sin α).const_mul R)).add ((h1.const_mul ((22 : ℝ) / 25)).mul h2) using 1; ring
  have hv_eq : ∀ α ∈ Set.Icc a b,
      capZstar + R * Real.sin α - min 1 (max 0 (-2 * x1 α)) * z2Off +
        (11 : ℝ) / 25 * min 1 (max (-1) (2 * x1 α)) * y1 α = v4 α := fun α hα => by
    have hxlo := (hx_b α hα).1; have hxhi := (hx_b α hα).2
    dsimp only [v4]
    rw [max_eq_left (by linarith only [hxlo] : -2 * x1 α ≤ 0), min_eq_right zero_le_one,
      max_eq_right (by linarith only [hxlo] : (-1 : ℝ) ≤ 2 * x1 α), min_eq_right (by linarith only [hxhi] : 2 * x1 α ≤ 1)]
    ring
  exact strictMonoOn_of_hasDerivAt_pos (g := fun α => u4 α / (1 + (1 / 4 : ℝ) * v4 α))
    (fun α hα => by
      rw [(hval α (hI α hα)).1, hv_eq α hα]
      rw [phiX_small_band_top (abs_le.mpr ⟨by linarith only [hcapXf_lo, (hx_b α hα).1], by linarith only [hcapXf_lo, (hx_b α hα).2]⟩)])
    (fun α hα => by
      have hvgt : (10 : ℝ) < v4 α := hv_eq α hα ▸ (hval α (hI α hα)).2.1
      exact hasDerivAt_div_lamY (u' := fun t => (-hx * Real.sin t) / capX false)
        (v' := fun t => R * Real.cos t + (22 : ℝ) / 25 * (-hx * Real.sin t * y1 t + x1 t * (-hy * Real.sin t)))
        (hdu α) (hdv α) (by linarith only [hvgt]))
    (fun α hα => by
      have hαc : α ∈ Set.Icc a b := ⟨hα.1.le, hα.2.le⟩
      have hαI := hI α hαc
      have hc := hcos α hα
      have hsin_gt : (9 : ℝ) / 10 < Real.sin α := by
        have hcs := Real.cos_sq_add_sin_sq α; have hsp := Real.sin_nonneg_of_nonneg_of_le_pi hαI.1 hαI.2
        nlinarith only [hcs, hsp, hc.1, hc.2]
      have hsin1 := Real.sin_le_one α
      have hv_gt : (10 : ℝ) < v4 α := hv_eq α hαc ▸ (hval α hαI).2.1
      have hu_b : 0 ≤ u4 α ∧ u4 α < 1 / 5 :=
        ⟨div_nonneg (hx_b α hαc).1 (by linarith only [hcapXf_lo]),
         (div_lt_iff₀ (by linarith only [hcapXf_lo])).mpr (by linarith only [(hx_b α hαc).2, hcapXf_lo])⟩
      have hy_b := (hval α hαI).2.2
      refine div_pos ?_ (sq_pos_of_pos (by linarith only [hv_gt]))
      have hterm1 : (12 : ℝ) / 10 < (-hx * Real.sin α) / capX false := by
        rw [lt_div_iff₀ (by linarith only [hcapXf_lo])]; nlinarith only [hhx.2, hcapXf_hi, hsin_gt]
      have hrc : R * Real.cos α < 0 := by nlinarith only [hR.1, hc.2]
      have hxy1 : -hx * Real.sin α * y1 α < 20 := by
        have h1 : -hx * Real.sin α < 39 / 10 := by nlinarith only [hhx.1, hsin1, hsin_gt]
        have h2 : 0 < -hx * Real.sin α := by nlinarith only [hhx.2, hsin_gt]
        nlinarith only [h1, h2, hy_b.1, hy_b.2]
      have hxy2 : x1 α * (-hy * Real.sin α) ≤ 0 := by
        have h1 : -hy * Real.sin α < 0 := by nlinarith only [hhy.1, hsin_gt]
        nlinarith only [h1, (hx_b α hαc).1]
      have hdv_ub : R * Real.cos α + (22 : ℝ) / 25 * (-hx * Real.sin α * y1 α + x1 α * (-hy * Real.sin α)) < 20 := by
        linarith only [hrc, hxy1, hxy2]
      nlinarith only [hterm1, hv_gt, hu_b.1, hu_b.2, hdv_ub])

private lemma tsTrue_p5 {mx hx my hy R a b : ℝ}
    (hhx : -(383 : ℝ) / 100 < hx ∧ hx < -(380 : ℝ) / 100)
    (hhy : (217 : ℝ) / 100 < hy ∧ hy < 219 / 100)
    (hR : (439 : ℝ) / 100 < R ∧ R < 440 / 100)
    (hI : ∀ α ∈ Set.Icc a b, α ∈ Set.Icc 0 Real.pi)
    (hx_b : ∀ α ∈ Set.Icc a b, (1 : ℝ) / 2 ≤ mx + Real.cos α * hx ∧ mx + Real.cos α * hx ≤ capX false)
    (hcs : ∀ α ∈ Set.Ioo a b, Real.cos α < -(3 : ℝ) / 10 ∧ 0 < Real.sin α)
    (hval : ∀ α ∈ Set.Icc 0 Real.pi,
      shrinkTopMap (step6TopMap (tsPos true 0 α)) 0 =
        phiX (mx + Real.cos α * hx) / (1 + (1 / 4 : ℝ) * (capZstar + R * Real.sin α -
          min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off +
          (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * (my + Real.cos α * hy))) ∧
      (10 : ℝ) < capZstar + R * Real.sin α - min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off +
        (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * (my + Real.cos α * hy)) :
    StrictMonoOn (fun α => shrinkTopMap (step6TopMap (tsPos true 0 α)) 0) (Set.Icc a b) := by
  have hcapXf_lo := taXf_tbd.1
  let x1 : ℝ → ℝ := fun α => mx + Real.cos α * hx
  let y1 : ℝ → ℝ := fun α => my + Real.cos α * hy
  let u5 : ℝ → ℝ := fun α => x1 α / capX false
  let v5 : ℝ → ℝ := fun α => capZstar + R * Real.sin α + (11 : ℝ) / 25 * y1 α
  have hdu : ∀ α, HasDerivAt u5 ((-hx * Real.sin α) / capX false) α := fun α => by
    have h1 : HasDerivAt x1 (-hx * Real.sin α) α := by
      convert (hasDerivAt_const α mx).add ((Real.hasDerivAt_cos α).mul_const hx) using 1; ring
    exact h1.div_const (capX false)
  have hdv : ∀ α, HasDerivAt v5 (R * Real.cos α - (11 : ℝ) / 25 * hy * Real.sin α) α := fun α => by
    have h1 : HasDerivAt y1 (-hy * Real.sin α) α := by
      convert (hasDerivAt_const α my).add ((Real.hasDerivAt_cos α).mul_const hy) using 1; ring
    convert ((hasDerivAt_const α capZstar).add ((Real.hasDerivAt_sin α).const_mul R)).add (h1.const_mul ((11 : ℝ) / 25)) using 1; ring
  have hv_eq : ∀ α ∈ Set.Icc a b,
      capZstar + R * Real.sin α - min 1 (max 0 (-2 * x1 α)) * z2Off +
        (11 : ℝ) / 25 * min 1 (max (-1) (2 * x1 α)) * y1 α = v5 α := fun α hα => by
    have hxlo := (hx_b α hα).1
    dsimp only [v5]
    rw [max_eq_left (by linarith only [hxlo] : -2 * x1 α ≤ 0), min_eq_right zero_le_one,
      max_eq_right (by linarith only [hxlo] : (-1 : ℝ) ≤ 2 * x1 α), min_eq_left (by linarith only [hxlo] : 1 ≤ 2 * x1 α)]
    simp only [zero_mul, sub_zero, mul_one]
  exact strictMonoOn_of_hasDerivAt_pos (g := fun α => u5 α / (1 + (1 / 4 : ℝ) * v5 α))
    (fun α hα => by
      rw [(hval α (hI α hα)).1, hv_eq α hα]
      rw [phiX_small_band_top (abs_le.mpr ⟨by linarith only [hcapXf_lo, (hx_b α hα).1], (hx_b α hα).2⟩)])
    (fun α hα => by
      have hvgt : (10 : ℝ) < v5 α := hv_eq α hα ▸ (hval α (hI α hα)).2
      exact hasDerivAt_div_lamY (u' := fun t => (-hx * Real.sin t) / capX false)
        (v' := fun t => R * Real.cos t - (11 : ℝ) / 25 * hy * Real.sin t) (hdu α) (hdv α) (by linarith only [hvgt]))
    (fun α hα => by
      have hαc : α ∈ Set.Icc a b := ⟨hα.1.le, hα.2.le⟩
      have hαI := hI α hαc
      have hcs' := hcs α hα
      have hv_gt : (10 : ℝ) < v5 α := hv_eq α hαc ▸ (hval α hαI).2
      have hu_pos : 0 < u5 α := div_pos (by linarith only [(hx_b α hαc).1]) (by linarith only [hcapXf_lo])
      refine div_pos ?_ (sq_pos_of_pos (by linarith only [hv_gt]))
      have hterm1 : 0 < (-hx * Real.sin α) / capX false := div_pos (by nlinarith only [hhx.2, hcs'.2]) (by linarith only [hcapXf_lo])
      have hdv_neg : R * Real.cos α - (11 : ℝ) / 25 * hy * Real.sin α < 0 := by
        nlinarith only [hR.1, hcs'.1, hhy.1, hcs'.2]
      nlinarith only [hterm1, hv_gt, hu_pos, hdv_neg])

private lemma tsTrue_p6 {mx hx my hy R a b : ℝ}
    (hhx : -(383 : ℝ) / 100 < hx ∧ hx < -(380 : ℝ) / 100)
    (hhy : (217 : ℝ) / 100 < hy ∧ hy < 219 / 100)
    (hR : (439 : ℝ) / 100 < R ∧ R < 440 / 100)
    (hI : ∀ α ∈ Set.Icc a b, α ∈ Set.Icc 0 Real.pi)
    (hx_b : ∀ α ∈ Set.Icc a b, capX false ≤ mx + Real.cos α * hx ∧ mx + Real.cos α * hx ≤ capX true)
    (hcs : ∀ α ∈ Set.Ioo a b, Real.cos α < -(9 : ℝ) / 10 ∧ 0 < Real.sin α)
    (hval : ∀ α ∈ Set.Icc 0 Real.pi,
      shrinkTopMap (step6TopMap (tsPos true 0 α)) 0 =
        phiX (mx + Real.cos α * hx) / (1 + (1 / 4 : ℝ) * (capZstar + R * Real.sin α -
          min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off +
          (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * (my + Real.cos α * hy))) ∧
      (10 : ℝ) < capZstar + R * Real.sin α - min 1 (max 0 (-2 * (mx + Real.cos α * hx))) * z2Off +
        (11 : ℝ) / 25 * min 1 (max (-1) (2 * (mx + Real.cos α * hx))) * (my + Real.cos α * hy)) :
    StrictMonoOn (fun α => shrinkTopMap (step6TopMap (tsPos true 0 α)) 0) (Set.Icc a b) := by
  have hcapXf_lo := taXf_tbd.1; have hcr := cRad_bounds_top
  let x1 : ℝ → ℝ := fun α => mx + Real.cos α * hx
  let y1 : ℝ → ℝ := fun α => my + Real.cos α * hy
  let u6 : ℝ → ℝ := fun α => 2 + (x1 α - cMid) / cRad
  let v6 : ℝ → ℝ := fun α => capZstar + R * Real.sin α + (11 : ℝ) / 25 * y1 α
  have hdu : ∀ α, HasDerivAt u6 ((-hx * Real.sin α) / cRad) α := fun α => by
    have h1 : HasDerivAt x1 (-hx * Real.sin α) α := by
      convert (hasDerivAt_const α mx).add ((Real.hasDerivAt_cos α).mul_const hx) using 1; ring
    convert (hasDerivAt_const α (2 : ℝ)).add ((h1.sub (hasDerivAt_const α cMid)).div_const cRad) using 1; ring
  have hdv : ∀ α, HasDerivAt v6 (R * Real.cos α - (11 : ℝ) / 25 * hy * Real.sin α) α := fun α => by
    have h1 : HasDerivAt y1 (-hy * Real.sin α) α := by
      convert (hasDerivAt_const α my).add ((Real.hasDerivAt_cos α).mul_const hy) using 1; ring
    convert ((hasDerivAt_const α capZstar).add ((Real.hasDerivAt_sin α).const_mul R)).add (h1.const_mul ((11 : ℝ) / 25)) using 1; ring
  have hv_eq : ∀ α ∈ Set.Icc a b,
      capZstar + R * Real.sin α - min 1 (max 0 (-2 * x1 α)) * z2Off +
        (11 : ℝ) / 25 * min 1 (max (-1) (2 * x1 α)) * y1 α = v6 α := fun α hα => by
    have hxlo := (hx_b α hα).1
    dsimp only [v6]
    rw [max_eq_left (by linarith only [hxlo, hcapXf_lo] : -2 * x1 α ≤ 0), min_eq_right zero_le_one,
      max_eq_right (by linarith only [hxlo, hcapXf_lo] : (-1 : ℝ) ≤ 2 * x1 α), min_eq_left (by linarith only [hxlo, hcapXf_lo] : 1 ≤ 2 * x1 α)]
    simp only [zero_mul, sub_zero, mul_one]
  exact strictMonoOn_of_hasDerivAt_pos (g := fun α => u6 α / (1 + (1 / 4 : ℝ) * v6 α))
    (fun α hα => by
      rw [(hval α (hI α hα)).1, hv_eq α hα, phiX_mid_band (hx_b α hα).1 (hx_b α hα).2])
    (fun α hα => by
      have hvgt : (10 : ℝ) < v6 α := hv_eq α hα ▸ (hval α (hI α hα)).2
      exact hasDerivAt_div_lamY (u' := fun t => (-hx * Real.sin t) / cRad)
        (v' := fun t => R * Real.cos t - (11 : ℝ) / 25 * hy * Real.sin t) (hdu α) (hdv α) (by linarith only [hvgt]))
    (fun α hα => by
      have hαc : α ∈ Set.Icc a b := ⟨hα.1.le, hα.2.le⟩
      have hαI := hI α hαc
      have hcs' := hcs α hα
      have hv_gt : (10 : ℝ) < v6 α := hv_eq α hαc ▸ (hval α hαI).2
      have hu_ge : (1 : ℝ) ≤ u6 α := by
        rw [show u6 α = phiX (x1 α) from (phiX_mid_band (hx_b α hαc).1 (hx_b α hαc).2).symm, ← phiX_capX_false]
        exact strictMono_phiX.monotone (hx_b α hαc).1
      refine div_pos ?_ (sq_pos_of_pos (by linarith only [hv_gt]))
      have hterm1 : 0 < (-hx * Real.sin α) / cRad := div_pos (by nlinarith only [hhx.2, hcs'.2]) (by linarith only [hcr.1])
      have hdv_neg : R * Real.cos α - (11 : ℝ) / 25 * hy * Real.sin α < 0 := by
        nlinarith only [hR.1, hcs'.1, hhy.1, hcs'.2]
      nlinarith only [hterm1, hv_gt, hu_ge, hdv_neg])

private noncomputable def tsT_bx : ℝ := capX false * Real.cos capDelta - capY false * Real.sin capDelta
private noncomputable def tsT_by : ℝ := -(capX false * Real.sin capDelta + capY false * Real.cos capDelta)
private noncomputable def tsT_mx : ℝ := (-capX true + tsT_bx) / 2
private noncomputable def tsT_hx : ℝ := (-capX true - tsT_bx) / 2
private noncomputable def tsT_my : ℝ := (capY true + tsT_by) / 2
private noncomputable def tsT_hy : ℝ := (capY true - tsT_by) / 2
private noncomputable def tsT_R : ℝ := capNormUp true / 2
private noncomputable def tsT_x1 (α : ℝ) : ℝ := tsT_mx + Real.cos α * tsT_hx
private noncomputable def tsT_y1 (α : ℝ) : ℝ := tsT_my + Real.cos α * tsT_hy
private noncomputable def tsT_z3 (α : ℝ) : ℝ :=
  capZstar + tsT_R * Real.sin α - min 1 (max 0 (-2 * tsT_x1 α)) * z2Off +
    (11 : ℝ) / 25 * min 1 (max (-1) (2 * tsT_x1 α)) * tsT_y1 α
private noncomputable def tsT_c1 : ℝ := (-capX false - tsT_mx) / tsT_hx
private noncomputable def tsT_c2 : ℝ := (-(1 : ℝ) / 2 - tsT_mx) / tsT_hx
private noncomputable def tsT_c3 : ℝ := (0 - tsT_mx) / tsT_hx
private noncomputable def tsT_c4 : ℝ := ((1 : ℝ) / 2 - tsT_mx) / tsT_hx
private noncomputable def tsT_c5 : ℝ := (capX false - tsT_mx) / tsT_hx
private noncomputable def tsT_a1 : ℝ := Real.arccos tsT_c1
private noncomputable def tsT_a2 : ℝ := Real.arccos tsT_c2
private noncomputable def tsT_a3 : ℝ := Real.arccos tsT_c3
private noncomputable def tsT_a4 : ℝ := Real.arccos tsT_c4
private noncomputable def tsT_a5 : ℝ := Real.arccos tsT_c5

private lemma tsT_hbx : (286 : ℝ) / 100 < tsT_bx ∧ tsT_bx < 289 / 100 := by
  unfold tsT_bx; constructor <;> nlinarith only [taXf_tbd.1, taXf_tbd.2, taYf_tbd.1, taYf_tbd.2, tbCosD_tbd.1, tbCosD_tbd.2, tbSinD_tbd.1, tbSinD_tbd.2]

private lemma tsT_hby : (35 : ℝ) / 100 < tsT_by ∧ tsT_by < 38 / 100 := by
  unfold tsT_by; constructor <;> nlinarith only [taXf_tbd.1, taXf_tbd.2, taYf_tbd.1, taYf_tbd.2, tbCosD_tbd.1, tbCosD_tbd.2, tbSinD_tbd.1, tbSinD_tbd.2]

private lemma tsT_hmx : -(95 : ℝ) / 100 < tsT_mx ∧ tsT_mx < -(93 : ℝ) / 100 := by
  unfold tsT_mx; constructor <;> linarith only [tsT_hbx.1, tsT_hbx.2, taXt_tbd.1, taXt_tbd.2]

private lemma tsT_hhx : -(383 : ℝ) / 100 < tsT_hx ∧ tsT_hx < -(380 : ℝ) / 100 := by
  unfold tsT_hx; constructor <;> linarith only [tsT_hbx.1, tsT_hbx.2, taXt_tbd.1, taXt_tbd.2]

private lemma tsT_hmy : (253 : ℝ) / 100 < tsT_my ∧ tsT_my < 256 / 100 := by
  unfold tsT_my; constructor <;> linarith only [tsT_hby.1, tsT_hby.2, taYt_tbd.1, taYt_tbd.2]

private lemma tsT_hhy : (217 : ℝ) / 100 < tsT_hy ∧ tsT_hy < 219 / 100 := by
  unfold tsT_hy; constructor <;> linarith only [tsT_hby.1, tsT_hby.2, taYt_tbd.1, taYt_tbd.2]

private lemma tsT_hR : (439 : ℝ) / 100 < tsT_R ∧ tsT_R < 440 / 100 := by
  unfold tsT_R; constructor <;> linarith only [tbNut_tbd.1, tbNut_tbd.2]

private lemma tsT_hval : ∀ α ∈ Set.Icc 0 Real.pi,
    shrinkTopMap (step6TopMap (tsPos true 0 α)) 0 = phiX (tsT_x1 α) / (1 + (1 / 4 : ℝ) * tsT_z3 α) ∧
    (10 : ℝ) < tsT_z3 α ∧ tsT_z3 α < 22 ∧ (3 : ℝ) / 10 < tsT_y1 α ∧ tsT_y1 α < 5 := fun α hα => by
  have hrot := rotUnwind_ts_eq true hα
  simp only [tsEnd0, tsEndPi, ↓reduceIte, ts_end_rot_eq.2.2.1, ts_end_rot_eq.2.2.2] at hrot
  have hpre : preBodyMap 0 (reflectY (tsPos true 0 α)) = mkPt (tsT_x1 α) (tsT_y1 α) (tsT_z3 α) := by
    unfold preBodyMap; rw [hrot]; ext i; fin_cases i <;>
      simp [phiShear, shiftZ2, tsT_x1, tsT_y1, tsT_z3, tsT_mx, tsT_hx, tsT_my, tsT_hy, tsT_R, tsT_bx, tsT_by]
  have hc1 := Real.neg_one_le_cos α; have hc2 := Real.cos_le_one α
  have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2; have hsn1 := Real.sin_le_one α
  have hyb : (3 : ℝ) / 10 < tsT_y1 α ∧ tsT_y1 α < 5 := by
    unfold tsT_y1; constructor <;> nlinarith only [hc1, hc2, tsT_hmy.1, tsT_hmy.2, tsT_hhy.1, tsT_hhy.2]
  have hsh1 : 0 ≤ min 1 (max 0 (-2 * tsT_x1 α)) ∧ min 1 (max 0 (-2 * tsT_x1 α)) ≤ 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hsh2 : -1 ≤ min 1 (max (-1) (2 * tsT_x1 α)) ∧ min 1 (max (-1) (2 * tsT_x1 α)) ≤ 1 := ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  have hzb : (10 : ℝ) < tsT_z3 α ∧ tsT_z3 α < 22 := by
    unfold tsT_z3; constructor <;>
      nlinarith only [tbZst_tbd.1, tbZst_tbd.2, tbZ2_tbd.1, tbZ2_tbd.2, tsT_hR.1, tsT_hR.2, hsn, hsn1, hsh1.1, hsh1.2, hsh2.1, hsh2.2, hyb.1, hyb.2]
  refine ⟨?_, hzb.1, hzb.2, hyb.1, hyb.2⟩
  simp only [shrinkTopMap, step6TopMap, hpre, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [lamY_ge_one (by linarith only [hzb.1]), show tsT_z3 α + 1 - 1 = tsT_z3 α by ring]; ring

private lemma tsT_hc_ord : -1 < tsT_c5 ∧ tsT_c5 < tsT_c4 ∧ tsT_c4 < tsT_c3 ∧ tsT_c3 < tsT_c2 ∧ tsT_c2 < tsT_c1 ∧ tsT_c1 < 1 := by
  have hneg : tsT_hx < 0 := by linarith only [tsT_hhx.2]
  unfold tsT_c1 tsT_c2 tsT_c3 tsT_c4 tsT_c5
  refine ⟨(lt_div_iff_of_neg hneg).mpr (by linarith only [tsT_hmx.1, tsT_hhx.2, taXf_tbd.2]),
          (div_lt_iff_of_neg hneg).mpr (by rw [div_mul_cancel₀ _ hneg.ne]; linarith only [taXf_tbd.1]),
          (div_lt_iff_of_neg hneg).mpr (by rw [div_mul_cancel₀ _ hneg.ne]; linarith),
          (div_lt_iff_of_neg hneg).mpr (by rw [div_mul_cancel₀ _ hneg.ne]; linarith),
          (div_lt_iff_of_neg hneg).mpr (by rw [div_mul_cancel₀ _ hneg.ne]; linarith only [taXf_tbd.1]),
          (div_lt_one_of_neg hneg).mpr (by linarith only [tsT_hmx.2, tsT_hhx.2, taXf_tbd.2])⟩

private lemma tsT_ha_ord : 0 < tsT_a1 ∧ tsT_a1 < tsT_a2 ∧ tsT_a2 < tsT_a3 ∧ tsT_a3 < tsT_a4 ∧ tsT_a4 < tsT_a5 ∧ tsT_a5 < Real.pi := by
  unfold tsT_a1 tsT_a2 tsT_a3 tsT_a4 tsT_a5
  refine ⟨Real.arccos_pos.mpr tsT_hc_ord.2.2.2.2.2,
          Real.arccos_lt_arccos (by linarith [tsT_hc_ord.1, tsT_hc_ord.2.1, tsT_hc_ord.2.2.1, tsT_hc_ord.2.2.2.1]) tsT_hc_ord.2.2.2.2.1 (by linarith [tsT_hc_ord.2.2.2.2.2]),
          Real.arccos_lt_arccos (by linarith [tsT_hc_ord.1, tsT_hc_ord.2.1, tsT_hc_ord.2.2.1]) tsT_hc_ord.2.2.2.1 (by linarith [tsT_hc_ord.2.2.2.2.1, tsT_hc_ord.2.2.2.2.2]),
          Real.arccos_lt_arccos (by linarith [tsT_hc_ord.1, tsT_hc_ord.2.1]) tsT_hc_ord.2.2.1 (by linarith [tsT_hc_ord.2.2.2.1, tsT_hc_ord.2.2.2.2.1, tsT_hc_ord.2.2.2.2.2]),
          Real.arccos_lt_arccos (by linarith [tsT_hc_ord.1]) tsT_hc_ord.2.1 (by linarith [tsT_hc_ord.2.2.1, tsT_hc_ord.2.2.2.1, tsT_hc_ord.2.2.2.2.1, tsT_hc_ord.2.2.2.2.2]),
          Real.arccos_lt_pi.mpr tsT_hc_ord.1⟩

private lemma tsT_hcos_at : Real.cos tsT_a1 = tsT_c1 ∧ Real.cos tsT_a2 = tsT_c2 ∧ Real.cos tsT_a3 = tsT_c3 ∧
    Real.cos tsT_a4 = tsT_c4 ∧ Real.cos tsT_a5 = tsT_c5 :=
  ⟨Real.cos_arccos (by linarith [tsT_hc_ord.1, tsT_hc_ord.2.1, tsT_hc_ord.2.2.1, tsT_hc_ord.2.2.2.1, tsT_hc_ord.2.2.2.2.1]) tsT_hc_ord.2.2.2.2.2.le,
   Real.cos_arccos (by linarith [tsT_hc_ord.1, tsT_hc_ord.2.1, tsT_hc_ord.2.2.1, tsT_hc_ord.2.2.2.1]) (by linarith [tsT_hc_ord.2.2.2.2.1, tsT_hc_ord.2.2.2.2.2]),
   Real.cos_arccos (by linarith [tsT_hc_ord.1, tsT_hc_ord.2.1, tsT_hc_ord.2.2.1]) (by linarith [tsT_hc_ord.2.2.2.1, tsT_hc_ord.2.2.2.2.1, tsT_hc_ord.2.2.2.2.2]),
   Real.cos_arccos (by linarith [tsT_hc_ord.1, tsT_hc_ord.2.1]) (by linarith [tsT_hc_ord.2.2.1, tsT_hc_ord.2.2.2.1, tsT_hc_ord.2.2.2.2.1, tsT_hc_ord.2.2.2.2.2]),
   Real.cos_arccos tsT_hc_ord.1.le (by linarith [tsT_hc_ord.2.1, tsT_hc_ord.2.2.1, tsT_hc_ord.2.2.2.1, tsT_hc_ord.2.2.2.2.1, tsT_hc_ord.2.2.2.2.2])⟩

private lemma tsT_hx1_mono {u v : ℝ} (hu : u ∈ Set.Icc 0 Real.pi) (hv : v ∈ Set.Icc 0 Real.pi) (huv : u ≤ v) :
    tsT_x1 u ≤ tsT_x1 v := by
  unfold tsT_x1; nlinarith only [Real.strictAntiOn_cos.antitoneOn hu hv huv, tsT_hhx.2]

private lemma tsT_hx1_vals : tsT_x1 0 = -capX true ∧ tsT_x1 tsT_a1 = -capX false ∧ tsT_x1 tsT_a2 = -(1 : ℝ) / 2 ∧
    tsT_x1 tsT_a3 = 0 ∧ tsT_x1 tsT_a4 = 1 / 2 ∧ tsT_x1 tsT_a5 = capX false ∧ tsT_x1 Real.pi = tsT_bx := by
  have hne : tsT_hx ≠ 0 := by linarith only [tsT_hhx.2]
  refine ⟨by unfold tsT_x1 tsT_mx tsT_hx; rw [Real.cos_zero]; ring,
          by unfold tsT_x1; rw [tsT_hcos_at.1]; unfold tsT_c1; rw [div_mul_cancel₀ _ hne]; ring,
          by unfold tsT_x1; rw [tsT_hcos_at.2.1]; unfold tsT_c2; rw [div_mul_cancel₀ _ hne]; ring,
          by unfold tsT_x1; rw [tsT_hcos_at.2.2.1]; unfold tsT_c3; rw [div_mul_cancel₀ _ hne]; ring,
          by unfold tsT_x1; rw [tsT_hcos_at.2.2.2.1]; unfold tsT_c4; rw [div_mul_cancel₀ _ hne]; ring,
          by unfold tsT_x1; rw [tsT_hcos_at.2.2.2.2]; unfold tsT_c5; rw [div_mul_cancel₀ _ hne]; ring,
          by unfold tsT_x1 tsT_mx tsT_hx; rw [Real.cos_pi]; ring⟩

private lemma tsT_hP1 : StrictMonoOn (fun α => shrinkTopMap (step6TopMap (tsPos true 0 α)) 0) (Set.Icc 0 tsT_a1) := by
  have hc1_gt : (4 : ℝ) / 10 < tsT_c1 := by unfold tsT_c1; rw [lt_div_iff_of_neg (by linarith only [tsT_hhx.2])]; linarith only [taXf_tbd.1, tsT_hmx.1, tsT_hhx.1]
  have ha1I : tsT_a1 ∈ Set.Icc 0 Real.pi := ⟨tsT_ha_ord.1.le, by linarith only [tsT_ha_ord.2.1, tsT_ha_ord.2.2.1, tsT_ha_ord.2.2.2.1, tsT_ha_ord.2.2.2.2.1, tsT_ha_ord.2.2.2.2.2]⟩
  refine tsTrue_p1 tsT_hhx tsT_hhy tsT_hR
    (fun α hα => ⟨hα.1, by linarith only [hα.2, ha1I.2]⟩)
    (fun α hα => ⟨tsT_hx1_vals.1.symm.trans_le (tsT_hx1_mono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hα.1, by linarith only [hα.2, ha1I.2]⟩ hα.1),
                  (tsT_hx1_mono ⟨hα.1, by linarith only [hα.2, ha1I.2]⟩ ha1I hα.2).trans_eq tsT_hx1_vals.2.1⟩)
    (fun α hα => by
      have hI : α ∈ Set.Icc 0 Real.pi := ⟨hα.1.le, by linarith only [hα.2, ha1I.2]⟩
      exact ⟨lt_of_lt_of_le hc1_gt (tsT_hcos_at.1.symm.trans_le (Real.strictAntiOn_cos.antitoneOn hI ha1I hα.2.le)),
             Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith only [hα.2, tsT_ha_ord.2.1, tsT_ha_ord.2.2.1, tsT_ha_ord.2.2.2.1, tsT_ha_ord.2.2.2.2.1, tsT_ha_ord.2.2.2.2.2])⟩)
    (fun α hα => ⟨(tsT_hval α hα).1, (tsT_hval α hα).2.1⟩)

private lemma tsT_hP2 : StrictMonoOn (fun α => shrinkTopMap (step6TopMap (tsPos true 0 α)) 0) (Set.Icc tsT_a1 tsT_a2) := by
  have hc2_gt : -(15 : ℝ) / 100 < tsT_c2 := by unfold tsT_c2; rw [lt_div_iff_of_neg (by linarith only [tsT_hhx.2])]; linarith only [tsT_hmx.1, tsT_hhx.2]
  have hc1_lt : tsT_c1 < 50 / 100 := by unfold tsT_c1; rw [div_lt_iff_of_neg (by linarith only [tsT_hhx.2])]; linarith only [taXf_tbd.2, tsT_hmx.2, tsT_hhx.2]
  have ha1I : tsT_a1 ∈ Set.Icc 0 Real.pi := ⟨tsT_ha_ord.1.le, by linarith only [tsT_ha_ord.2.1, tsT_ha_ord.2.2.1, tsT_ha_ord.2.2.2.1, tsT_ha_ord.2.2.2.2.1, tsT_ha_ord.2.2.2.2.2]⟩
  have ha2I : tsT_a2 ∈ Set.Icc 0 Real.pi := ⟨by linarith only [tsT_ha_ord.1, tsT_ha_ord.2.1], by linarith only [tsT_ha_ord.2.2.1, tsT_ha_ord.2.2.2.1, tsT_ha_ord.2.2.2.2.1, tsT_ha_ord.2.2.2.2.2]⟩
  refine tsTrue_p2 tsT_hhx tsT_hhy tsT_hR
    (fun α hα => ⟨by linarith only [ha1I.1, hα.1], by linarith only [ha2I.2, hα.2]⟩)
    (fun α hα => ⟨tsT_hx1_vals.2.1.symm.trans_le (tsT_hx1_mono ha1I ⟨by linarith only [ha1I.1, hα.1], by linarith only [ha2I.2, hα.2]⟩ hα.1),
                  (tsT_hx1_mono ⟨by linarith only [ha1I.1, hα.1], by linarith only [ha2I.2, hα.2]⟩ ha2I hα.2).trans_eq tsT_hx1_vals.2.2.1⟩)
    (fun α hα => by
      have hI : α ∈ Set.Icc 0 Real.pi := ⟨by linarith only [ha1I.1, hα.1], by linarith only [ha2I.2, hα.2]⟩
      exact ⟨lt_of_lt_of_le hc2_gt (tsT_hcos_at.2.1.symm.trans_le (Real.strictAntiOn_cos.antitoneOn hI ha2I hα.2.le)),
             lt_of_le_of_lt ((Real.strictAntiOn_cos.antitoneOn ha1I hI hα.1.le).trans_eq tsT_hcos_at.1) hc1_lt⟩)
    (fun α hα => ⟨(tsT_hval α hα).1, (tsT_hval α hα).2.1⟩)

private lemma tsT_hP3 : StrictMonoOn (fun α => shrinkTopMap (step6TopMap (tsPos true 0 α)) 0) (Set.Icc tsT_a2 tsT_a3) := by
  have hc3_gt : -(3 : ℝ) / 10 < tsT_c3 := by unfold tsT_c3; rw [lt_div_iff_of_neg (by linarith only [tsT_hhx.2])]; linarith only [tsT_hmx.1, tsT_hhx.2]
  have hc2_lt : tsT_c2 < 0 := div_neg_of_pos_of_neg (by linarith only [tsT_hmx.2]) (by linarith only [tsT_hhx.2])
  have ha2I : tsT_a2 ∈ Set.Icc 0 Real.pi := ⟨by linarith only [tsT_ha_ord.1, tsT_ha_ord.2.1], by linarith only [tsT_ha_ord.2.2.1, tsT_ha_ord.2.2.2.1, tsT_ha_ord.2.2.2.2.1, tsT_ha_ord.2.2.2.2.2]⟩
  have ha3I : tsT_a3 ∈ Set.Icc 0 Real.pi := ⟨by linarith only [tsT_ha_ord.1, tsT_ha_ord.2.1, tsT_ha_ord.2.2.1], by linarith only [tsT_ha_ord.2.2.2.1, tsT_ha_ord.2.2.2.2.1, tsT_ha_ord.2.2.2.2.2]⟩
  refine tsTrue_p3 tsT_hhx tsT_hhy tsT_hR
    (fun α hα => ⟨by linarith only [ha2I.1, hα.1], by linarith only [ha3I.2, hα.2]⟩)
    (fun α hα => ⟨tsT_hx1_vals.2.2.1.symm.trans_le (tsT_hx1_mono ha2I ⟨by linarith only [ha2I.1, hα.1], by linarith only [ha3I.2, hα.2]⟩ hα.1),
                  (tsT_hx1_mono ⟨by linarith only [ha2I.1, hα.1], by linarith only [ha3I.2, hα.2]⟩ ha3I hα.2).trans_eq tsT_hx1_vals.2.2.2.1⟩)
    (fun α hα => by
      have hI : α ∈ Set.Icc 0 Real.pi := ⟨by linarith only [ha2I.1, hα.1], by linarith only [ha3I.2, hα.2]⟩
      exact ⟨lt_of_lt_of_le hc3_gt (tsT_hcos_at.2.2.1.symm.trans_le (Real.strictAntiOn_cos.antitoneOn hI ha3I hα.2.le)),
             lt_of_le_of_lt ((Real.strictAntiOn_cos.antitoneOn ha2I hI hα.1.le).trans_eq tsT_hcos_at.2.1) hc2_lt⟩)
    (fun α hα => ⟨(tsT_hval α hα).1, (tsT_hval α hα).2.1, (tsT_hval α hα).2.2.2.1⟩)

private lemma tsT_hP4 : StrictMonoOn (fun α => shrinkTopMap (step6TopMap (tsPos true 0 α)) 0) (Set.Icc tsT_a3 tsT_a4) := by
  have hc4_gt : -(4 : ℝ) / 10 < tsT_c4 := by unfold tsT_c4; rw [lt_div_iff_of_neg (by linarith only [tsT_hhx.2])]; linarith only [tsT_hmx.1, tsT_hhx.2]
  have hc3_lt : tsT_c3 < 0 := div_neg_of_pos_of_neg (by linarith only [tsT_hmx.2]) (by linarith only [tsT_hhx.2])
  have ha3I : tsT_a3 ∈ Set.Icc 0 Real.pi := ⟨by linarith only [tsT_ha_ord.1, tsT_ha_ord.2.1, tsT_ha_ord.2.2.1], by linarith only [tsT_ha_ord.2.2.2.1, tsT_ha_ord.2.2.2.2.1, tsT_ha_ord.2.2.2.2.2]⟩
  have ha4I : tsT_a4 ∈ Set.Icc 0 Real.pi := ⟨by linarith only [tsT_ha_ord.1, tsT_ha_ord.2.1, tsT_ha_ord.2.2.1, tsT_ha_ord.2.2.2.1], by linarith only [tsT_ha_ord.2.2.2.2.1, tsT_ha_ord.2.2.2.2.2]⟩
  refine tsTrue_p4 tsT_hhx tsT_hhy tsT_hR
    (fun α hα => ⟨by linarith only [ha3I.1, hα.1], by linarith only [ha4I.2, hα.2]⟩)
    (fun α hα => ⟨tsT_hx1_vals.2.2.2.1.symm.trans_le (tsT_hx1_mono ha3I ⟨by linarith only [ha3I.1, hα.1], by linarith only [ha4I.2, hα.2]⟩ hα.1),
                  (tsT_hx1_mono ⟨by linarith only [ha3I.1, hα.1], by linarith only [ha4I.2, hα.2]⟩ ha4I hα.2).trans_eq tsT_hx1_vals.2.2.2.2.1⟩)
    (fun α hα => by
      have hI : α ∈ Set.Icc 0 Real.pi := ⟨by linarith only [ha3I.1, hα.1], by linarith only [ha4I.2, hα.2]⟩
      exact ⟨lt_of_lt_of_le hc4_gt (tsT_hcos_at.2.2.2.1.symm.trans_le (Real.strictAntiOn_cos.antitoneOn hI ha4I hα.2.le)),
             lt_of_le_of_lt ((Real.strictAntiOn_cos.antitoneOn ha3I hI hα.1.le).trans_eq tsT_hcos_at.2.2.1) hc3_lt⟩)
    (fun α hα => ⟨(tsT_hval α hα).1, (tsT_hval α hα).2.1, (tsT_hval α hα).2.2.2.1, (tsT_hval α hα).2.2.2.2⟩)

private lemma tsT_hP5 : StrictMonoOn (fun α => shrinkTopMap (step6TopMap (tsPos true 0 α)) 0) (Set.Icc tsT_a4 tsT_a5) := by
  have hc4_lt : tsT_c4 < -(3 : ℝ) / 10 := by unfold tsT_c4; rw [div_lt_iff_of_neg (by linarith only [tsT_hhx.2])]; linarith only [tsT_hmx.2, tsT_hhx.1]
  have ha4I : tsT_a4 ∈ Set.Icc 0 Real.pi := ⟨by linarith only [tsT_ha_ord.1, tsT_ha_ord.2.1, tsT_ha_ord.2.2.1, tsT_ha_ord.2.2.2.1], by linarith only [tsT_ha_ord.2.2.2.2.1, tsT_ha_ord.2.2.2.2.2]⟩
  have ha5I : tsT_a5 ∈ Set.Icc 0 Real.pi := ⟨by linarith only [tsT_ha_ord.1, tsT_ha_ord.2.1, tsT_ha_ord.2.2.1, tsT_ha_ord.2.2.2.1, tsT_ha_ord.2.2.2.2.1], tsT_ha_ord.2.2.2.2.2.le⟩
  refine tsTrue_p5 tsT_hhx tsT_hhy tsT_hR
    (fun α hα => ⟨by linarith only [ha4I.1, hα.1], by linarith only [ha5I.2, hα.2]⟩)
    (fun α hα => ⟨tsT_hx1_vals.2.2.2.2.1.symm.trans_le (tsT_hx1_mono ha4I ⟨by linarith only [ha4I.1, hα.1], by linarith only [ha5I.2, hα.2]⟩ hα.1),
                  (tsT_hx1_mono ⟨by linarith only [ha4I.1, hα.1], by linarith only [ha5I.2, hα.2]⟩ ha5I hα.2).trans_eq tsT_hx1_vals.2.2.2.2.2.1⟩)
    (fun α hα => by
      have hI : α ∈ Set.Icc 0 Real.pi := ⟨by linarith only [ha4I.1, hα.1], by linarith only [ha5I.2, hα.2]⟩
      exact ⟨lt_of_le_of_lt ((Real.strictAntiOn_cos.antitoneOn ha4I hI hα.1.le).trans_eq tsT_hcos_at.2.2.2.1) hc4_lt,
             Real.sin_pos_of_pos_of_lt_pi (by linarith only [tsT_ha_ord.1, tsT_ha_ord.2.1, tsT_ha_ord.2.2.1, tsT_ha_ord.2.2.2.1, hα.1])
               (by linarith only [hα.2, tsT_ha_ord.2.2.2.2.2])⟩)
    (fun α hα => ⟨(tsT_hval α hα).1, (tsT_hval α hα).2.1⟩)

private lemma tsT_hP6 : StrictMonoOn (fun α => shrinkTopMap (step6TopMap (tsPos true 0 α)) 0) (Set.Icc tsT_a5 Real.pi) := by
  have hc5_lt : tsT_c5 < -(9 : ℝ) / 10 := by unfold tsT_c5; rw [div_lt_iff_of_neg (by linarith only [tsT_hhx.2])]; linarith only [taXf_tbd.1, tsT_hmx.2, tsT_hhx.1]
  have ha5I : tsT_a5 ∈ Set.Icc 0 Real.pi := ⟨by linarith only [tsT_ha_ord.1, tsT_ha_ord.2.1, tsT_ha_ord.2.2.1, tsT_ha_ord.2.2.2.1, tsT_ha_ord.2.2.2.2.1], tsT_ha_ord.2.2.2.2.2.le⟩
  refine tsTrue_p6 tsT_hhx tsT_hhy tsT_hR
    (fun α hα => ⟨by linarith only [ha5I.1, hα.1], hα.2⟩)
    (fun α hα => ⟨tsT_hx1_vals.2.2.2.2.2.1.symm.trans_le (tsT_hx1_mono ha5I ⟨by linarith only [ha5I.1, hα.1], hα.2⟩ hα.1),
                  (tsT_hx1_mono ⟨by linarith only [ha5I.1, hα.1], hα.2⟩ ⟨Real.pi_pos.le, le_rfl⟩ hα.2).trans
                    (by rw [tsT_hx1_vals.2.2.2.2.2.2]; linarith only [tsT_hbx.2, taXt_tbd.1])⟩)
    (fun α hα => by
      have hI : α ∈ Set.Icc 0 Real.pi := ⟨by linarith only [ha5I.1, hα.1], hα.2.le⟩
      exact ⟨lt_of_le_of_lt ((Real.strictAntiOn_cos.antitoneOn ha5I hI hα.1.le).trans_eq tsT_hcos_at.2.2.2.2) hc5_lt,
             Real.sin_pos_of_pos_of_lt_pi (by linarith only [tsT_ha_ord.1, tsT_ha_ord.2.1, tsT_ha_ord.2.2.1, tsT_ha_ord.2.2.2.1, tsT_ha_ord.2.2.2.2.1, hα.1]) hα.2⟩)
    (fun α hα => ⟨(tsT_hval α hα).1, (tsT_hval α hα).2.1⟩)

private lemma strictMonoOn_ts_true :
    StrictMonoOn (fun α => shrinkTopMap (step6TopMap (tsPos true 0 α)) 0) (Set.Icc 0 Real.pi) :=
  strictMonoOn_union_Icc_top (strictMonoOn_union_Icc_top (strictMonoOn_union_Icc_top
    (strictMonoOn_union_Icc_top (strictMonoOn_union_Icc_top tsT_hP1 tsT_hP2) tsT_hP3) tsT_hP4) tsT_hP5) tsT_hP6

private lemma strictAntiOn_tf_neg_z3 (o : Bool) :
    StrictAntiOn (fun φ => capQ o * (Real.sin (capΘ o) - Real.sin φ) -
      (11 : ℝ) / 25 * (-capSgnPy o * capQ o * (capCz o - Real.cos φ))) (Set.Icc 0 (capΘ o)) := by
  have ha := top_cap_bounds_a
  have hθ_lt : capΘ o < Real.pi / 2 := capΘ_lt_pi_half o
  have hd : ∀ φ ∈ Set.Icc 0 (capΘ o),
      HasDerivAt (fun t => capQ o * (Real.sin (capΘ o) - Real.sin t) -
        (11 : ℝ) / 25 * (-capSgnPy o * capQ o * (capCz o - Real.cos t)))
        (-capQ o * Real.cos φ - (11 : ℝ) / 25 * (-capSgnPy o * capQ o * Real.sin φ)) φ := fun φ _ => by
    have h1 : HasDerivAt (fun t => capQ o * (Real.sin (capΘ o) - Real.sin t)) (-capQ o * Real.cos φ) φ := by
      convert ((hasDerivAt_const φ _).sub (Real.hasDerivAt_sin φ)).const_mul (capQ o) using 1; ring
    have h2 : HasDerivAt (fun t => -capSgnPy o * capQ o * (capCz o - Real.cos t)) (-capSgnPy o * capQ o * Real.sin φ) φ := by
      convert ((hasDerivAt_const φ _).sub (Real.hasDerivAt_cos φ)).const_mul (-capSgnPy o * capQ o) using 1; ring
    exact h1.sub (h2.const_mul ((11 : ℝ) / 25))
  refine strictAntiOn_of_hasDerivAt_neg (fun _ _ => rfl) hd (fun φ hφ => ?_)
  have hth_eq : Real.cos (capΘ o) = capCz o :=
    Real.cos_arccos (by linarith [capCz_pos o]) (by linarith [capCz_lt_one o])
  have hcm : capCz o ≤ Real.cos φ := by
    rw [← hth_eq]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hφ.1.le, by linarith [hφ.2, hθ_lt, Real.pi_pos]⟩ ⟨(capΘ_pos o).le, by linarith [hθ_lt, Real.pi_pos]⟩ hφ.2.le
  have hsm : 0 ≤ Real.sin φ ∧ Real.sin φ ≤ Real.sin (capΘ o) :=
    ⟨Real.sin_nonneg_of_nonneg_of_le_pi hφ.1.le (by linarith [hφ.2, hθ_lt, Real.pi_pos]),
     Real.strictMonoOn_sin.monotoneOn ⟨by linarith only [hφ.1, Real.pi_pos], by linarith [hφ.2, hθ_lt]⟩
       ⟨by linarith [capΘ_pos o, Real.pi_pos], hθ_lt.le⟩ hφ.2.le⟩
  cases o
  · have hq : capQ false = 3 := by unfold capQ cQin Qin_num; norm_num
    simp only [capSgnPy, Bool.false_eq_true, ↓reduceIte, hq]; nlinarith only [hcm, hsm.1, taCzf_tbd.1]
  · have hq : capQ true = 15 := by unfold capQ cQout Qout_num Qout_den; norm_num
    simp only [capSgnPy, ↓reduceIte, hq]; nlinarith only [hcm, hsm.1, hsm.2, taCzt_tbd.1, taSint_tbd.2]

private lemma continuous_step6TopMap : Continuous step6TopMap := by
  have hrot : Continuous (rotUnwind 0) := by
    have hθ : Continuous (fun p : R3 => -min (paramZ 0 + z2Off) (max 0 (p 2)) * cAlpha) :=
      ((continuous_const.min (continuous_const.max (continuous_proj3 2))).neg).mul continuous_const
    exact continuous_toLp3
      (((Real.continuous_cos.comp hθ).mul (continuous_proj3 0)).sub ((Real.continuous_sin.comp hθ).mul (continuous_proj3 1)))
      (((Real.continuous_sin.comp hθ).mul (continuous_proj3 0)).add ((Real.continuous_cos.comp hθ).mul (continuous_proj3 1)))
      (continuous_proj3 2)
  have hsh : Continuous shiftZ2 :=
    continuous_toLp3 (continuous_proj3 0) (continuous_proj3 1)
      ((continuous_proj3 2).sub ((continuous_const.min (continuous_const.max (continuous_const.mul (continuous_proj3 0)))).mul continuous_const))
  have hph : Continuous phiShear :=
    continuous_toLp3 (continuous_proj3 0) (continuous_proj3 1)
      ((continuous_proj3 2).add ((continuous_const.mul (continuous_const.min (continuous_const.max (continuous_const.mul (continuous_proj3 0))))).mul (continuous_proj3 1)))
  have hpre : Continuous (fun p : R3 => preBodyMap 0 (reflectY p)) :=
    (hph.comp (hsh.comp hrot)).comp (continuous_toLp3 (continuous_proj3 0) (continuous_proj3 1).neg (continuous_proj3 2))
  exact continuous_toLp3
    (continuous_phiX.comp ((continuous_proj3 0).comp hpre))
    (((continuous_proj3 2).comp hpre).add continuous_const)
    ((((continuous_proj3 1).comp hpre).neg).div_const cRad)

private lemma continuous_shrinkTopMap : Continuous shrinkTopMap :=
  continuous_toLp3 ((continuous_lamY.comp (continuous_proj3 1)).mul (continuous_proj3 0))
    (continuous_proj3 1) (continuous_proj3 2)

private noncomputable def top1PreCurve (s : ℝ) : R3 :=
  if s ≤ 1 then tfPos 0 true 1 ((1 - s) * capΘ true)
  else if s ≤ 2 then tvPos 0 true 1 ((s - 1) * tvLen true 1)
  else if s ≤ 3 then tsPos false 0 ((s - 2) * Real.pi)
  else if s ≤ 4 then tvPos 0 false (-1) ((4 - s) * tvLen false (-1))
  else tfPos 0 false (-1) ((s - 4) * capΘ false)

private noncomputable def top2PreCurve (s : ℝ) : R3 :=
  if s ≤ 1 then tfPos 0 true (-1) ((1 - s) * capΘ true)
  else if s ≤ 2 then tvPos 0 true (-1) ((s - 1) * tvLen true (-1))
  else if s ≤ 3 then tsPos true 0 ((s - 2) * Real.pi)
  else if s ≤ 4 then tvPos 0 false 1 ((4 - s) * tvLen false 1)
  else tfPos 0 false 1 ((s - 4) * capΘ false)

private lemma continuous_tfPos0 (o : Bool) (cs : Int) : Continuous (tfPos 0 o cs) :=
  continuous_iff_continuousAt.mpr fun φ => (hasDerivAt_tfPos 0 o cs φ).continuousAt

private lemma continuous_tvPos0 (o : Bool) (cs : Int) : Continuous (tvPos 0 o cs) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_tvPos 0 o cs s).continuousAt

private lemma continuous_tsPos0 (sec : Bool) : Continuous (tsPos sec 0) := by
  unfold tsPos
  exact continuous_toLp3
    (continuous_const.add (Real.continuous_cos.mul continuous_const))
    (continuous_const.add (Real.continuous_cos.mul continuous_const))
    (continuous_const.add (continuous_const.mul Real.continuous_sin))

private lemma tsPos_ends_top :
    tsPos false 0 0 = tvPos 0 true 1 (tvLen true 1) ∧
    tsPos false 0 Real.pi = tvPos 0 false (-1) (tvLen false (-1)) ∧
    tsPos true 0 0 = tvPos 0 true (-1) (tvLen true (-1)) ∧
    tsPos true 0 Real.pi = tvPos 0 false 1 (tvLen false 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [tvPos_top]; ext i; fin_cases i <;> simp [tsPos, tsEnd0, tsEndPi] <;> ring)

private lemma continuous_top1PreCurve : Continuous top1PreCurve := by
  unfold top1PreCurve
  have h4 : Continuous (fun s : ℝ => if s ≤ 4 then tvPos 0 false (-1) ((4 - s) * tvLen false (-1)) else tfPos 0 false (-1) ((s - 4) * capΘ false)) :=
    Continuous.if_le ((continuous_tvPos0 false (-1)).comp ((continuous_const.sub continuous_id).mul continuous_const))
      ((continuous_tfPos0 false (-1)).comp ((continuous_id.sub continuous_const).mul continuous_const))
      continuous_id continuous_const fun s hs => by rw [hs]; simp [tvPos_zero 0 false (-1) (Or.inr rfl)]
  have h3 : Continuous (fun s : ℝ => if s ≤ 3 then tsPos false 0 ((s - 2) * Real.pi) else
      if s ≤ 4 then tvPos 0 false (-1) ((4 - s) * tvLen false (-1)) else tfPos 0 false (-1) ((s - 4) * capΘ false)) :=
    Continuous.if_le ((continuous_tsPos0 false).comp ((continuous_id.sub continuous_const).mul continuous_const)) h4
      continuous_id continuous_const fun s hs => by
        rw [hs]; simp only [show (3 : ℝ) ≤ 4 by norm_num, ↓reduceIte,
          show (3 - 2 : ℝ) * Real.pi = Real.pi by ring, show (4 - 3 : ℝ) * tvLen false (-1) = tvLen false (-1) by ring]
        exact tsPos_ends_top.2.1
  have h2 : Continuous (fun s : ℝ => if s ≤ 2 then tvPos 0 true 1 ((s - 1) * tvLen true 1) else
      if s ≤ 3 then tsPos false 0 ((s - 2) * Real.pi) else
      if s ≤ 4 then tvPos 0 false (-1) ((4 - s) * tvLen false (-1)) else tfPos 0 false (-1) ((s - 4) * capΘ false)) :=
    Continuous.if_le ((continuous_tvPos0 true 1).comp ((continuous_id.sub continuous_const).mul continuous_const)) h3
      continuous_id continuous_const fun s hs => by
        rw [hs]; simp only [show (2 : ℝ) ≤ 3 by norm_num, ↓reduceIte,
          show (2 - 1 : ℝ) * tvLen true 1 = tvLen true 1 by ring, sub_self, zero_mul]
        exact tsPos_ends_top.1.symm
  exact Continuous.if_le ((continuous_tfPos0 true 1).comp ((continuous_const.sub continuous_id).mul continuous_const)) h2
    continuous_id continuous_const fun s hs => by rw [hs]; simp [tvPos_zero 0 true 1 (Or.inl rfl)]

private lemma continuous_top2PreCurve : Continuous top2PreCurve := by
  unfold top2PreCurve
  have h4 : Continuous (fun s : ℝ => if s ≤ 4 then tvPos 0 false 1 ((4 - s) * tvLen false 1) else tfPos 0 false 1 ((s - 4) * capΘ false)) :=
    Continuous.if_le ((continuous_tvPos0 false 1).comp ((continuous_const.sub continuous_id).mul continuous_const))
      ((continuous_tfPos0 false 1).comp ((continuous_id.sub continuous_const).mul continuous_const))
      continuous_id continuous_const fun s hs => by rw [hs]; simp [tvPos_zero 0 false 1 (Or.inl rfl)]
  have h3 : Continuous (fun s : ℝ => if s ≤ 3 then tsPos true 0 ((s - 2) * Real.pi) else
      if s ≤ 4 then tvPos 0 false 1 ((4 - s) * tvLen false 1) else tfPos 0 false 1 ((s - 4) * capΘ false)) :=
    Continuous.if_le ((continuous_tsPos0 true).comp ((continuous_id.sub continuous_const).mul continuous_const)) h4
      continuous_id continuous_const fun s hs => by
        rw [hs]; simp only [show (3 : ℝ) ≤ 4 by norm_num, ↓reduceIte,
          show (3 - 2 : ℝ) * Real.pi = Real.pi by ring, show (4 - 3 : ℝ) * tvLen false 1 = tvLen false 1 by ring]
        exact tsPos_ends_top.2.2.2
  have h2 : Continuous (fun s : ℝ => if s ≤ 2 then tvPos 0 true (-1) ((s - 1) * tvLen true (-1)) else
      if s ≤ 3 then tsPos true 0 ((s - 2) * Real.pi) else
      if s ≤ 4 then tvPos 0 false 1 ((4 - s) * tvLen false 1) else tfPos 0 false 1 ((s - 4) * capΘ false)) :=
    Continuous.if_le ((continuous_tvPos0 true (-1)).comp ((continuous_id.sub continuous_const).mul continuous_const)) h3
      continuous_id continuous_const fun s hs => by
        rw [hs]; simp only [show (2 : ℝ) ≤ 3 by norm_num, ↓reduceIte,
          show (2 - 1 : ℝ) * tvLen true (-1) = tvLen true (-1) by ring, sub_self, zero_mul]
        exact tsPos_ends_top.2.2.1.symm
  exact Continuous.if_le ((continuous_tfPos0 true (-1)).comp ((continuous_const.sub continuous_id).mul continuous_const)) h2
    continuous_id continuous_const fun s hs => by rw [hs]; simp [tvPos_zero 0 true (-1) (Or.inr rfl)]

private lemma top1PreCurve_image : top1PreCurve '' Set.Icc 0 5 = rawTop1Set 0 := by
  ext q; refine ⟨?_, ?_⟩
  · rintro ⟨s, hs, rfl⟩
    unfold top1PreCurve rawTop1Set
    by_cases h1 : s ≤ 1
    · simp only [h1, ↓reduceIte]; exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, ⟨by nlinarith only [capΘ_pos true, h1], by nlinarith only [capΘ_pos true, hs.1]⟩, rfl⟩)))
    · by_cases h2 : s ≤ 2
      · simp only [h1, h2, ↓reduceIte]; exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, ⟨by nlinarith only [tvLen_pos true 1, not_le.mp h1], by nlinarith [tvLen_pos true 1, h2]⟩, rfl⟩)))
      · by_cases h3 : s ≤ 3
        · simp only [h1, h2, h3, ↓reduceIte]; exact Or.inl (Or.inl (Or.inr ⟨_, ⟨by nlinarith only [Real.pi_pos, not_le.mp h2], by nlinarith [Real.pi_pos, h3]⟩, rfl⟩))
        · by_cases h4 : s ≤ 4
          · simp only [h1, h2, h3, h4, ↓reduceIte]; exact Or.inl (Or.inr ⟨_, ⟨by nlinarith only [tvLen_pos false (-1), h4], by nlinarith [tvLen_pos false (-1), not_le.mp h3]⟩, rfl⟩)
          · simp only [h1, h2, h3, h4, ↓reduceIte]; exact Or.inr ⟨_, ⟨by nlinarith only [capΘ_pos false, not_le.mp h4], by nlinarith only [capΘ_pos false, hs.2]⟩, rfl⟩
  · intro hq; unfold rawTop1Set at hq
    rcases hq with ((((⟨φ, hφ, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨α, hα, rfl⟩) | ⟨u, hu, rfl⟩) | ⟨φ, hφ, rfl⟩)
    · have hθ := capΘ_pos true; refine ⟨1 - φ / capΘ true, ⟨by rw [sub_nonneg]; exact (div_le_one hθ).mpr hφ.2, by linarith [div_nonneg hφ.1 hθ.le]⟩, ?_⟩
      unfold top1PreCurve; simp only [show 1 - φ / capΘ true ≤ 1 by linarith [div_nonneg hφ.1 hθ.le], ↓reduceIte]; congr 1; field_simp [hθ.ne']; ring
    · have hl := tvLen_pos true 1; set s := 1 + u / tvLen true 1
      have hs : s ∈ Set.Icc 1 2 := ⟨by dsimp [s]; linarith [div_nonneg hu.1 hl.le], by dsimp [s]; linarith [(div_le_one hl).mpr hu.2]⟩
      refine ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      unfold top1PreCurve; rcases eq_or_lt_of_le hs.1 with heq | hgt
      · have hu0 : u = 0 := by dsimp [s] at heq; have := div_eq_zero_iff.mp (by linarith : u / tvLen true 1 = 0); exact this.resolve_right hl.ne'
        rw [hu0, ← heq]; simp [tvPos_zero 0 true 1 (Or.inl rfl)]
      · simp only [not_le.mpr hgt, hs.2, ↓reduceIte]; congr 1; dsimp [s]; field_simp [hl.ne']; ring
    · set s := 2 + α / Real.pi
      have hs : s ∈ Set.Icc 2 3 := ⟨by dsimp [s]; linarith [div_nonneg hα.1 Real.pi_pos.le], by dsimp [s]; linarith [(div_le_one Real.pi_pos).mpr hα.2]⟩
      refine ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      unfold top1PreCurve; rcases eq_or_lt_of_le hs.1 with heq | hgt
      · rw [← heq]; simp only [show ¬(2 : ℝ) ≤ 1 by norm_num, le_rfl, ↓reduceIte]
        have hα0 : α = 0 := by dsimp [s] at heq; exact (div_eq_zero_iff.mp (by linarith : α / Real.pi = 0)).resolve_right Real.pi_pos.ne'
        rw [hα0, tsPos_ends_top.1, show (2 - 1 : ℝ) * tvLen true 1 = tvLen true 1 by ring]
      · simp only [show ¬ s ≤ 1 by linarith, not_le.mpr hgt, hs.2, ↓reduceIte]; congr 1; dsimp [s]; field_simp [Real.pi_pos.ne']; ring
    · have hl := tvLen_pos false (-1); set s := 4 - u / tvLen false (-1)
      have hs : s ∈ Set.Icc 3 4 := ⟨by dsimp [s]; linarith [(div_le_one hl).mpr hu.2], by dsimp [s]; linarith [div_nonneg hu.1 hl.le]⟩
      refine ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      unfold top1PreCurve; rcases eq_or_lt_of_le hs.1 with heq | hgt
      · rw [← heq]; simp only [show ¬(3 : ℝ) ≤ 1 by norm_num, show ¬(3 : ℝ) ≤ 2 by norm_num, le_rfl, ↓reduceIte]
        have hul : u = tvLen false (-1) := by dsimp [s] at heq; exact (div_eq_one_iff_eq hl.ne').mp (by linarith)
        rw [hul, show (3 - 2) * Real.pi = Real.pi by ring, tsPos_ends_top.2.1]
      · simp only [show ¬ s ≤ 1 by linarith, show ¬ s ≤ 2 by linarith, not_le.mpr hgt, hs.2, ↓reduceIte]; congr 1; dsimp [s]; field_simp [hl.ne']; ring
    · have hθ := capΘ_pos false; set s := 4 + φ / capΘ false
      have hs : s ∈ Set.Icc 4 5 := ⟨by dsimp [s]; linarith [div_nonneg hφ.1 hθ.le], by dsimp [s]; linarith [(div_le_one hθ).mpr hφ.2]⟩
      refine ⟨s, ⟨by linarith [hs.1], hs.2⟩, ?_⟩
      unfold top1PreCurve; rcases eq_or_lt_of_le hs.1 with heq | hgt
      · rw [← heq]; simp only [show ¬(4 : ℝ) ≤ 1 by norm_num, show ¬(4 : ℝ) ≤ 2 by norm_num, show ¬(4 : ℝ) ≤ 3 by norm_num, le_rfl, ↓reduceIte]
        have hφ0 : φ = 0 := by dsimp [s] at heq; exact (div_eq_zero_iff.mp (by linarith : φ / capΘ false = 0)).resolve_right hθ.ne'
        rw [hφ0]; simp [tvPos_zero 0 false (-1) (Or.inr rfl)]
      · simp only [show ¬ s ≤ 1 by linarith, show ¬ s ≤ 2 by linarith, show ¬ s ≤ 3 by linarith, not_le.mpr hgt, ↓reduceIte]; congr 1; dsimp [s]; field_simp [hθ.ne']; ring

private lemma top2PreCurve_image : top2PreCurve '' Set.Icc 0 5 = rawTop2Set 0 := by
  ext q; refine ⟨?_, ?_⟩
  · rintro ⟨s, hs, rfl⟩
    unfold top2PreCurve rawTop2Set
    by_cases h1 : s ≤ 1
    · simp only [h1, ↓reduceIte]; exact Or.inr ⟨_, ⟨by nlinarith only [capΘ_pos true, h1], by nlinarith only [capΘ_pos true, hs.1]⟩, rfl⟩
    · by_cases h2 : s ≤ 2
      · simp only [h1, h2, ↓reduceIte]; exact Or.inl (Or.inr ⟨_, ⟨by nlinarith only [tvLen_pos true (-1), not_le.mp h1], by nlinarith [tvLen_pos true (-1), h2]⟩, rfl⟩)
      · by_cases h3 : s ≤ 3
        · simp only [h1, h2, h3, ↓reduceIte]; exact Or.inl (Or.inl (Or.inr ⟨_, ⟨by nlinarith only [Real.pi_pos, not_le.mp h2], by nlinarith [Real.pi_pos, h3]⟩, rfl⟩))
        · by_cases h4 : s ≤ 4
          · simp only [h1, h2, h3, h4, ↓reduceIte]; exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, ⟨by nlinarith only [tvLen_pos false 1, h4], by nlinarith [tvLen_pos false 1, not_le.mp h3]⟩, rfl⟩)))
          · simp only [h1, h2, h3, h4, ↓reduceIte]; exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, ⟨by nlinarith only [capΘ_pos false, not_le.mp h4], by nlinarith only [capΘ_pos false, hs.2]⟩, rfl⟩)))
  · intro hq; unfold rawTop2Set at hq
    rcases hq with ((((⟨φ, hφ, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨α, hα, rfl⟩) | ⟨u, hu, rfl⟩) | ⟨φ, hφ, rfl⟩)
    · have hθ := capΘ_pos false; set s := 4 + φ / capΘ false
      have hs : s ∈ Set.Icc 4 5 := ⟨by dsimp [s]; linarith [div_nonneg hφ.1 hθ.le], by dsimp [s]; linarith [(div_le_one hθ).mpr hφ.2]⟩
      refine ⟨s, ⟨by linarith [hs.1], hs.2⟩, ?_⟩
      unfold top2PreCurve; rcases eq_or_lt_of_le hs.1 with heq | hgt
      · rw [← heq]; simp only [show ¬(4 : ℝ) ≤ 1 by norm_num, show ¬(4 : ℝ) ≤ 2 by norm_num, show ¬(4 : ℝ) ≤ 3 by norm_num, le_rfl, ↓reduceIte]
        have hφ0 : φ = 0 := by dsimp [s] at heq; exact (div_eq_zero_iff.mp (by linarith : φ / capΘ false = 0)).resolve_right hθ.ne'
        rw [hφ0]; simp [tvPos_zero 0 false 1 (Or.inl rfl)]
      · simp only [show ¬ s ≤ 1 by linarith, show ¬ s ≤ 2 by linarith, show ¬ s ≤ 3 by linarith, not_le.mpr hgt, ↓reduceIte]; congr 1; dsimp [s]; field_simp [hθ.ne']; ring
    · have hl := tvLen_pos false 1; set s := 4 - u / tvLen false 1
      have hs : s ∈ Set.Icc 3 4 := ⟨by dsimp [s]; linarith [(div_le_one hl).mpr hu.2], by dsimp [s]; linarith [div_nonneg hu.1 hl.le]⟩
      refine ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      unfold top2PreCurve; rcases eq_or_lt_of_le hs.1 with heq | hgt
      · rw [← heq]; simp only [show ¬(3 : ℝ) ≤ 1 by norm_num, show ¬(3 : ℝ) ≤ 2 by norm_num, le_rfl, ↓reduceIte]
        have hul : u = tvLen false 1 := by dsimp [s] at heq; exact (div_eq_one_iff_eq hl.ne').mp (by linarith)
        rw [hul, show (3 - 2) * Real.pi = Real.pi by ring, tsPos_ends_top.2.2.2]
      · simp only [show ¬ s ≤ 1 by linarith, show ¬ s ≤ 2 by linarith, not_le.mpr hgt, hs.2, ↓reduceIte]; congr 1; dsimp [s]; field_simp [hl.ne']; ring
    · set s := 2 + α / Real.pi
      have hs : s ∈ Set.Icc 2 3 := ⟨by dsimp [s]; linarith [div_nonneg hα.1 Real.pi_pos.le], by dsimp [s]; linarith [(div_le_one Real.pi_pos).mpr hα.2]⟩
      refine ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      unfold top2PreCurve; rcases eq_or_lt_of_le hs.1 with heq | hgt
      · rw [← heq]; simp only [show ¬(2 : ℝ) ≤ 1 by norm_num, le_rfl, ↓reduceIte]
        have hα0 : α = 0 := by dsimp [s] at heq; exact (div_eq_zero_iff.mp (by linarith : α / Real.pi = 0)).resolve_right Real.pi_pos.ne'
        rw [hα0, tsPos_ends_top.2.2.1, show (2 - 1 : ℝ) * tvLen true (-1) = tvLen true (-1) by ring]
      · simp only [show ¬ s ≤ 1 by linarith, not_le.mpr hgt, hs.2, ↓reduceIte]; congr 1; dsimp [s]; field_simp [Real.pi_pos.ne']; ring
    · have hl := tvLen_pos true (-1); set s := 1 + u / tvLen true (-1)
      have hs : s ∈ Set.Icc 1 2 := ⟨by dsimp [s]; linarith [div_nonneg hu.1 hl.le], by dsimp [s]; linarith [(div_le_one hl).mpr hu.2]⟩
      refine ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      unfold top2PreCurve; rcases eq_or_lt_of_le hs.1 with heq | hgt
      · have hu0 : u = 0 := by dsimp [s] at heq; exact (div_eq_zero_iff.mp (by linarith : u / tvLen true (-1) = 0)).resolve_right hl.ne'
        rw [hu0, ← heq]; simp [tvPos_zero 0 true (-1) (Or.inr rfl)]
      · simp only [not_le.mpr hgt, hs.2, ↓reduceIte]; congr 1; dsimp [s]; field_simp [hl.ne']; ring
    · have hθ := capΘ_pos true; refine ⟨1 - φ / capΘ true, ⟨by rw [sub_nonneg]; exact (div_le_one hθ).mpr hφ.2, by linarith [div_nonneg hφ.1 hθ.le]⟩, ?_⟩
      unfold top2PreCurve; simp only [show 1 - φ / capΘ true ≤ 1 by linarith [div_nonneg hφ.1 hθ.le], ↓reduceIte]; congr 1; field_simp [hθ.ne']; ring

private lemma step6Top_tf_theta (o : Bool) (cs : Int) (hcs : cs = 1 ∨ cs = -1) :
    shrinkTopMap (step6TopMap (tfPos 0 o cs (capΘ o))) =
      mkPt ((cs : ℝ) * (if o then 3 else 1)) 1 0 := by
  have hp : preBodyMap 0 (reflectY (tfPos 0 o cs (capΘ o))) = mkPt ((cs : ℝ) * capX o) 0 0 := by
    rw [tfPos_theta 0 o cs hcs, show paramU 0 = 0 by unfold paramU; simp]
    have hst := preBodyMap_strand o cs hcs (n := 0) (u := 0) ⟨le_rfl, by unfold paramU; simp⟩
    have hux : unwoundX o 0 = capX o := by
      unfold unwoundX; rw [(strand_zero_bdy o).2.1, (strand_zero_bdy o).1]; simp [capX]
    have huy : unwoundY o 0 = 0 := by
      unfold unwoundY; rw [(strand_zero_bdy o).2.1, (strand_zero_bdy o).1]; simp
    have hsz : shearZ o 0 = 0 := shearZ_zero o
    rw [hux, huy, hsz] at hst; simpa using hst
  have hphi : phiX ((cs : ℝ) * capX o) = (cs : ℝ) * (if o then 3 else 1) := by
    rcases hcs with rfl | rfl <;> cases o <;> simp [phiX_capX_true, phiX_capX_false, phiX_neg]
  simp only [shrinkTopMap, step6TopMap, hp, hphi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, zero_add, lamY_le_one le_rfl, one_mul, neg_zero, zero_div]

private lemma exists_graph_of_param_Icc {γ : ℝ → R3} {xL xR zLo zHi : ℝ}
    (hγc : Continuous γ)
    (hmono : StrictMonoOn (fun s => γ s 0) (Set.Icc 0 5) ∨ StrictAntiOn (fun s => γ s 0) (Set.Icc 0 5))
    (hend : (γ 0 0 = xL ∧ γ 5 0 = xR ∧ γ 0 1 = 1 ∧ γ 5 1 = 1 ∧ γ 0 2 = 0 ∧ γ 5 2 = 0) ∨
            (γ 0 0 = xR ∧ γ 5 0 = xL ∧ γ 0 1 = 1 ∧ γ 5 1 = 1 ∧ γ 0 2 = 0 ∧ γ 5 2 = 0))
    (hLR : xL < xR)
    (hyin : ∀ s ∈ Set.Ioo (0 : ℝ) 5, 1 < γ s 1 ∧ γ s 1 < 200)
    (hzin : ∀ s ∈ Set.Ioo (0 : ℝ) 5, zLo < γ s 2 ∧ γ s 2 < zHi) :
    ∃ yF zF : ℝ → ℝ,
      Continuous yF ∧ Continuous zF ∧
      yF xL = 1 ∧ yF xR = 1 ∧ zF xL = 0 ∧ zF xR = 0 ∧
      (∀ x ∈ Set.Ioo xL xR, 1 < yF x ∧ yF x < 200) ∧
      (∀ x ∈ Set.Ioo xL xR, zLo < zF x ∧ zF x < zHi) ∧
      γ '' Set.Icc 0 5 = {q | ∃ x ∈ Set.Icc xL xR, q = mkPt x (yF x) (zF x)} := by
  have hx_c : Continuous (fun s => γ s 0) := (continuous_proj3 0).comp hγc
  have hy_c : Continuous (fun s => γ s 1) := (continuous_proj3 1).comp hγc
  have hz_c : Continuous (fun s => γ s 2) := (continuous_proj3 2).comp hγc
  have h5 : (0 : ℝ) < 5 := by norm_num
  -- Helper given a strictly increasing parameterization `σ : ℝ → R3` on `[0, 5]` with `σ 0 0 = xL, σ 5 0 = xR`
  have hbuild : ∀ (σ : ℝ → R3), Continuous σ → StrictMonoOn (fun s => σ s 0) (Set.Icc 0 5) →
      σ 0 0 = xL → σ 5 0 = xR → σ 0 1 = 1 → σ 5 1 = 1 → σ 0 2 = 0 → σ 5 2 = 0 →
      (∀ s ∈ Set.Ioo (0 : ℝ) 5, 1 < σ s 1 ∧ σ s 1 < 200) →
      (∀ s ∈ Set.Ioo (0 : ℝ) 5, zLo < σ s 2 ∧ σ s 2 < zHi) →
      ∃ yF zF : ℝ → ℝ, Continuous yF ∧ Continuous zF ∧
        yF xL = 1 ∧ yF xR = 1 ∧ zF xL = 0 ∧ zF xR = 0 ∧
        (∀ x ∈ Set.Ioo xL xR, 1 < yF x ∧ yF x < 200) ∧
        (∀ x ∈ Set.Ioo xL xR, zLo < zF x ∧ zF x < zHi) ∧
        σ '' Set.Icc 0 5 = {q | ∃ x ∈ Set.Icc xL xR, q = mkPt x (yF x) (zF x)} :=
    fun σ hσc hσm h00 h50 h01 h51 h02 h52 hσy hσz => by
      let fx : ℝ → ℝ := fun s => if s ≤ 0 then xL + s else if s ≤ 5 then σ s 0 else xR + (s - 5)
      have hfxc : Continuous fx := by
        unfold fx
        have htail : Continuous (fun s : ℝ => if s ≤ 5 then σ s 0 else xR + (s - 5)) :=
          Continuous.if_le ((continuous_proj3 0).comp hσc) (continuous_const.add (continuous_id.sub continuous_const))
            continuous_id continuous_const fun s hs => by rw [hs, h50]; ring
        exact Continuous.if_le (continuous_const.add continuous_id) htail continuous_id continuous_const
          fun s hs => by rw [hs]; simp [h00]
      have hfxm : StrictMono fx := fun a b hab => by
        unfold fx; split_ifs with ha1 hb1 hb2 ha2 hb3 hb4 <;> try linarith
        · linarith [hσm ⟨le_rfl, h5.le⟩ ⟨by linarith, hb2⟩ (by linarith), h00]
        · exact hσm ⟨(not_le.mp ha1).le, ha2⟩ ⟨by linarith [not_le.mp ha1], hb4⟩ hab
        · have hle : σ a 0 ≤ xR := by
            rcases eq_or_lt_of_le ha2 with rfl | hlt
            · exact h50.le
            · linarith [hσm ⟨by linarith, ha2⟩ ⟨h5.le, le_rfl⟩ hlt, h50]
          linarith
      have hfx0 : fx 0 = xL := by unfold fx; simp
      have hfx5 : fx 5 = xR := by unfold fx; simp [h50]
      have hfxs : Function.Surjective fx := fun x => by
        by_cases h1 : x ≤ xL
        · exact ⟨x - xL, by unfold fx; simp [show x - xL ≤ 0 by linarith]⟩
        · by_cases h2 : x ≤ xR
          · rcases intermediate_value_Icc h5.le hfxc.continuousOn (by rw [hfx0, hfx5]; exact ⟨by linarith, h2⟩) with ⟨s, _, hs⟩
            exact ⟨s, hs⟩
          · exact ⟨5 + (x - xR), by unfold fx; simp [show ¬ 5 + (x - xR) ≤ 0 by linarith, show ¬ 5 + (x - xR) ≤ 5 by linarith]⟩
      rcases continuous_param_inv (f := fun _ : Unit => fx) (hfxc.comp continuous_snd)
        (fun _ => hfxm) (fun _ => hfxs) with ⟨gInv, hgIc, hgIl, hgIr⟩
      let sOfX : ℝ → ℝ := fun x => gInv () x
      have hsC : Continuous sOfX := hgIc.comp (continuous_const.prodMk continuous_id)
      have hfx_eq : ∀ s ∈ Set.Icc (0 : ℝ) 5, fx s = σ s 0 := fun s hs => by
        unfold fx; rcases eq_or_lt_of_le hs.1 with rfl | hp
        · simp [h00]
        · simp [not_le.mpr hp, hs.2]
      have hs_at : ∀ s ∈ Set.Icc (0 : ℝ) 5, sOfX (σ s 0) = s := fun s hs => by
        dsimp [sOfX]; rw [← hfx_eq s hs]; exact hgIl () s
      have hs_inv : ∀ x ∈ Set.Icc xL xR, sOfX x ∈ Set.Icc (0 : ℝ) 5 ∧ σ (sOfX x) 0 = x := fun x hx => by
        have hge : 0 ≤ sOfX x := hfxm.le_iff_le.mp (by dsimp [sOfX]; rw [hgIr, hfx0]; exact hx.1)
        have hle : sOfX x ≤ 5 := hfxm.le_iff_le.mp (by dsimp [sOfX]; rw [hgIr, hfx5]; exact hx.2)
        have hv := hgIr () x; dsimp [sOfX] at hv ⊢; rw [hfx_eq _ ⟨hge, hle⟩] at hv; exact ⟨⟨hge, hle⟩, hv⟩
      have hs_ioo : ∀ x ∈ Set.Ioo xL xR, sOfX x ∈ Set.Ioo (0 : ℝ) 5 := fun x hx => by
        have hs := hs_inv x ⟨hx.1.le, hx.2.le⟩
        exact ⟨lt_of_le_of_ne hs.1.1 fun h0 => by have := hs.2; rw [← h0, h00] at this; linarith [hx.1],
               lt_of_le_of_ne hs.1.2 fun h1 => by have := hs.2; rw [h1, h50] at this; linarith [hx.2]⟩
      refine ⟨fun x => σ (sOfX x) 1, fun x => σ (sOfX x) 2,
        ((continuous_proj3 1).comp hσc).comp hsC, ((continuous_proj3 2).comp hσc).comp hsC,
        by dsimp only; rw [← h00, hs_at 0 ⟨le_rfl, h5.le⟩, h01], by dsimp only; rw [← h50, hs_at 5 ⟨h5.le, le_rfl⟩, h51],
        by dsimp only; rw [← h00, hs_at 0 ⟨le_rfl, h5.le⟩, h02], by dsimp only; rw [← h50, hs_at 5 ⟨h5.le, le_rfl⟩, h52],
        fun x hx => hσy (sOfX x) (hs_ioo x hx), fun x hx => hσz (sOfX x) (hs_ioo x hx), ?_⟩
      ext q; refine ⟨?_, ?_⟩
      · rintro ⟨s, hs, rfl⟩
        have hxm : σ s 0 ∈ Set.Icc xL xR :=
          ⟨h00 ▸ hσm.monotoneOn ⟨le_rfl, h5.le⟩ hs hs.1, h50 ▸ hσm.monotoneOn hs ⟨h5.le, le_rfl⟩ hs.2⟩
        refine ⟨σ s 0, hxm, ?_⟩; dsimp only; rw [hs_at s hs]; ext i; fin_cases i <;> rfl
      · rintro ⟨x, hx, rfl⟩; have hs := hs_inv x hx
        refine ⟨sOfX x, hs.1, ?_⟩; ext i; fin_cases i <;> [exact hs.2; rfl; rfl]
  rcases hmono with hm | ha
  · rcases hend with ⟨h00, h50, h01, h51, h02, h52⟩ | ⟨h00, h50, _, _, _, _⟩
    · exact hbuild γ hγc hm h00 h50 h01 h51 h02 h52 hyin hzin
    · have := hm ⟨le_rfl, h5.le⟩ ⟨h5.le, le_rfl⟩ h5; linarith
  · rcases hend with ⟨h00, h50, _, _, _, _⟩ | ⟨h00, h50, h01, h51, h02, h52⟩
    · have := ha ⟨le_rfl, h5.le⟩ ⟨h5.le, le_rfl⟩ h5; linarith
    · let σ : ℝ → R3 := fun s => γ (5 - s)
      have hσ_img : σ '' Set.Icc 0 5 = γ '' Set.Icc 0 5 := by
        ext q; refine ⟨by rintro ⟨s, hs, rfl⟩; exact ⟨5 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩,
          by rintro ⟨s, hs, rfl⟩; exact ⟨5 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by dsimp [σ]; ring_nf⟩⟩
      rw [← hσ_img]
      exact hbuild σ (hγc.comp (continuous_const.sub continuous_id))
        (fun u hu v hv huv => ha ⟨by linarith [hv.2], by linarith [hv.1]⟩ ⟨by linarith [hu.2], by linarith [hu.1]⟩ (by linarith))
        (by simp [σ, h50]) (by simp [σ, h00]) (by simp [σ, h51]) (by simp [σ, h01]) (by simp [σ, h52]) (by simp [σ, h02])
        (fun s hs => hyin (5 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
        (fun s hs => hzin (5 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)

private noncomputable def top1γ (s : ℝ) : R3 := shrinkTopMap (step6TopMap (top1PreCurve s))

private lemma top1_hseg1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, top1PreCurve s = tfPos 0 true 1 ((1 - s) * capΘ true) := fun s hs => by
  unfold top1PreCurve; simp [hs.2]

private lemma top1_hseg2 : ∀ s ∈ Set.Icc (1 : ℝ) 2, top1PreCurve s = tvPos 0 true 1 ((s - 1) * tvLen true 1) := fun s hs => by
  unfold top1PreCurve; rcases eq_or_lt_of_le hs.1 with rfl | hgt
  · simp [tvPos_zero 0 true 1 (Or.inl rfl)]
  · simp [not_le.mpr hgt, hs.2]

private lemma top1_hseg3 : ∀ s ∈ Set.Icc (2 : ℝ) 3, top1PreCurve s = tsPos false 0 ((s - 2) * Real.pi) := fun s hs => by
  unfold top1PreCurve; rcases eq_or_lt_of_le hs.1 with rfl | hgt
  · simp only [show ¬(2 : ℝ) ≤ 1 by norm_num, le_rfl, ↓reduceIte]; rw [show (2 - 1 : ℝ) * tvLen true 1 = tvLen true 1 by ring, sub_self, zero_mul, tsPos_ends_top.1]
  · simp [show ¬ s ≤ 1 by linarith, not_le.mpr hgt, hs.2]

private lemma top1_hseg4 : ∀ s ∈ Set.Icc (3 : ℝ) 4, top1PreCurve s = tvPos 0 false (-1) ((4 - s) * tvLen false (-1)) := fun s hs => by
  unfold top1PreCurve; rcases eq_or_lt_of_le hs.1 with rfl | hgt
  · simp only [show ¬(3 : ℝ) ≤ 1 by norm_num, show ¬(3 : ℝ) ≤ 2 by norm_num, le_rfl, ↓reduceIte]
    rw [show (3 - 2 : ℝ) * Real.pi = Real.pi by ring, show (4 - 3 : ℝ) * tvLen false (-1) = tvLen false (-1) by ring, tsPos_ends_top.2.1]
  · simp [show ¬ s ≤ 1 by linarith, show ¬ s ≤ 2 by linarith, not_le.mpr hgt, hs.2]

private lemma top1_hseg5 : ∀ s ∈ Set.Icc (4 : ℝ) 5, top1PreCurve s = tfPos 0 false (-1) ((s - 4) * capΘ false) := fun s hs => by
  unfold top1PreCurve; rcases eq_or_lt_of_le hs.1 with rfl | hgt
  · simp only [show ¬(4 : ℝ) ≤ 1 by norm_num, show ¬(4 : ℝ) ≤ 2 by norm_num, show ¬(4 : ℝ) ≤ 3 by norm_num, le_rfl, ↓reduceIte]
    simp [tvPos_zero 0 false (-1) (Or.inr rfl)]
  · simp [show ¬ s ≤ 1 by linarith, show ¬ s ≤ 2 by linarith, show ¬ s ≤ 3 by linarith, not_le.mpr hgt]

private lemma top1_hanti : StrictAntiOn (fun s => top1γ s 0) (Set.Icc 0 5) := by
  have hm1 : StrictAntiOn (fun s => top1γ s 0) (Set.Icc 0 1) := fun u hu v hv huv => by
    dsimp [top1γ]; rw [top1_hseg1 u hu, top1_hseg1 v hv]
    exact strictMonoOn_tf_pos_true ⟨by nlinarith only [capΘ_pos true, hv.2], by nlinarith only [capΘ_pos true, hv.1]⟩
      ⟨by nlinarith only [capΘ_pos true, hu.2], by nlinarith only [capΘ_pos true, hu.1]⟩ (by nlinarith only [capΘ_pos true, huv])
  have hm2 : StrictAntiOn (fun s => top1γ s 0) (Set.Icc 1 2) := fun u hu v hv huv => by
    dsimp [top1γ]; rw [top1_hseg2 u hu, top1_hseg2 v hv]
    have hpreu := preBody_tv_pos_eq true (s := (u - 1) * tvLen true 1) (mul_nonneg (by linarith [hu.1]) (tvLen_pos true 1).le)
    have hprev := preBody_tv_pos_eq true (s := (v - 1) * tvLen true 1) (mul_nonneg (by linarith [hv.1]) (tvLen_pos true 1).le)
    set x1 := capX true * Real.cos capDelta - capY true * Real.sin capDelta
    set y1 := -(capX true * Real.sin capDelta + capY true * Real.cos capDelta)
    have hx1_pos : 0 < phiX x1 := by
      have : 0 < x1 := by dsimp [x1]; nlinarith only [taXt_tbd.1, taYt_tbd.1, taYt_tbd.2, tbCosD_tbd.1, tbSinD_tbd.1, tbSinD_tbd.2]
      have := strictMono_phiX this; rwa [show phiX 0 = 0 by unfold phiX; simp [phiXPos_zero]] at this
    have hz_u : 0 ≤ capZ true + (u - 1) * tvLen true 1 + (11 : ℝ) / 25 * y1 := by
      dsimp [y1]; nlinarith only [taZt_tbd.1, taXt_tbd.1, taXt_tbd.2, taYt_tbd.1, taYt_tbd.2, tbCosD_tbd.1, tbCosD_tbd.2, tbSinD_tbd.1, tbSinD_tbd.2, tvLen_pos true 1, hu.1]
    have hz_lt : capZ true + (u - 1) * tvLen true 1 + (11 : ℝ) / 25 * y1 < capZ true + (v - 1) * tvLen true 1 + (11 : ℝ) / 25 * y1 := by
      nlinarith only [tvLen_pos true 1, huv]
    simp only [shrinkTopMap, step6TopMap, hpreu, hprev, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    dsimp only [y1] at hz_u hz_lt
    rw [lamY_ge_one (by linarith only [hz_u, hz_lt]), lamY_ge_one (by linarith only [hz_u])]; simp only [one_div_mul_eq_div]
    refine div_lt_div_of_pos_left hx1_pos ?_ ?_ <;> linarith only [hz_u, hz_lt]
  have hm3 : StrictAntiOn (fun s => top1γ s 0) (Set.Icc 2 3) := fun u hu v hv huv => by
    dsimp [top1γ]; rw [top1_hseg3 u hu, top1_hseg3 v hv]
    exact strictAntiOn_ts_false ⟨by nlinarith only [Real.pi_pos, hu.1], by nlinarith only [Real.pi_pos, hu.2]⟩
      ⟨by nlinarith only [Real.pi_pos, hv.1], by nlinarith only [Real.pi_pos, hv.2]⟩ (by nlinarith only [Real.pi_pos, huv])
  have hm4 : StrictAntiOn (fun s => top1γ s 0) (Set.Icc 3 4) := fun u hu v hv huv => by
    dsimp [top1γ]; rw [top1_hseg4 u hu, top1_hseg4 v hv]
    have hpreu := preBody_tv_neg_eq false (s := (4 - u) * tvLen false (-1)) (mul_nonneg (by linarith [hu.2]) (tvLen_pos false (-1)).le)
    have hprev := preBody_tv_neg_eq false (s := (4 - v) * tvLen false (-1)) (mul_nonneg (by linarith [hv.2]) (tvLen_pos false (-1)).le)
    have hz_v : 0 ≤ capZ false + (4 - v) * tvLen false (-1) - (11 : ℝ) / 25 * capY false := by
      nlinarith only [taZf_tbd.1, taYf_tbd.2, tvLen_pos false (-1), hv.2]
    have hz_lt : capZ false + (4 - v) * tvLen false (-1) - (11 : ℝ) / 25 * capY false <
        capZ false + (4 - u) * tvLen false (-1) - (11 : ℝ) / 25 * capY false := by nlinarith only [tvLen_pos false (-1), huv]
    simp only [shrinkTopMap, step6TopMap, hpreu, hprev, phiX_neg, phiX_capX_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [lamY_ge_one (by linarith only [hz_v]), lamY_ge_one (by linarith only [hz_v, hz_lt]), mul_neg_one, mul_neg_one, neg_lt_neg_iff]
    refine one_div_lt_one_div_of_lt ?_ ?_ <;> linarith only [hz_v, hz_lt]
  have hm5 : StrictAntiOn (fun s => top1γ s 0) (Set.Icc 4 5) := fun u hu v hv huv => by
    dsimp [top1γ]; rw [top1_hseg5 u hu, top1_hseg5 v hv]
    have hφu : (u - 4) * capΘ false ∈ Set.Icc 0 (capΘ false) := ⟨by nlinarith only [capΘ_pos false, hu.1], by nlinarith only [capΘ_pos false, hu.2]⟩
    have hφv : (v - 4) * capΘ false ∈ Set.Icc 0 (capΘ false) := ⟨by nlinarith only [capΘ_pos false, hv.1], by nlinarith only [capΘ_pos false, hv.2]⟩
    have hpreu := preBody_tf_neg_eq false hφu; have hprev := preBody_tf_neg_eq false hφv
    have hz_lt := strictAntiOn_tf_neg_z3 false hφu hφv (by nlinarith only [capΘ_pos false, huv])
    have hz_v : 0 ≤ capQ false * (Real.sin (capΘ false) - Real.sin ((v - 4) * capΘ false)) -
        (11 : ℝ) / 25 * (-capSgnPy false * capQ false * (capCz false - Real.cos ((v - 4) * capΘ false))) := by
      have hz := (capsPre_z_bounds 0).1 (tfPos 0 false (-1) ((v - 4) * capΘ false)) (Or.inl (Or.inr ⟨_, hφv, rfl⟩))
      rw [show paramZ 0 = 0 by unfold paramZ; simp, hprev] at hz; exact hz
    simp only [shrinkTopMap, step6TopMap, hpreu, hprev, phiX_neg, phiX_capX_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [lamY_ge_one (by linarith only [hz_v]), lamY_ge_one (by linarith only [hz_v, hz_lt]), mul_neg_one, mul_neg_one, neg_lt_neg_iff]
    refine one_div_lt_one_div_of_lt ?_ ?_ <;> linarith only [hz_v, hz_lt]
  exact strictAntiOn_union_Icc_top (strictAntiOn_union_Icc_top (strictAntiOn_union_Icc_top (strictAntiOn_union_Icc_top hm1 hm2) hm3) hm4) hm5

private lemma top1_hint : ∀ s ∈ Set.Ioo (0 : ℝ) 5, (1 < top1γ s 1 ∧ top1γ s 1 < 200) ∧ (0 < top1γ s 2 ∧ top1γ s 2 < 200) := fun s hs => by
  have hcr := cRad_bounds_top
  have hq_y : ∀ p : R3, (shrinkTopMap (step6TopMap p)) 1 = preBodyMap 0 (reflectY p) 2 + 1 := fun _ => rfl
  have hq_z : ∀ p : R3, (shrinkTopMap (step6TopMap p)) 2 = -preBodyMap 0 (reflectY p) 1 / cRad := fun _ => rfl
  dsimp [top1γ]; rw [hq_y, hq_z]
  by_cases h1 : s ≤ 1
  · rw [top1_hseg1 s ⟨hs.1.le, h1⟩]
    have hφ : (1 - s) * capΘ true ∈ Set.Icc 0 (capΘ true) := ⟨by nlinarith only [capΘ_pos true, h1], by nlinarith only [capΘ_pos true, hs.1]⟩
    have hφ_lt : (1 - s) * capΘ true < capΘ true := by nlinarith only [capΘ_pos true, hs.1]
    have hpre := preBody_tf_pos_eq true hφ
    rw [hpre.1]; have hyb := hpre.2.2.2.1 rfl
    have hy_neg := hyb.1 hφ_lt
    have hz_pos : 0 < capQ true * (Real.sin (capΘ true) - Real.sin ((1 - s) * capΘ true)) +
        (11 : ℝ) / 25 * (-(capX true * Real.sin (min z2Off (capQ true * (Real.sin (capΘ true) - Real.sin ((1 - s) * capΘ true))) * cAlpha) +
          capSgnPy true * capQ true * (Real.cos ((1 - s) * capΘ true) - capCz true) * Real.cos (min z2Off (capQ true * (Real.sin (capΘ true) - Real.sin ((1 - s) * capΘ true))) * cAlpha))) := by
      have hθ_lt : capΘ true < Real.pi / 2 := capΘ_lt_pi_half true
      set φ := (1 - s) * capΘ true
      set d := capQ true * (Real.sin (capΘ true) - Real.sin φ)
      set β := min z2Off d * cAlpha
      have hd_pos : 0 < d := mul_pos (capQ_pos true) (sub_pos.mpr
        (Real.strictMonoOn_sin ⟨by linarith only [hφ.1, Real.pi_pos], by linarith only [hφ.2, hθ_lt]⟩
          ⟨by linarith only [capΘ_pos true, Real.pi_pos], hθ_lt.le⟩ hφ_lt))
      have hβ_le : β ≤ d * cAlpha := mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith [tbAlp_tbd.1])
      have hsinβ : Real.sin β ≤ d * cAlpha := (Real.sin_le (mul_nonneg (le_min z2Off_pos.le hd_pos.le) (by linarith [tbAlp_tbd.1]))).trans hβ_le
      have hth_c : Real.cos (capΘ true) = capCz true :=
        Real.cos_arccos (by linarith [capCz_pos true]) (by linarith [capCz_lt_one true])
      have htan_bd : Real.cos φ - capCz true ≤ (11 : ℝ) / 10 * (Real.sin (capΘ true) - Real.sin φ) := by
        let g : ℝ → ℝ := fun t => Real.cos t + (11 : ℝ) / 10 * Real.sin t
        have hg_mono : StrictMonoOn g (Set.Icc 0 (capΘ true)) :=
          strictMonoOn_of_hasDerivAt_pos (fun _ _ => rfl)
            (fun t _ => by convert (Real.hasDerivAt_cos t).add ((Real.hasDerivAt_sin t).const_mul ((11 : ℝ) / 10)) using 1)
            (fun t ht => by
              have hct : capCz true ≤ Real.cos t := by
                rw [← hth_c]
                exact Real.strictAntiOn_cos.antitoneOn ⟨ht.1.le, by linarith [ht.2, hθ_lt, Real.pi_pos]⟩ ⟨(capΘ_pos true).le, by linarith [hθ_lt, Real.pi_pos]⟩ ht.2.le
              have hst : Real.sin t ≤ Real.sin (capΘ true) :=
                Real.strictMonoOn_sin.monotoneOn ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, hθ_lt]⟩
                  ⟨by linarith only [capΘ_pos true, Real.pi_pos], hθ_lt.le⟩ ht.2.le
              nlinarith only [hct, hst, taCzt_tbd.1, taSint_tbd.2])
        have hlt := hg_mono hφ ⟨(capΘ_pos true).le, le_rfl⟩ hφ_lt
        dsimp [g] at hlt; rw [hth_c] at hlt; linarith
      have hcosβ_le : Real.cos β ≤ 1 := Real.cos_le_one β
      have hcr_nn : 0 ≤ Real.cos φ - capCz true := by
        rw [← hth_c]
        exact sub_nonneg.mpr (Real.strictAntiOn_cos.antitoneOn ⟨hφ.1, by linarith [hφ.2, hθ_lt, Real.pi_pos]⟩ ⟨(capΘ_pos true).le, by linarith [hθ_lt, Real.pi_pos]⟩ hφ.2)
      have hyt_le : capQ true * (Real.cos φ - capCz true) ≤ (11 : ℝ) / 10 * d := by dsimp [d]; nlinarith only [htan_bd, capQ_pos true]
      simp only [capSgnPy, ↓reduceIte, one_mul]
      change 0 < d + (11 : ℝ) / 25 * (-(capX true * Real.sin β + capQ true * (Real.cos φ - capCz true) * Real.cos β))
      have hsin_bd : capX true * Real.sin β ≤ (476 : ℝ) / 100 * (d * ((20 : ℝ) / 100)) := by
        have h1 : d * cAlpha ≤ d * ((20 : ℝ) / 100) := mul_le_mul_of_nonneg_left (by linarith only [tbAlp_tbd.2]) hd_pos.le
        have h2 : Real.sin β ≤ d * ((20 : ℝ) / 100) := hsinβ.trans h1
        nlinarith only [taXt_tbd.1, taXt_tbd.2, h2, hd_pos]
      have hyt_bd : capQ true * (Real.cos φ - capCz true) * Real.cos β ≤ (11 : ℝ) / 10 * d := by
        have hqnn : 0 ≤ capQ true * (Real.cos φ - capCz true) := mul_nonneg (capQ_pos true).le hcr_nn
        nlinarith only [hyt_le, hcosβ_le, hqnn]
      linarith only [hd_pos, hsin_bd, hyt_bd]
    have hz_hi : capQ true * (Real.sin (capΘ true) - Real.sin ((1 - s) * capΘ true)) +
        (11 : ℝ) / 25 * (-(capX true * Real.sin (min z2Off (capQ true * (Real.sin (capΘ true) - Real.sin ((1 - s) * capΘ true))) * cAlpha) +
          capSgnPy true * capQ true * (Real.cos ((1 - s) * capΘ true) - capCz true) * Real.cos (min z2Off (capQ true * (Real.sin (capΘ true) - Real.sin ((1 - s) * capΘ true))) * cAlpha))) < 199 := by
      have hle1 : capQ true * (Real.sin (capΘ true) - Real.sin ((1 - s) * capΘ true)) +
          (11 : ℝ) / 25 * (-(capX true * Real.sin (min z2Off (capQ true * (Real.sin (capΘ true) - Real.sin ((1 - s) * capΘ true))) * cAlpha) +
            capSgnPy true * capQ true * (Real.cos ((1 - s) * capΘ true) - capCz true) * Real.cos (min z2Off (capQ true * (Real.sin (capΘ true) - Real.sin ((1 - s) * capΘ true))) * cAlpha))) ≤
          capQ true * (Real.sin (capΘ true) - Real.sin ((1 - s) * capΘ true)) := by linarith only [hyb.2.2.2]
      have hq : capQ true = 15 := by unfold capQ cQout Qout_num Qout_den; norm_num
      have hsn : 0 ≤ Real.sin ((1 - s) * capΘ true) := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, capΘ_lt_pi_half true, Real.pi_pos])
      have h199 : capQ true * (Real.sin (capΘ true) - Real.sin ((1 - s) * capΘ true)) < 199 := by
        rw [hq]; linarith only [hsn, taSint_tbd.2]
      linarith only [hle1, h199]
    rw [mkPt_1, mkPt_2]
    exact ⟨⟨by linarith only [hz_pos], by linarith only [hz_hi]⟩,
           ⟨div_pos (by linarith only [hy_neg]) (by linarith only [hcr.1]),
            (div_lt_iff₀ (by linarith only [hcr.1])).mpr (by linarith only [hyb.2.2.1, hcr.1])⟩⟩
  · by_cases h2 : s ≤ 2
    · rw [top1_hseg2 s ⟨(not_le.mp h1).le, h2⟩]
      have htvp := tvLen_pos true 1
      have hu_nn : 0 ≤ (s - 1) * tvLen true 1 := mul_nonneg (by linarith only [h1]) htvp.le
      have hu_le : (s - 1) * tvLen true 1 ≤ tvLen true 1 := by nlinarith only [h2, htvp]
      have hpre := preBody_tv_pos_eq true hu_nn; rw [hpre, mkPt_1, mkPt_2]
      set y1 := -(capX true * Real.sin capDelta + capY true * Real.cos capDelta)
      have hy1_b : -6 < y1 ∧ y1 < -5 := by
        dsimp [y1]; constructor <;> nlinarith only [taXt_tbd.1, taXt_tbd.2, taYt_tbd.1, taYt_tbd.2, tbCosD_tbd.1, tbCosD_tbd.2, tbSinD_tbd.1, tbSinD_tbd.2]
      have htv : tvLen true 1 < 5 := by unfold tvLen; simp; linarith only [tbZst_tbd.2, taZt_tbd.1]
      change (1 < (capZ true + (s - 1) * tvLen true 1 + (11 : ℝ) / 25 * y1) + 1 ∧
              (capZ true + (s - 1) * tvLen true 1 + (11 : ℝ) / 25 * y1) + 1 < 200) ∧
             (0 < -y1 / cRad ∧ -y1 / cRad < 200)
      exact ⟨⟨by linarith only [taZt_tbd.1, hu_nn, hy1_b.1], by linarith only [taZt_tbd.2, hu_le, htv, hy1_b.2]⟩,
             ⟨div_pos (by linarith only [hy1_b.2]) (by linarith only [hcr.1]),
              (div_lt_iff₀ (by linarith only [hcr.1])).mpr (by linarith only [hy1_b.1, hcr.1])⟩⟩
    · by_cases h3 : s ≤ 3
      · rw [top1_hseg3 s ⟨(not_le.mp h2).le, h3⟩]
        have hα : (s - 2) * Real.pi ∈ Set.Icc 0 Real.pi := ⟨by nlinarith only [h2, Real.pi_pos], by nlinarith only [h3, Real.pi_pos]⟩
        have hrot := rotUnwind_ts_eq false hα
        simp only [tsEnd0, tsEndPi, Bool.false_eq_true, ↓reduceIte, ts_end_rot_eq.1, ts_end_rot_eq.2.1] at hrot
        set ax := capX true * Real.cos capDelta - capY true * Real.sin capDelta
        set ay := -(capX true * Real.sin capDelta + capY true * Real.cos capDelta)
        set y1 := (ay + capY false) / 2 + Real.cos ((s - 2) * Real.pi) * ((ay - capY false) / 2)
        have hay : -(558 : ℝ) / 100 < ay ∧ ay < -(553 : ℝ) / 100 := by
          dsimp [ay]; constructor <;> nlinarith only [taXt_tbd.1, taXt_tbd.2, taYt_tbd.1, taYt_tbd.2, tbCosD_tbd.1, tbCosD_tbd.2, tbSinD_tbd.1, tbSinD_tbd.2]
        have hy1_b : -6 < y1 ∧ y1 < -(9 : ℝ) / 10 := by
          dsimp [y1]; rw [show (ay + capY false) / 2 + Real.cos ((s - 2) * Real.pi) * ((ay - capY false) / 2) =
            ((1 + Real.cos ((s - 2) * Real.pi)) / 2) * ay + ((1 - Real.cos ((s - 2) * Real.pi)) / 2) * capY false by ring]
          constructor <;> nlinarith only [hay.1, hay.2, Real.neg_one_le_cos ((s - 2) * Real.pi), Real.cos_le_one ((s - 2) * Real.pi), taYf_tbd.1, taYf_tbd.2]
        have hpre_y : preBodyMap 0 (reflectY (tsPos false 0 ((s - 2) * Real.pi))) 1 = y1 := by unfold preBodyMap; rw [hrot]; rfl
        have hpre_z : 10 < preBodyMap 0 (reflectY (tsPos false 0 ((s - 2) * Real.pi))) 2 ∧
            preBodyMap 0 (reflectY (tsPos false 0 ((s - 2) * Real.pi))) 2 < 22 := by
          unfold preBodyMap; rw [hrot]; simp only [phiShear, shiftZ2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          have hsh1 : 0 ≤ min 1 (max 0 (-2 * ((ax + -capX false) / 2 + Real.cos ((s - 2) * Real.pi) * ((ax - -capX false) / 2)))) ∧
              min 1 (max 0 (-2 * ((ax + -capX false) / 2 + Real.cos ((s - 2) * Real.pi) * ((ax - -capX false) / 2)))) ≤ 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
          have hsh2 : -1 ≤ min 1 (max (-1) (2 * ((ax + -capX false) / 2 + Real.cos ((s - 2) * Real.pi) * ((ax - -capX false) / 2)))) ∧
              min 1 (max (-1) (2 * ((ax + -capX false) / 2 + Real.cos ((s - 2) * Real.pi) * ((ax - -capX false) / 2)))) ≤ 1 := ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
          have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2; have hsn1 := Real.sin_le_one ((s - 2) * Real.pi)
          constructor <;> nlinarith only [hsh1.1, hsh1.2, hsh2.1, hsh2.2, hsn, hsn1, hy1_b.1, hy1_b.2,
            tbZst_tbd.1, tbZst_tbd.2, tbNuf_tbd.1, tbNuf_tbd.2, tbZ2_tbd.1, tbZ2_tbd.2]
        rw [hpre_y]
        exact ⟨⟨by linarith only [hpre_z.1], by linarith only [hpre_z.2]⟩,
               ⟨div_pos (by linarith only [hy1_b.2]) (by linarith only [hcr.1]),
                (div_lt_iff₀ (by linarith only [hcr.1])).mpr (by linarith only [hy1_b.1, hcr.1])⟩⟩
      · by_cases h4 : s ≤ 4
        · rw [top1_hseg4 s ⟨(not_le.mp h3).le, h4⟩]
          have htvp := tvLen_pos false (-1)
          have hu_nn : 0 ≤ (4 - s) * tvLen false (-1) := mul_nonneg (by linarith only [h4]) htvp.le
          have hu_le : (4 - s) * tvLen false (-1) ≤ tvLen false (-1) := by nlinarith only [h3, htvp]
          have hpre := preBody_tv_neg_eq false hu_nn; rw [hpre, mkPt_1, mkPt_2]
          have htv : tvLen false (-1) < 12 := by unfold tvLen; simp; linarith only [tbZst_tbd.2, taZf_tbd.1, tbZ2_tbd.1]
          exact ⟨⟨by linarith only [taZf_tbd.1, taYf_tbd.2, hu_nn], by linarith only [taZf_tbd.2, taYf_tbd.1, hu_le, htv]⟩,
                 ⟨div_pos (by linarith only [taYf_tbd.2]) (by linarith only [hcr.1]),
                  (div_lt_iff₀ (by linarith only [hcr.1])).mpr (by linarith only [taYf_tbd.1, hcr.1])⟩⟩
        · rw [top1_hseg5 s ⟨(not_le.mp h4).le, hs.2.le⟩]
          have hthp := capΘ_pos false
          have hφ : (s - 4) * capΘ false ∈ Set.Icc 0 (capΘ false) := ⟨by nlinarith only [h4, hthp], by nlinarith only [hs.2, hthp]⟩
          have hφ_lt : (s - 4) * capΘ false < capΘ false := by nlinarith only [hs.2, hthp]
          have hpre := preBody_tf_neg_eq false hφ; rw [hpre, mkPt_1, mkPt_2]
          have hq : capQ false = 3 := by unfold capQ cQin Qin_num; norm_num
          have hth_eq : Real.cos (capΘ false) = capCz false :=
            Real.cos_arccos (by linarith only [capCz_pos false]) (by linarith only [capCz_lt_one false])
          have hcos_gt : capCz false < Real.cos ((s - 4) * capΘ false) := by
            rw [← hth_eq]; exact Real.strictAntiOn_cos ⟨hφ.1, by linarith only [hφ.2, capΘ_lt_pi_half false, Real.pi_pos]⟩
              ⟨hthp.le, by linarith only [capΘ_lt_pi_half false, Real.pi_pos]⟩ hφ_lt
          have hsin_lt : Real.sin ((s - 4) * capΘ false) < Real.sin (capΘ false) :=
            Real.strictMonoOn_sin ⟨by linarith only [hφ.1, Real.pi_pos], by linarith only [hφ.2, capΘ_lt_pi_half false]⟩
              ⟨by linarith only [hthp, Real.pi_pos], (capΘ_lt_pi_half false).le⟩ hφ_lt
          have hsn : 0 ≤ Real.sin ((s - 4) * capΘ false) := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith only [hφ.2, capΘ_lt_pi_half false, Real.pi_pos])
          simp only [capSgnPy, Bool.false_eq_true, ↓reduceIte, hq]
          exact ⟨⟨by nlinarith only [hsin_lt, hcos_gt],
                  by nlinarith only [hsn, hcos_gt, Real.cos_le_one ((s - 4) * capΘ false), taCzf_tbd.1, taSinf_tbd.2]⟩,
                 ⟨div_pos (by nlinarith only [hcos_gt]) (by linarith only [hcr.1]),
                  (div_lt_iff₀ (by linarith only [hcr.1])).mpr (by nlinarith only [Real.cos_le_one ((s - 4) * capΘ false), taCzf_tbd.1, hcr.1])⟩⟩

lemma exists_shrinkTop1_graph :
    ∃ y1 z1 : ℝ → ℝ,
      Continuous y1 ∧ Continuous z1 ∧
      y1 (-1) = 1 ∧ y1 3 = 1 ∧ z1 (-1) = 0 ∧ z1 3 = 0 ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 3, 1 < y1 x ∧ y1 x < 200) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 3, 0 < z1 x ∧ z1 x < 200) ∧
      shrinkTopMap '' preFanTop1Set = {q | ∃ x ∈ Set.Icc (-1 : ℝ) 3, q = mkPt x (y1 x) (z1 x)} := by
  have hγ_img : shrinkTopMap '' preFanTop1Set = top1γ '' Set.Icc 0 5 := by
    unfold preFanTop1Set top1γ; rw [← top1PreCurve_image, ← Set.image_comp, ← Set.image_comp]; rfl
  rw [hγ_img]
  have hγc : Continuous top1γ := (continuous_shrinkTopMap.comp continuous_step6TopMap).comp continuous_top1PreCurve
  have h0 : top1γ 0 = mkPt 3 1 0 := by
    dsimp [top1γ]; unfold top1PreCurve; simp only [show (0 : ℝ) ≤ 1 by norm_num, ↓reduceIte, sub_zero, one_mul]
    simpa using step6Top_tf_theta true 1 (Or.inl rfl)
  have h5 : top1γ 5 = mkPt (-1) 1 0 := by
    dsimp [top1γ]; unfold top1PreCurve
    simp only [show ¬(5 : ℝ) ≤ 1 by norm_num, show ¬(5 : ℝ) ≤ 2 by norm_num, show ¬(5 : ℝ) ≤ 3 by norm_num, show ¬(5 : ℝ) ≤ 4 by norm_num, ↓reduceIte]
    simpa [show (5 - 4 : ℝ) * capΘ false = capΘ false by ring] using step6Top_tf_theta false (-1) (Or.inr rfl)
  exact exists_graph_of_param_Icc hγc (Or.inr top1_hanti)
    (Or.inr ⟨by rw [h0]; rfl, by rw [h5]; rfl, by rw [h0]; rfl, by rw [h5]; rfl, by rw [h0]; rfl, by rw [h5]; rfl⟩)
    (by norm_num) (fun s hs => (top1_hint s hs).1) (fun s hs => (top1_hint s hs).2)

lemma exists_shrinkTop2_graph :
    ∃ y2 z2 : ℝ → ℝ,
      Continuous y2 ∧ Continuous z2 ∧
      y2 (-3) = 1 ∧ y2 1 = 1 ∧ z2 (-3) = 0 ∧ z2 1 = 0 ∧
      (∀ x ∈ Set.Ioo (-3 : ℝ) 1, 1 < y2 x ∧ y2 x < 200) ∧
      (∀ x ∈ Set.Ioo (-3 : ℝ) 1, -200 < z2 x ∧ z2 x < 0) ∧
      shrinkTopMap '' preFanTop2Set = {q | ∃ x ∈ Set.Icc (-3 : ℝ) 1, q = mkPt x (y2 x) (z2 x)} := by
  have ha := top_cap_bounds_a; have hb := top_cap_bounds_b; have hcr := cRad_bounds_top
  let γ : ℝ → R3 := fun s => shrinkTopMap (step6TopMap (top2PreCurve s))
  have hγ_img : shrinkTopMap '' preFanTop2Set = γ '' Set.Icc 0 5 := by
    unfold preFanTop2Set; rw [← top2PreCurve_image, ← Set.image_comp, ← Set.image_comp]; rfl
  rw [hγ_img]
  have hγc : Continuous γ := (continuous_shrinkTopMap.comp continuous_step6TopMap).comp continuous_top2PreCurve
  have h0 : γ 0 = mkPt (-3) 1 0 := by
    dsimp [γ]; unfold top2PreCurve; simp only [show (0 : ℝ) ≤ 1 by norm_num, ↓reduceIte, sub_zero, one_mul]
    simpa using step6Top_tf_theta true (-1) (Or.inr rfl)
  have h5 : γ 5 = mkPt 1 1 0 := by
    dsimp [γ]; unfold top2PreCurve
    simp only [show ¬(5 : ℝ) ≤ 1 by norm_num, show ¬(5 : ℝ) ≤ 2 by norm_num, show ¬(5 : ℝ) ≤ 3 by norm_num, show ¬(5 : ℝ) ≤ 4 by norm_num, ↓reduceIte]
    simpa [show (5 - 4 : ℝ) * capΘ false = capΘ false by ring] using step6Top_tf_theta false 1 (Or.inl rfl)
  have hseg1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, top2PreCurve s = tfPos 0 true (-1) ((1 - s) * capΘ true) := fun s hs => by unfold top2PreCurve; simp [hs.2]
  have hseg2 : ∀ s ∈ Set.Icc (1 : ℝ) 2, top2PreCurve s = tvPos 0 true (-1) ((s - 1) * tvLen true (-1)) := fun s hs => by
    unfold top2PreCurve; rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · simp [tvPos_zero 0 true (-1) (Or.inr rfl)]
    · simp [not_le.mpr hgt, hs.2]
  have hseg3 : ∀ s ∈ Set.Icc (2 : ℝ) 3, top2PreCurve s = tsPos true 0 ((s - 2) * Real.pi) := fun s hs => by
    unfold top2PreCurve; rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · simp only [show ¬(2 : ℝ) ≤ 1 by norm_num, le_rfl, ↓reduceIte]; rw [show (2 - 1 : ℝ) * tvLen true (-1) = tvLen true (-1) by ring, sub_self, zero_mul, tsPos_ends_top.2.2.1]
    · simp [show ¬ s ≤ 1 by linarith, not_le.mpr hgt, hs.2]
  have hseg4 : ∀ s ∈ Set.Icc (3 : ℝ) 4, top2PreCurve s = tvPos 0 false 1 ((4 - s) * tvLen false 1) := fun s hs => by
    unfold top2PreCurve; rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · simp only [show ¬(3 : ℝ) ≤ 1 by norm_num, show ¬(3 : ℝ) ≤ 2 by norm_num, le_rfl, ↓reduceIte]
      rw [show (3 - 2 : ℝ) * Real.pi = Real.pi by ring, show (4 - 3 : ℝ) * tvLen false 1 = tvLen false 1 by ring, tsPos_ends_top.2.2.2]
    · simp [show ¬ s ≤ 1 by linarith, show ¬ s ≤ 2 by linarith, not_le.mpr hgt, hs.2]
  have hseg5 : ∀ s ∈ Set.Icc (4 : ℝ) 5, top2PreCurve s = tfPos 0 false 1 ((s - 4) * capΘ false) := fun s hs => by
    unfold top2PreCurve; rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · simp only [show ¬(4 : ℝ) ≤ 1 by norm_num, show ¬(4 : ℝ) ≤ 2 by norm_num, show ¬(4 : ℝ) ≤ 3 by norm_num, le_rfl, ↓reduceIte]
      simp [tvPos_zero 0 false 1 (Or.inl rfl)]
    · simp [show ¬ s ≤ 1 by linarith, show ¬ s ≤ 2 by linarith, show ¬ s ≤ 3 by linarith, not_le.mpr hgt]
  have hm1 : StrictMonoOn (fun s => γ s 0) (Set.Icc 0 1) := fun u hu v hv huv => by
    dsimp [γ]; rw [hseg1 u hu, hseg1 v hv]
    have hφu : (1 - u) * capΘ true ∈ Set.Icc 0 (capΘ true) := ⟨by nlinarith only [capΘ_pos true, hu.2], by nlinarith only [capΘ_pos true, hu.1]⟩
    have hφv : (1 - v) * capΘ true ∈ Set.Icc 0 (capΘ true) := ⟨by nlinarith only [capΘ_pos true, hv.2], by nlinarith only [capΘ_pos true, hv.1]⟩
    have hpreu := preBody_tf_neg_eq true hφu; have hprev := preBody_tf_neg_eq true hφv
    have hz_lt := strictAntiOn_tf_neg_z3 true hφv hφu (by nlinarith only [capΘ_pos true, huv])
    have hz_u : 0 ≤ capQ true * (Real.sin (capΘ true) - Real.sin ((1 - u) * capΘ true)) -
        (11 : ℝ) / 25 * (-capSgnPy true * capQ true * (capCz true - Real.cos ((1 - u) * capΘ true))) := by
      have hz := (capsPre_z_bounds 0).1 (tfPos 0 true (-1) ((1 - u) * capΘ true)) (Or.inr (Or.inr ⟨_, hφu, rfl⟩))
      rw [show paramZ 0 = 0 by unfold paramZ; simp, hpreu] at hz; exact hz
    simp only [shrinkTopMap, step6TopMap, hpreu, hprev, phiX_neg, phiX_capX_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [lamY_ge_one (by linarith only [hz_u]), lamY_ge_one (by linarith only [hz_u, hz_lt]), mul_neg, mul_neg, neg_lt_neg_iff]; simp only [one_div_mul_eq_div]
    refine div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 3) ?_ ?_ <;> linarith only [hz_u, hz_lt]
  have hm2 : StrictMonoOn (fun s => γ s 0) (Set.Icc 1 2) := fun u hu v hv huv => by
    dsimp [γ]; rw [hseg2 u hu, hseg2 v hv]
    have hpreu := preBody_tv_neg_eq true (s := (u - 1) * tvLen true (-1)) (mul_nonneg (by linarith [hu.1]) (tvLen_pos true (-1)).le)
    have hprev := preBody_tv_neg_eq true (s := (v - 1) * tvLen true (-1)) (mul_nonneg (by linarith [hv.1]) (tvLen_pos true (-1)).le)
    have hz_u : 0 ≤ capZ true + (u - 1) * tvLen true (-1) - (11 : ℝ) / 25 * capY true := by
      nlinarith only [taZt_tbd.1, taYt_tbd.2, tvLen_pos true (-1), hu.1]
    have hz_lt : capZ true + (u - 1) * tvLen true (-1) - (11 : ℝ) / 25 * capY true <
        capZ true + (v - 1) * tvLen true (-1) - (11 : ℝ) / 25 * capY true := by nlinarith only [tvLen_pos true (-1), huv]
    simp only [shrinkTopMap, step6TopMap, hpreu, hprev, phiX_neg, phiX_capX_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [lamY_ge_one (by linarith only [hz_u]), lamY_ge_one (by linarith only [hz_u, hz_lt]), mul_neg, mul_neg, neg_lt_neg_iff]; simp only [one_div_mul_eq_div]
    refine div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 3) ?_ ?_ <;> linarith only [hz_u, hz_lt]
  have hm3 : StrictMonoOn (fun s => γ s 0) (Set.Icc 2 3) := fun u hu v hv huv => by
    dsimp [γ]; rw [hseg3 u hu, hseg3 v hv]
    exact strictMonoOn_ts_true ⟨by nlinarith only [Real.pi_pos, hu.1], by nlinarith only [Real.pi_pos, hu.2]⟩
      ⟨by nlinarith only [Real.pi_pos, hv.1], by nlinarith only [Real.pi_pos, hv.2]⟩ (by nlinarith only [Real.pi_pos, huv])
  have hm4 : StrictMonoOn (fun s => γ s 0) (Set.Icc 3 4) := fun u hu v hv huv => by
    dsimp [γ]; rw [hseg4 u hu, hseg4 v hv]
    have hpreu := preBody_tv_pos_eq false (s := (4 - u) * tvLen false 1) (mul_nonneg (by linarith [hu.2]) (tvLen_pos false 1).le)
    have hprev := preBody_tv_pos_eq false (s := (4 - v) * tvLen false 1) (mul_nonneg (by linarith [hv.2]) (tvLen_pos false 1).le)
    set x1 := capX false * Real.cos capDelta - capY false * Real.sin capDelta
    set y1 := -(capX false * Real.sin capDelta + capY false * Real.cos capDelta)
    have hx1_pos : 0 < phiX x1 := by
      have : 0 < x1 := by dsimp [x1]; nlinarith only [taXf_tbd.1, taYf_tbd.2, tbCosD_tbd.1, tbSinD_tbd.1]
      have := strictMono_phiX this; rwa [show phiX 0 = 0 by unfold phiX; simp [phiXPos_zero]] at this
    have hz_v : 0 ≤ capZ false + (4 - v) * tvLen false 1 + (11 : ℝ) / 25 * y1 := by
      dsimp [y1]; nlinarith only [taZf_tbd.1, taXf_tbd.1, taXf_tbd.2, taYf_tbd.1, taYf_tbd.2, tbCosD_tbd.1, tbCosD_tbd.2, tbSinD_tbd.1, tbSinD_tbd.2, tvLen_pos false 1, hv.2]
    have hz_lt : capZ false + (4 - v) * tvLen false 1 + (11 : ℝ) / 25 * y1 <
        capZ false + (4 - u) * tvLen false 1 + (11 : ℝ) / 25 * y1 := by nlinarith only [tvLen_pos false 1, huv]
    simp only [shrinkTopMap, step6TopMap, hpreu, hprev, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    dsimp only [y1] at hz_v hz_lt
    rw [lamY_ge_one (by linarith only [hz_v, hz_lt]), lamY_ge_one (by linarith only [hz_v])]; simp only [one_div_mul_eq_div]
    refine div_lt_div_of_pos_left hx1_pos ?_ ?_ <;> linarith only [hz_v, hz_lt]
  have hm5 : StrictMonoOn (fun s => γ s 0) (Set.Icc 4 5) := fun u hu v hv huv => by
    dsimp [γ]; rw [hseg5 u hu, hseg5 v hv]
    exact strictMonoOn_tf_pos_false ⟨by nlinarith only [capΘ_pos false, hu.1], by nlinarith only [capΘ_pos false, hu.2]⟩
      ⟨by nlinarith only [capΘ_pos false, hv.1], by nlinarith only [capΘ_pos false, hv.2]⟩ (by nlinarith only [capΘ_pos false, huv])
  have hmono : StrictMonoOn (fun s => γ s 0) (Set.Icc 0 5) :=
    strictMonoOn_union_Icc_top (strictMonoOn_union_Icc_top (strictMonoOn_union_Icc_top (strictMonoOn_union_Icc_top hm1 hm2) hm3) hm4) hm5
  -- Interior y ∈ (1, 200) and z ∈ (-200, 0) for s ∈ (0, 5)
  have hint : ∀ s ∈ Set.Ioo (0 : ℝ) 5, (1 < γ s 1 ∧ γ s 1 < 200) ∧ (-200 < γ s 2 ∧ γ s 2 < 0) := fun s hs => by
    have hq_y : ∀ p : R3, (shrinkTopMap (step6TopMap p)) 1 = preBodyMap 0 (reflectY p) 2 + 1 := fun _ => rfl
    have hq_z : ∀ p : R3, (shrinkTopMap (step6TopMap p)) 2 = -preBodyMap 0 (reflectY p) 1 / cRad := fun _ => rfl
    dsimp [γ]; rw [hq_y, hq_z]
    by_cases h1 : s ≤ 1
    · rw [hseg1 s ⟨hs.1.le, h1⟩]
      have hφ : (1 - s) * capΘ true ∈ Set.Icc 0 (capΘ true) := ⟨by nlinarith only [capΘ_pos true, h1], by nlinarith only [capΘ_pos true, hs.1]⟩
      have hφ_lt : (1 - s) * capΘ true < capΘ true := by nlinarith only [capΘ_pos true, hs.1]
      have hpre := preBody_tf_neg_eq true hφ; rw [hpre]
      have hq : capQ true = 15 := by unfold capQ cQout Qout_num Qout_den; norm_num
      have hth_eq : Real.cos (capΘ true) = capCz true :=
        Real.cos_arccos (by linarith [capCz_pos true]) (by linarith [capCz_lt_one true])
      have hcos_gt : capCz true < Real.cos ((1 - s) * capΘ true) := by
        rw [← hth_eq]
        exact Real.strictAntiOn_cos ⟨hφ.1, by linarith [hφ.2, capΘ_lt_pi_half true, Real.pi_pos]⟩
          ⟨(capΘ_pos true).le, by linarith [capΘ_lt_pi_half true, Real.pi_pos]⟩ hφ_lt
      have hz_gt : 0 < capQ true * (Real.sin (capΘ true) - Real.sin ((1 - s) * capΘ true)) -
          (11 : ℝ) / 25 * (-capSgnPy true * capQ true * (capCz true - Real.cos ((1 - s) * capΘ true))) := by
        have hgt := strictAntiOn_tf_neg_z3 true hφ ⟨(capΘ_pos true).le, le_rfl⟩ hφ_lt
        dsimp only at hgt
        rw [sub_self, mul_zero, hth_eq, sub_self, mul_zero, mul_zero, sub_zero] at hgt; exact hgt
      have hsn : 0 ≤ Real.sin ((1 - s) * capΘ true) := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, capΘ_lt_pi_half true, Real.pi_pos])
      change (1 < (capQ true * (Real.sin (capΘ true) - Real.sin ((1 - s) * capΘ true)) -
          (11 : ℝ) / 25 * (-capSgnPy true * capQ true * (capCz true - Real.cos ((1 - s) * capΘ true)))) + 1 ∧
        (capQ true * (Real.sin (capΘ true) - Real.sin ((1 - s) * capΘ true)) -
          (11 : ℝ) / 25 * (-capSgnPy true * capQ true * (capCz true - Real.cos ((1 - s) * capΘ true)))) + 1 < 200) ∧
        (-200 < -(-capSgnPy true * capQ true * (capCz true - Real.cos ((1 - s) * capΘ true))) / cRad ∧
         -(-capSgnPy true * capQ true * (capCz true - Real.cos ((1 - s) * capΘ true))) / cRad < 0)
      simp only [capSgnPy, ↓reduceIte, hq] at hz_gt ⊢
      exact ⟨⟨by linarith only [hz_gt], by nlinarith only [hsn, hcos_gt, Real.cos_le_one ((1 - s) * capΘ true), taCzt_tbd.1, taSint_tbd.2]⟩,
             ⟨(lt_div_iff₀ (by linarith only [hcr.1])).mpr (by nlinarith only [Real.cos_le_one ((1 - s) * capΘ true), taCzt_tbd.1, hcr.1]),
              div_neg_of_neg_of_pos (by linarith only [hcos_gt]) (by linarith only [hcr.1])⟩⟩
    · by_cases h2 : s ≤ 2
      · rw [hseg2 s ⟨(not_le.mp h1).le, h2⟩]
        have htvp := tvLen_pos true (-1)
        have hu_nn : 0 ≤ (s - 1) * tvLen true (-1) := mul_nonneg (by linarith only [h1]) htvp.le
        have hu_le : (s - 1) * tvLen true (-1) ≤ tvLen true (-1) := by nlinarith only [h2, htvp]
        have hpre := preBody_tv_neg_eq true hu_nn; rw [hpre, mkPt_1, mkPt_2]
        have htv : tvLen true (-1) < 5 := by unfold tvLen; simp; linarith only [tbZst_tbd.2, taZt_tbd.1, tbZ2_tbd.1]
        exact ⟨⟨by linarith only [taZt_tbd.1, taYt_tbd.2, hu_nn], by linarith only [taZt_tbd.2, taYt_tbd.1, hu_le, htv]⟩,
               ⟨(lt_div_iff₀ (by linarith only [hcr.1])).mpr (by linarith only [taYt_tbd.2, hcr.1]),
                div_neg_of_neg_of_pos (by linarith only [taYt_tbd.1]) (by linarith only [hcr.1])⟩⟩
      · by_cases h3 : s ≤ 3
        · rw [hseg3 s ⟨(not_le.mp h2).le, h3⟩]
          have hα : (s - 2) * Real.pi ∈ Set.Icc 0 Real.pi := ⟨by nlinarith only [h2, Real.pi_pos], by nlinarith only [h3, Real.pi_pos]⟩
          have hrot := rotUnwind_ts_eq true hα
          simp only [tsEnd0, tsEndPi, ↓reduceIte, ts_end_rot_eq.2.2.1, ts_end_rot_eq.2.2.2] at hrot
          set bx := capX false * Real.cos capDelta - capY false * Real.sin capDelta
          set by_ := -(capX false * Real.sin capDelta + capY false * Real.cos capDelta)
          set y1 := (capY true + by_) / 2 + Real.cos ((s - 2) * Real.pi) * ((capY true - by_) / 2)
          have hby : (35 : ℝ) / 100 < by_ ∧ by_ < 38 / 100 := by
            dsimp [by_]; constructor <;> nlinarith only [taXf_tbd.1, taXf_tbd.2, taYf_tbd.1, taYf_tbd.2, tbCosD_tbd.1, tbCosD_tbd.2, tbSinD_tbd.1, tbSinD_tbd.2]
          have hy1_b : (3 : ℝ) / 10 < y1 ∧ y1 < 5 := by
            dsimp [y1]; rw [show (capY true + by_) / 2 + Real.cos ((s - 2) * Real.pi) * ((capY true - by_) / 2) =
              ((1 + Real.cos ((s - 2) * Real.pi)) / 2) * capY true + ((1 - Real.cos ((s - 2) * Real.pi)) / 2) * by_ by ring]
            constructor <;> nlinarith only [hby.1, hby.2, Real.neg_one_le_cos ((s - 2) * Real.pi), Real.cos_le_one ((s - 2) * Real.pi), taYt_tbd.1, taYt_tbd.2]
          have hpre_y : preBodyMap 0 (reflectY (tsPos true 0 ((s - 2) * Real.pi))) 1 = y1 := by unfold preBodyMap; rw [hrot]; rfl
          have hpre_z : 10 < preBodyMap 0 (reflectY (tsPos true 0 ((s - 2) * Real.pi))) 2 ∧
              preBodyMap 0 (reflectY (tsPos true 0 ((s - 2) * Real.pi))) 2 < 22 := by
            unfold preBodyMap; rw [hrot]; simp only [phiShear, shiftZ2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            have hsh1 : 0 ≤ min 1 (max 0 (-2 * ((-capX true + bx) / 2 + Real.cos ((s - 2) * Real.pi) * ((-capX true - bx) / 2)))) ∧
                min 1 (max 0 (-2 * ((-capX true + bx) / 2 + Real.cos ((s - 2) * Real.pi) * ((-capX true - bx) / 2)))) ≤ 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
            have hsh2 : -1 ≤ min 1 (max (-1) (2 * ((-capX true + bx) / 2 + Real.cos ((s - 2) * Real.pi) * ((-capX true - bx) / 2)))) ∧
                min 1 (max (-1) (2 * ((-capX true + bx) / 2 + Real.cos ((s - 2) * Real.pi) * ((-capX true - bx) / 2)))) ≤ 1 := ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
            have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2; have hsn1 := Real.sin_le_one ((s - 2) * Real.pi)
            constructor <;> nlinarith only [hsh1.1, hsh1.2, hsh2.1, hsh2.2, hsn, hsn1, hy1_b.1, hy1_b.2,
              tbZst_tbd.1, tbZst_tbd.2, tbNut_tbd.1, tbNut_tbd.2, tbZ2_tbd.1, tbZ2_tbd.2]
          rw [hpre_y]
          exact ⟨⟨by linarith only [hpre_z.1], by linarith only [hpre_z.2]⟩,
                 ⟨(lt_div_iff₀ (by linarith only [hcr.1])).mpr (by linarith only [hy1_b.2, hcr.1]),
                  div_neg_of_neg_of_pos (by linarith only [hy1_b.1]) (by linarith only [hcr.1])⟩⟩
        · by_cases h4 : s ≤ 4
          · rw [hseg4 s ⟨(not_le.mp h3).le, h4⟩]
            have htvp := tvLen_pos false 1
            have hu_nn : 0 ≤ (4 - s) * tvLen false 1 := mul_nonneg (by linarith only [h4]) htvp.le
            have hu_le : (4 - s) * tvLen false 1 ≤ tvLen false 1 := by nlinarith only [h3, htvp]
            have hpre := preBody_tv_pos_eq false hu_nn; rw [hpre, mkPt_1, mkPt_2]
            set y1 := -(capX false * Real.sin capDelta + capY false * Real.cos capDelta)
            have hy1_b : (3 : ℝ) / 10 < y1 ∧ y1 < 1 := by
              dsimp [y1]; constructor <;> nlinarith only [taXf_tbd.1, taXf_tbd.2, taYf_tbd.1, taYf_tbd.2, tbCosD_tbd.1, tbCosD_tbd.2, tbSinD_tbd.1, tbSinD_tbd.2]
            have htv : tvLen false 1 < 13 := by unfold tvLen; simp; linarith only [tbZst_tbd.2, taZf_tbd.1]
            change (1 < (capZ false + (4 - s) * tvLen false 1 + (11 : ℝ) / 25 * y1) + 1 ∧
                    (capZ false + (4 - s) * tvLen false 1 + (11 : ℝ) / 25 * y1) + 1 < 200) ∧
                   (-200 < -y1 / cRad ∧ -y1 / cRad < 0)
            exact ⟨⟨by linarith only [taZf_tbd.1, hu_nn, hy1_b.1], by linarith only [taZf_tbd.2, hu_le, htv, hy1_b.2]⟩,
                   ⟨(lt_div_iff₀ (by linarith only [hcr.1])).mpr (by linarith only [hy1_b.2, hcr.1]),
                    div_neg_of_neg_of_pos (by linarith only [hy1_b.1]) (by linarith only [hcr.1])⟩⟩
          · rw [hseg5 s ⟨(not_le.mp h4).le, hs.2.le⟩]
            have hthp := capΘ_pos false
            have hφ : (s - 4) * capΘ false ∈ Set.Icc 0 (capΘ false) := ⟨by nlinarith only [h4, hthp], by nlinarith only [hs.2, hthp]⟩
            have hφ_lt : (s - 4) * capΘ false < capΘ false := by nlinarith only [hs.2, hthp]
            have hpre := preBody_tf_pos_eq false hφ; rw [hpre.1, mkPt_1, mkPt_2]
            have hyb := hpre.2.2.2.2 rfl
            have hy_pos := hyb.1 hφ_lt
            have hq : capQ false = 3 := by unfold capQ cQin Qin_num; norm_num
            have hsin_lt : Real.sin ((s - 4) * capΘ false) < Real.sin (capΘ false) :=
              Real.strictMonoOn_sin ⟨by linarith only [hφ.1, Real.pi_pos], by linarith only [hφ.2, capΘ_lt_pi_half false]⟩
                ⟨by linarith only [hthp, Real.pi_pos], (capΘ_lt_pi_half false).le⟩ hφ_lt
            have hsn : 0 ≤ Real.sin ((s - 4) * capΘ false) := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith only [hφ.2, capΘ_lt_pi_half false, Real.pi_pos])
            rw [hq] at hy_pos hyb ⊢
            exact ⟨⟨by linarith only [hsin_lt, hy_pos],
                    by linarith only [hsn, taSinf_tbd.2, hyb.2.2.2]⟩,
                   ⟨(lt_div_iff₀ (by linarith only [hcr.1])).mpr (by linarith only [hyb.2.2.2, hcr.1]),
                    div_neg_of_neg_of_pos (by linarith only [hy_pos]) (by linarith only [hcr.1])⟩⟩
  exact exists_graph_of_param_Icc hγc (Or.inl hmono)
    (Or.inl ⟨by rw [h0]; rfl, by rw [h5]; rfl, by rw [h0]; rfl, by rw [h5]; rfl, by rw [h0]; rfl, by rw [h5]; rfl⟩)
    (by norm_num) (fun s hs => (hint s hs).1) (fun s hs => (hint s hs).2)

end TightKnotC22b
