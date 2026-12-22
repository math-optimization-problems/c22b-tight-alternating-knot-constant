module

public import C22b.CapSep


@[expose] public section

open Real

namespace TightKnotC22b


lemma two_div_pi_mul_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    (2 / Real.pi) * x ≤ Real.sin x :=
  Real.mul_le_sin hx0 hx1

private lemma norm_ge_two_of_coord_ge_two {p q : R3} (i : Fin 3) (h : 2 ≤ |p i - q i|) :
    2 ≤ ‖p - q‖ := by
  have h1 : |p i - q i| ≤ ‖p - q‖ := by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (p - q) i
  linarith

private lemma circle_chord_sq (R a b : ℝ) :
    (R * (Real.cos a - Real.cos b)) ^ 2 + (R * (Real.sin a - Real.sin b)) ^ 2 =
      (2 * R * Real.sin ((a - b) / 2)) ^ 2 := by
  have hc : Real.cos a - Real.cos b = -2 * Real.sin ((a + b) / 2) * Real.sin ((a - b) / 2) := by
    rw [Real.cos_sub_cos]
  have hs : Real.sin a - Real.sin b = 2 * Real.sin ((a - b) / 2) * Real.cos ((a + b) / 2) := by
    rw [Real.sin_sub_sin]
  rw [hc, hs]
  have h1 := Real.sin_sq_add_cos_sq ((a + b) / 2)
  linear_combination (4 * R ^ 2 * Real.sin ((a - b) / 2) ^ 2) * h1

private lemma two_mul_R_sin_ge_two {R δ : ℝ} (hR : 0 < R) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ Real.pi)
    (harc : Real.pi ≤ R * δ) :
    2 ≤ 2 * R * Real.sin (δ / 2) := by
  have hsin := two_div_pi_mul_le_sin (by linarith : 0 ≤ δ / 2) (by linarith : δ / 2 ≤ Real.pi / 2)
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 2 * R * ((2 / Real.pi) * (δ / 2)) ≤ 2 * R * Real.sin (δ / 2) :=
    mul_le_mul_of_nonneg_left hsin (by linarith)
  have h2 : 2 * R * ((2 / Real.pi) * (δ / 2)) = (2 / Real.pi) * (R * δ) := by
    field_simp [hpi.ne']
  have h3 : (2 : ℝ) ≤ (2 / Real.pi) * (R * δ) :=
    calc (2 : ℝ) = (2 / Real.pi) * Real.pi := by field_simp [hpi.ne']
      _ ≤ (2 / Real.pi) * (R * δ) := mul_le_mul_of_nonneg_left harc (by positivity)
  linarith

private lemma arcsep_extra_decide :
    ((evCap0 true).px.hi < 5 * SCALE) ∧
    ((evCap0 false).px.hi < 3 * SCALE) ∧
    (-6 * SCALE < (capX2Bot_iv true).lo) ∧
    (-6 * SCALE < (capX2Bot_iv false).lo) ∧
    (13 * SCALE < (capD_iv false).lo * 5) ∧
    (9 * SCALE < z2Off_iv.lo * 10) ∧
    (2 * SCALE < (((evCap0 true).px.mul capCosDelta_iv).sub ((capY_iv true).mul capSinDelta_iv)).lo) ∧
    (2 * SCALE < ((evCap0 false).px.mul capCosDelta_iv).lo) := by
  decide +kernel

private lemma capX_out_lt_five : capX true < 5 := by
  have h1 : ((evCap0 true).px.hi : ℝ) < 5 * scaleR := by unfold scaleR; exact_mod_cast arcsep_extra_decide.1
  exact (mem_capX true).2.trans_lt ((div_lt_iff₀ scaleR_pos).mpr h1)

private lemma capX_in_lt_three : capX false < 3 := by
  have h1 : ((evCap0 false).px.hi : ℝ) < 3 * scaleR := by unfold scaleR; exact_mod_cast arcsep_extra_decide.2.1
  exact (mem_capX false).2.trans_lt ((div_lt_iff₀ scaleR_pos).mpr h1)

private lemma capX2Bot_gt_neg_six (o : Bool) : -6 < capX2Bot o := by
  have h1 : (-6 : ℝ) * scaleR < ((capX2Bot_iv o).lo : ℝ) := by
    unfold scaleR
    cases o <;> [exact_mod_cast arcsep_extra_decide.2.2.2.1; exact_mod_cast arcsep_extra_decide.2.2.1]
  exact ((lt_div_iff₀ scaleR_pos).mpr h1).trans_le (mem_capX2Bot o).1

private lemma capD_in_gt_13_5 : (13 : ℝ) / 5 < capD false := by
  have h1 : (13 : ℝ) * scaleR < ((capD_iv false).lo : ℝ) * 5 := by
    unfold scaleR; exact_mod_cast arcsep_extra_decide.2.2.2.2.1
  have h2 : (13 : ℝ) / 5 < ((capD_iv false).lo : ℝ) / scaleR := by
    rw [div_lt_div_iff₀ (by norm_num) scaleR_pos]; linarith
  exact h2.trans_le (mem_capD false).1

private lemma z2Off_gt_9_10 : (9 : ℝ) / 10 < z2Off := by
  have h1 : (9 : ℝ) * scaleR < (z2Off_iv.lo : ℝ) * 10 := by
    unfold scaleR; exact_mod_cast arcsep_extra_decide.2.2.2.2.2.1
  have h2 : (9 : ℝ) / 10 < (z2Off_iv.lo : ℝ) / scaleR := by
    rw [div_lt_div_iff₀ (by norm_num) scaleR_pos]; linarith
  exact h2.trans_le mem_z2Off.1

private lemma bfPos_neg_x_lt_neg_two (o : Bool) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o) :
    bfPos o (-1) φ 0 < -2 := by
  have hcos_le : Real.cos φ ≤ 1 := Real.cos_le_one φ
  have hcos_ge : capCz o ≤ Real.cos φ := by
    have hcz : capCz o = Real.cos (capΘ o) :=
      (Real.cos_arccos (by linarith [capCz_pos o]) (by linarith [capCz_lt_one o])).symm
    rw [hcz]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hφ0 (by linarith [capΘ_lt_pi_half o, Real.pi_pos]) hφ1
  change -(capX o * Real.cos capDelta + (capSgnPy o * capQ o * (capCz o - Real.cos φ)) * Real.sin capDelta) < -2
  cases o
  · have hy_nn : 0 ≤ capSgnPy false * capQ false * (capCz false - Real.cos φ) := by
      simp only [capSgnPy, Bool.false_eq_true, ↓reduceIte]; nlinarith [capQ_pos false]
    have hm := Iv.mem_mul (mem_capX false) mem_capCosSinDelta.1
    have h1 : (2 : ℝ) * scaleR < (((evCap0 false).px.mul capCosDelta_iv).lo : ℝ) := by
      unfold scaleR; exact_mod_cast arcsep_extra_decide.2.2.2.2.2.2.2
    have hgt : 2 < capX false * Real.cos capDelta := ((lt_div_iff₀ scaleR_pos).mpr h1).trans_le hm.1
    nlinarith [sin_capDelta_pos]
  · have hy_ge : -capY true ≤ capSgnPy true * capQ true * (capCz true - Real.cos φ) := by
      unfold capY capSgnPy; simp only [↓reduceIte]; nlinarith [capQ_pos true]
    have hm := Iv.mem_sub (Iv.mem_mul (mem_capX true) mem_capCosSinDelta.1)
      (Iv.mem_mul (mem_capY true) mem_capCosSinDelta.2)
    have h1 : (2 : ℝ) * scaleR < ((((evCap0 true).px.mul capCosDelta_iv).sub ((capY_iv true).mul capSinDelta_iv)).lo : ℝ) := by
      unfold scaleR; exact_mod_cast arcsep_extra_decide.2.2.2.2.2.2.1
    have hgt : 2 < capX true * Real.cos capDelta - capY true * Real.sin capDelta :=
      ((lt_div_iff₀ scaleR_pos).mpr h1).trans_le hm.1
    nlinarith [sin_capDelta_pos]


lemma dist_bf_same_ge_two (o : Bool) {cs : Int} (hcs : cs = 1 ∨ cs = -1) {φ1 φ2 : ℝ}
    (h1a : 0 ≤ φ1) (h1b : φ1 ≤ capΘ o) (h2a : 0 ≤ φ2) (h2b : φ2 ≤ capΘ o)
    (harc : Real.pi ≤ capQ o * |φ1 - φ2|) :
    2 ≤ ‖bfPos o cs φ1 - bfPos o cs φ2‖ := by
  have hbase : 2 ≤ ‖bfPos1 o φ1 - bfPos1 o φ2‖ := by
    have hsgn2 : capSgnPy o ^ 2 = 1 := by cases o <;> simp [capSgnPy]
    have hsq : ‖bfPos1 o φ1 - bfPos1 o φ2‖ ^ 2 =
        (2 * capQ o * Real.sin (|φ1 - φ2| / 2)) ^ 2 := by
      rw [norm_sq_R3]
      simp only [bfPos1, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hy : (capSgnPy o * capQ o * (capCz o - Real.cos φ1) -
          capSgnPy o * capQ o * (capCz o - Real.cos φ2)) ^ 2 =
          (capQ o * (Real.cos φ1 - Real.cos φ2)) ^ 2 := by
        have : (capSgnPy o * capQ o * (capCz o - Real.cos φ1) -
            capSgnPy o * capQ o * (capCz o - Real.cos φ2)) ^ 2 =
            capSgnPy o ^ 2 * (capQ o * (Real.cos φ1 - Real.cos φ2)) ^ 2 := by ring
        rw [this, hsgn2]; ring
      have hz : (-capQ o * (Real.sin (capΘ o) - Real.sin φ1) -
          (-capQ o * (Real.sin (capΘ o) - Real.sin φ2))) ^ 2 =
          (capQ o * (Real.sin φ1 - Real.sin φ2)) ^ 2 := by ring
      have hch := circle_chord_sq (capQ o) φ1 φ2
      have habs_sin : Real.sin (|φ1 - φ2| / 2) ^ 2 = Real.sin ((φ1 - φ2) / 2) ^ 2 := by
        rcases le_total 0 (φ1 - φ2) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, neg_div, Real.sin_neg, neg_sq]
      rw [sub_self, zero_pow two_ne_zero, zero_add, hy, hz, hch]
      linear_combination -(2 * capQ o) ^ 2 * habs_sin
    have hle : |φ1 - φ2| ≤ Real.pi := by
      rw [abs_le]; constructor <;> linarith [capΘ_lt_pi_half o]
    have h2 := two_mul_R_sin_ge_two (capQ_pos o) (abs_nonneg _) hle harc
    nlinarith [norm_nonneg (bfPos1 o φ1 - bfPos1 o φ2)]
  rcases hcs with rfl | rfl
  · exact hbase
  · rw [bfPos_neg, bfPos_neg, norm_screwPi_sub]; exact hbase

lemma dist_tf_same_ge_two (n : ℕ) (o : Bool) {cs : Int} (hcs : cs = 1 ∨ cs = -1) {φ1 φ2 : ℝ}
    (h1a : 0 ≤ φ1) (h1b : φ1 ≤ capΘ o) (h2a : 0 ≤ φ2) (h2b : φ2 ≤ capΘ o)
    (harc : Real.pi ≤ capQ o * |φ1 - φ2|) :
    2 ≤ ‖tfPos n o cs φ1 - tfPos n o cs φ2‖ := by
  rcases hcs with rfl | rfl
  · rw [tfPos_one, tfPos_one, tfPos1, tfPos1, norm_tauTop_sub]
    exact dist_bf_same_ge_two o (Or.inl rfl) h1a h1b h2a h2b harc
  · rw [tfPos_neg, tfPos_neg, norm_screwPi_sub, tfPos1, tfPos1, norm_tauTop_sub]
    exact dist_bf_same_ge_two o (Or.inl rfl) h1a h1b h2a h2b harc

lemma dist_tv_same_ge_two (n : ℕ) (o : Bool) (cs : Int) {s1 s2 : ℝ}
    (harc : Real.pi ≤ |s1 - s2|) :
    2 ≤ ‖tvPos n o cs s1 - tvPos n o cs s2‖ := by
  apply norm_ge_two_of_coord_ge_two 2
  have h : tvPos n o cs s1 2 - tvPos n o cs s2 2 = s1 - s2 := by
    unfold tvPos; split_ifs <;> simp
  rw [h]; linarith [Real.pi_gt_three]

lemma dist_br_same_ge_two (o : Bool) {s1 s2 : ℝ} (harc : Real.pi ≤ |s1 - s2|) :
    2 ≤ ‖brPos o s1 - brPos o s2‖ := by
  apply norm_ge_two_of_coord_ge_two 2
  have h : brPos o s1 2 - brPos o s2 2 = -(s1 - s2) := by simp [brPos]
  rw [h, abs_neg]; linarith [Real.pi_gt_three]

lemma dist_bs_same_ge_two (o : Bool) {α1 α2 : ℝ}
    (h1a : 0 ≤ α1) (h1b : α1 ≤ Real.pi) (h2a : 0 ≤ α2) (h2b : α2 ≤ Real.pi)
    (harc : Real.pi ≤ capD o * |α1 - α2|) :
    2 ≤ ‖bsPos o α1 - bsPos o α2‖ := by
  let hx : ℝ := (capX2Bot o - capX o) / 2
  let hy : ℝ := (capY2Bot o - (-capY o)) / 2
  have hD2 : hx ^ 2 + hy ^ 2 = capD o ^ 2 := by
    unfold capD; exact (Real.sq_sqrt (by positivity)).symm
  have hsq : ‖bsPos o α1 - bsPos o α2‖ ^ 2 =
      (2 * capD o * Real.sin (|α1 - α2| / 2)) ^ 2 := by
    rw [norm_sq_R3]
    simp only [bsPos, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hch := circle_chord_sq (capD o) α1 α2
    have habs_sin : Real.sin (|α1 - α2| / 2) ^ 2 = Real.sin ((α1 - α2) / 2) ^ 2 := by
      rcases le_total 0 (α1 - α2) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, neg_div, Real.sin_neg, neg_sq]
    have hxy : (((capX2Bot o + capX o) / 2 + Real.cos α1 * hx) -
          ((capX2Bot o + capX o) / 2 + Real.cos α2 * hx)) ^ 2 +
        (((capY2Bot o + -capY o) / 2 + Real.cos α1 * hy) -
          ((capY2Bot o + -capY o) / 2 + Real.cos α2 * hy)) ^ 2 =
        (capD o * (Real.cos α1 - Real.cos α2)) ^ 2 := by
      calc _ = (hx ^ 2 + hy ^ 2) * (Real.cos α1 - Real.cos α2) ^ 2 := by ring
        _ = capD o ^ 2 * (Real.cos α1 - Real.cos α2) ^ 2 := by rw [hD2]
        _ = (capD o * (Real.cos α1 - Real.cos α2)) ^ 2 := by ring
    dsimp only [hx, hy] at hxy
    nlinarith [hxy, hch, habs_sin]
  have hle : |α1 - α2| ≤ Real.pi := by rw [abs_le]; constructor <;> linarith
  have h2 := two_mul_R_sin_ge_two (capD_pos o) (abs_nonneg _) hle harc
  nlinarith [norm_nonneg (bsPos o α1 - bsPos o α2)]

lemma dist_ts_same_ge_two (second : Bool) (n : ℕ) {α1 α2 : ℝ}
    (h1a : 0 ≤ α1) (h1b : α1 ≤ Real.pi) (h2a : 0 ≤ α2) (h2b : α2 ≤ Real.pi)
    (harc : Real.pi ≤ (capNormUp second / 2) * |α1 - α2|) :
    2 ≤ ‖tsPos second n α1 - tsPos second n α2‖ := by
  let a := tsEnd0 second; let b := tsEndPi second
  let hx : ℝ := (a.1 - b.1) / 2; let hy : ℝ := (a.2 - b.2) / 2
  have hN2 : hx ^ 2 + hy ^ 2 = (capNormUp second / 2) ^ 2 := tsHalf_sq second
  have hsq : ‖tsPos second n α1 - tsPos second n α2‖ ^ 2 =
      (2 * (capNormUp second / 2) * Real.sin (|α1 - α2| / 2)) ^ 2 := by
    rw [norm_sq_R3]
    simp only [tsPos, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hch := circle_chord_sq (capNormUp second / 2) α1 α2
    have habs_sin : Real.sin (|α1 - α2| / 2) ^ 2 = Real.sin ((α1 - α2) / 2) ^ 2 := by
      rcases le_total 0 (α1 - α2) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, neg_div, Real.sin_neg, neg_sq]
    have hxy : (((a.1 + b.1) / 2 + Real.cos α1 * hx) - ((a.1 + b.1) / 2 + Real.cos α2 * hx)) ^ 2 +
        (((a.2 + b.2) / 2 + Real.cos α1 * hy) - ((a.2 + b.2) / 2 + Real.cos α2 * hy)) ^ 2 =
        ((capNormUp second / 2) * (Real.cos α1 - Real.cos α2)) ^ 2 := by
      calc _ = (hx ^ 2 + hy ^ 2) * (Real.cos α1 - Real.cos α2) ^ 2 := by ring
        _ = (capNormUp second / 2) ^ 2 * (Real.cos α1 - Real.cos α2) ^ 2 := by rw [hN2]
        _ = ((capNormUp second / 2) * (Real.cos α1 - Real.cos α2)) ^ 2 := by ring
    dsimp only [a, b, hx, hy] at hxy
    nlinarith [hxy, hch, habs_sin]
  have hle : |α1 - α2| ≤ Real.pi := by rw [abs_le]; constructor <;> linarith
  have h2 := two_mul_R_sin_ge_two (by linarith [capNormUp_pos second]) (abs_nonneg _) hle harc
  nlinarith [norm_nonneg (tsPos second n α1 - tsPos second n α2)]


lemma dist_tv_tf_same_ge_two (n : ℕ) (o : Bool) {cs : Int} (hcs : cs = 1 ∨ cs = -1) {s φ : ℝ}
    (hs0 : 0 ≤ s) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o)
    (harc : Real.pi ≤ s + capQ o * φ) :
    2 ≤ ‖tvPos n o cs s - tfPos n o cs φ‖ := by
  apply norm_ge_two_of_coord_ge_two 2
  have hdz : tvPos n o cs s 2 - tfPos n o cs φ 2 = s + capQ o * Real.sin φ := by
    rcases hcs with rfl | rfl
    · simp only [tvPos, tfPos, tfPos1, tauTop, bfPos1, ↓reduceIte, PiLp.toLp_apply, Matrix.cons_val]
      rw [capZ_eq_mul_sin]; ring
    · simp only [tvPos, tfPos, tfPos1, tauTop, bfPos1, screwPi, show ¬((-1 : Int) = 1) by decide,
        ↓reduceIte, PiLp.toLp_apply, Matrix.cons_val]
      rw [capZ_eq_mul_sin]; ring
  have hsin := two_div_pi_mul_le_sin hφ0 (hφ1.trans (capΘ_lt_pi_half o).le)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs_le : (2 / Real.pi) * s ≤ s := by
    have : 2 / Real.pi ≤ 1 := by rw [div_le_one hpi]; linarith [Real.pi_gt_three]
    nlinarith
  have hcomb : (2 / Real.pi) * (s + capQ o * φ) ≤ s + capQ o * Real.sin φ := by
    nlinarith [capQ_pos o]
  have hge2 : (2 : ℝ) ≤ (2 / Real.pi) * (s + capQ o * φ) :=
    calc (2 : ℝ) = (2 / Real.pi) * Real.pi := by field_simp [hpi.ne']
      _ ≤ (2 / Real.pi) * (s + capQ o * φ) := mul_le_mul_of_nonneg_left harc (by positivity)
  rw [hdz, abs_of_nonneg (by linarith)]; linarith

lemma dist_br_bf_same_ge_two (o : Bool) {s φ : ℝ}
    (hs0 : 0 ≤ s) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o)
    (harc : Real.pi ≤ s + capQ o * φ) :
    2 ≤ ‖brPos o s - bfPos o (-1) φ‖ := by
  apply norm_ge_two_of_coord_ge_two 2
  have hdz : bfPos o (-1) φ 2 - brPos o s 2 = s + capQ o * Real.sin φ := by
    simp only [brPos, bfPos, bfPos1, screwPi, show ¬((-1 : Int) = 1) by decide,
      ↓reduceIte, PiLp.toLp_apply, Matrix.cons_val]
    rw [capZ_eq_mul_sin]; ring
  have hsin := two_div_pi_mul_le_sin hφ0 (hφ1.trans (capΘ_lt_pi_half o).le)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs_le : (2 / Real.pi) * s ≤ s := by
    have : 2 / Real.pi ≤ 1 := by rw [div_le_one hpi]; linarith [Real.pi_gt_three]
    nlinarith
  have hcomb : (2 / Real.pi) * (s + capQ o * φ) ≤ s + capQ o * Real.sin φ := by
    nlinarith [capQ_pos o]
  have hge2 : (2 : ℝ) ≤ (2 / Real.pi) * (s + capQ o * φ) :=
    calc (2 : ℝ) = (2 / Real.pi) * Real.pi := by field_simp [hpi.ne']
      _ ≤ (2 / Real.pi) * (s + capQ o * φ) := mul_le_mul_of_nonneg_left harc (by positivity)
  rw [abs_sub_comm, hdz, abs_of_nonneg (by linarith)]; linarith

lemma dist_bs_br_same_ge_two (o : Bool) {α s : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi) (hs1 : s ≤ z2Off)
    (harc : Real.pi ≤ (z2Off - s) + capD o * α) :
    2 ≤ ‖bsPos o α - brPos o s‖ := by
  by_cases hhalf : α ≤ Real.pi / 2
  · apply norm_ge_two_of_coord_ge_two 2
    have hdz : brPos o s 2 - bsPos o α 2 = (z2Off - s) + capD o * Real.sin α := by
      simp only [brPos, bsPos, PiLp.toLp_apply, Matrix.cons_val]; ring
    have hsin := two_div_pi_mul_le_sin hα0 hhalf
    have hpi : 0 < Real.pi := Real.pi_pos
    have hd_nn : 0 ≤ z2Off - s := by linarith
    have hd_le : (2 / Real.pi) * (z2Off - s) ≤ z2Off - s := by
      have : 2 / Real.pi ≤ 1 := by rw [div_le_one hpi]; linarith [Real.pi_gt_three]
      nlinarith
    have hge2 : (2 : ℝ) ≤ (2 / Real.pi) * ((z2Off - s) + capD o * α) :=
      calc (2 : ℝ) = (2 / Real.pi) * Real.pi := by field_simp [hpi.ne']
        _ ≤ (2 / Real.pi) * ((z2Off - s) + capD o * α) :=
          mul_le_mul_of_nonneg_left harc (by positivity)
    rw [abs_sub_comm, hdz, abs_of_nonneg (by nlinarith [capD_pos o])]; nlinarith [capD_pos o]
  · push Not at hhalf
    have hcos_le : Real.cos α ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hhalf.le (by linarith)
    let hx : ℝ := (capX2Bot o - capX o) / 2
    let hy : ℝ := (capY2Bot o - (-capY o)) / 2
    have hD2 : hx ^ 2 + hy ^ 2 = capD o ^ 2 := by
      unfold capD; exact (Real.sq_sqrt (by positivity)).symm
    have hsq : (capD o * (1 - Real.cos α)) ^ 2 ≤ ‖bsPos o α - brPos o s‖ ^ 2 := by
      rw [norm_sq_R3]
      simp only [bsPos, brPos, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hx_eq : ((capX2Bot o + capX o) / 2 + Real.cos α * hx) - capX2Bot o = -hx * (1 - Real.cos α) := by
        dsimp only [hx]; ring
      have hy_eq : ((capY2Bot o + -capY o) / 2 + Real.cos α * hy) - capY2Bot o = -hy * (1 - Real.cos α) := by
        dsimp only [hy]; ring
      have hxy : (-hx * (1 - Real.cos α)) ^ 2 + (-hy * (1 - Real.cos α)) ^ 2 =
          (capD o * (1 - Real.cos α)) ^ 2 := by
        calc _ = (hx ^ 2 + hy ^ 2) * (1 - Real.cos α) ^ 2 := by ring
          _ = capD o ^ 2 * (1 - Real.cos α) ^ 2 := by rw [hD2]
          _ = (capD o * (1 - Real.cos α)) ^ 2 := by ring
      dsimp only [hx, hy] at hx_eq hy_eq hxy
      rw [hx_eq, hy_eq]
      nlinarith [hxy, sq_nonneg (-capZ o - capD o * Real.sin α - (-capZ o + z2Off - s))]
    have hD_gt2 : 2 < capD o := by cases o <;> [exact capD_in_gt_two; linarith [capD_out_gt_six]]
    have hD1_gt2 : 2 < capD o * (1 - Real.cos α) := by nlinarith
    nlinarith [norm_nonneg (bsPos o α - brPos o s)]

lemma dist_ts_tv_same_leg0_ge_two (second : Bool) (n : ℕ) {α s : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi)
    (hs1 : s ≤ tvLen true (if second then -1 else 1))
    (harc : Real.pi ≤ (tvLen true (if second then -1 else 1) - s) + (capNormUp second / 2) * α) :
    2 ≤ ‖tsPos second n α - tvPos n true (if second then -1 else 1) s‖ := by
  by_cases hhalf : α ≤ Real.pi / 2
  · apply norm_ge_two_of_coord_ge_two 2
    have hdz : tsPos second n α 2 - tvPos n true (if second then -1 else 1) s 2 =
        (tvLen true (if second then -1 else 1) - s) + (capNormUp second / 2) * Real.sin α := by
      cases second <;>
        (simp only [tsPos, tvPos, tvLen, Bool.false_eq_true, show ¬((-1 : Int) = 1) by decide,
          ↓reduceIte, PiLp.toLp_apply, Matrix.cons_val]; ring)
    have hsin := two_div_pi_mul_le_sin hα0 hhalf
    have hpi : 0 < Real.pi := Real.pi_pos
    have hd_nn : 0 ≤ tvLen true (if second then -1 else 1) - s := by linarith
    have hd_le : (2 / Real.pi) * (tvLen true (if second then -1 else 1) - s) ≤
        tvLen true (if second then -1 else 1) - s := by
      have : 2 / Real.pi ≤ 1 := by rw [div_le_one hpi]; linarith [Real.pi_gt_three]
      nlinarith
    have hge2 : (2 : ℝ) ≤ (2 / Real.pi) * ((tvLen true (if second then -1 else 1) - s) +
        (capNormUp second / 2) * α) :=
      calc (2 : ℝ) = (2 / Real.pi) * Real.pi := by field_simp [hpi.ne']
        _ ≤ (2 / Real.pi) * ((tvLen true (if second then -1 else 1) - s) +
              (capNormUp second / 2) * α) := mul_le_mul_of_nonneg_left harc (by positivity)
    rw [hdz, abs_of_nonneg (by nlinarith [capNormUp_pos second])]; nlinarith [capNormUp_pos second]
  · push Not at hhalf
    have hcos_le : Real.cos α ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hhalf.le (by linarith)
    let a := tsEnd0 second; let b := tsEndPi second
    let hx : ℝ := (a.1 - b.1) / 2; let hy : ℝ := (a.2 - b.2) / 2
    have hN2 : hx ^ 2 + hy ^ 2 = (capNormUp second / 2) ^ 2 := tsHalf_sq second
    have htv0 : tvPos n true (if second then -1 else 1) s 0 = a.1 := by
      cases second <;> simp [tvPos, a, tsEnd0]
    have htv1 : tvPos n true (if second then -1 else 1) s 1 = a.2 := by
      cases second <;> simp [tvPos, a, tsEnd0]
    have hsq : ((capNormUp second / 2) * (1 - Real.cos α)) ^ 2 ≤
        ‖tsPos second n α - tvPos n true (if second then -1 else 1) s‖ ^ 2 := by
      rw [norm_sq_R3]; simp only [PiLp.sub_apply, htv0, htv1]
      have hx_eq : tsPos second n α 0 - a.1 = -hx * (1 - Real.cos α) := by
        change (a.1 + b.1) / 2 + Real.cos α * hx - a.1 = _; dsimp only [hx]; ring
      have hy_eq : tsPos second n α 1 - a.2 = -hy * (1 - Real.cos α) := by
        change (a.2 + b.2) / 2 + Real.cos α * hy - a.2 = _; dsimp only [hy]; ring
      have hxy : (-hx * (1 - Real.cos α)) ^ 2 + (-hy * (1 - Real.cos α)) ^ 2 =
          ((capNormUp second / 2) * (1 - Real.cos α)) ^ 2 := by
        calc _ = (hx ^ 2 + hy ^ 2) * (1 - Real.cos α) ^ 2 := by ring
          _ = (capNormUp second / 2) ^ 2 * (1 - Real.cos α) ^ 2 := by rw [hN2]
          _ = ((capNormUp second / 2) * (1 - Real.cos α)) ^ 2 := by ring
      rw [hx_eq, hy_eq]
      nlinarith [hxy, sq_nonneg (tsPos second n α 2 - tvPos n true (if second then -1 else 1) s 2)]
    have hge3 : (3 : ℝ) ≤ (capNormUp second / 2) * (1 - Real.cos α) := by
      nlinarith [capNormUp_gt_seven second]
    nlinarith [norm_nonneg (tsPos second n α - tvPos n true (if second then -1 else 1) s)]

lemma dist_ts_tv_same_legPi_ge_two (second : Bool) (n : ℕ) {α s : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi)
    (hs1 : s ≤ tvLen false (if second then 1 else -1))
    (harc : Real.pi ≤ (tvLen false (if second then 1 else -1) - s) +
      (capNormUp second / 2) * (Real.pi - α)) :
    2 ≤ ‖tsPos second n α - tvPos n false (if second then 1 else -1) s‖ := by
  by_cases hhalf : Real.pi / 2 ≤ α
  · apply norm_ge_two_of_coord_ge_two 2
    have hdz : tsPos second n α 2 - tvPos n false (if second then 1 else -1) s 2 =
        (tvLen false (if second then 1 else -1) - s) + (capNormUp second / 2) * Real.sin (Real.pi - α) := by
      cases second <;>
        (simp only [tsPos, tvPos, tvLen, Bool.false_eq_true, show ¬((-1 : Int) = 1) by decide,
          ↓reduceIte, PiLp.toLp_apply, Matrix.cons_val, Real.sin_pi_sub]; ring)
    have hsin := two_div_pi_mul_le_sin (by linarith : 0 ≤ Real.pi - α) (by linarith : Real.pi - α ≤ Real.pi / 2)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hd_nn : 0 ≤ tvLen false (if second then 1 else -1) - s := by linarith
    have hd_le : (2 / Real.pi) * (tvLen false (if second then 1 else -1) - s) ≤
        tvLen false (if second then 1 else -1) - s := by
      have : 2 / Real.pi ≤ 1 := by rw [div_le_one hpi]; linarith [Real.pi_gt_three]
      nlinarith
    have hge2 : (2 : ℝ) ≤ (2 / Real.pi) * ((tvLen false (if second then 1 else -1) - s) +
        (capNormUp second / 2) * (Real.pi - α)) :=
      calc (2 : ℝ) = (2 / Real.pi) * Real.pi := by field_simp [hpi.ne']
        _ ≤ (2 / Real.pi) * ((tvLen false (if second then 1 else -1) - s) +
              (capNormUp second / 2) * (Real.pi - α)) := mul_le_mul_of_nonneg_left harc (by positivity)
    rw [hdz, abs_of_nonneg (by nlinarith [capNormUp_pos second])]; nlinarith [capNormUp_pos second]
  · push Not at hhalf
    have hcos_nn : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hhalf.le⟩
    let a := tsEnd0 second; let b := tsEndPi second
    let hx : ℝ := (a.1 - b.1) / 2; let hy : ℝ := (a.2 - b.2) / 2
    have hN2 : hx ^ 2 + hy ^ 2 = (capNormUp second / 2) ^ 2 := tsHalf_sq second
    have htv0 : tvPos n false (if second then 1 else -1) s 0 = b.1 := by
      cases second <;> simp [tvPos, b, tsEndPi]
    have htv1 : tvPos n false (if second then 1 else -1) s 1 = b.2 := by
      cases second <;> simp [tvPos, b, tsEndPi]
    have hsq : ((capNormUp second / 2) * (1 + Real.cos α)) ^ 2 ≤
        ‖tsPos second n α - tvPos n false (if second then 1 else -1) s‖ ^ 2 := by
      rw [norm_sq_R3]; simp only [PiLp.sub_apply, htv0, htv1]
      have hx_eq : tsPos second n α 0 - b.1 = hx * (1 + Real.cos α) := by
        change (a.1 + b.1) / 2 + Real.cos α * hx - b.1 = _; dsimp only [hx]; ring
      have hy_eq : tsPos second n α 1 - b.2 = hy * (1 + Real.cos α) := by
        change (a.2 + b.2) / 2 + Real.cos α * hy - b.2 = _; dsimp only [hy]; ring
      have hxy : (hx * (1 + Real.cos α)) ^ 2 + (hy * (1 + Real.cos α)) ^ 2 =
          ((capNormUp second / 2) * (1 + Real.cos α)) ^ 2 := by
        calc _ = (hx ^ 2 + hy ^ 2) * (1 + Real.cos α) ^ 2 := by ring
          _ = (capNormUp second / 2) ^ 2 * (1 + Real.cos α) ^ 2 := by rw [hN2]
          _ = ((capNormUp second / 2) * (1 + Real.cos α)) ^ 2 := by ring
      rw [hx_eq, hy_eq]
      nlinarith [hxy, sq_nonneg (tsPos second n α 2 - tvPos n false (if second then 1 else -1) s 2)]
    have hge3 : (3 : ℝ) ≤ (capNormUp second / 2) * (1 + Real.cos α) := by
      nlinarith [capNormUp_gt_seven second]
    nlinarith [norm_nonneg (tsPos second n α - tvPos n false (if second then 1 else -1) s)]

lemma dist_bs_bf_same_neg_ge_two (o : Bool) {α φ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o)
    (harc : Real.pi ≤ capD o * α + z2Off + capQ o * φ) :
    2 ≤ ‖bsPos o α - bfPos o (-1) φ‖ := by
  have hdz : bfPos o (-1) φ 2 - bsPos o α 2 = z2Off + capQ o * Real.sin φ + capD o * Real.sin α := by
    simp only [bfPos, bfPos1, screwPi, bsPos, show ¬((-1 : Int) = 1) by decide,
      ↓reduceIte, PiLp.toLp_apply, Matrix.cons_val]
    rw [capZ_eq_mul_sin]; ring
  have hsinφ_nn : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [capΘ_lt_pi_half o, Real.pi_pos])
  by_cases hhalf : α ≤ Real.pi / 2
  · apply norm_ge_two_of_coord_ge_two 2
    have hsinφ := two_div_pi_mul_le_sin hφ0 (hφ1.trans (capΘ_lt_pi_half o).le)
    have hsinα := two_div_pi_mul_le_sin hα0 hhalf
    have hpi : 0 < Real.pi := Real.pi_pos
    have hz_le : (2 / Real.pi) * z2Off ≤ z2Off := by
      have : 2 / Real.pi ≤ 1 := by rw [div_le_one hpi]; linarith [Real.pi_gt_three]
      nlinarith [z2Off_pos]
    have hge2 : (2 : ℝ) ≤ (2 / Real.pi) * (capD o * α + z2Off + capQ o * φ) :=
      calc (2 : ℝ) = (2 / Real.pi) * Real.pi := by field_simp [hpi.ne']
        _ ≤ (2 / Real.pi) * (capD o * α + z2Off + capQ o * φ) :=
          mul_le_mul_of_nonneg_left harc (by positivity)
    rw [abs_sub_comm, hdz, abs_of_nonneg (by nlinarith [capQ_pos o, capD_pos o, z2Off_pos])]
    nlinarith [capQ_pos o, capD_pos o, z2Off_pos]
  · push Not at hhalf
    have hcos_le : Real.cos α ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hhalf.le (by linarith)
    by_cases hsin35 : (3 : ℝ) / 5 ≤ Real.sin α
    · apply norm_ge_two_of_coord_ge_two 2
      have hD2 : 2 < capD o := by cases o <;> [exact capD_in_gt_two; linarith [capD_out_gt_six]]
      rw [abs_sub_comm, hdz, abs_of_nonneg (by nlinarith [capQ_pos o, capD_pos o, z2Off_pos])]
      nlinarith [capQ_pos o, z2Off_gt_9_10]
    · push Not at hsin35
      have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hα1
      have hcos_lt : Real.cos α < -(4 : ℝ) / 5 := by
        have htrig := Real.sin_sq_add_cos_sq α
        nlinarith
      apply norm_ge_two_of_coord_ge_two 0
      have hx_bs : (1 : ℝ) < bsPos o α 0 := by
        have hX2 : 2 < capX o := by cases o <;> [exact capX_in_gt_two; linarith [capX_out_gt_four]]
        have hB6 : -6 < capX2Bot o := capX2Bot_gt_neg_six o
        have hlt : capX2Bot o < capX o := by
          cases o <;> [linarith [capX2Bot_in_lt_neg_two, capX_in_gt_two]; linarith [capX2Bot_out_lt_neg_three, capX_out_gt_four]]
        change (1 : ℝ) < (capX2Bot o + capX o) / 2 + Real.cos α * ((capX2Bot o - capX o) / 2)
        nlinarith
      have hx_bf : bfPos o (-1) φ 0 < -2 := bfPos_neg_x_lt_neg_two o hφ0 hφ1
      rw [abs_of_pos (by linarith)]; linarith

lemma dist_bs_bf_same_pos_ge_two (o : Bool) {α φ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o)
    (harc : Real.pi ≤ capD o * (Real.pi - α) + capQ o * φ) :
    2 ≤ ‖bsPos o α - bfPos o 1 φ‖ := by
  have hdz : bfPos o 1 φ 2 - bsPos o α 2 = capQ o * Real.sin φ + capD o * Real.sin α := by
    simp only [bfPos, bfPos1, bsPos, ↓reduceIte, PiLp.toLp_apply, Matrix.cons_val]
    rw [capZ_eq_mul_sin]; ring
  have hsinφ_nn : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [capΘ_lt_pi_half o, Real.pi_pos])
  by_cases hhalf : Real.pi / 2 ≤ α
  · apply norm_ge_two_of_coord_ge_two 2
    have hsinφ := two_div_pi_mul_le_sin hφ0 (hφ1.trans (capΘ_lt_pi_half o).le)
    have hsinα := two_div_pi_mul_le_sin (by linarith : 0 ≤ Real.pi - α) (by linarith : Real.pi - α ≤ Real.pi / 2)
    rw [Real.sin_pi_sub] at hsinα
    have hpi : 0 < Real.pi := Real.pi_pos
    have hge2 : (2 : ℝ) ≤ (2 / Real.pi) * (capD o * (Real.pi - α) + capQ o * φ) :=
      calc (2 : ℝ) = (2 / Real.pi) * Real.pi := by field_simp [hpi.ne']
        _ ≤ (2 / Real.pi) * (capD o * (Real.pi - α) + capQ o * φ) :=
          mul_le_mul_of_nonneg_left harc (by positivity)
    rw [abs_sub_comm, hdz, abs_of_nonneg (by nlinarith [capQ_pos o, capD_pos o])]
    nlinarith [capQ_pos o, capD_pos o]
  · push Not at hhalf
    have hcos_nn : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hhalf.le⟩
    by_cases hsin45 : (4 : ℝ) / 5 ≤ Real.sin α
    · apply norm_ge_two_of_coord_ge_two 2
      have hD : (13 : ℝ) / 5 < capD o := by cases o <;> [exact capD_in_gt_13_5; linarith [capD_out_gt_six]]
      rw [abs_sub_comm, hdz, abs_of_nonneg (by nlinarith [capQ_pos o, capD_pos o])]
      nlinarith [capQ_pos o]
    · push Not at hsin45
      have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hα1
      have hcos_gt : (3 : ℝ) / 5 < Real.cos α := by
        have htrig := Real.sin_sq_add_cos_sq α
        nlinarith
      apply norm_ge_two_of_coord_ge_two 0
      have hx_bf : bfPos o 1 φ 0 = capX o := rfl
      cases o
      · have hx_bs : bsPos false α 0 < -1 := by
          have hB : capX2Bot false < -2 := capX2Bot_in_lt_neg_two
          have hX : capX false < 3 := capX_in_lt_three
          change (capX2Bot false + capX false) / 2 + Real.cos α * ((capX2Bot false - capX false) / 2) < -1
          nlinarith [capX_in_gt_two]
        rw [hx_bf, abs_of_neg (by linarith [capX_in_gt_two])]; linarith [capX_in_gt_two]
      · have hx_bs : bsPos true α 0 < -1 := by
          have hB : capX2Bot true < -3 := capX2Bot_out_lt_neg_three
          have hX : capX true < 5 := capX_out_lt_five
          change (capX2Bot true + capX true) / 2 + Real.cos α * ((capX2Bot true - capX true) / 2) < -1
          nlinarith [capX_out_gt_four]
        rw [hx_bf, abs_of_neg (by linarith [capX_out_gt_four])]; linarith [capX_out_gt_four]

lemma dist_bs_bf_same_ge_two (o : Bool) {cs : Int} (hcs : cs = 1 ∨ cs = -1) {α φ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o)
    (harc : Real.pi ≤ (if cs = -1 then capD o * α + z2Off else capD o * (Real.pi - α)) + capQ o * φ) :
    2 ≤ ‖bsPos o α - bfPos o cs φ‖ := by
  rcases hcs with rfl | rfl
  · simp only [show ¬((1 : Int) = -1) by decide, ↓reduceIte] at harc
    exact dist_bs_bf_same_pos_ge_two o hα0 hα1 hφ0 hφ1 harc
  · simp only [↓reduceIte] at harc
    exact dist_bs_bf_same_neg_ge_two o hα0 hα1 hφ0 hφ1 harc

end TightKnotC22b
