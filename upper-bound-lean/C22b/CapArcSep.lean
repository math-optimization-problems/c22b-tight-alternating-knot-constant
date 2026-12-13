module

public import C22b.CapSep


@[expose] public section

open Real

namespace TightKnotC22b


lemma two_div_pi_mul_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    (2 / Real.pi) * x ≤ Real.sin x :=
  Real.mul_le_sin hx0 hx1

lemma rotZPi_bsPos (o : Bool) (α : ℝ) : rotZPi (bsPos o α) = bsPos o (Real.pi - α) := by
  ext i; fin_cases i <;> simp [rotZPi, bsPos, Real.cos_pi_sub, Real.sin_pi_sub]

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


lemma dist_bf_same_ge_two (o : Bool) {cs : Int} (hcs : cs = 1 ∨ cs = -1) {φ1 φ2 : ℝ}
    (h1a : 0 ≤ φ1) (h1b : φ1 ≤ capΘ o) (h2a : 0 ≤ φ2) (h2b : φ2 ≤ capΘ o)
    (harc : Real.pi ≤ capQ o * |φ1 - φ2|) :
    2 ≤ ‖bfPos o cs φ1 - bfPos o cs φ2‖ := by
  have hcs2 : (cs : ℝ) ^ 2 = 1 := by rcases hcs with rfl | rfl <;> norm_num
  have hsgn2 : capSgnPy o ^ 2 = 1 := by cases o <;> simp [capSgnPy]
  have hsq : ‖bfPos o cs φ1 - bfPos o cs φ2‖ ^ 2 =
      (2 * capQ o * Real.sin (|φ1 - φ2| / 2)) ^ 2 := by
    rw [norm_sq_R3]
    simp only [bfPos, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hy : ((cs : ℝ) * capSgnPy o * capQ o * (capCz o - Real.cos φ1) -
        (cs : ℝ) * capSgnPy o * capQ o * (capCz o - Real.cos φ2)) ^ 2 =
        (capQ o * (Real.cos φ1 - Real.cos φ2)) ^ 2 := by
      have : ((cs : ℝ) * capSgnPy o * capQ o * (capCz o - Real.cos φ1) -
          (cs : ℝ) * capSgnPy o * capQ o * (capCz o - Real.cos φ2)) ^ 2 =
          (cs : ℝ) ^ 2 * capSgnPy o ^ 2 * (capQ o * (Real.cos φ1 - Real.cos φ2)) ^ 2 := by ring
      rw [this, hcs2, hsgn2]; ring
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
  nlinarith [norm_nonneg (bfPos o cs φ1 - bfPos o cs φ2)]

lemma dist_tf_same_ge_two (n : ℕ) (o : Bool) {cs : Int} (hcs : cs = 1 ∨ cs = -1) {φ1 φ2 : ℝ}
    (h1a : 0 ≤ φ1) (h1b : φ1 ≤ capΘ o) (h2a : 0 ≤ φ2) (h2b : φ2 ≤ capΘ o)
    (harc : Real.pi ≤ capQ o * |φ1 - φ2|) :
    2 ≤ ‖tfPos n o cs φ1 - tfPos n o cs φ2‖ := by
  rw [← norm_tauTop_sub n, tfPos, tfPos, tauTop_invol, tauTop_invol]
  exact dist_bf_same_ge_two o hcs h1a h1b h2a h2b harc

lemma dist_tv_same_ge_two (n : ℕ) (o : Bool) (cs : Int) {s1 s2 : ℝ}
    (harc : Real.pi ≤ |s1 - s2|) :
    2 ≤ ‖tvPos n o cs s1 - tvPos n o cs s2‖ := by
  apply norm_ge_two_of_coord_ge_two 2
  have h : tvPos n o cs s1 2 - tvPos n o cs s2 2 = s1 - s2 := by simp [tvPos]
  rw [h]; linarith [Real.pi_gt_three]

lemma dist_bs_same_ge_two (o : Bool) {α1 α2 : ℝ}
    (h1a : 0 ≤ α1) (h1b : α1 ≤ Real.pi) (h2a : 0 ≤ α2) (h2b : α2 ≤ Real.pi)
    (harc : Real.pi ≤ capD o * |α1 - α2|) :
    2 ≤ ‖bsPos o α1 - bsPos o α2‖ := by
  have hD2 : capX o ^ 2 + capY o ^ 2 = capD o ^ 2 := by
    unfold capD; exact (Real.sq_sqrt (by positivity)).symm
  have hsq : ‖bsPos o α1 - bsPos o α2‖ ^ 2 =
      (2 * capD o * Real.sin (|α1 - α2| / 2)) ^ 2 := by
    rw [norm_sq_R3]
    simp only [bsPos, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hch := circle_chord_sq (capD o) α1 α2
    have habs_sin : Real.sin (|α1 - α2| / 2) ^ 2 = Real.sin ((α1 - α2) / 2) ^ 2 := by
      rcases le_total 0 (α1 - α2) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, neg_div, Real.sin_neg, neg_sq]
    have hxy : (-Real.cos α1 * capX o - -Real.cos α2 * capX o) ^ 2 +
        (Real.cos α1 * capY o - Real.cos α2 * capY o) ^ 2 =
        (capD o * (Real.cos α1 - Real.cos α2)) ^ 2 := by
      calc (-Real.cos α1 * capX o - -Real.cos α2 * capX o) ^ 2 +
            (Real.cos α1 * capY o - Real.cos α2 * capY o) ^ 2
          = (capX o ^ 2 + capY o ^ 2) * (Real.cos α1 - Real.cos α2) ^ 2 := by ring
        _ = capD o ^ 2 * (Real.cos α1 - Real.cos α2) ^ 2 := by rw [hD2]
        _ = (capD o * (Real.cos α1 - Real.cos α2)) ^ 2 := by ring
    nlinarith [hxy, hch, habs_sin]
  have hle : |α1 - α2| ≤ Real.pi := by rw [abs_le]; constructor <;> linarith
  have h2 := two_mul_R_sin_ge_two (capD_pos o) (abs_nonneg _) hle harc
  nlinarith [norm_nonneg (bsPos o α1 - bsPos o α2)]

lemma dist_ts_same_ge_two (second : Bool) (n : ℕ) {α1 α2 : ℝ}
    (h1a : 0 ≤ α1) (h1b : α1 ≤ Real.pi) (h2a : 0 ≤ α2) (h2b : α2 ≤ Real.pi)
    (harc : Real.pi ≤ (capNormUp / 2) * |α1 - α2|) :
    2 ≤ ‖tsPos second n α1 - tsPos second n α2‖ := by
  have hN2 : ((capX true + capX false) / 2) ^ 2 + ((capY true + capY false) / 2) ^ 2 =
      (capNormUp / 2) ^ 2 := by
    have h0 : (capX false + capX true) ^ 2 + (capY true + capY false) ^ 2 = capNormUp ^ 2 := by
      unfold capNormUp; exact (Real.sq_sqrt (by positivity)).symm
    linarith
  have hbase : ‖tsPos false n α1 - tsPos false n α2‖ ^ 2 =
      (2 * (capNormUp / 2) * Real.sin (|α1 - α2| / 2)) ^ 2 := by
    rw [norm_sq_R3]
    simp only [tsPos, Bool.false_eq_true, ↓reduceIte, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hch := circle_chord_sq (capNormUp / 2) α1 α2
    have habs_sin : Real.sin (|α1 - α2| / 2) ^ 2 = Real.sin ((α1 - α2) / 2) ^ 2 := by
      rcases le_total 0 (α1 - α2) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, neg_div, Real.sin_neg, neg_sq]
    have hxy : (((capX true - capX false) / 2 + Real.cos α1 * ((capX true + capX false) / 2)) -
          ((capX true - capX false) / 2 + Real.cos α2 * ((capX true + capX false) / 2))) ^ 2 +
        (((capY true - capY false) / 2 + Real.cos α1 * ((capY true + capY false) / 2)) -
          ((capY true - capY false) / 2 + Real.cos α2 * ((capY true + capY false) / 2))) ^ 2 =
        ((capNormUp / 2) * (Real.cos α1 - Real.cos α2)) ^ 2 := by
      calc _ = (((capX true + capX false) / 2) ^ 2 + ((capY true + capY false) / 2) ^ 2) *
              (Real.cos α1 - Real.cos α2) ^ 2 := by ring
        _ = (capNormUp / 2) ^ 2 * (Real.cos α1 - Real.cos α2) ^ 2 := by rw [hN2]
        _ = ((capNormUp / 2) * (Real.cos α1 - Real.cos α2)) ^ 2 := by ring
    nlinarith [hxy, hch, habs_sin]
  have hnorm_eq : ‖tsPos second n α1 - tsPos second n α2‖ =
      ‖tsPos false n α1 - tsPos false n α2‖ := by
    cases second
    · rfl
    · simpa [tsPos] using norm_rotZPi_sub (tsPos false n α1) (tsPos false n α2)
  have hle : |α1 - α2| ≤ Real.pi := by rw [abs_le]; constructor <;> linarith
  have h2 := two_mul_R_sin_ge_two (by linarith [capNormUp_pos]) (abs_nonneg _) hle harc
  rw [hnorm_eq]
  nlinarith [norm_nonneg (tsPos false n α1 - tsPos false n α2)]


lemma dist_tv_tf_same_ge_two (n : ℕ) (o : Bool) (cs : Int) {s φ : ℝ}
    (hs0 : 0 ≤ s) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o)
    (harc : Real.pi ≤ s + capQ o * φ) :
    2 ≤ ‖tvPos n o cs s - tfPos n o cs φ‖ := by
  apply norm_ge_two_of_coord_ge_two 2
  have hdz : tvPos n o cs s 2 - tfPos n o cs φ 2 = s + capQ o * Real.sin φ := by
    simp only [tvPos, tfPos, tauTop, bfPos, PiLp.toLp_apply, Matrix.cons_val]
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

lemma dist_ts_tv_same_leg0_ge_two (second : Bool) (n : ℕ) {α s : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi) (hs1 : s ≤ capZstar - capZ true)
    (harc : Real.pi ≤ (capZstar - capZ true - s) + (capNormUp / 2) * α) :
    2 ≤ ‖tsPos second n α - tvPos n true (if second then -1 else 1) s‖ := by
  have hnorm_eq : ‖tsPos second n α - tvPos n true (if second then -1 else 1) s‖ =
      ‖tsPos false n α - tvPos n true 1 s‖ := by
    cases second
    · rfl
    · simp only [↓reduceIte]
      rw [← norm_rotZPi_sub]
      have htv : rotZPi (tvPos n true (-1) s) = tvPos n true 1 s := by
        ext i; fin_cases i <;> simp [rotZPi, tvPos]
      have hts : rotZPi (tsPos true n α) = tsPos false n α := by
        simp [tsPos, rotZPi_invol]
      rw [hts, htv]
  rw [hnorm_eq]
  by_cases hhalf : α ≤ Real.pi / 2
  · apply norm_ge_two_of_coord_ge_two 2
    have hdz : tsPos false n α 2 - tvPos n true 1 s 2 =
        (capZstar - capZ true - s) + (capNormUp / 2) * Real.sin α := by
      simp only [tsPos, tvPos, Bool.false_eq_true, ↓reduceIte, PiLp.toLp_apply, Matrix.cons_val]; ring
    have hsin := two_div_pi_mul_le_sin hα0 hhalf
    have hpi : 0 < Real.pi := Real.pi_pos
    have hd_nn : 0 ≤ capZstar - capZ true - s := by linarith
    have hd_le : (2 / Real.pi) * (capZstar - capZ true - s) ≤ capZstar - capZ true - s := by
      have : 2 / Real.pi ≤ 1 := by rw [div_le_one hpi]; linarith [Real.pi_gt_three]
      nlinarith
    have hge2 : (2 : ℝ) ≤ (2 / Real.pi) * ((capZstar - capZ true - s) + (capNormUp / 2) * α) :=
      calc (2 : ℝ) = (2 / Real.pi) * Real.pi := by field_simp [hpi.ne']
        _ ≤ (2 / Real.pi) * ((capZstar - capZ true - s) + (capNormUp / 2) * α) :=
          mul_le_mul_of_nonneg_left harc (by positivity)
    rw [hdz, abs_of_nonneg (by nlinarith [capNormUp_pos])]; nlinarith [capNormUp_pos]
  · push Not at hhalf
    have hcos_le : Real.cos α ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hhalf.le (by linarith)
    have hN2 : ((capX true + capX false) / 2) ^ 2 + ((capY true + capY false) / 2) ^ 2 =
        (capNormUp / 2) ^ 2 := by
      have h0 : (capX false + capX true) ^ 2 + (capY true + capY false) ^ 2 = capNormUp ^ 2 := by
        unfold capNormUp; exact (Real.sq_sqrt (by positivity)).symm
      linarith
    have hsq : ((capNormUp / 2) * (1 - Real.cos α)) ^ 2 ≤
        ‖tsPos false n α - tvPos n true 1 s‖ ^ 2 := by
      rw [norm_sq_R3]
      simp only [tsPos, tvPos, Bool.false_eq_true, ↓reduceIte, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hx : ((capX true - capX false) / 2 + Real.cos α * ((capX true + capX false) / 2) -
          (1 : ℝ) * capX true) = -((capX true + capX false) / 2) * (1 - Real.cos α) := by ring
      have hy : ((capY true - capY false) / 2 + Real.cos α * ((capY true + capY false) / 2) -
          (1 : ℝ) * capY true) = -((capY true + capY false) / 2) * (1 - Real.cos α) := by ring
      have hxy : (-((capX true + capX false) / 2) * (1 - Real.cos α)) ^ 2 +
          (-((capY true + capY false) / 2) * (1 - Real.cos α)) ^ 2 =
          (capNormUp / 2) ^ 2 * (1 - Real.cos α) ^ 2 := by
        calc (-((capX true + capX false) / 2) * (1 - Real.cos α)) ^ 2 +
              (-((capY true + capY false) / 2) * (1 - Real.cos α)) ^ 2
            = (((capX true + capX false) / 2) ^ 2 + ((capY true + capY false) / 2) ^ 2) *
                (1 - Real.cos α) ^ 2 := by ring
          _ = (capNormUp / 2) ^ 2 * (1 - Real.cos α) ^ 2 := by rw [hN2]
      push_cast; rw [hx, hy]
      nlinarith [hxy, sq_nonneg (paramZ n + capZstar + capNormUp / 2 * Real.sin α - (paramZ n + capZ true + s))]
    have hge4 : (4 : ℝ) ≤ (capNormUp / 2) * (1 - Real.cos α) := by nlinarith [capNormUp_gt_eight]
    nlinarith [norm_nonneg (tsPos false n α - tvPos n true 1 s)]

lemma dist_ts_tv_same_legPi_ge_two (second : Bool) (n : ℕ) {α s : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi) (hs1 : s ≤ capZstar - capZ false)
    (harc : Real.pi ≤ (capZstar - capZ false - s) + (capNormUp / 2) * (Real.pi - α)) :
    2 ≤ ‖tsPos second n α - tvPos n false (if second then 1 else -1) s‖ := by
  have hnorm_eq : ‖tsPos second n α - tvPos n false (if second then 1 else -1) s‖ =
      ‖tsPos false n α - tvPos n false (-1) s‖ := by
    cases second
    · rfl
    · simp only [↓reduceIte]
      rw [← norm_rotZPi_sub]
      have htv : rotZPi (tvPos n false 1 s) = tvPos n false (-1) s := by
        ext i; fin_cases i <;> simp [rotZPi, tvPos]
      have hts : rotZPi (tsPos true n α) = tsPos false n α := by
        simp [tsPos, rotZPi_invol]
      rw [hts, htv]
  rw [hnorm_eq]
  by_cases hhalf : Real.pi / 2 ≤ α
  · apply norm_ge_two_of_coord_ge_two 2
    have hdz : tsPos false n α 2 - tvPos n false (-1) s 2 =
        (capZstar - capZ false - s) + (capNormUp / 2) * Real.sin (Real.pi - α) := by
      simp only [tsPos, tvPos, Bool.false_eq_true, ↓reduceIte, PiLp.toLp_apply, Matrix.cons_val,
        Real.sin_pi_sub]; ring
    have hsin := two_div_pi_mul_le_sin (by linarith : 0 ≤ Real.pi - α) (by linarith : Real.pi - α ≤ Real.pi / 2)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hd_nn : 0 ≤ capZstar - capZ false - s := by linarith
    have hd_le : (2 / Real.pi) * (capZstar - capZ false - s) ≤ capZstar - capZ false - s := by
      have : 2 / Real.pi ≤ 1 := by rw [div_le_one hpi]; linarith [Real.pi_gt_three]
      nlinarith
    have hge2 : (2 : ℝ) ≤ (2 / Real.pi) * ((capZstar - capZ false - s) + (capNormUp / 2) * (Real.pi - α)) :=
      calc (2 : ℝ) = (2 / Real.pi) * Real.pi := by field_simp [hpi.ne']
        _ ≤ (2 / Real.pi) * ((capZstar - capZ false - s) + (capNormUp / 2) * (Real.pi - α)) :=
          mul_le_mul_of_nonneg_left harc (by positivity)
    rw [hdz, abs_of_nonneg (by nlinarith [capNormUp_pos])]; nlinarith [capNormUp_pos]
  · push Not at hhalf
    have hcos_nn : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hhalf.le⟩
    have hN2 : ((capX true + capX false) / 2) ^ 2 + ((capY true + capY false) / 2) ^ 2 =
        (capNormUp / 2) ^ 2 := by
      have h0 : (capX false + capX true) ^ 2 + (capY true + capY false) ^ 2 = capNormUp ^ 2 := by
        unfold capNormUp; exact (Real.sq_sqrt (by positivity)).symm
      linarith
    have hsq : ((capNormUp / 2) * (1 + Real.cos α)) ^ 2 ≤
        ‖tsPos false n α - tvPos n false (-1) s‖ ^ 2 := by
      rw [norm_sq_R3]
      simp only [tsPos, tvPos, Bool.false_eq_true, ↓reduceIte, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hx : ((capX true - capX false) / 2 + Real.cos α * ((capX true + capX false) / 2) -
          (-1 : ℝ) * capX false) = ((capX true + capX false) / 2) * (1 + Real.cos α) := by ring
      have hy : ((capY true - capY false) / 2 + Real.cos α * ((capY true + capY false) / 2) -
          (-1 : ℝ) * capY false) = ((capY true + capY false) / 2) * (1 + Real.cos α) := by ring
      have hxy : (((capX true + capX false) / 2) * (1 + Real.cos α)) ^ 2 +
          (((capY true + capY false) / 2) * (1 + Real.cos α)) ^ 2 =
          (capNormUp / 2) ^ 2 * (1 + Real.cos α) ^ 2 := by
        calc _ = (((capX true + capX false) / 2) ^ 2 + ((capY true + capY false) / 2) ^ 2) *
                (1 + Real.cos α) ^ 2 := by ring
          _ = (capNormUp / 2) ^ 2 * (1 + Real.cos α) ^ 2 := by rw [hN2]
      push_cast; rw [hx, hy]
      nlinarith [hxy, sq_nonneg (paramZ n + capZstar + capNormUp / 2 * Real.sin α - (paramZ n + capZ false + s))]
    have hge4 : (4 : ℝ) ≤ (capNormUp / 2) * (1 + Real.cos α) := by nlinarith [capNormUp_gt_eight]
    nlinarith [norm_nonneg (tsPos false n α - tvPos n false (-1) s)]

private lemma dist_bs_bf_same_neg_ge_two (o : Bool) {α φ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o)
    (harc : Real.pi ≤ capD o * α + capQ o * φ) :
    2 ≤ ‖bsPos o α - bfPos o (-1) φ‖ := by
  by_cases hhalf : α ≤ Real.pi / 2
  · apply norm_ge_two_of_coord_ge_two 2
    have hdz : bfPos o (-1) φ 2 - bsPos o α 2 = capQ o * Real.sin φ + capD o * Real.sin α := by
      simp only [bfPos, bsPos, PiLp.toLp_apply, Matrix.cons_val]
      rw [capZ_eq_mul_sin]; ring
    have hsinφ := two_div_pi_mul_le_sin hφ0 (hφ1.trans (capΘ_lt_pi_half o).le)
    have hsinα := two_div_pi_mul_le_sin hα0 hhalf
    have hpi : 0 < Real.pi := Real.pi_pos
    have hge2 : (2 : ℝ) ≤ (2 / Real.pi) * (capD o * α + capQ o * φ) :=
      calc (2 : ℝ) = (2 / Real.pi) * Real.pi := by field_simp [hpi.ne']
        _ ≤ (2 / Real.pi) * (capD o * α + capQ o * φ) :=
          mul_le_mul_of_nonneg_left harc (by positivity)
    rw [abs_sub_comm, hdz, abs_of_nonneg (by nlinarith [capQ_pos o, capD_pos o])]
    nlinarith [capQ_pos o, capD_pos o]
  · push Not at hhalf
    have hcos_le : Real.cos α ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hhalf.le (by linarith)
    cases o
    · apply norm_ge_two_of_coord_ge_two 0
      have hdx : bsPos false α 0 - bfPos false (-1) φ 0 = capX false * (1 - Real.cos α) := by
        simp only [bsPos, bfPos, PiLp.toLp_apply, Matrix.cons_val_zero]; push_cast; ring
      rw [hdx, abs_of_nonneg (by nlinarith [capX_in_gt_two])]
      nlinarith [capX_in_gt_two]
    · have hsinα : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hα1
      have hsinφ : 0 ≤ Real.sin φ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [capΘ_lt_pi_half true, Real.pi_pos])
      have hcosφ_ge : capCz true ≤ Real.cos φ := by
        have hcz : capCz true = Real.cos (capΘ true) :=
          (Real.cos_arccos (by linarith [capCz_pos true]) (by linarith [capCz_lt_one true])).symm
        rw [hcz]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hφ0 (by linarith [capΘ_lt_pi_half true, Real.pi_pos]) hφ1
      have hdy : 5 * (-Real.cos α) ≤ bsPos true α 1 - bfPos true (-1) φ 1 := by
        have : bsPos true α 1 - bfPos true (-1) φ 1 =
            (-Real.cos α) * (-capY true) + capQ true * (Real.cos φ - capCz true) := by
          simp only [bsPos, bfPos, capSgnPy, ↓reduceIte, PiLp.toLp_apply, Matrix.cons_val_one,
            Matrix.cons_val]; push_cast; ring
        rw [this]; nlinarith [capY_out_lt_neg_five, capQ_pos true]
      have hdz : 4 * Real.sin α ≤ bfPos true (-1) φ 2 - bsPos true α 2 := by
        have : bfPos true (-1) φ 2 - bsPos true α 2 = capQ true * Real.sin φ + capD true * Real.sin α := by
          simp only [bfPos, bsPos, PiLp.toLp_apply, Matrix.cons_val]; rw [capZ_eq_mul_sin]; ring
        rw [this]; nlinarith [capQ_pos true, capD_out_gt_four]
      have hsq : 16 ≤ ‖bsPos true α - bfPos true (-1) φ‖ ^ 2 := by
        rw [norm_sq_R3]; simp only [PiLp.sub_apply]
        have h1 : (5 * (-Real.cos α)) ^ 2 ≤ (bsPos true α 1 - bfPos true (-1) φ 1) ^ 2 := by nlinarith
        have h2 : (4 * Real.sin α) ^ 2 ≤ (bsPos true α 2 - bfPos true (-1) φ 2) ^ 2 := by nlinarith
        have htrig := Real.sin_sq_add_cos_sq α
        nlinarith [sq_nonneg (bsPos true α 0 - bfPos true (-1) φ 0)]
      nlinarith [norm_nonneg (bsPos true α - bfPos true (-1) φ)]

lemma dist_bs_bf_same_ge_two (o : Bool) {cs : Int} (hcs : cs = 1 ∨ cs = -1) {α φ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o)
    (harc : Real.pi ≤ capD o * (if cs = -1 then α else Real.pi - α) + capQ o * φ) :
    2 ≤ ‖bsPos o α - bfPos o cs φ‖ := by
  rcases hcs with rfl | rfl
  · rw [← norm_rotZPi_sub, rotZPi_bsPos, rotZPi_bfPos]
    simp only [show ¬((1 : Int) = -1) by decide, ↓reduceIte] at harc
    exact dist_bs_bf_same_neg_ge_two o (by linarith) (by linarith) hφ0 hφ1 harc
  · simp only [↓reduceIte] at harc
    exact dist_bs_bf_same_neg_ge_two o hα0 hα1 hφ0 hφ1 harc

end TightKnotC22b
