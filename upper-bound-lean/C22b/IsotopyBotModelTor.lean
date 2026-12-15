module

public import C22b.IsotopyCapBodyD


@[expose] public section

open Real

namespace TightKnotC22b


private lemma bot_outer_enclosure :
    (-(20 : Int) * SCALE < (capY_iv true).lo) ∧ ((capD_iv true).hi < 20 * SCALE) := by
  decide +kernel

lemma capY_out_gt_neg20 : -(20 : ℝ) < capY true :=
  ((lt_div_iff₀ scaleR_pos).mpr (by unfold scaleR; exact_mod_cast bot_outer_enclosure.1)).trans_le (mem_capY true).1

lemma capD_out_lt_20 : capD true < 20 :=
  (mem_capD true).2.trans_lt ((div_lt_iff₀ scaleR_pos).mpr (by unfold scaleR; exact_mod_cast bot_outer_enclosure.2))

lemma capZ_out_lt_ten : capZ true < 10 := by
  have hc : (0 : ℝ) < cClear := by unfold cClear clear_num clear_den; norm_num
  have hz := capZstar_lt_ten; unfold capZstar at hz; linarith


noncomputable def botUOfT (t : ℝ) : ℝ :=
  (1 : ℝ) / 2 + Real.arctan t / (Real.pi - 2 * thetaWall0)

noncomputable def botWTor (o : Bool) (t : ℝ) : ℝ :=
  (if o then 2 - Real.cos (2 * Real.pi * botUOfT t) else 2 + Real.cos (2 * Real.pi * botUOfT t)) /
    Real.sqrt (1 + t ^ 2)

noncomputable def botZTor (o : Bool) (t : ℝ) : ℝ :=
  if o then -Real.sin (2 * Real.pi * botUOfT t) else Real.sin (2 * Real.pi * botUOfT t)

lemma continuous_botUOfT : Continuous botUOfT :=
  continuous_const.add (Real.continuous_arctan.div_const _)

lemma continuous_botWTor (o : Bool) : Continuous (botWTor o) := by
  have hden : Continuous (fun t : ℝ => Real.sqrt (1 + t ^ 2)) := (continuous_const.add (continuous_id.pow 2)).sqrt
  have hcos : Continuous (fun t : ℝ => Real.cos (2 * Real.pi * botUOfT t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_botUOfT)
  have hne : ∀ t : ℝ, Real.sqrt (1 + t ^ 2) ≠ 0 := fun t => (Real.sqrt_pos.mpr (by positivity)).ne'
  cases o <;> [exact (continuous_const.add hcos).div hden hne; exact (continuous_const.sub hcos).div hden hne]

lemma continuous_botZTor (o : Bool) : Continuous (botZTor o) := by
  have hsin : Continuous (fun t : ℝ => Real.sin (2 * Real.pi * botUOfT t)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_botUOfT)
  cases o <;> [exact hsin; exact hsin.neg]

lemma arctan_two_eq : Real.arctan 2 = Real.pi / 2 - thetaWall0 := by
  have h := Real.arctan_inv_of_pos (show (0 : ℝ) < 2 by norm_num)
  rw [show (2 : ℝ)⁻¹ = (1 : ℝ) / 2 by norm_num] at h
  unfold thetaWall0; linarith

lemma botUOfT_vals :
    botUOfT (-2) = 0 ∧ botUOfT 0 = (1 : ℝ) / 2 ∧ botUOfT 2 = 1 := by
  have hspan : Real.pi - 2 * thetaWall0 ≠ 0 := by linarith [thetaWall0_lt_pi_fourth, Real.pi_pos]
  exact ⟨by unfold botUOfT; rw [Real.arctan_neg, arctan_two_eq]; field_simp [hspan]; ring,
         by unfold botUOfT; simp,
         by unfold botUOfT; rw [arctan_two_eq]; field_simp [hspan]; ring⟩

lemma strictMono_botUOfT : StrictMono botUOfT := fun _ _ hab => by
  have hspan : 0 < Real.pi - 2 * thetaWall0 := by linarith [thetaWall0_lt_pi_fourth, Real.pi_pos]
  unfold botUOfT; linarith [div_lt_div_of_pos_right (Real.arctan_strictMono hab) hspan]

private lemma bot_angle_trig (t : ℝ) :
    Real.cos (Real.pi + thetaWall0 + botUOfT t * (Real.pi - 2 * thetaWall0)) = t / Real.sqrt (1 + t ^ 2) ∧
    Real.sin (Real.pi + thetaWall0 + botUOfT t * (Real.pi - 2 * thetaWall0)) = -1 / Real.sqrt (1 + t ^ 2) := by
  have hspan : Real.pi - 2 * thetaWall0 ≠ 0 := by linarith [thetaWall0_lt_pi_fourth, Real.pi_pos]
  have hang : Real.pi + thetaWall0 + botUOfT t * (Real.pi - 2 * thetaWall0) =
      (Real.arctan t - Real.pi / 2) + 2 * Real.pi := by
    unfold botUOfT
    have hmul : (Real.arctan t / (Real.pi - 2 * thetaWall0)) * (Real.pi - 2 * thetaWall0) = Real.arctan t :=
      div_mul_cancel₀ _ hspan
    rw [add_mul, hmul]; ring
  rw [hang, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two,
    Real.sin_arctan, Real.cos_arctan]
  exact ⟨by ring, by ring⟩

lemma botArc_eq_slope_graph (o : Bool) :
    (if o then botArcOut else botArcIn) =
      {q | ∃ t ∈ Set.Icc (-2 : ℝ) 2,
        q = mkPt (t * botWTor o t) (-botWTor o t) (botZTor o t)} := by
  have hspan : 0 < Real.pi - 2 * thetaWall0 := by linarith [thetaWall0_lt_pi_fourth, Real.pi_pos]
  have hθ0 := thetaWall0_pos; have hθ1 := thetaWall0_lt_pi_fourth
  have hpt_eq : ∀ t : ℝ,
      let u := botUOfT t
      let rad := if o then 2 - Real.cos (2 * Real.pi * u) else 2 + Real.cos (2 * Real.pi * u)
      mkPt (rad * Real.cos (Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0)))
           (rad * Real.sin (Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0)))
           (botZTor o t) =
        mkPt (t * botWTor o t) (-botWTor o t) (botZTor o t) := fun t => by
    have hcs := bot_angle_trig t
    have hsq : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp only [botWTor]; rw [hcs.1, hcs.2]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; field_simp [hsq]
    · simp only [Fin.mk_one, Matrix.cons_val_one]; field_simp [hsq]
    · rfl
  ext q; constructor
  · intro hq
    have hmem : ∃ u ∈ Set.Icc (0 : ℝ) 1,
        let rad := if o then 2 - Real.cos (2 * Real.pi * u) else 2 + Real.cos (2 * Real.pi * u)
        q = mkPt (rad * Real.cos (Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0)))
                 (rad * Real.sin (Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0)))
                 (if o then -Real.sin (2 * Real.pi * u) else Real.sin (2 * Real.pi * u)) := by
      cases o <;> simpa [botArcOut, botArcIn] using hq
    rcases hmem with ⟨u, hu, rfl⟩
    set φ : ℝ := (u - 1 / 2) * (Real.pi - 2 * thetaWall0)
    have hφ_bd : -(Real.pi / 2 - thetaWall0) ≤ φ ∧ φ ≤ Real.pi / 2 - thetaWall0 :=
      ⟨by dsimp [φ]; nlinarith [hu.1], by dsimp [φ]; nlinarith [hu.2]⟩
    set t : ℝ := Real.tan φ
    have htan2 : Real.tan (Real.pi / 2 - thetaWall0) = 2 := by rw [← arctan_two_eq, Real.tan_arctan]
    have ht_mem : t ∈ Set.Icc (-2 : ℝ) 2 :=
      ⟨by rw [← htan2, ← Real.tan_neg]
          exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hφ_bd.1,
       by rw [← htan2]
          exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hφ_bd.2⟩
    have hu_eq : botUOfT t = u := by
      unfold botUOfT; dsimp only [t]
      rw [Real.arctan_tan (by linarith) (by linarith)]
      dsimp only [φ]; field_simp [hspan.ne']; ring
    refine ⟨t, ht_mem, ?_⟩
    rw [← hu_eq]
    exact hpt_eq t
  · rintro ⟨t, ht, rfl⟩
    have hu_mem : botUOfT t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨botUOfT_vals.1 ▸ strictMono_botUOfT.monotone ht.1, botUOfT_vals.2.2 ▸ strictMono_botUOfT.monotone ht.2⟩
    have hp := (hpt_eq t).symm
    cases o <;> exact ⟨botUOfT t, hu_mem, by simpa [botZTor] using hp⟩

lemma botWTor_bounds (o : Bool) {t : ℝ} (ht : t ∈ Set.Icc (-2 : ℝ) 2) :
    (1 : ℝ) / 10 < botWTor o t ∧ botWTor o t < 200 := by
  have hsq_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq_ge1 : 1 ≤ Real.sqrt (1 + t ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
  have hsq_lt3 : Real.sqrt (1 + t ^ 2) < 3 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith [ht.1, ht.2])
  have hc1 := Real.neg_one_le_cos (2 * Real.pi * botUOfT t)
  have hc2 := Real.cos_le_one (2 * Real.pi * botUOfT t)
  unfold botWTor
  refine ⟨(div_lt_div_iff₀ (by norm_num) hsq_pos).mpr ?_, (div_lt_iff₀ hsq_pos).mpr ?_⟩ <;>
    cases o <;> simp <;> nlinarith

lemma botWTor_bdy (o : Bool) :
    botWTor o (-2) = (if o then 1 else 3) / Real.sqrt 5 ∧
    botWTor o 2 = (if o then 1 else 3) / Real.sqrt 5 := by
  unfold botWTor
  rw [botUOfT_vals.1, botUOfT_vals.2.2, show (1 : ℝ) + (-2 : ℝ) ^ 2 = 5 by norm_num,
    show (1 : ℝ) + (2 : ℝ) ^ 2 = 5 by norm_num, mul_zero, mul_one, Real.cos_zero, Real.cos_two_pi]
  cases o <;> simp <;> norm_num

lemma botZTor_bdy_and_signs :
    (∀ o, botZTor o (-2) = 0 ∧ botZTor o 0 = 0 ∧ botZTor o 2 = 0) ∧
    (∀ t ∈ Set.Ioo (-2 : ℝ) 0, 0 < botZTor false t ∧ botZTor true t < 0) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 2, botZTor false t < 0 ∧ 0 < botZTor true t) ∧
    (∀ o t, |botZTor o t| < 50) := by
  refine ⟨fun o => ?_, fun t ht => ?_, fun t ht => ?_, fun o t => ?_⟩
  · unfold botZTor
    rw [botUOfT_vals.1, botUOfT_vals.2.1, botUOfT_vals.2.2, mul_zero,
      show 2 * Real.pi * ((1 : ℝ) / 2) = Real.pi by ring, mul_one,
      Real.sin_zero, Real.sin_pi, Real.sin_two_pi]
    cases o <;> simp
  · have hu0 : 0 < botUOfT t := botUOfT_vals.1 ▸ strictMono_botUOfT ht.1
    have hu1 : botUOfT t < 1 / 2 := botUOfT_vals.2.1 ▸ strictMono_botUOfT ht.2
    have hsp : 0 < Real.sin (2 * Real.pi * botUOfT t) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    exact ⟨by simpa [botZTor] using hsp, by simp [botZTor]; linarith⟩
  · have hu0 : 1 / 2 < botUOfT t := botUOfT_vals.2.1 ▸ strictMono_botUOfT ht.1
    have hu1 : botUOfT t < 1 := botUOfT_vals.2.2 ▸ strictMono_botUOfT ht.2
    have hsn : Real.sin (2 * Real.pi * botUOfT t) < 0 := by
      rw [show 2 * Real.pi * botUOfT t = 2 * Real.pi * (botUOfT t - 1 / 2) + Real.pi by ring, Real.sin_add_pi]
      have hsp : 0 < Real.sin (2 * Real.pi * (botUOfT t - 1 / 2)) :=
        Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hu0]) (by nlinarith [Real.pi_pos, hu1])
      linarith
    exact ⟨by simpa [botZTor] using hsn, by simp [botZTor]; linarith⟩
  · have h1 := Real.abs_sin_le_one (2 * Real.pi * botUOfT t)
    cases o <;> simp [botZTor] <;> linarith

lemma botWTor_sep_center {t : ℝ} (ht : |t| ≤ (1 : ℝ) / 6) :
    botWTor false t < botWTor true t := by
  have hmono : StrictMonoOn (fun z : ℝ => z - Real.arctan z) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_id.sub Real.continuous_arctan).continuousOn fun y hy => by
      rw [interior_Ici] at hy
      have hd : HasDerivAt (fun z : ℝ => z - Real.arctan z) (1 - 1 / (1 + y ^ 2)) y :=
        (hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)
      rw [hd.deriv]
      have h1 : 1 / (1 + y ^ 2) < 1 := (div_lt_one (by positivity)).mpr (by nlinarith [sq_pos_of_pos hy])
      linarith
  have hat_pos : ∀ x : ℝ, 0 ≤ x → Real.arctan x ≤ x := fun x hx => by
    have h0 := hmono.monotoneOn le_rfl hx hx
    simp only [Real.arctan_zero, sub_zero] at h0; linarith
  have hθ_lt : thetaWall0 < (1 : ℝ) / 2 := by
    have h0 := hmono le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [Real.arctan_zero, sub_zero] at h0; unfold thetaWall0; linarith
  have hspan : (2 : ℝ) < Real.pi - 2 * thetaWall0 := by linarith [Real.pi_gt_three]
  have hat_le : |Real.arctan t| ≤ |t| := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.arctan_nonneg.mpr h)]; exact hat_pos t h
    · have h0 : Real.arctan t ≤ 0 := Real.arctan_zero ▸ Real.arctan_strictMono.monotone h
      rw [abs_of_nonpos h, abs_of_nonpos h0, ← Real.arctan_neg]; exact hat_pos (-t) (by linarith)
  have harg : |2 * Real.pi * (botUOfT t - 1 / 2)| < Real.pi / 2 := by
    unfold botUOfT; rw [add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
      abs_div, abs_of_pos (by linarith : 0 < Real.pi - 2 * thetaWall0)]
    have hq : |Real.arctan t| / (Real.pi - 2 * thetaWall0) < (1 : ℝ) / 4 :=
      (div_lt_iff₀ (by linarith)).mpr (by linarith)
    nlinarith [Real.pi_pos]
  have hcos_neg : Real.cos (2 * Real.pi * botUOfT t) < 0 := by
    rw [show 2 * Real.pi * botUOfT t = 2 * Real.pi * (botUOfT t - 1 / 2) + Real.pi by ring, Real.cos_add_pi]
    linarith [Real.cos_pos_of_mem_Ioo (abs_lt.mp harg)]
  unfold botWTor; simp only [Bool.false_eq_true, ↓reduceIte]
  exact div_lt_div_of_pos_right (by linarith) (Real.sqrt_pos.mpr (by positivity))

end TightKnotC22b
