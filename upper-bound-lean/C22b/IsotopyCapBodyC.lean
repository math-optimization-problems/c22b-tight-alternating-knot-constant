module

public import C22b.IsotopyCapBodyC1


@[expose] public section

open Real

namespace TightKnotC22b

noncomputable def cMid : ℝ := (capX true + capX false) / 2
noncomputable def cRad : ℝ := (capX true - capX false) / 2

lemma cRad_pos : 0 < cRad := by unfold cRad; linarith [capX_sep_gt_two]

noncomputable def bodyStep5Set (n : ℕ) : Set R3 :=
  {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z; q = mkPt (cMid + cRad * Real.cos a) (-(cRad * Real.sin a)) z} ∪
  {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z; q = mkPt (cMid - cRad * Real.cos a) (cRad * Real.sin a) z} ∪
  {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z; q = mkPt (-(cMid + cRad * Real.cos a)) (cRad * Real.sin a) z} ∪
  {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z; q = mkPt (-(cMid - cRad * Real.cos a)) (-(cRad * Real.sin a)) z}

private noncomputable def boxClamp01 (t : ℝ) : ℝ := min 1 (max 0 t)
private lemma continuous_boxClamp01 : Continuous boxClamp01 := continuous_const.min (continuous_const.max continuous_id)
private lemma boxClamp01_bounds (t : ℝ) : 0 ≤ boxClamp01 t ∧ boxClamp01 t ≤ 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private lemma body_step5_half (n : ℕ) (hn : 1 ≤ n) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (S_fixed : Set R3)
    (hfix_disj : ∀ p ∈ S_fixed, p 2 ≤ 0 ∨ paramZ n ≤ p 2 ∨ (28 : ℝ) / 10 ≤ Real.sqrt ((p 0 - sgn * cCenter) ^ 2 + p 1 ^ 2)) :
    AmbientIsotopic
      ({q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z;
            q = mkPt (sgn * (cCenter + cR0 * Real.cos a)) (sgn * (-(cR0 * Real.sin a))) z} ∪
       {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = mkPt (sgn * capX false) 0 z} ∪ S_fixed)
      ({q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z;
            q = mkPt (sgn * (cMid + cRad * Real.cos a)) (sgn * (-(cRad * Real.sin a))) z} ∪
       {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z;
            q = mkPt (sgn * (cMid - cRad * Real.cos a)) (sgn * (cRad * Real.sin a)) z} ∪ S_fixed) := by
  have hZpos : 0 < paramZ n := by linarith [paramZ_gt_twenty hn]
  have hsgn2 : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  set δ : ℝ := capX false - cCenter; set μ : ℝ := cMid - cCenter
  have hδ_abs : |δ| < (1 : ℝ) / 5 := capX_false_sub_cCenter_lt
  have hR0 := cR0_bounds
  have hμ_eq : μ = (δ + cR0) / 2 := by dsimp [μ, δ]; unfold cMid cR0; ring
  have hrad_eq : cRad = (cR0 - δ) / 2 := by dsimp [δ]; unfold cRad cR0; ring
  have hμ_pos : 0 < μ := by linarith [(abs_lt.mp hδ_abs).1, hμ_eq, hR0.1]
  have hμ_abs : |μ| < (13 : ℝ) / 10 := abs_lt.mpr ⟨by linarith, by linarith [(abs_lt.mp hδ_abs).2, hμ_eq, hR0.2]⟩
  let aOfZ : ℝ → ℝ := fun z => paramU n / paramZ n * min (paramZ n) (max 0 z)
  have haOfZ_c : Continuous aOfZ := continuous_const.mul (continuous_const.min (continuous_const.max continuous_id))
  have htrig_bdy : ∀ z, (z ≤ 0 ∨ paramZ n ≤ z) → Real.cos (aOfZ z) = 1 ∧ Real.sin (aOfZ z) = 0 := fun z hz => by
    rcases hz with hle | hge
    · simp [aOfZ, max_eq_left hle, min_eq_right hZpos.le]
    · have : aOfZ z = paramU n := by dsimp [aOfZ]; rw [max_eq_right (hZpos.le.trans hge), min_eq_left hge, div_mul_cancel₀ _ hZpos.ne']
      rw [this]; unfold paramU
      rw [show ((n * paramP : ℕ) : ℝ) * (2 * Real.pi) = 0 + (((n * paramP : ℕ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]; simp
  let T : R3 → R3 := fun p =>
    let dx := sgn * (p 0 - sgn * cCenter); let dy := sgn * p 1; let a := aOfZ (p 2)
    mkPt (dx * Real.cos a - dy * Real.sin a) (dx * Real.sin a + dy * Real.cos a) (p 2)
  let Tinv : R3 → R3 := fun q =>
    let a := aOfZ (q 2)
    mkPt (sgn * cCenter + sgn * (q 0 * Real.cos a + q 1 * Real.sin a)) (sgn * (-q 0 * Real.sin a + q 1 * Real.cos a)) (q 2)
  have hcA := Real.continuous_cos.comp (haOfZ_c.comp (continuous_proj3 2))
  have hsA := Real.continuous_sin.comp (haOfZ_c.comp (continuous_proj3 2))
  have hTc : Continuous T := continuous_toLp3
    (((continuous_const.mul ((continuous_proj3 0).sub continuous_const)).mul hcA).sub ((continuous_const.mul (continuous_proj3 1)).mul hsA))
    (((continuous_const.mul ((continuous_proj3 0).sub continuous_const)).mul hsA).add ((continuous_const.mul (continuous_proj3 1)).mul hcA))
    (continuous_proj3 2)
  have hTic : Continuous Tinv := continuous_toLp3
    (continuous_const.add (continuous_const.mul (((continuous_proj3 0).mul hcA).add ((continuous_proj3 1).mul hsA))))
    (continuous_const.mul (((continuous_proj3 0).neg.mul hsA).add ((continuous_proj3 1).mul hcA))) (continuous_proj3 2)
  have hTL : ∀ p, Tinv (T p) = p := fun p => by
    ext i; fin_cases i
    · simp only [T, Tinv, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rcases hsgn with rfl | rfl
      · linear_combination (p 0 - cCenter) * Real.cos_sq_add_sin_sq (aOfZ (p 2))
      · linear_combination (p 0 + cCenter) * Real.cos_sq_add_sin_sq (aOfZ (p 2))
    · simp only [T, Tinv, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rcases hsgn with rfl | rfl <;> linear_combination p 1 * Real.cos_sq_add_sin_sq (aOfZ (p 2))
    · rfl
  have hTR : ∀ q, T (Tinv q) = q := fun q => by
    ext i; fin_cases i
    · simp only [T, Tinv, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rcases hsgn with rfl | rfl <;> linear_combination q 0 * Real.cos_sq_add_sin_sq (aOfZ (q 2))
    · simp only [T, Tinv, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rcases hsgn with rfl | rfl <;> linear_combination q 1 * Real.cos_sq_add_sin_sq (aOfZ (q 2))
    · rfl
  apply ambientIsotopic_conj hTc hTic hTL hTR
  let wBox : ℝ → ℝ := fun ux => boxClamp01 (((24 : ℝ) / 10 - |ux|) / ((1 : ℝ) / 20))
  let wOut : ℝ → ℝ := fun ux => boxClamp01 ((ux - (1 : ℝ) / 2) / ((1 : ℝ) / 2))
  let yFrom : ℝ → ℝ → ℝ := fun ux z => wBox ux * (1 - wOut ux) * (δ * Real.sin (aOfZ z))
  let yTo : ℝ → ℝ → ℝ := fun ux z => wBox ux * (μ * Real.sin (aOfZ z))
  have hyF_c : Continuous (Function.uncurry yFrom) :=
    (((continuous_boxClamp01.comp ((continuous_const.sub continuous_abs).div_const _)).comp continuous_fst).mul
      (continuous_const.sub ((continuous_boxClamp01.comp ((continuous_id.sub continuous_const).div_const _)).comp continuous_fst))).mul
      (continuous_const.mul ((Real.continuous_sin.comp haOfZ_c).comp continuous_snd))
  have hyT_c : Continuous (Function.uncurry yTo) :=
    ((continuous_boxClamp01.comp ((continuous_const.sub continuous_abs).div_const _)).comp continuous_fst).mul
      (continuous_const.mul ((Real.continuous_sin.comp haOfZ_c).comp continuous_snd))
  have hyF_bd : ∀ ux z, -(135 : ℝ) / 100 < yFrom ux z ∧ yFrom ux z < (135 : ℝ) / 100 := fun ux z => by
    have h1 : 0 ≤ wBox ux ∧ wBox ux ≤ 1 := boxClamp01_bounds _
    have h2 : 0 ≤ wOut ux ∧ wOut ux ≤ 1 := boxClamp01_bounds _
    have habs : |yFrom ux z| ≤ |δ| := by
      dsimp [yFrom]; rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg (sub_nonneg.mpr h2.2)]
      exact (mul_le_mul (mul_le_mul h1.2 (sub_le_self 1 h2.1) (sub_nonneg.mpr h2.2) zero_le_one)
        (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)) (by positivity) (by norm_num)).trans_eq (by ring)
    exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  have hyT_bd : ∀ ux z, -(135 : ℝ) / 100 < yTo ux z ∧ yTo ux z < (135 : ℝ) / 100 := fun ux z => by
    have h1 : 0 ≤ wBox ux ∧ wBox ux ≤ 1 := boxClamp01_bounds _
    have habs : |yTo ux z| ≤ |μ| := by
      dsimp [yTo]; rw [abs_mul, abs_mul, abs_of_nonneg h1.1]
      exact (mul_le_mul h1.2 (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)) (by positivity) zero_le_one).trans_eq (by ring)
    exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  let wY : ℝ → ℝ := fun uy => boxClamp01 (((135 : ℝ) / 100 - |uy|) / ((1 : ℝ) / 20))
  let a1 : ℝ → ℝ → ℝ := fun _ z => δ * Real.cos (aOfZ z)
  let a2 : ℝ → ℝ → ℝ := fun _ _ => cR0
  let b1 : ℝ → ℝ → ℝ := fun uy z => (1 - wY uy) * (δ * Real.cos (aOfZ z)) + wY uy * (μ * Real.cos (aOfZ z) - cRad)
  let b2 : ℝ → ℝ → ℝ := fun uy z => (1 - wY uy) * cR0 + wY uy * (μ * Real.cos (aOfZ z) + cRad)
  have hb_ord : ∀ uy z, -(24 : ℝ) / 10 < a1 uy z ∧ a1 uy z < a2 uy z ∧ a2 uy z < (24 : ℝ) / 10 ∧
      -(24 : ℝ) / 10 < b1 uy z ∧ b1 uy z < b2 uy z ∧ b2 uy z < (24 : ℝ) / 10 := fun uy z => by
    have hδc : |δ * Real.cos (aOfZ z)| ≤ |δ| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hμc : |μ * Real.cos (aOfZ z)| ≤ μ := by
      rw [abs_mul, abs_of_pos hμ_pos]
      exact mul_le_of_le_one_right hμ_pos.le (Real.abs_cos_le_one _)
    have hw : 0 ≤ wY uy ∧ wY uy ≤ 1 := boxClamp01_bounds _
    have ha1_lo : -(24 : ℝ) / 10 < δ * Real.cos (aOfZ z) := by linarith [(abs_le.mp hδc).1]
    have ha12_lt : δ * Real.cos (aOfZ z) < cR0 := by linarith [(abs_le.mp hδc).2, hR0.1]
    have ha2_hi : cR0 < (24 : ℝ) / 10 := by linarith [hR0.2]
    have hq1_lo : -(24 : ℝ) / 10 < μ * Real.cos (aOfZ z) - cRad := by linarith [(abs_le.mp hμc).1, hμ_eq, hrad_eq, hR0.2]
    have hq12_lt : μ * Real.cos (aOfZ z) - cRad < μ * Real.cos (aOfZ z) + cRad := by linarith [cRad_pos]
    have hq2_hi : μ * Real.cos (aOfZ z) + cRad < (24 : ℝ) / 10 := by linarith [(abs_le.mp hμc).2, hμ_eq, hrad_eq, hR0.2]
    exact ⟨ha1_lo, ha12_lt, ha2_hi, convex_gt_of_gt hw.1 hw.2 ha1_lo hq1_lo,
      by have := convex_gt_of_gt hw.1 hw.2 (sub_pos.mpr ha12_lt) (sub_pos.mpr hq12_lt); dsimp [b1, b2]; linarith,
      convex_lt_of_lt hw.1 hw.2 ha2_hi hq2_hi⟩
  let S_in : Set R3 :=
    {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z; q = mkPt (sgn * (cCenter + cR0 * Real.cos a)) (sgn * (-(cR0 * Real.sin a))) z} ∪
    {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = mkPt (sgn * capX false) 0 z} ∪ S_fixed
  let S_out : Set R3 :=
    {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z; q = mkPt (sgn * (cMid + cRad * Real.cos a)) (sgn * (-(cRad * Real.sin a))) z} ∪
    {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z; q = mkPt (sgn * (cMid - cRad * Real.cos a)) (sgn * (cRad * Real.sin a)) z} ∪ S_fixed
  let Fy : R3 → R3 := fun q => mkPt (q 0) (pwl1 (-(135 : ℝ) / 100) ((135 : ℝ) / 100) (yFrom (q 0) (q 2)) (yTo (q 0) (q 2)) (q 1)) (q 2)
  let Fx : R3 → R3 := fun q => mkPt (pwl2 (-(24 : ℝ) / 10) ((24 : ℝ) / 10) (a1 (q 1) (q 2)) (a2 (q 1) (q 2)) (b1 (q 1) (q 2)) (b2 (q 1) (q 2)) (q 0)) (q 1) (q 2)
  have hstepY := ambientIsotopic_pwl1Y_interior (by norm_num) hyF_c hyT_c
    (fun x z => (hyF_bd x z).1) (fun x z => (hyF_bd x z).2) (fun x z => (hyT_bd x z).1) (fun x z => (hyT_bd x z).2) (T '' S_in)
  have ha1c : Continuous (Function.uncurry a1) := continuous_const.mul ((Real.continuous_cos.comp haOfZ_c).comp continuous_snd)
  have hwYc : Continuous (fun q : ℝ × ℝ => wY q.1) := (continuous_boxClamp01.comp ((continuous_const.sub continuous_abs).div_const _)).comp continuous_fst
  have hb1c : Continuous (Function.uncurry b1) := ((continuous_const.sub hwYc).mul ha1c).add
    (hwYc.mul ((continuous_const.mul ((Real.continuous_cos.comp haOfZ_c).comp continuous_snd)).sub continuous_const))
  have hb2c : Continuous (Function.uncurry b2) := ((continuous_const.sub hwYc).mul continuous_const).add
    (hwYc.mul ((continuous_const.mul ((Real.continuous_cos.comp haOfZ_c).comp continuous_snd)).add continuous_const))
  have hstepX := ambientIsotopic_pwl2X_interior ha1c continuous_const hb1c hb2c
    (fun y z => (hb_ord y z).1) (fun y z => (hb_ord y z).2.1) (fun y z => (hb_ord y z).2.2.1)
    (fun y z => (hb_ord y z).2.2.2.1) (fun y z => (hb_ord y z).2.2.2.2.1) (fun y z => (hb_ord y z).2.2.2.2.2) (Fy '' (T '' S_in))
  have hfix_bdy : ∀ p : R3, (p 2 ≤ 0 ∨ paramZ n ≤ p 2) → Fx (Fy (T p)) = T p := fun p hbd => by
    have htr := htrig_bdy (p 2) hbd
    have hfy : Fy (T p) = T p := by
      ext i; fin_cases i <;> [rfl; (change pwl1 _ _ (yFrom _ (p 2)) (yTo _ (p 2)) _ = _; simp [yFrom, yTo, htr.2, pwl1_self]); rfl]
    have hb1e : b1 ((T p) 1) (p 2) = a1 ((T p) 1) (p 2) := by dsimp [b1, a1]; rw [htr.1]; linear_combination wY ((T p) 1) * (hμ_eq - hrad_eq)
    have hb2e : b2 ((T p) 1) (p 2) = a2 ((T p) 1) (p 2) := by dsimp [b2, a2]; rw [htr.1]; linear_combination wY ((T p) 1) * (hμ_eq + hrad_eq)
    rw [hfy]; ext i; fin_cases i
    · change pwl2 _ _ _ _ (b1 _ (p 2)) (b2 _ (p 2)) _ = _; rw [hb1e, hb2e]
      exact pwl2_self (hb_ord ((T p) 1) (p 2)).1 (hb_ord ((T p) 1) (p 2)).2.1 (hb_ord ((T p) 1) (p 2)).2.2.1
    · rfl
    · rfl
  have hfix_q : ∀ p ∈ S_fixed, Fx (Fy (T p)) = T p := fun p hp => by
    rcases hfix_disj p hp with hle | hge | hrad
    · exact hfix_bdy p (Or.inl hle)
    · exact hfix_bdy p (Or.inr hge)
    · have hsqT : (T p) 0 ^ 2 + (T p) 1 ^ 2 = (p 0 - sgn * cCenter) ^ 2 + p 1 ^ 2 := by
        change (_ - _) ^ 2 + (_ + _) ^ 2 = _
        linear_combination ((p 0 - sgn * cCenter) ^ 2 + p 1 ^ 2) * (Real.cos (aOfZ (p 2)) ^ 2 + Real.sin (aOfZ (p 2)) ^ 2) * hsgn2 +
          ((p 0 - sgn * cCenter) ^ 2 + p 1 ^ 2) * Real.cos_sq_add_sin_sq (aOfZ (p 2))
      have hge_sq : ((28 : ℝ) / 10) ^ 2 ≤ (T p) 0 ^ 2 + (T p) 1 ^ 2 :=
        hsqT ▸ (Real.sq_sqrt (by positivity : 0 ≤ (p 0 - sgn * cCenter) ^ 2 + p 1 ^ 2)) ▸ pow_le_pow_left₀ (by norm_num) hrad 2
      have hout : (24 : ℝ) / 10 ≤ |(T p) 0| ∨ (135 : ℝ) / 100 ≤ |(T p) 1| := by
        by_contra hboth; push Not at hboth
        have h1 : (T p) 0 ^ 2 < ((24 : ℝ) / 10) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg ((T p) 0)]
        have h2 : (T p) 1 ^ 2 < ((135 : ℝ) / 100) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg ((T p) 1)]
        linarith
      have hfy : Fy (T p) = T p := by
        ext i; fin_cases i <;> [rfl; (change pwl1 _ _ (yFrom ((T p) 0) ((T p) 2)) (yTo ((T p) 0) ((T p) 2)) ((T p) 1) = (T p) 1); rfl]
        rcases hout with hx | hy
        · have hw0 : wBox ((T p) 0) = 0 := by dsimp [wBox, boxClamp01]; rw [max_eq_left (by linarith), min_eq_right zero_le_one]
          simp [yFrom, yTo, hw0, pwl1_self]
        · rcases le_total 0 ((T p) 1) with hp1 | hn1
          · exact pwl1_of_hi_le (by norm_num) (hyF_bd _ _).2.le (fun h => absurd h (hyF_bd _ _).2.ne) (abs_of_nonneg hp1 ▸ hy)
          · exact pwl1_le_lo (by linarith [abs_of_nonpos hn1 ▸ hy])
      rw [hfy]; ext i; fin_cases i <;> [ (change pwl2 _ _ _ _ _ _ ((T p) 0) = (T p) 0); rfl; rfl]
      rcases hout with hx | hy
      · rcases le_total 0 ((T p) 0) with hp0 | hn0
        · exact pwl2_ge_hi (hb_ord ((T p) 1) ((T p) 2)).1 (hb_ord ((T p) 1) ((T p) 2)).2.1 (hb_ord ((T p) 1) ((T p) 2)).2.2.1 (abs_of_nonneg hp0 ▸ hx)
        · exact pwl2_le_lo (by linarith [abs_of_nonpos hn0 ▸ hx])
      · have hw0 : wY ((T p) 1) = 0 := by dsimp [wY, boxClamp01]; rw [max_eq_left (by linarith), min_eq_right zero_le_one]
        rw [show b1 ((T p) 1) ((T p) 2) = a1 ((T p) 1) ((T p) 2) by simp [b1, a1, hw0],
            show b2 ((T p) 1) ((T p) 2) = a2 ((T p) 1) ((T p) 2) by simp [b2, a2, hw0]]
        exact pwl2_self (hb_ord ((T p) 1) ((T p) 2)).1 (hb_ord ((T p) 1) ((T p) 2)).2.1 (hb_ord ((T p) 1) ((T p) 2)).2.2.1
  have himg : Fx '' (Fy '' (T '' S_in)) = T '' S_out := by
    rw [← Set.image_comp, ← Set.image_comp, Function.comp_assoc]; dsimp only [S_in, S_out]; simp only [Set.image_union]
    have hwy_hit : ∀ a : ℝ, wY (μ * Real.sin a) = 1 := fun a => by
      have hle : |μ * Real.sin a| ≤ |μ| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
      dsimp [wY, boxClamp01]; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    have hTq_gen : ∀ (z : ℝ) (hz : z ∈ Set.Icc 0 (paramZ n)) (eps : ℝ),
        let a := paramU n / paramZ n * z
        T (mkPt (sgn * (cMid + eps * cRad * Real.cos a)) (sgn * (-eps * cRad * Real.sin a)) z) =
          mkPt (μ * Real.cos a + eps * cRad) (μ * Real.sin a) z := fun z hz eps => by
      dsimp only; set a := paramU n / paramZ n * z
      have ha_eq : aOfZ z = a := by dsimp [aOfZ, a]; rw [max_eq_right hz.1, min_eq_right hz.2]
      have hdx : sgn * (sgn * (cMid + eps * cRad * Real.cos a) - sgn * cCenter) = μ + eps * cRad * Real.cos a := by
        dsimp [μ]; linear_combination (cMid - cCenter + eps * cRad * Real.cos a) * hsgn2
      have hdy : sgn * (sgn * (-eps * cRad * Real.sin a)) = -eps * cRad * Real.sin a := by linear_combination -eps * cRad * Real.sin a * hsgn2
      ext i; fin_cases i
      · simp only [T, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [ha_eq, hdx, hdy]; linear_combination eps * cRad * Real.cos_sq_add_sin_sq a
      · simp only [T, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [ha_eq, hdx, hdy]; ring
      · rfl
    have ho_map : ∀ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z
        Fx (Fy (T (mkPt (sgn * (cCenter + cR0 * Real.cos a)) (sgn * (-(cR0 * Real.sin a))) z))) =
          T (mkPt (sgn * (cMid + cRad * Real.cos a)) (sgn * (-(cRad * Real.sin a))) z) := fun z hz => by
      dsimp only; set a := paramU n / paramZ n * z
      have ha_eq : aOfZ z = a := by dsimp [aOfZ, a]; rw [max_eq_right hz.1, min_eq_right hz.2]
      have hTp : T (mkPt (sgn * (cCenter + cR0 * Real.cos a)) (sgn * (-(cR0 * Real.sin a))) z) = mkPt cR0 0 z := by
        ext i; fin_cases i
        · simp only [T, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          rw [ha_eq]; rcases hsgn with rfl | rfl <;> linear_combination cR0 * Real.cos_sq_add_sin_sq a
        · simp only [T, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          rw [ha_eq]; rcases hsgn with rfl | rfl <;> ring
        · rfl
      have hwb : wBox cR0 = 1 := by dsimp [wBox, boxClamp01]; rw [abs_of_pos (by linarith), max_eq_right (by linarith), min_eq_left (by linarith)]
      have hwo : wOut cR0 = 1 := by dsimp [wOut, boxClamp01]; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
      have hfy : Fy (mkPt cR0 0 z) = mkPt cR0 (μ * Real.sin a) z := by
        ext i; fin_cases i <;> [rfl; (change pwl1 _ _ (yFrom cR0 z) (yTo cR0 z) 0 = _; simp only [yFrom, yTo, hwo, hwb, ha_eq, sub_self, mul_zero, zero_mul, one_mul]; exact pwl1_at_a (by norm_num) (by norm_num)); rfl]
      have hTq := hTq_gen z hz 1
      have harg_eq : mkPt (sgn * (cMid + cRad * Real.cos a)) (sgn * (-(cRad * Real.sin a))) z =
          mkPt (sgn * (cMid + 1 * cRad * Real.cos a)) (sgn * (-1 * cRad * Real.sin a)) z := by
        ext i; fin_cases i <;> [ (dsimp [mkPt]; ring); (dsimp [mkPt]; ring); rfl]
      rw [hTp, hfy, harg_eq, hTq]
      ext i; fin_cases i
      · change pwl2 _ _ _ (a2 (μ * Real.sin a) z) _ (b2 (μ * Real.sin a) z) cR0 = _
        rw [show μ * Real.cos a + 1 * cRad = b2 (μ * Real.sin a) z by simp [b2, hwy_hit, ha_eq]]
        exact pwl2_at_a2 (hb_ord (μ * Real.sin a) z).1 (hb_ord (μ * Real.sin a) z).2.1
      · rfl
      · rfl
    have hi_map : ∀ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z
        Fx (Fy (T (mkPt (sgn * capX false) 0 z))) =
          T (mkPt (sgn * (cMid - cRad * Real.cos a)) (sgn * (cRad * Real.sin a)) z) := fun z hz => by
      dsimp only; set a := paramU n / paramZ n * z
      have ha_eq : aOfZ z = a := by dsimp [aOfZ, a]; rw [max_eq_right hz.1, min_eq_right hz.2]
      have hTp : T (mkPt (sgn * capX false) 0 z) = mkPt (δ * Real.cos a) (δ * Real.sin a) z := by
        have hdx : sgn * (sgn * capX false - sgn * cCenter) = δ := by dsimp [δ]; linear_combination (capX false - cCenter) * hsgn2
        ext i; fin_cases i
        · simp only [T, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          rw [ha_eq, hdx]; ring
        · simp only [T, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          rw [ha_eq, hdx]; ring
        · rfl
      have hδc : |δ * Real.cos a| ≤ |δ| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      have hwb : wBox (δ * Real.cos a) = 1 := by dsimp [wBox, boxClamp01]; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
      have hwo : wOut (δ * Real.cos a) = 0 := by dsimp [wOut, boxClamp01]; rw [max_eq_left (by linarith [(abs_le.mp hδc).2]), min_eq_right zero_le_one]
      have hfy : Fy (mkPt (δ * Real.cos a) (δ * Real.sin a) z) = mkPt (δ * Real.cos a) (μ * Real.sin a) z := by
        have hδs : |δ * Real.sin a| ≤ |δ| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
        ext i; fin_cases i <;> [rfl;
          (change pwl1 _ _ (yFrom (δ * Real.cos a) z) (yTo (δ * Real.cos a) z) (δ * Real.sin a) = μ * Real.sin a
           simp only [yFrom, yTo, hwb, hwo, ha_eq, sub_zero, mul_one, one_mul]
           exact pwl1_at_a (by linarith [(abs_le.mp hδs).1]) (fun h => by linarith [(abs_le.mp hδs).1])); rfl]
      have hTq := hTq_gen z hz (-1)
      have harg_eq : mkPt (sgn * (cMid - cRad * Real.cos a)) (sgn * (cRad * Real.sin a)) z =
          mkPt (sgn * (cMid + -1 * cRad * Real.cos a)) (sgn * (-(-1 : ℝ) * cRad * Real.sin a)) z := by
        ext i; fin_cases i <;> [ (dsimp [mkPt]; ring); (dsimp [mkPt]; ring); rfl]
      rw [hTp, hfy, harg_eq, hTq]; ext i; fin_cases i
      · change pwl2 _ _ (a1 (μ * Real.sin a) z) _ (b1 (μ * Real.sin a) z) _ (δ * Real.cos a) = _
        rw [show μ * Real.cos a + -1 * cRad = b1 (μ * Real.sin a) z by simp [b1, hwy_hit, ha_eq]; ring,
            show δ * Real.cos a = a1 (μ * Real.sin a) z by simp [a1, ha_eq]]
        exact pwl2_at_a1 (hb_ord (μ * Real.sin a) z).1
      · rfl
      · rfl
    have hfixS : (Fx ∘ Fy ∘ T) '' S_fixed = T '' S_fixed := by
      ext q; exact ⟨by rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, (hfix_q p hp).symm⟩, by rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, hfix_q p hp⟩⟩
    have ho : (Fx ∘ Fy ∘ T) '' {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z;
          q = mkPt (sgn * (cCenter + cR0 * Real.cos a)) (sgn * (-(cR0 * Real.sin a))) z} =
        T '' {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z;
          q = mkPt (sgn * (cMid + cRad * Real.cos a)) (sgn * (-(cRad * Real.sin a))) z} := by
      ext q; exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, (ho_map z hz).symm⟩,
        by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, ho_map z hz⟩⟩
    have hi : (Fx ∘ Fy ∘ T) '' {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = mkPt (sgn * capX false) 0 z} =
        T '' {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z;
          q = mkPt (sgn * (cMid - cRad * Real.cos a)) (sgn * (cRad * Real.sin a)) z} := by
      ext q; exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, (hi_map z hz).symm⟩,
        by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, hi_map z hz⟩⟩
    rw [hfixS, ho, hi]
  exact ambientIsotopic_trans hstepY (himg ▸ hstepX)

lemma body_step5_center_sym (n : ℕ) (hn : 1 ≤ n) :
    AmbientIsotopic (bodyStep4Set n ∪ capsPre n) (bodyStep5Set n ∪ capsPre n) := by
  have hcc : (14 : ℝ) / 5 < cCenter := cCenter_gt_28; have hR0 := cR0_bounds; have hδ_abs := capX_false_sub_cCenter_lt
  have hrad_far : ∀ x y cx : ℝ, (28 : ℝ) / 10 ≤ |x - cx| → (28 : ℝ) / 10 ≤ Real.sqrt ((x - cx) ^ 2 + y ^ 2) := fun x y cx h =>
    (Real.sqrt_sq (by norm_num)).symm.trans_le (Real.sqrt_le_sqrt (by rw [← sq_abs (x - cx)]; nlinarith [sq_nonneg y, abs_nonneg (x - cx)]))
  let S_left4 : Set R3 :=
    {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z; q = mkPt (-(cCenter + cR0 * Real.cos a)) (cR0 * Real.sin a) z} ∪
    {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = mkPt (-capX false) 0 z} ∪ capsPre n
  let S_right5 : Set R3 :=
    {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z; q = mkPt (cMid + cRad * Real.cos a) (-(cRad * Real.sin a)) z} ∪
    {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z; q = mkPt (cMid - cRad * Real.cos a) (cRad * Real.sin a) z} ∪ capsPre n
  have h1 := body_step5_half n hn 1 (Or.inl rfl) S_left4 fun p hp => by
    rcases hp with (⟨z, _, rfl⟩ | ⟨z, _, rfl⟩) | hc
    · right; right; apply hrad_far
      have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (paramU n / paramZ n * z)) (by linarith : 0 ≤ cR0)
      simp only [one_mul, Matrix.cons_val_zero]; rw [abs_of_neg (by linarith)]; linarith
    · right; right; apply hrad_far
      simp only [one_mul, Matrix.cons_val_zero]; rw [abs_of_neg (by linarith [(abs_lt.mp hδ_abs).1])]; linarith [(abs_lt.mp hδ_abs).1]
    · rcases capsPre_z_out n p hc with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]
  have hcr : cMid - cRad = capX false := by unfold cMid cRad; ring
  have h2 := body_step5_half n hn (-1) (Or.inr rfl) S_right5 fun p hp => by
    rcases hp with (⟨z, _, rfl⟩ | ⟨z, _, rfl⟩) | hc
    · right; right; apply hrad_far
      have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (paramU n / paramZ n * z)) cRad_pos.le
      simp only [neg_one_mul, Matrix.cons_val_zero]; rw [abs_of_pos (by linarith [capX_in_gt_two])]; linarith [capX_in_gt_two]
    · right; right; apply hrad_far
      have := mul_le_of_le_one_right cRad_pos.le (Real.cos_le_one (paramU n / paramZ n * z))
      simp only [neg_one_mul, Matrix.cons_val_zero]; rw [abs_of_pos (by linarith [capX_in_gt_two])]; linarith [capX_in_gt_two]
    · rcases capsPre_z_out n p hc with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]
  have heqA : bodyStep4Set n ∪ capsPre n =
      ({q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z; q = mkPt (1 * (cCenter + cR0 * Real.cos a)) (1 * (-(cR0 * Real.sin a))) z} ∪
       {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = mkPt (1 * capX false) 0 z} ∪ S_left4) := by
    unfold bodyStep4Set; dsimp [S_left4]; simp only [one_mul, Set.union_assoc]
  have heqMid :
      ({q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z; q = mkPt (1 * (cMid + cRad * Real.cos a)) (1 * (-(cRad * Real.sin a))) z} ∪
       {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z; q = mkPt (1 * (cMid - cRad * Real.cos a)) (1 * (cRad * Real.sin a)) z} ∪ S_left4) =
      ({q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z; q = mkPt ((-1 : ℝ) * (cCenter + cR0 * Real.cos a)) ((-1 : ℝ) * (-(cR0 * Real.sin a))) z} ∪
       {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = mkPt ((-1 : ℝ) * capX false) 0 z} ∪ S_right5) := by
    dsimp [S_left4, S_right5]; simp only [one_mul, neg_mul, neg_neg]; rw [Set.union_left_comm]
  have heqB :
      ({q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z; q = mkPt ((-1 : ℝ) * (cMid + cRad * Real.cos a)) ((-1 : ℝ) * (-(cRad * Real.sin a))) z} ∪
       {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z; q = mkPt ((-1 : ℝ) * (cMid - cRad * Real.cos a)) ((-1 : ℝ) * (cRad * Real.sin a)) z} ∪ S_right5) =
      bodyStep5Set n ∪ capsPre n := by
    unfold bodyStep5Set; dsimp [S_right5]; simp only [neg_mul, one_mul, neg_neg]; rw [Set.union_left_comm, ← Set.union_assoc, ← Set.union_assoc]
  rw [heqA, ← heqB]; exact ambientIsotopic_trans h1 (heqMid ▸ h2)

end TightKnotC22b
