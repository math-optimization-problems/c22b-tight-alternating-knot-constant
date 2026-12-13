module

public import C22b.CapGeom


@[expose] public section

open Real

namespace TightKnotC22b


noncomputable def tauTop (n : ℕ) (p : R3) : R3 :=
  WithLp.toLp 2 ![p 0, -p 1, paramZ n - p 2]

noncomputable def rotZPi (p : R3) : R3 :=
  WithLp.toLp 2 ![-p 0, -p 1, p 2]

lemma tauTop_invol (n : ℕ) (p : R3) : tauTop n (tauTop n p) = p := by
  ext i; fin_cases i <;> simp [tauTop]

lemma norm_tauTop_sub (n : ℕ) (p q : R3) : ‖tauTop n p - tauTop n q‖ = ‖p - q‖ := by
  have hsq : ‖tauTop n p - tauTop n q‖ ^ 2 = ‖p - q‖ ^ 2 := by
    rw [norm_sq_R3, norm_sq_R3]
    simp only [tauTop, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  nlinarith [norm_nonneg (tauTop n p - tauTop n q), norm_nonneg (p - q)]

lemma rotZPi_invol (p : R3) : rotZPi (rotZPi p) = p := by
  ext i; fin_cases i <;> simp [rotZPi]

lemma norm_rotZPi_sub (p q : R3) : ‖rotZPi p - rotZPi q‖ = ‖p - q‖ := by
  have hsq : ‖rotZPi p - rotZPi q‖ ^ 2 = ‖p - q‖ ^ 2 := by
    rw [norm_sq_R3, norm_sq_R3]
    simp only [rotZPi, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  nlinarith [norm_nonneg (rotZPi p - rotZPi q), norm_nonneg (p - q)]

lemma strandX_neg (o : Bool) (c : Int) (u : ℝ) : strandX o c (-u) = strandX o c u := by
  unfold strandX strandRad strandTan; dsimp only
  rw [fourierCos_neg, fourierSin_neg, fourierSin_neg, show (-u) * cinvN = -(u * cinvN) by ring,
    Real.cos_neg, Real.sin_neg]; ring

lemma strandY_neg (o : Bool) (c : Int) (u : ℝ) : strandY o c (-u) = -strandY o c u := by
  unfold strandY strandRad strandTan; dsimp only
  rw [fourierCos_neg, fourierSin_neg, fourierSin_neg, show (-u) * cinvN = -(u * cinvN) by ring,
    Real.cos_neg, Real.sin_neg]; ring

lemma strandZ_neg (o : Bool) (u : ℝ) : strandZ o (-u) = -strandZ o u := by
  unfold strandZ; rw [fourierSin_neg, fourierSin_neg]; ring

lemma tauTop_strandPos (o : Bool) (cs : Int) (n : ℕ) (u : ℝ) :
    tauTop n (strandPos o cs u) = strandPos o cs (paramU n - u) := by
  have harg : paramU n - u = (-u) + paramU n := by ring
  rw [harg, strandPos_add_paramU]
  ext i; fin_cases i
  · change strandPos o cs u 0 = strandX o cs (-u) + 0
    rw [strandX_neg]; simp [strandPos]
  · change -strandPos o cs u 1 = strandY o cs (-u) + 0
    rw [strandY_neg]; simp [strandPos]
  · change paramZ n - strandPos o cs u 2 = strandZ o (-u) + paramZ n
    rw [strandZ_neg]; simp [strandPos]; ring

lemma rotZPi_strandPos (o : Bool) (cs : Int) (u : ℝ) :
    rotZPi (strandPos o cs u) = strandPos o (-cs) u := by
  ext i; fin_cases i
  · change -strandX o cs u = strandX o (-cs) u; unfold strandX; push_cast; ring
  · change -strandY o cs u = strandY o (-cs) u; unfold strandY; push_cast; ring
  · rfl


lemma hasDerivAt_toLp3 {f0 f1 f2 : ℝ → ℝ} {v0 v1 v2 t : ℝ}
    (h0 : HasDerivAt f0 v0 t) (h1 : HasDerivAt f1 v1 t) (h2 : HasDerivAt f2 v2 t) :
    HasDerivAt (fun x => WithLp.toLp 2 ![f0 x, f1 x, f2 x])
      (WithLp.toLp 2 ![v0, v1, v2]) t := by
  let e0 : R3 := WithLp.toLp 2 ![1, 0, 0]
  let e1 : R3 := WithLp.toLp 2 ![0, 1, 0]
  let e2 : R3 := WithLp.toLp 2 ![0, 0, 1]
  have hfn : (fun x => WithLp.toLp 2 ![f0 x, f1 x, f2 x]) =
      fun x => (f0 x • e0 + f1 x • e1) + f2 x • e2 := by
    ext x i; fin_cases i <;> simp [e0, e1, e2]
  have hv : WithLp.toLp 2 ![v0, v1, v2] = (v0 • e0 + v1 • e1) + v2 • e2 := by
    ext i; fin_cases i <;> simp [e0, e1, e2]
  rw [hfn, hv]
  exact ((h0.smul_const e0).add (h1.smul_const e1)).add (h2.smul_const e2)

lemma sin_capΘ (o : Bool) : Real.sin (capΘ o) = capSgnPy o * capPy o := by
  rw [capΘ, Real.sin_arccos]
  have hsq : 1 - capCz o ^ 2 = (capSgnPy o * capPy o) ^ 2 := by
    have h1 := capCz_sq_add_capPy_sq o
    cases o <;> simp [capSgnPy] <;> nlinarith
  have hp : 0 ≤ capSgnPy o * capPy o := by
    cases o
    · simp [capSgnPy]; exact capPy_in_pos.le
    · simp [capSgnPy]; exact capPy_out_neg.le
  rw [hsq, Real.sqrt_sq hp]

lemma capZ_eq_mul_sin (o : Bool) : capZ o = capQ o * Real.sin (capΘ o) := by
  rw [sin_capΘ]; rfl

noncomputable def bfPos (o : Bool) (cs : Int) (φ : ℝ) : R3 :=
  WithLp.toLp 2
    ![ (cs : ℝ) * capX o,
       (cs : ℝ) * capSgnPy o * capQ o * (capCz o - Real.cos φ),
       -capQ o * (Real.sin (capΘ o) - Real.sin φ) ]

noncomputable def bfUnitVel (o : Bool) (cs : Int) (φ : ℝ) : R3 :=
  WithLp.toLp 2 ![0, (cs : ℝ) * capSgnPy o * Real.sin φ, Real.cos φ]

lemma norm_bfUnitVel (o : Bool) {cs : Int} (hcs : cs = 1 ∨ cs = -1) (φ : ℝ) :
    ‖bfUnitVel o cs φ‖ = 1 := by
  have hsq : ‖bfUnitVel o cs φ‖ ^ 2 = 1 := by
    rw [norm_sq_R3]
    simp only [bfUnitVel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hcs2 : (cs : ℝ) ^ 2 = 1 := by rcases hcs with rfl | rfl <;> norm_num
    have hsgn2 : capSgnPy o ^ 2 = 1 := by cases o <;> simp [capSgnPy]
    calc (0 : ℝ) ^ 2 + ((cs : ℝ) * capSgnPy o * Real.sin φ) ^ 2 + Real.cos φ ^ 2
        = ((cs : ℝ) ^ 2) * (capSgnPy o ^ 2) * Real.sin φ ^ 2 + Real.cos φ ^ 2 := by ring
      _ = Real.sin φ ^ 2 + Real.cos φ ^ 2 := by rw [hcs2, hsgn2]; ring
      _ = 1 := Real.sin_sq_add_cos_sq φ
  nlinarith [norm_nonneg (bfUnitVel o cs φ)]

lemma hasDerivAt_bfPos (o : Bool) (cs : Int) (φ : ℝ) :
    HasDerivAt (bfPos o cs) (capQ o • bfUnitVel o cs φ) φ := by
  have h0 : HasDerivAt (fun _ : ℝ => (cs : ℝ) * capX o) 0 φ := hasDerivAt_const φ _
  have h1 : HasDerivAt (fun t => (cs : ℝ) * capSgnPy o * capQ o * (capCz o - Real.cos t))
      ((cs : ℝ) * capSgnPy o * capQ o * Real.sin φ) φ := by
    have hc := (hasDerivAt_const φ (capCz o)).sub (Real.hasDerivAt_cos φ)
    convert hc.const_mul ((cs : ℝ) * capSgnPy o * capQ o) using 1; ring
  have h2 : HasDerivAt (fun t => -capQ o * (Real.sin (capΘ o) - Real.sin t))
      (capQ o * Real.cos φ) φ := by
    have hs := (hasDerivAt_const φ (Real.sin (capΘ o))).sub (Real.hasDerivAt_sin φ)
    convert hs.const_mul (-capQ o) using 1; ring
  have hvec := hasDerivAt_toLp3 h0 h1 h2
  unfold bfPos
  convert hvec using 1
  ext i; fin_cases i <;> simp [bfUnitVel]; ring

lemma bfPos_theta (o : Bool) (cs : Int) (hcs : cs = 1 ∨ cs = -1) :
    bfPos o cs (capΘ o) = strandPos o cs 0 := by
  rw [strandPos_zero_eq o cs hcs]
  have hcos : Real.cos (capΘ o) = capCz o :=
    Real.cos_arccos (by linarith [capCz_pos o]) (by linarith [capCz_lt_one o])
  ext i; fin_cases i <;> simp [bfPos, hcos]

lemma bfPos_zero (o : Bool) (cs : Int) :
    bfPos o cs 0 = WithLp.toLp 2 ![(cs : ℝ) * capX o, -(cs : ℝ) * capY o, -capZ o] := by
  ext i; fin_cases i
  · rfl
  · change (cs : ℝ) * capSgnPy o * capQ o * (capCz o - Real.cos 0) = -(cs : ℝ) * capY o
    rw [Real.cos_zero]; unfold capY; ring
  · change -capQ o * (Real.sin (capΘ o) - Real.sin 0) = -capZ o
    rw [Real.sin_zero, sub_zero, capZ_eq_mul_sin]; ring

noncomputable def tfPos (n : ℕ) (o : Bool) (cs : Int) (φ : ℝ) : R3 :=
  tauTop n (bfPos o cs φ)

lemma hasDerivAt_tfPos (n : ℕ) (o : Bool) (cs : Int) (φ : ℝ) :
    HasDerivAt (tfPos n o cs) (-(capQ o) • bfUnitVel o cs φ) φ := by
  have h0 : HasDerivAt (fun _ : ℝ => (cs : ℝ) * capX o) 0 φ := hasDerivAt_const φ _
  have h1 : HasDerivAt (fun t => -((cs : ℝ) * capSgnPy o * capQ o * (capCz o - Real.cos t)))
      (-((cs : ℝ) * capSgnPy o * capQ o * Real.sin φ)) φ := by
    have hc := (hasDerivAt_const φ (capCz o)).sub (Real.hasDerivAt_cos φ)
    convert (hc.const_mul ((cs : ℝ) * capSgnPy o * capQ o)).neg using 1; ring
  have h2 : HasDerivAt (fun t => paramZ n - (-capQ o * (Real.sin (capΘ o) - Real.sin t)))
      (-(capQ o * Real.cos φ)) φ := by
    have hs := (hasDerivAt_const φ (Real.sin (capΘ o))).sub (Real.hasDerivAt_sin φ)
    convert (hasDerivAt_const φ (paramZ n)).sub (hs.const_mul (-capQ o)) using 1; ring
  have hfn : tfPos n o cs = fun t => WithLp.toLp 2
      ![(cs : ℝ) * capX o, -((cs : ℝ) * capSgnPy o * capQ o * (capCz o - Real.cos t)),
        paramZ n - (-capQ o * (Real.sin (capΘ o) - Real.sin t))] := by
    ext t i; fin_cases i <;> simp [tfPos, tauTop, bfPos]
  rw [hfn]
  convert hasDerivAt_toLp3 h0 h1 h2 using 1
  ext i; fin_cases i <;> simp [bfUnitVel]; ring

lemma tfPos_theta (n : ℕ) (o : Bool) (cs : Int) (hcs : cs = 1 ∨ cs = -1) :
    tfPos n o cs (capΘ o) = strandPos o cs (paramU n) := by
  unfold tfPos; rw [bfPos_theta o cs hcs, tauTop_strandPos, sub_zero]

lemma tfPos_zero (n : ℕ) (o : Bool) (cs : Int) :
    tfPos n o cs 0 = WithLp.toLp 2 ![(cs : ℝ) * capX o, (cs : ℝ) * capY o, paramZ n + capZ o] := by
  unfold tfPos; rw [bfPos_zero]
  ext i; fin_cases i <;> simp [tauTop]

noncomputable def tvPos (n : ℕ) (o : Bool) (cs : Int) (s : ℝ) : R3 :=
  WithLp.toLp 2 ![(cs : ℝ) * capX o, (cs : ℝ) * capY o, paramZ n + capZ o + s]

lemma hasDerivAt_tvPos (n : ℕ) (o : Bool) (cs : Int) (s : ℝ) :
    HasDerivAt (tvPos n o cs) (bfUnitVel o cs 0) s := by
  have h0 : HasDerivAt (fun _ : ℝ => (cs : ℝ) * capX o) 0 s := hasDerivAt_const s _
  have h1 : HasDerivAt (fun _ : ℝ => (cs : ℝ) * capY o) 0 s := hasDerivAt_const s _
  have h2 : HasDerivAt (fun t => paramZ n + capZ o + t) 1 s := by
    have := (hasDerivAt_const s (paramZ n + capZ o)).add (hasDerivAt_id s)
    rwa [zero_add] at this
  unfold tvPos
  convert hasDerivAt_toLp3 h0 h1 h2 using 1
  ext i; fin_cases i <;> simp [bfUnitVel]

noncomputable def bsPos (o : Bool) (α : ℝ) : R3 :=
  WithLp.toLp 2
    ![ -Real.cos α * capX o,
       Real.cos α * capY o,
       -capZ o - capD o * Real.sin α ]

noncomputable def bsUnitVel (o : Bool) (α : ℝ) : R3 :=
  (1 / capD o) • WithLp.toLp 2
    ![ Real.sin α * capX o,
       -Real.sin α * capY o,
       -capD o * Real.cos α ]

lemma capD_pos (o : Bool) : 0 < capD o := by
  cases o
  · linarith [capD_in_gt_one]
  · linarith [capD_out_gt_four]

lemma norm_bsUnitVel (o : Bool) (α : ℝ) : ‖bsUnitVel o α‖ = 1 := by
  have hd : 0 < capD o := capD_pos o
  have hsqD : capX o ^ 2 + capY o ^ 2 = capD o ^ 2 := by
    unfold capD; exact (Real.sq_sqrt (by positivity)).symm
  have hsq : ‖WithLp.toLp 2 ![Real.sin α * capX o,
      -Real.sin α * capY o, -capD o * Real.cos α]‖ ^ 2 = capD o ^ 2 := by
    rw [norm_sq_R3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc (Real.sin α * capX o) ^ 2 + (-Real.sin α * capY o) ^ 2 + (-capD o * Real.cos α) ^ 2
        = Real.sin α ^ 2 * (capX o ^ 2 + capY o ^ 2) + capD o ^ 2 * Real.cos α ^ 2 := by ring
      _ = Real.sin α ^ 2 * capD o ^ 2 + capD o ^ 2 * Real.cos α ^ 2 := by rw [hsqD]
      _ = capD o ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2) := by ring
      _ = capD o ^ 2 := by rw [Real.sin_sq_add_cos_sq]; ring
  unfold bsUnitVel
  rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hd.le)]
  have hnorm : ‖WithLp.toLp 2 ![Real.sin α * capX o,
      -Real.sin α * capY o, -capD o * Real.cos α]‖ = capD o := by
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.sin α * capX o,
      -Real.sin α * capY o, -capD o * Real.cos α])]
  rw [hnorm, one_div_mul_cancel hd.ne']

lemma hasDerivAt_bsPos (o : Bool) (α : ℝ) :
    HasDerivAt (bsPos o) (capD o • bsUnitVel o α) α := by
  have hd : capD o ≠ 0 := (capD_pos o).ne'
  have h0 : HasDerivAt (fun t => -Real.cos t * capX o) (Real.sin α * capX o) α := by
    convert (Real.hasDerivAt_cos α).neg.mul_const (capX o) using 1; ring
  have h1 : HasDerivAt (fun t => Real.cos t * capY o) (-Real.sin α * capY o) α :=
    (Real.hasDerivAt_cos α).mul_const (capY o)
  have h2 : HasDerivAt (fun t => -capZ o - capD o * Real.sin t) (-capD o * Real.cos α) α := by
    convert (hasDerivAt_const α (-capZ o)).sub ((Real.hasDerivAt_sin α).const_mul (capD o)) using 1
    ring
  unfold bsPos
  convert hasDerivAt_toLp3 h0 h1 h2 using 1
  unfold bsUnitVel
  rw [← mul_smul, mul_one_div_cancel hd, one_smul]

lemma bsPos_zero (o : Bool) : bsPos o 0 = bfPos o (-1) 0 := by
  rw [bfPos_zero]; ext i; fin_cases i <;> simp [bsPos]

lemma bsPos_pi (o : Bool) : bsPos o Real.pi = bfPos o 1 0 := by
  rw [bfPos_zero]; ext i; fin_cases i <;> simp [bsPos]

lemma bsUnitVel_zero (o : Bool) : bsUnitVel o 0 = -bfUnitVel o (-1) 0 := by
  have hd : capD o ≠ 0 := (capD_pos o).ne'
  ext i; fin_cases i <;> simp [bsUnitVel, bfUnitVel, hd]

lemma bsUnitVel_pi (o : Bool) : bsUnitVel o Real.pi = bfUnitVel o 1 0 := by
  have hd : capD o ≠ 0 := (capD_pos o).ne'
  ext i; fin_cases i <;> simp [bsUnitVel, bfUnitVel, hd]

lemma tvPos_zero (n : ℕ) (o : Bool) (cs : Int) : tvPos n o cs 0 = tfPos n o cs 0 := by
  rw [tfPos_zero]; ext i; fin_cases i <;> simp [tvPos]

noncomputable def tsPos (second : Bool) (n : ℕ) (α : ℝ) : R3 :=
  let mx : ℝ := (capX true - capX false) / 2
  let my : ℝ := (capY true - capY false) / 2
  let hx : ℝ := (capX true + capX false) / 2
  let hy : ℝ := (capY true + capY false) / 2
  let p0 : R3 := WithLp.toLp 2
    ![ mx + Real.cos α * hx,
       my + Real.cos α * hy,
       paramZ n + capZstar + (capNormUp / 2) * Real.sin α ]
  if second then rotZPi p0 else p0

noncomputable def tsUnitVel (second : Bool) (α : ℝ) : R3 :=
  let hx : ℝ := (capX true + capX false) / 2
  let hy : ℝ := (capY true + capY false) / 2
  let v0 : R3 := (2 / capNormUp) • WithLp.toLp 2
    ![ -Real.sin α * hx, -Real.sin α * hy, (capNormUp / 2) * Real.cos α ]
  if second then rotZPi v0 else v0

lemma capNormUp_pos : 0 < capNormUp := by linarith [capNormUp_gt_eight]

lemma norm_rotZPi (p : R3) : ‖rotZPi p‖ = ‖p‖ := by
  have h := norm_rotZPi_sub p 0
  have h0 : rotZPi 0 = 0 := by ext i; fin_cases i <;> simp [rotZPi]
  simpa [h0] using h

lemma norm_tsUnitVel (second : Bool) (α : ℝ) : ‖tsUnitVel second α‖ = 1 := by
  have hn : 0 < capNormUp := capNormUp_pos
  have hsqN : ((capX true + capX false) / 2) ^ 2 + ((capY true + capY false) / 2) ^ 2 =
      (capNormUp / 2) ^ 2 := by
    have h0 : (capX false + capX true) ^ 2 + (capY true + capY false) ^ 2 = capNormUp ^ 2 := by
      unfold capNormUp; exact (Real.sq_sqrt (by positivity)).symm
    linarith
  let hx : ℝ := (capX true + capX false) / 2
  let hy : ℝ := (capY true + capY false) / 2
  let w : R3 := WithLp.toLp 2 ![-Real.sin α * hx, -Real.sin α * hy, (capNormUp / 2) * Real.cos α]
  have hw2 : ‖w‖ ^ 2 = (capNormUp / 2) ^ 2 := by
    rw [norm_sq_R3]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc (-Real.sin α * hx) ^ 2 + (-Real.sin α * hy) ^ 2 + ((capNormUp / 2) * Real.cos α) ^ 2
        = Real.sin α ^ 2 * (hx ^ 2 + hy ^ 2) + (capNormUp / 2) ^ 2 * Real.cos α ^ 2 := by ring
      _ = Real.sin α ^ 2 * (capNormUp / 2) ^ 2 + (capNormUp / 2) ^ 2 * Real.cos α ^ 2 := by
          dsimp only [hx, hy]; rw [hsqN]
      _ = (capNormUp / 2) ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2) := by ring
      _ = (capNormUp / 2) ^ 2 := by rw [Real.sin_sq_add_cos_sq]; ring
  have hw : ‖w‖ = capNormUp / 2 := by nlinarith [norm_nonneg w]
  have hv0 : ‖(2 / capNormUp) • w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hw]; field_simp [hn.ne']
  unfold tsUnitVel
  cases second
  · simpa [w, hx, hy] using hv0
  · simpa [w, hx, hy, norm_rotZPi] using hv0

lemma hasDerivAt_tsPos (second : Bool) (n : ℕ) (α : ℝ) :
    HasDerivAt (tsPos second n) ((capNormUp / 2) • tsUnitVel second α) α := by
  have hn : capNormUp ≠ 0 := capNormUp_pos.ne'
  let mx : ℝ := (capX true - capX false) / 2
  let my : ℝ := (capY true - capY false) / 2
  let hx : ℝ := (capX true + capX false) / 2
  let hy : ℝ := (capY true + capY false) / 2
  have h0 : HasDerivAt (fun t => mx + Real.cos t * hx) (-Real.sin α * hx) α := by
    convert (hasDerivAt_const α mx).add ((Real.hasDerivAt_cos α).mul_const hx) using 1; ring
  have h1 : HasDerivAt (fun t => my + Real.cos t * hy) (-Real.sin α * hy) α := by
    convert (hasDerivAt_const α my).add ((Real.hasDerivAt_cos α).mul_const hy) using 1; ring
  have h2 : HasDerivAt (fun t => paramZ n + capZstar + (capNormUp / 2) * Real.sin t)
      ((capNormUp / 2) * Real.cos α) α := by
    convert (hasDerivAt_const α (paramZ n + capZstar)).add
      ((Real.hasDerivAt_sin α).const_mul (capNormUp / 2)) using 1; ring
  have hp0 := hasDerivAt_toLp3 h0 h1 h2
  cases second
  · have hfn : tsPos false n = fun t => WithLp.toLp 2
        ![mx + Real.cos t * hx, my + Real.cos t * hy, paramZ n + capZstar + (capNormUp / 2) * Real.sin t] := by
      ext t i; fin_cases i <;> simp [tsPos, mx, my, hx, hy]
    rw [hfn]
    convert hp0 using 1
    unfold tsUnitVel; simp only [Bool.false_eq_true, ↓reduceIte, ← mul_smul]
    have : capNormUp / 2 * (2 / capNormUp) = 1 := by field_simp [hn]
    rw [this, one_smul]
  · have hfn : tsPos true n = fun t => WithLp.toLp 2
        ![-(mx + Real.cos t * hx), -(my + Real.cos t * hy), paramZ n + capZstar + (capNormUp / 2) * Real.sin t] := by
      ext t i; fin_cases i <;> simp [tsPos, rotZPi, mx, my, hx, hy]
    rw [hfn]
    have hc0 : HasDerivAt (fun t => -(mx + Real.cos t * hx)) (-(-Real.sin α * hx)) α := h0.neg
    have hc1 : HasDerivAt (fun t => -(my + Real.cos t * hy)) (-(-Real.sin α * hy)) α := h1.neg
    convert hasDerivAt_toLp3 hc0 hc1 h2 using 1
    unfold tsUnitVel; simp only [↓reduceIte]
    have hrot : ∀ (c : ℝ) (p : R3), rotZPi (c • p) = c • rotZPi p := by
      intro c p; ext i; fin_cases i <;> simp [rotZPi]
    rw [hrot, ← mul_smul, show capNormUp / 2 * (2 / capNormUp) = 1 by field_simp [hn], one_smul]
    ext i; fin_cases i <;> simp [rotZPi, hx, hy]

lemma tsPos_false_zero (n : ℕ) :
    tsPos false n 0 = tvPos n true 1 (capZstar - capZ true) := by
  ext i; fin_cases i <;> simp [tsPos, tvPos] <;> ring

lemma tsPos_false_pi (n : ℕ) :
    tsPos false n Real.pi = tvPos n false (-1) (capZstar - capZ false) := by
  ext i; fin_cases i <;> simp [tsPos, tvPos] <;> ring

lemma tsPos_true_zero (n : ℕ) :
    tsPos true n 0 = tvPos n true (-1) (capZstar - capZ true) := by
  ext i; fin_cases i <;> simp [tsPos, tvPos, rotZPi] <;> ring

lemma tsPos_true_pi (n : ℕ) :
    tsPos true n Real.pi = tvPos n false 1 (capZstar - capZ false) := by
  ext i; fin_cases i <;> simp [tsPos, tvPos, rotZPi] <;> ring

lemma tsUnitVel_zero (second : Bool) : tsUnitVel second 0 = bfUnitVel true 1 0 := by
  have hn : capNormUp ≠ 0 := capNormUp_pos.ne'
  cases second <;> ext i <;> fin_cases i <;> simp [tsUnitVel, bfUnitVel, rotZPi] <;> exact hn

lemma tsUnitVel_pi (second : Bool) : tsUnitVel second Real.pi = -bfUnitVel true 1 0 := by
  have hn : capNormUp ≠ 0 := capNormUp_pos.ne'
  cases second <;> ext i <;> fin_cases i <;> simp [tsUnitVel, bfUnitVel, rotZPi] <;> exact hn

lemma rotZPi_bfPos (o : Bool) (cs : Int) (φ : ℝ) :
    rotZPi (bfPos o cs φ) = bfPos o (-cs) φ := by
  ext i; fin_cases i
  · change -((cs : ℝ) * capX o) = ((-cs : Int) : ℝ) * capX o; push_cast; ring
  · change -((cs : ℝ) * capSgnPy o * capQ o * (capCz o - Real.cos φ)) =
      ((-cs : Int) : ℝ) * capSgnPy o * capQ o * (capCz o - Real.cos φ); push_cast; ring
  · rfl

end TightKnotC22b
