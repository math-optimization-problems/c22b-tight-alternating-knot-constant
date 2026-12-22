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

lemma norm_rotZPi (p : R3) : ‖rotZPi p‖ = ‖p‖ := by
  have h := norm_rotZPi_sub p 0
  have h0 : rotZPi 0 = 0 := by ext i; fin_cases i <;> simp [rotZPi]
  simpa [h0] using h

noncomputable def rotScrew (v : R3) : R3 :=
  WithLp.toLp 2 ![rotPiDX (v 0) (v 1), rotPiDY (v 0) (v 1), v 2]

lemma screwPi_eq_rotScrew_add (p : R3) :
    screwPi p = rotScrew p + WithLp.toLp 2 ![0, 0, z2Off] := by
  ext i; fin_cases i <;> simp [screwPi, rotScrew, rotPiDX, rotPiDY, capDelta]

lemma norm_rotScrew (v : R3) : ‖rotScrew v‖ = ‖v‖ := by
  have hsq : ‖rotScrew v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_R3, norm_sq_R3]
    simp only [rotScrew, rotPiDX, rotPiDY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.cos_sq_add_sin_sq capDelta
  nlinarith [norm_nonneg (rotScrew v), norm_nonneg v]

lemma inner_rotScrew (u v : R3) : inner ℝ (rotScrew u) (rotScrew v) = inner ℝ u v := by
  rw [inner_R3, inner_R3]
  simp only [rotScrew, rotPiDX, rotPiDY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (u 0 * v 0 + u 1 * v 1) * Real.cos_sq_add_sin_sq capDelta

lemma rotScrew_smul (c : ℝ) (v : R3) : rotScrew (c • v) = c • rotScrew v := by
  ext i; fin_cases i <;> simp [rotScrew, rotPiDX, rotPiDY] <;> ring

lemma rotScrew_neg (v : R3) : rotScrew (-v) = -rotScrew v := by
  ext i; fin_cases i <;> simp [rotScrew, rotPiDX, rotPiDY] <;> ring

lemma tauTop_strandPos_one (o : Bool) (n : ℕ) (u : ℝ) :
    tauTop n (strandPos o 1 u) = strandPos o 1 (paramU n - u) := by
  rw [strandPos_paramU_sub_one]; rfl

lemma tauTop_strandPos_neg (o : Bool) (n : ℕ) (u : ℝ) :
    tauTop n (strandPos o (-1) u) = strandPos o (-1) (paramU n - 2 * Real.pi - u) := by
  rw [strandPos_paramU_sub_two_pi_neg]; rfl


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

lemma hasDerivAt_screwPi {f : ℝ → R3} {v : R3} {t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (fun s => screwPi (f s)) (rotScrew v) t := by
  have h0 := (EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hf
  have h1 := (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hf
  have h2 := (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hf
  have hx : HasDerivAt (fun s => -(f s 0 * Real.cos capDelta + f s 1 * Real.sin capDelta))
      (rotPiDX (v 0) (v 1)) t := by
    unfold rotPiDX
    exact ((h0.mul_const (Real.cos capDelta)).add (h1.mul_const (Real.sin capDelta))).neg
  have hy : HasDerivAt (fun s => f s 0 * Real.sin capDelta - f s 1 * Real.cos capDelta)
      (rotPiDY (v 0) (v 1)) t :=
    (h0.mul_const (Real.sin capDelta)).sub (h1.mul_const (Real.cos capDelta))
  have hz : HasDerivAt (fun s => f s 2 + z2Off) (v 2) t := by
    simpa using h2.add_const z2Off
  exact hasDerivAt_toLp3 hx hy hz

lemma hasDerivAt_rotScrew {f : ℝ → R3} {v : R3} {t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (fun s => rotScrew (f s)) (rotScrew v) t := by
  have h0 := (EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hf
  have h1 := (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hf
  have h2 := (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hf
  have hx : HasDerivAt (fun s => -(f s 0 * Real.cos capDelta + f s 1 * Real.sin capDelta))
      (rotPiDX (v 0) (v 1)) t := by
    unfold rotPiDX
    exact ((h0.mul_const (Real.cos capDelta)).add (h1.mul_const (Real.sin capDelta))).neg
  have hy : HasDerivAt (fun s => f s 0 * Real.sin capDelta - f s 1 * Real.cos capDelta)
      (rotPiDY (v 0) (v 1)) t :=
    (h0.mul_const (Real.sin capDelta)).sub (h1.mul_const (Real.cos capDelta))
  exact hasDerivAt_toLp3 hx hy h2

lemma continuous_rotScrew : Continuous rotScrew := by
  have hpi : Continuous (fun p : R3 => ![rotPiDX (p 0) (p 1), rotPiDY (p 0) (p 1), p 2]) := by
    rw [continuous_pi_iff]; intro i; fin_cases i
    · exact (((EuclideanSpace.proj (0 : Fin 3)).continuous.mul continuous_const).add
        ((EuclideanSpace.proj (1 : Fin 3)).continuous.mul continuous_const)).neg
    · exact ((EuclideanSpace.proj (0 : Fin 3)).continuous.mul continuous_const).sub
        ((EuclideanSpace.proj (1 : Fin 3)).continuous.mul continuous_const)
    · exact (EuclideanSpace.proj (2 : Fin 3)).continuous
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp hpi

lemma sin_capΘ (o : Bool) : Real.sin (capΘ o) = capSgnPy o * capPy o := by
  rw [capΘ, Real.sin_arccos]
  have hsq : 1 - capCz o ^ 2 = (capSgnPy o * capPy o) ^ 2 := by
    have h1 := capCz_sq_add_capPy_sq o
    cases o <;> simp [capSgnPy] <;> nlinarith
  have hp : 0 ≤ capSgnPy o * capPy o := by
    cases o
    · simp [capSgnPy]; exact capPy_in_neg.le
    · simp [capSgnPy]; exact capPy_out_pos.le
  rw [hsq, Real.sqrt_sq hp]

lemma capZ_eq_mul_sin (o : Bool) : capZ o = capQ o * Real.sin (capΘ o) := by
  rw [sin_capΘ]; rfl

noncomputable def bfPos1 (o : Bool) (φ : ℝ) : R3 :=
  WithLp.toLp 2
    ![ capX o,
       capSgnPy o * capQ o * (capCz o - Real.cos φ),
       -capQ o * (Real.sin (capΘ o) - Real.sin φ) ]

noncomputable def bfPos (o : Bool) (cs : Int) (φ : ℝ) : R3 :=
  if cs = 1 then bfPos1 o φ else screwPi (bfPos1 o φ)

noncomputable def bfUnitVel1 (o : Bool) (φ : ℝ) : R3 :=
  WithLp.toLp 2 ![0, capSgnPy o * Real.sin φ, Real.cos φ]

noncomputable def bfUnitVel (o : Bool) (cs : Int) (φ : ℝ) : R3 :=
  if cs = 1 then bfUnitVel1 o φ else rotScrew (bfUnitVel1 o φ)

lemma bfPos_one (o : Bool) (φ : ℝ) : bfPos o 1 φ = bfPos1 o φ := rfl
lemma bfPos_neg (o : Bool) (φ : ℝ) : bfPos o (-1) φ = screwPi (bfPos1 o φ) := rfl
lemma bfUnitVel_one (o : Bool) (φ : ℝ) : bfUnitVel o 1 φ = bfUnitVel1 o φ := rfl
lemma bfUnitVel_neg (o : Bool) (φ : ℝ) : bfUnitVel o (-1) φ = rotScrew (bfUnitVel1 o φ) := rfl

lemma bfUnitVel_zero_eq (o : Bool) (cs : Int) :
    bfUnitVel o cs 0 = bfUnitVel true 1 0 := by
  unfold bfUnitVel bfUnitVel1
  simp only [↓reduceIte]
  split_ifs
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp [rotScrew, rotPiDX, rotPiDY]

lemma norm_bfUnitVel1 (o : Bool) (φ : ℝ) : ‖bfUnitVel1 o φ‖ = 1 := by
  have hsq : ‖bfUnitVel1 o φ‖ ^ 2 = 1 := by
    rw [norm_sq_R3]
    simp only [bfUnitVel1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsgn2 : capSgnPy o ^ 2 = 1 := by cases o <;> simp [capSgnPy]
    calc (0 : ℝ) ^ 2 + (capSgnPy o * Real.sin φ) ^ 2 + Real.cos φ ^ 2
        = capSgnPy o ^ 2 * Real.sin φ ^ 2 + Real.cos φ ^ 2 := by ring
      _ = Real.sin φ ^ 2 + Real.cos φ ^ 2 := by rw [hsgn2]; ring
      _ = 1 := Real.sin_sq_add_cos_sq φ
  nlinarith [norm_nonneg (bfUnitVel1 o φ)]

lemma norm_bfUnitVel (o : Bool) (cs : Int) (φ : ℝ) : ‖bfUnitVel o cs φ‖ = 1 := by
  unfold bfUnitVel
  split_ifs
  · exact norm_bfUnitVel1 o φ
  · rw [norm_rotScrew]; exact norm_bfUnitVel1 o φ

lemma hasDerivAt_bfPos1 (o : Bool) (φ : ℝ) :
    HasDerivAt (bfPos1 o) (capQ o • bfUnitVel1 o φ) φ := by
  have h0 : HasDerivAt (fun _ : ℝ => capX o) 0 φ := hasDerivAt_const φ _
  have h1 : HasDerivAt (fun t => capSgnPy o * capQ o * (capCz o - Real.cos t))
      (capSgnPy o * capQ o * Real.sin φ) φ := by
    have hc := (hasDerivAt_const φ (capCz o)).sub (Real.hasDerivAt_cos φ)
    convert hc.const_mul (capSgnPy o * capQ o) using 1; ring
  have h2 : HasDerivAt (fun t => -capQ o * (Real.sin (capΘ o) - Real.sin t))
      (capQ o * Real.cos φ) φ := by
    have hs := (hasDerivAt_const φ (Real.sin (capΘ o))).sub (Real.hasDerivAt_sin φ)
    convert hs.const_mul (-capQ o) using 1; ring
  unfold bfPos1
  convert hasDerivAt_toLp3 h0 h1 h2 using 1
  ext i; fin_cases i <;> simp [bfUnitVel1]; ring

lemma hasDerivAt_bfPos (o : Bool) (cs : Int) (φ : ℝ) :
    HasDerivAt (bfPos o cs) (capQ o • bfUnitVel o cs φ) φ := by
  unfold bfPos bfUnitVel
  split_ifs
  · exact hasDerivAt_bfPos1 o φ
  · simpa [rotScrew_smul] using hasDerivAt_screwPi (hasDerivAt_bfPos1 o φ)

lemma bfPos_theta (o : Bool) (cs : Int) (hcs : cs = 1 ∨ cs = -1) :
    bfPos o cs (capΘ o) = strandPos o cs 0 := by
  have h1 : bfPos1 o (capΘ o) = strandPos o 1 0 := by
    rw [strandPos_zero_one o]
    have hcos : Real.cos (capΘ o) = capCz o :=
      Real.cos_arccos (by linarith [capCz_pos o]) (by linarith [capCz_lt_one o])
    ext i; fin_cases i <;> simp [bfPos1, hcos]
  rcases hcs with rfl | rfl
  · exact h1
  · rw [bfPos_neg, h1, screwPi_strandPos_one]

lemma bfPos1_zero (o : Bool) :
    bfPos1 o 0 = WithLp.toLp 2 ![capX o, -capY o, -capZ o] := by
  ext i; fin_cases i
  · rfl
  · change capSgnPy o * capQ o * (capCz o - Real.cos 0) = -capY o
    rw [Real.cos_zero]; unfold capY; ring
  · change -capQ o * (Real.sin (capΘ o) - Real.sin 0) = -capZ o
    rw [Real.sin_zero, sub_zero, capZ_eq_mul_sin]; ring

lemma bfPos_neg_zero (o : Bool) :
    bfPos o (-1) 0 = WithLp.toLp 2 ![capX2Bot o, capY2Bot o, -capZ o + z2Off] := by
  rw [bfPos_neg, bfPos1_zero]
  ext i; fin_cases i <;> simp [screwPi, capX2Bot, capY2Bot, rotPiDX, rotPiDY, capDelta]

noncomputable def brPos (o : Bool) (s : ℝ) : R3 :=
  WithLp.toLp 2 ![capX2Bot o, capY2Bot o, -capZ o + z2Off - s]

lemma brPos_zero (o : Bool) : brPos o 0 = bfPos o (-1) 0 := by
  rw [bfPos_neg_zero]; ext i; fin_cases i <;> simp [brPos]

lemma brPos_z2Off (o : Bool) : brPos o z2Off = WithLp.toLp 2 ![capX2Bot o, capY2Bot o, -capZ o] := by
  ext i; fin_cases i <;> simp [brPos]

lemma hasDerivAt_brPos (o : Bool) (s : ℝ) :
    HasDerivAt (brPos o) (-bfUnitVel true 1 0) s := by
  have h0 : HasDerivAt (fun _ : ℝ => capX2Bot o) 0 s := hasDerivAt_const s _
  have h1 : HasDerivAt (fun _ : ℝ => capY2Bot o) 0 s := hasDerivAt_const s _
  have h2 : HasDerivAt (fun t => -capZ o + z2Off - t) (-1) s := by
    have := (hasDerivAt_const s (-capZ o + z2Off)).sub (hasDerivAt_id s)
    rwa [zero_sub] at this
  unfold brPos
  convert hasDerivAt_toLp3 h0 h1 h2 using 1
  ext i; fin_cases i <;> simp [bfUnitVel, bfUnitVel1]

lemma screwPi_brPos_eq (o : Bool) (s : ℝ) :
    brPos o s = screwPi (WithLp.toLp 2 ![capX o, -capY o, -capZ o - s]) := by
  ext i; fin_cases i <;> simp [brPos, screwPi, capX2Bot, capY2Bot, rotPiDX, rotPiDY, capDelta]; ring

noncomputable def tfPos1 (n : ℕ) (o : Bool) (φ : ℝ) : R3 :=
  tauTop n (bfPos1 o φ)

noncomputable def tfPos (n : ℕ) (o : Bool) (cs : Int) (φ : ℝ) : R3 :=
  if cs = 1 then tfPos1 n o φ else screwPi (tfPos1 n o φ)

lemma tfPos_one (n : ℕ) (o : Bool) (φ : ℝ) : tfPos n o 1 φ = tfPos1 n o φ := rfl
lemma tfPos_neg (n : ℕ) (o : Bool) (φ : ℝ) : tfPos n o (-1) φ = screwPi (tfPos1 n o φ) := rfl

lemma hasDerivAt_tfPos1 (n : ℕ) (o : Bool) (φ : ℝ) :
    HasDerivAt (tfPos1 n o) (-(capQ o) • bfUnitVel1 o φ) φ := by
  have h0 : HasDerivAt (fun _ : ℝ => capX o) 0 φ := hasDerivAt_const φ _
  have h1 : HasDerivAt (fun t => -(capSgnPy o * capQ o * (capCz o - Real.cos t)))
      (-(capSgnPy o * capQ o * Real.sin φ)) φ := by
    have hc := (hasDerivAt_const φ (capCz o)).sub (Real.hasDerivAt_cos φ)
    convert (hc.const_mul (capSgnPy o * capQ o)).neg using 1; ring
  have h2 : HasDerivAt (fun t => paramZ n - (-capQ o * (Real.sin (capΘ o) - Real.sin t)))
      (-(capQ o * Real.cos φ)) φ := by
    have hs := (hasDerivAt_const φ (Real.sin (capΘ o))).sub (Real.hasDerivAt_sin φ)
    convert (hasDerivAt_const φ (paramZ n)).sub (hs.const_mul (-capQ o)) using 1; ring
  have hfn : tfPos1 n o = fun t => WithLp.toLp 2
      ![capX o, -(capSgnPy o * capQ o * (capCz o - Real.cos t)),
        paramZ n - (-capQ o * (Real.sin (capΘ o) - Real.sin t))] := by
    ext t i; fin_cases i <;> simp [tfPos1, tauTop, bfPos1]
  rw [hfn]
  convert hasDerivAt_toLp3 h0 h1 h2 using 1
  ext i; fin_cases i <;> simp [bfUnitVel1]; ring

lemma hasDerivAt_tfPos (n : ℕ) (o : Bool) (cs : Int) (φ : ℝ) :
    HasDerivAt (tfPos n o cs) (-(capQ o) • bfUnitVel o cs φ) φ := by
  unfold tfPos bfUnitVel
  split_ifs
  · exact hasDerivAt_tfPos1 n o φ
  · simpa [rotScrew_neg, rotScrew_smul, neg_smul] using hasDerivAt_screwPi (hasDerivAt_tfPos1 n o φ)

lemma tfPos_theta (n : ℕ) (o : Bool) (cs : Int) (hcs : cs = 1 ∨ cs = -1) :
    tfPos n o cs (capΘ o) = strandPos o cs (paramU n) := by
  have h1 : tfPos1 n o (capΘ o) = strandPos o 1 (paramU n) := by
    unfold tfPos1
    have hb : bfPos1 o (capΘ o) = strandPos o 1 0 := bfPos_theta o 1 (Or.inl rfl)
    rw [hb, tauTop_strandPos_one, sub_zero]
  rcases hcs with rfl | rfl
  · exact h1
  · rw [tfPos_neg, h1, screwPi_strandPos_one]

lemma tfPos1_zero (n : ℕ) (o : Bool) :
    tfPos1 n o 0 = WithLp.toLp 2 ![capX o, capY o, paramZ n + capZ o] := by
  unfold tfPos1; rw [bfPos1_zero]
  ext i; fin_cases i <;> simp [tauTop]

lemma tfPos_neg_zero (n : ℕ) (o : Bool) :
    tfPos n o (-1) 0 = WithLp.toLp 2 ![capX2Top o, capY2Top o, paramZ n + capZ o + z2Off] := by
  rw [tfPos_neg, tfPos1_zero]
  ext i; fin_cases i <;> simp [screwPi, capX2Top, capY2Top, rotPiDX, rotPiDY, capDelta]

noncomputable def tvLen (o : Bool) (cs : Int) : ℝ :=
  if cs = 1 then capZstar - capZ o else capZstar - capZ o - z2Off

lemma tvLen_pos (o : Bool) (cs : Int) : 0 < tvLen o cs := by
  unfold tvLen
  split_ifs
  · cases o
    · linarith [capZstar_gt_thirteen, capZ_in_lt_three]
    · unfold capZstar cClear clear_num clear_den; linarith [z2Off_pos]
  · cases o
    · linarith [capZstar_gt_thirteen, capZ_in_lt_three, z2Off_lt_one]
    · unfold capZstar cClear clear_num clear_den; linarith

noncomputable def tvPos (n : ℕ) (o : Bool) (cs : Int) (s : ℝ) : R3 :=
  if cs = 1 then WithLp.toLp 2 ![capX o, capY o, paramZ n + capZ o + s]
  else WithLp.toLp 2 ![capX2Top o, capY2Top o, paramZ n + capZ o + z2Off + s]

lemma tvPos_zero (n : ℕ) (o : Bool) (cs : Int) (hcs : cs = 1 ∨ cs = -1) :
    tvPos n o cs 0 = tfPos n o cs 0 := by
  rcases hcs with rfl | rfl
  · rw [tfPos_one, tfPos1_zero]; ext i; fin_cases i <;> simp [tvPos]
  · rw [tfPos_neg_zero]; ext i; fin_cases i <;> simp [tvPos]

lemma tvPos_top (n : ℕ) (o : Bool) (cs : Int) :
    tvPos n o cs (tvLen o cs) =
      if cs = 1 then WithLp.toLp 2 ![capX o, capY o, paramZ n + capZstar]
      else WithLp.toLp 2 ![capX2Top o, capY2Top o, paramZ n + capZstar] := by
  unfold tvPos tvLen; split_ifs <;> (ext i; fin_cases i <;> simp)

lemma hasDerivAt_tvPos (n : ℕ) (o : Bool) (cs : Int) (s : ℝ) :
    HasDerivAt (tvPos n o cs) (bfUnitVel true 1 0) s := by
  unfold tvPos
  split_ifs
  · have h0 : HasDerivAt (fun _ : ℝ => capX o) 0 s := hasDerivAt_const s _
    have h1 : HasDerivAt (fun _ : ℝ => capY o) 0 s := hasDerivAt_const s _
    have h2 : HasDerivAt (fun t => paramZ n + capZ o + t) 1 s :=
      (hasDerivAt_id s).const_add (paramZ n + capZ o)
    convert hasDerivAt_toLp3 h0 h1 h2 using 1
    ext i; fin_cases i <;> simp [bfUnitVel, bfUnitVel1]
  · have h0 : HasDerivAt (fun _ : ℝ => capX2Top o) 0 s := hasDerivAt_const s _
    have h1 : HasDerivAt (fun _ : ℝ => capY2Top o) 0 s := hasDerivAt_const s _
    have h2 : HasDerivAt (fun t => paramZ n + capZ o + z2Off + t) 1 s :=
      (hasDerivAt_id s).const_add (paramZ n + capZ o + z2Off)
    convert hasDerivAt_toLp3 h0 h1 h2 using 1
    ext i; fin_cases i <;> simp [bfUnitVel, bfUnitVel1]

lemma capD_pos (o : Bool) : 0 < capD o := by
  cases o <;> linarith [capD_in_gt_two, capD_out_gt_six]

noncomputable def bsPos (o : Bool) (α : ℝ) : R3 :=
  let mx : ℝ := (capX2Bot o + capX o) / 2
  let my : ℝ := (capY2Bot o + (-capY o)) / 2
  let hx : ℝ := (capX2Bot o - capX o) / 2
  let hy : ℝ := (capY2Bot o - (-capY o)) / 2
  WithLp.toLp 2
    ![ mx + Real.cos α * hx,
       my + Real.cos α * hy,
       -capZ o - capD o * Real.sin α ]

noncomputable def bsUnitVel (o : Bool) (α : ℝ) : R3 :=
  let hx : ℝ := (capX2Bot o - capX o) / 2
  let hy : ℝ := (capY2Bot o - (-capY o)) / 2
  (1 / capD o) • WithLp.toLp 2
    ![ -Real.sin α * hx,
       -Real.sin α * hy,
       -capD o * Real.cos α ]

lemma norm_bsUnitVel (o : Bool) (α : ℝ) : ‖bsUnitVel o α‖ = 1 := by
  have hd : 0 < capD o := capD_pos o
  let hx : ℝ := (capX2Bot o - capX o) / 2
  let hy : ℝ := (capY2Bot o - (-capY o)) / 2
  have hsqD : hx ^ 2 + hy ^ 2 = capD o ^ 2 := by
    unfold capD; exact (Real.sq_sqrt (by positivity)).symm
  let w : R3 := WithLp.toLp 2 ![-Real.sin α * hx, -Real.sin α * hy, -capD o * Real.cos α]
  have hsq : ‖w‖ ^ 2 = capD o ^ 2 := by
    rw [norm_sq_R3]; simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc (-Real.sin α * hx) ^ 2 + (-Real.sin α * hy) ^ 2 + (-capD o * Real.cos α) ^ 2
        = Real.sin α ^ 2 * (hx ^ 2 + hy ^ 2) + capD o ^ 2 * Real.cos α ^ 2 := by ring
      _ = capD o ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2) := by rw [hsqD]; ring
      _ = capD o ^ 2 := by rw [Real.sin_sq_add_cos_sq]; ring
  unfold bsUnitVel
  rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hd.le)]
  have hnorm : ‖w‖ = capD o := by nlinarith [norm_nonneg w]
  change (1 / capD o) * ‖w‖ = 1
  rw [hnorm, one_div_mul_cancel hd.ne']

lemma hasDerivAt_bsPos (o : Bool) (α : ℝ) :
    HasDerivAt (bsPos o) (capD o • bsUnitVel o α) α := by
  have hd : capD o ≠ 0 := (capD_pos o).ne'
  let mx : ℝ := (capX2Bot o + capX o) / 2
  let my : ℝ := (capY2Bot o + (-capY o)) / 2
  let hx : ℝ := (capX2Bot o - capX o) / 2
  let hy : ℝ := (capY2Bot o - (-capY o)) / 2
  have h0 : HasDerivAt (fun t => mx + Real.cos t * hx) (-Real.sin α * hx) α := by
    convert (hasDerivAt_const α mx).add ((Real.hasDerivAt_cos α).mul_const hx) using 1; ring
  have h1 : HasDerivAt (fun t => my + Real.cos t * hy) (-Real.sin α * hy) α := by
    convert (hasDerivAt_const α my).add ((Real.hasDerivAt_cos α).mul_const hy) using 1; ring
  have h2 : HasDerivAt (fun t => -capZ o - capD o * Real.sin t) (-capD o * Real.cos α) α := by
    convert (hasDerivAt_const α (-capZ o)).sub ((Real.hasDerivAt_sin α).const_mul (capD o)) using 1; ring
  unfold bsPos
  convert hasDerivAt_toLp3 h0 h1 h2 using 1
  unfold bsUnitVel
  rw [← mul_smul, mul_one_div_cancel hd, one_smul]

lemma bsPos_zero (o : Bool) : bsPos o 0 = brPos o z2Off := by
  rw [brPos_z2Off]; ext i; fin_cases i <;> simp [bsPos] <;> ring

lemma bsPos_pi (o : Bool) : bsPos o Real.pi = bfPos o 1 0 := by
  rw [bfPos_one, bfPos1_zero]; ext i; fin_cases i <;> simp [bsPos] <;> ring

lemma bsUnitVel_zero (o : Bool) : bsUnitVel o 0 = -bfUnitVel true 1 0 := by
  have hd : capD o ≠ 0 := (capD_pos o).ne'
  ext i; fin_cases i <;> simp [bsUnitVel, bfUnitVel, bfUnitVel1, hd]

lemma bsUnitVel_pi (o : Bool) : bsUnitVel o Real.pi = bfUnitVel true 1 0 := by
  have hd : capD o ≠ 0 := (capD_pos o).ne'
  ext i; fin_cases i <;> simp [bsUnitVel, bfUnitVel, bfUnitVel1, hd]

lemma capNormUp_pos (second : Bool) : 0 < capNormUp second := by linarith [capNormUp_gt_seven second]

noncomputable def tsEnd0 (second : Bool) : ℝ × ℝ :=
  if second then (capX2Top true, capY2Top true) else (capX true, capY true)

noncomputable def tsEndPi (second : Bool) : ℝ × ℝ :=
  if second then (capX false, capY false) else (capX2Top false, capY2Top false)

noncomputable def tsPos (second : Bool) (n : ℕ) (α : ℝ) : R3 :=
  let a := tsEnd0 second; let b := tsEndPi second
  let mx : ℝ := (a.1 + b.1) / 2; let my : ℝ := (a.2 + b.2) / 2
  let hx : ℝ := (a.1 - b.1) / 2; let hy : ℝ := (a.2 - b.2) / 2
  WithLp.toLp 2
    ![ mx + Real.cos α * hx,
       my + Real.cos α * hy,
       paramZ n + capZstar + (capNormUp second / 2) * Real.sin α ]

noncomputable def tsUnitVel (second : Bool) (α : ℝ) : R3 :=
  let a := tsEnd0 second; let b := tsEndPi second
  let hx : ℝ := (a.1 - b.1) / 2; let hy : ℝ := (a.2 - b.2) / 2
  (2 / capNormUp second) • WithLp.toLp 2
    ![ -Real.sin α * hx, -Real.sin α * hy, (capNormUp second / 2) * Real.cos α ]

lemma tsHalf_sq (second : Bool) :
    (((tsEnd0 second).1 - (tsEndPi second).1) / 2) ^ 2 +
    (((tsEnd0 second).2 - (tsEndPi second).2) / 2) ^ 2 = (capNormUp second / 2) ^ 2 := by
  cases second
  · have h0 : (capX true - capX2Top false) ^ 2 + (capY true - capY2Top false) ^ 2 = capNormUp false ^ 2 := by
      unfold capNormUp; simp only [Bool.false_eq_true, ↓reduceIte]; exact (Real.sq_sqrt (by positivity)).symm
    dsimp [tsEnd0, tsEndPi]; linarith
  · have h0 : (capX2Top true - capX false) ^ 2 + (capY2Top true - capY false) ^ 2 = capNormUp true ^ 2 := by
      unfold capNormUp; simp only [↓reduceIte]; exact (Real.sq_sqrt (by positivity)).symm
    dsimp [tsEnd0, tsEndPi]; linarith

lemma norm_tsUnitVel (second : Bool) (α : ℝ) : ‖tsUnitVel second α‖ = 1 := by
  have hn : 0 < capNormUp second := capNormUp_pos second
  have hsqN := tsHalf_sq second
  let hx := ((tsEnd0 second).1 - (tsEndPi second).1) / 2
  let hy := ((tsEnd0 second).2 - (tsEndPi second).2) / 2
  let w : R3 := WithLp.toLp 2 ![-Real.sin α * hx, -Real.sin α * hy, (capNormUp second / 2) * Real.cos α]
  have hw2 : ‖w‖ ^ 2 = (capNormUp second / 2) ^ 2 := by
    rw [norm_sq_R3]; simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc (-Real.sin α * hx) ^ 2 + (-Real.sin α * hy) ^ 2 + ((capNormUp second / 2) * Real.cos α) ^ 2
        = Real.sin α ^ 2 * (hx ^ 2 + hy ^ 2) + (capNormUp second / 2) ^ 2 * Real.cos α ^ 2 := by ring
      _ = (capNormUp second / 2) ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2) := by dsimp [hx, hy]; rw [hsqN]; ring
      _ = (capNormUp second / 2) ^ 2 := by rw [Real.sin_sq_add_cos_sq]; ring
  have hw : ‖w‖ = capNormUp second / 2 := by nlinarith [norm_nonneg w]
  unfold tsUnitVel
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  change (2 / capNormUp second) * ‖w‖ = 1
  rw [hw]; field_simp [hn.ne']

lemma hasDerivAt_tsPos (second : Bool) (n : ℕ) (α : ℝ) :
    HasDerivAt (tsPos second n) ((capNormUp second / 2) • tsUnitVel second α) α := by
  have hn : capNormUp second ≠ 0 := (capNormUp_pos second).ne'
  let a := tsEnd0 second; let b := tsEndPi second
  let mx : ℝ := (a.1 + b.1) / 2; let my : ℝ := (a.2 + b.2) / 2
  let hx : ℝ := (a.1 - b.1) / 2; let hy : ℝ := (a.2 - b.2) / 2
  have h0 : HasDerivAt (fun t => mx + Real.cos t * hx) (-Real.sin α * hx) α := by
    convert (hasDerivAt_const α mx).add ((Real.hasDerivAt_cos α).mul_const hx) using 1; ring
  have h1 : HasDerivAt (fun t => my + Real.cos t * hy) (-Real.sin α * hy) α := by
    convert (hasDerivAt_const α my).add ((Real.hasDerivAt_cos α).mul_const hy) using 1; ring
  have h2 : HasDerivAt (fun t => paramZ n + capZstar + (capNormUp second / 2) * Real.sin t)
      ((capNormUp second / 2) * Real.cos α) α := by
    convert (hasDerivAt_const α (paramZ n + capZstar)).add
      ((Real.hasDerivAt_sin α).const_mul (capNormUp second / 2)) using 1; ring
  unfold tsPos
  convert hasDerivAt_toLp3 h0 h1 h2 using 1
  unfold tsUnitVel
  rw [← mul_smul, show capNormUp second / 2 * (2 / capNormUp second) = 1 by field_simp [hn], one_smul]

lemma tsPos_zero (second : Bool) (n : ℕ) :
    tsPos second n 0 = tvPos n true (if second then -1 else 1) (tvLen true (if second then -1 else 1)) := by
  rw [tvPos_top]
  cases second <;> (ext i; fin_cases i <;> simp [tsPos, tsEnd0, tsEndPi] <;> ring)

lemma tsPos_pi (second : Bool) (n : ℕ) :
    tsPos second n Real.pi = tvPos n false (if second then 1 else -1) (tvLen false (if second then 1 else -1)) := by
  rw [tvPos_top]
  cases second <;> (ext i; fin_cases i <;> simp [tsPos, tsEnd0, tsEndPi] <;> ring)

lemma tsUnitVel_zero (second : Bool) : tsUnitVel second 0 = bfUnitVel true 1 0 := by
  have hn : capNormUp second ≠ 0 := (capNormUp_pos second).ne'
  ext i; fin_cases i
  · simp [tsUnitVel, bfUnitVel, bfUnitVel1]
  · simp [tsUnitVel, bfUnitVel, bfUnitVel1]
  · change (2 / capNormUp second) * ((capNormUp second / 2) * Real.cos 0) = Real.cos 0
    rw [Real.cos_zero]; field_simp [hn]

lemma tsUnitVel_pi (second : Bool) : tsUnitVel second Real.pi = -bfUnitVel true 1 0 := by
  have hn : capNormUp second ≠ 0 := (capNormUp_pos second).ne'
  ext i; fin_cases i
  · simp [tsUnitVel, bfUnitVel, bfUnitVel1]
  · simp [tsUnitVel, bfUnitVel, bfUnitVel1]
  · change (2 / capNormUp second) * ((capNormUp second / 2) * Real.cos Real.pi) = -Real.cos 0
    rw [Real.cos_pi, Real.cos_zero]; field_simp [hn]

end TightKnotC22b
