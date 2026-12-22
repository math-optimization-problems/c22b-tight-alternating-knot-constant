module

public import C22b.SuperhelixDist
public import C22b.SuperhelixLenCurv


@[expose] public section

open Real

namespace TightKnotC22b


noncomputable def reflectY (p : R3) : R3 :=
  WithLp.toLp 2 ![p 0, -p 1, p 2]

lemma reflectY_apply_0 (p : R3) : reflectY p 0 = p 0 := rfl
lemma reflectY_apply_1 (p : R3) : reflectY p 1 = -p 1 := rfl
lemma reflectY_apply_2 (p : R3) : reflectY p 2 = p 2 := rfl

lemma reflectY_reflectY (p : R3) : reflectY (reflectY p) = p := by
  ext i; fin_cases i <;> simp [reflectY]

lemma reflectY_sub (p q : R3) : reflectY (p - q) = reflectY p - reflectY q := by
  ext i; fin_cases i <;> simp [reflectY, sub_eq_add_neg]; ring

lemma reflectY_add (p q : R3) : reflectY (p + q) = reflectY p + reflectY q := by
  ext i; fin_cases i <;> simp [reflectY, add_comm]

lemma reflectY_smul (c : ℝ) (p : R3) : reflectY (c • p) = c • reflectY p := by
  ext i; fin_cases i <;> simp [reflectY]

lemma norm_reflectY (p : R3) : ‖reflectY p‖ = ‖p‖ := by
  have hsq : ‖reflectY p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [norm_sq_R3, norm_sq_R3]
    simp only [reflectY_apply_0, reflectY_apply_1, reflectY_apply_2]; ring
  nlinarith [norm_nonneg (reflectY p), norm_nonneg p]

lemma norm_cross3_reflectY (u v : R3) :
    ‖cross3 (reflectY u) (reflectY v)‖ = ‖cross3 u v‖ := by
  have hsq : ‖cross3 (reflectY u) (reflectY v)‖ ^ 2 = ‖cross3 u v‖ ^ 2 := by
    rw [norm_sq_R3, norm_sq_R3]
    simp only [cross3, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      reflectY_apply_0, reflectY_apply_1, reflectY_apply_2]
    ring
  nlinarith [norm_nonneg (cross3 (reflectY u) (reflectY v)), norm_nonneg (cross3 u v)]

noncomputable def paramU (n : ℕ) : ℝ :=
  ((n * paramP : ℕ) : ℝ) * (2 * Real.pi)

noncomputable def paramZ (n : ℕ) : ℝ :=
  clam * ch * (((n * paramQ : ℕ) : ℝ) * (2 * Real.pi))

lemma paramU_mul_cinvN (n : ℕ) :
    paramU n * cinvN = (((n * paramQ : ℕ) : ℝ) * (2 * Real.pi)) := by
  unfold paramU cinvN paramP paramQ
  push_cast
  ring

lemma strandPos_add_paramU (o : Bool) (cs : Int) (n : ℕ) (u : ℝ) :
    strandPos o cs (u + paramU n) =
      strandPos o cs u + WithLp.toLp 2 ![0, 0, paramZ n] := by
  let kp : Int := ((n * paramP : ℕ) : Int)
  let kq : Int := ((n * paramQ : ℕ) : Int)
  have hU : u + paramU n = u + (kp : ℝ) * (2 * Real.pi) := by
    unfold paramU; simp [kp]
  have hT : strandPhase cs (u + paramU n) = strandPhase cs u + (kq : ℝ) * (2 * Real.pi) := by
    unfold strandPhase
    split_ifs
    · rw [add_mul, paramU_mul_cinvN]; simp [kq]
    · rw [show u + paramU n + Real.pi = (u + Real.pi) + paramU n by ring, add_mul, paramU_mul_cinvN]; simp [kq]
  ext i
  fin_cases i
  · change strandX o cs (u + paramU n) = strandX o cs u + 0
    unfold strandX; dsimp only
    rw [show strandRad o (u + paramU n) = strandRad o u by
          unfold strandRad; rw [hU, fourierCos_add_int_two_pi],
        show strandTan o (u + paramU n) = strandTan o u by
          unfold strandTan; rw [hU, fourierSin_add_int_two_pi, fourierSin_add_int_two_pi],
        hT, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    ring
  · change strandY o cs (u + paramU n) = strandY o cs u + 0
    unfold strandY; dsimp only
    rw [show strandRad o (u + paramU n) = strandRad o u by
          unfold strandRad; rw [hU, fourierCos_add_int_two_pi],
        show strandTan o (u + paramU n) = strandTan o u by
          unfold strandTan; rw [hU, fourierSin_add_int_two_pi, fourierSin_add_int_two_pi],
        hT, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    ring
  · change strandZOf o cs (u + paramU n) = strandZOf o cs u + paramZ n
    have hT1 : (u + paramU n) * cinvN = u * cinvN + (kq : ℝ) * (2 * Real.pi) := by
      rw [add_mul, paramU_mul_cinvN]; simp [kq]
    unfold strandZOf strandZ paramZ
    rw [hT1, hU, fourierSin_add_int_two_pi, fourierSin_add_int_two_pi]
    split_ifs <;> (simp [kq]; ring)

lemma strandPos_paramU_sub_one (o : Bool) (n : ℕ) (u : ℝ) :
    strandPos o 1 (paramU n - u) =
      WithLp.toLp 2 ![strandX o 1 u, -strandY o 1 u, paramZ n - strandZOf o 1 u] := by
  let kp : Int := ((n * paramP : ℕ) : Int)
  let kq : Int := ((n * paramQ : ℕ) : Int)
  have hU : paramU n - u = (-u) + (kp : ℝ) * (2 * Real.pi) := by
    unfold paramU; simp [kp]; ring
  have hT : (paramU n - u) * cinvN = -(u * cinvN) + (kq : ℝ) * (2 * Real.pi) := by
    rw [sub_mul, paramU_mul_cinvN]; simp [kq]; ring
  ext i
  fin_cases i
  · change strandX o 1 (paramU n - u) = strandX o 1 u
    unfold strandX strandPhase; simp only [↓reduceIte]
    rw [show strandRad o (paramU n - u) = strandRad o u by
          unfold strandRad; rw [hU, fourierCos_add_int_two_pi, fourierCos_neg],
        show strandTan o (paramU n - u) = -strandTan o u by
          unfold strandTan; rw [hU, fourierSin_add_int_two_pi, fourierSin_add_int_two_pi,
            fourierSin_neg, fourierSin_neg]; ring,
        hT, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_neg, Real.sin_neg]
    ring
  · change strandY o 1 (paramU n - u) = -strandY o 1 u
    unfold strandY strandPhase; simp only [↓reduceIte]
    rw [show strandRad o (paramU n - u) = strandRad o u by
          unfold strandRad; rw [hU, fourierCos_add_int_two_pi, fourierCos_neg],
        show strandTan o (paramU n - u) = -strandTan o u by
          unfold strandTan; rw [hU, fourierSin_add_int_two_pi, fourierSin_add_int_two_pi,
            fourierSin_neg, fourierSin_neg]; ring,
        hT, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_neg, Real.sin_neg]
    ring
  · change strandZOf o 1 (paramU n - u) = paramZ n - strandZOf o 1 u
    unfold strandZOf strandZ paramZ; simp only [↓reduceIte]
    rw [hT, hU, fourierSin_add_int_two_pi, fourierSin_add_int_two_pi, fourierSin_neg, fourierSin_neg]
    simp [kq]; ring

lemma strandPos_paramU_sub_two_pi_neg (o : Bool) (n : ℕ) (u : ℝ) :
    strandPos o (-1) (paramU n - 2 * Real.pi - u) =
      WithLp.toLp 2 ![strandX o (-1) u, -strandY o (-1) u, paramZ n - strandZOf o (-1) u] := by
  let kp : Int := ((n * paramP : ℕ) : Int) - 1
  let kq : Int := ((n * paramQ : ℕ) : Int)
  have hU : paramU n - 2 * Real.pi - u = (-u) + (kp : ℝ) * (2 * Real.pi) := by
    unfold paramU; simp only [kp, Int.cast_sub, Int.cast_natCast, Int.cast_one]; ring
  have hT : strandPhase (-1) (paramU n - 2 * Real.pi - u) =
      -(strandPhase (-1) u) + (kq : ℝ) * (2 * Real.pi) := by
    unfold strandPhase; simp only [show ¬((-1 : Int) = 1) by decide, ↓reduceIte]
    rw [show paramU n - 2 * Real.pi - u + Real.pi = paramU n - (u + Real.pi) by ring,
      sub_mul, paramU_mul_cinvN]; simp [kq]; ring
  ext i
  fin_cases i
  · change strandX o (-1) (paramU n - 2 * Real.pi - u) = strandX o (-1) u
    unfold strandX; dsimp only
    rw [show strandRad o (paramU n - 2 * Real.pi - u) = strandRad o u by
          unfold strandRad; rw [hU, fourierCos_add_int_two_pi, fourierCos_neg],
        show strandTan o (paramU n - 2 * Real.pi - u) = -strandTan o u by
          unfold strandTan; rw [hU, fourierSin_add_int_two_pi, fourierSin_add_int_two_pi,
            fourierSin_neg, fourierSin_neg]; ring,
        hT, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_neg, Real.sin_neg]
    ring
  · change strandY o (-1) (paramU n - 2 * Real.pi - u) = -strandY o (-1) u
    unfold strandY; dsimp only
    rw [show strandRad o (paramU n - 2 * Real.pi - u) = strandRad o u by
          unfold strandRad; rw [hU, fourierCos_add_int_two_pi, fourierCos_neg],
        show strandTan o (paramU n - 2 * Real.pi - u) = -strandTan o u by
          unfold strandTan; rw [hU, fourierSin_add_int_two_pi, fourierSin_add_int_two_pi,
            fourierSin_neg, fourierSin_neg]; ring,
        hT, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_neg, Real.sin_neg]
    ring
  · change strandZOf o (-1) (paramU n - 2 * Real.pi - u) = paramZ n - strandZOf o (-1) u
    unfold strandZOf strandZ z2Off paramZ; simp only [show ¬((-1 : Int) = 1) by decide, ↓reduceIte]
    have hmul : (paramU n - 2 * Real.pi - u) * cinvN =
        (((n * paramQ : ℕ) : ℝ) * (2 * Real.pi)) - 2 * Real.pi * cinvN - u * cinvN := by
      rw [sub_mul, sub_mul, paramU_mul_cinvN]
    rw [hmul, hU, fourierSin_add_int_two_pi, fourierSin_add_int_two_pi, fourierSin_neg, fourierSin_neg]
    ring

lemma strandVel_add_paramU (o : Bool) (cs : Int) (n : ℕ) (u : ℝ) :
    strandVel o cs (u + paramU n) = strandVel o cs u := by
  let kp : Int := ((n * paramP : ℕ) : Int)
  let kq : Int := ((n * paramQ : ℕ) : Int)
  have hU : u + paramU n = u + (kp : ℝ) * (2 * Real.pi) := by
    unfold paramU; simp [kp]
  have hT : strandPhase cs (u + paramU n) = strandPhase cs u + (kq : ℝ) * (2 * Real.pi) := by
    unfold strandPhase
    split_ifs
    · rw [add_mul, paramU_mul_cinvN]; simp [kq]
    · rw [show u + paramU n + Real.pi = (u + Real.pi) + paramU n by ring, add_mul, paramU_mul_cinvN]; simp [kq]
  ext i
  fin_cases i
  · change strandVX o cs (u + paramU n) = strandVX o cs u
    unfold strandVX; dsimp only
    rw [show strandRad o (u + paramU n) = strandRad o u by
          unfold strandRad; rw [hU, fourierCos_add_int_two_pi],
        show strandTan o (u + paramU n) = strandTan o u by
          unfold strandTan; rw [hU, fourierSin_add_int_two_pi, fourierSin_add_int_two_pi],
        show strandRad' o (u + paramU n) = strandRad' o u by
          unfold strandRad'; rw [hU, fourierCosDeriv_add_int_two_pi],
        show strandTan' o (u + paramU n) = strandTan' o u by
          unfold strandTan'; rw [hU, fourierSinDeriv_add_int_two_pi, fourierSinDeriv_add_int_two_pi],
        hT, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  · change strandVY o cs (u + paramU n) = strandVY o cs u
    unfold strandVY; dsimp only
    rw [show strandRad o (u + paramU n) = strandRad o u by
          unfold strandRad; rw [hU, fourierCos_add_int_two_pi],
        show strandTan o (u + paramU n) = strandTan o u by
          unfold strandTan; rw [hU, fourierSin_add_int_two_pi, fourierSin_add_int_two_pi],
        show strandRad' o (u + paramU n) = strandRad' o u by
          unfold strandRad'; rw [hU, fourierCosDeriv_add_int_two_pi],
        show strandTan' o (u + paramU n) = strandTan' o u by
          unfold strandTan'; rw [hU, fourierSinDeriv_add_int_two_pi, fourierSinDeriv_add_int_two_pi],
        hT, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  · change strandVZ o (u + paramU n) = strandVZ o u
    unfold strandVZ
    rw [hU, fourierSinDeriv_add_int_two_pi, fourierSinDeriv_add_int_two_pi]


noncomputable def capX (o : Bool) : ℝ := strandX o 1 0
noncomputable def capQ (o : Bool) : ℝ := if o then cQout else cQin
noncomputable def capVn (o : Bool) : ℝ := ‖strandVel o 1 0‖
noncomputable def capCz (o : Bool) : ℝ := strandVZ o 0 / capVn o
noncomputable def capPy (o : Bool) : ℝ := strandVY o 1 0 / capVn o
noncomputable def capSgnPy (o : Bool) : ℝ := if o then 1 else -1
noncomputable def capΘ (o : Bool) : ℝ := Real.arccos (capCz o)
noncomputable def capY (o : Bool) : ℝ := capSgnPy o * capQ o * (1 - capCz o)
noncomputable def capZ (o : Bool) : ℝ := capQ o * (capSgnPy o * capPy o)

noncomputable def capDelta : ℝ := Real.pi * cinvN
noncomputable def rotPiDX (x y : ℝ) : ℝ := -(x * Real.cos capDelta + y * Real.sin capDelta)
noncomputable def rotPiDY (x y : ℝ) : ℝ := x * Real.sin capDelta - y * Real.cos capDelta

noncomputable def capX2Bot (o : Bool) : ℝ := rotPiDX (capX o) (-capY o)
noncomputable def capY2Bot (o : Bool) : ℝ := rotPiDY (capX o) (-capY o)
noncomputable def capX2Top (o : Bool) : ℝ := rotPiDX (capX o) (capY o)
noncomputable def capY2Top (o : Bool) : ℝ := rotPiDY (capX o) (capY o)

noncomputable def capD (o : Bool) : ℝ :=
  Real.sqrt (((capX2Bot o - capX o) / 2) ^ 2 + ((capY2Bot o - (-capY o)) / 2) ^ 2)

noncomputable def capZstar : ℝ := capZ true + z2Off + cClear

noncomputable def capNormUp (second : Bool) : ℝ :=
  if second then
    Real.sqrt ((capX2Top true - capX false) ^ 2 + (capY2Top true - capY false) ^ 2)
  else
    Real.sqrt ((capX true - capX2Top false) ^ 2 + (capY true - capY2Top false) ^ 2)

noncomputable def capTotalLen : ℝ :=
  4 * (cQout * capΘ true + cQin * capΘ false) + 4 * capZstar -
    2 * (capZ true + capZ false) +
    Real.pi * ((capNormUp false + capNormUp true) / 2 + capD true + capD false)

lemma strandPos_zero_one (o : Bool) :
    strandPos o 1 0 = WithLp.toLp 2 ![capX o, 0, 0] := by
  have hb := strand_zero_bdy o
  ext i; fin_cases i
  · rfl
  · exact hb.1
  · exact hb.2.1

lemma capVn_pos (o : Bool) : 0 < capVn o :=
  (strand_curv_speed_rad o (Or.inl rfl) 0).1

lemma capCz_sq_add_capPy_sq (o : Bool) : capCz o ^ 2 + capPy o ^ 2 = 1 := by
  have hv : capVn o ≠ 0 := (capVn_pos o).ne'
  have hvx0 : strandVX o 1 0 = 0 := (strand_zero_bdy o).2.2
  have hsq : capVn o ^ 2 = strandVY o 1 0 ^ 2 + strandVZ o 0 ^ 2 := by
    unfold capVn
    rw [norm_sq_R3]
    simp only [strandVel, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hvx0]
    ring
  unfold capCz capPy
  field_simp [hv]
  linarith


def evCap0 (o : Bool) : StrandIv := fevalStrandFastExact o 1 ⟨0, 0⟩
def capQ_iv (o : Bool) : Iv := if o then Iv.ofRat Qout_num Qout_den else Iv.ofInt Qin_num
def capVnSq_iv (o : Bool) : Iv :=
  let s := evCap0 o
  (s.vy.sq).add (s.vz.sq)
def capVn_iv (o : Bool) : Iv :=
  if o then ⟨525280968000676, 525280968001168⟩ else ⟨118560723060017, 118560723060498⟩
def capCz_iv (o : Bool) : Iv := (evCap0 o).vz.divPos (capVn_iv o)
def capPy_iv (o : Bool) : Iv := (evCap0 o).vy.divPos (capVn_iv o)
def thoCertIv : Iv := ⟨229615144812318, 229615144820880⟩
def thiCertIv : Iv := ⟨225528599257430, 225528599267247⟩
def capθ_iv (o : Bool) : Iv := if o then thoCertIv else thiCertIv
def capY_iv (o : Bool) : Iv :=
  let d := (Iv.ofInt 1).sub (capCz_iv o)
  if o then (capQ_iv true).mul d else ((capQ_iv false).mul d).neg
def capZ_iv (o : Bool) : Iv :=
  if o then (capQ_iv true).mul (capPy_iv true) else (capQ_iv false).mul (capPy_iv false).neg
def z2Off_iv : Iv := ((lam_iv.mul h_iv).mul piIv).mul invN_iv
def capDelta_iv : Iv := piIv.mul invN_iv
def capCosDelta_iv : Iv := (fcosSinIv capDelta_iv).1
def capSinDelta_iv : Iv := (fcosSinIv capDelta_iv).2
def rotPiDX_iv (x y : Iv) : Iv := ((x.mul capCosDelta_iv).add (y.mul capSinDelta_iv)).neg
def rotPiDY_iv (x y : Iv) : Iv := (x.mul capSinDelta_iv).sub (y.mul capCosDelta_iv)
def capX2Bot_iv (o : Bool) : Iv := rotPiDX_iv (evCap0 o).px (capY_iv o).neg
def capY2Bot_iv (o : Bool) : Iv := rotPiDY_iv (evCap0 o).px (capY_iv o).neg
def capX2Top_iv (o : Bool) : Iv := rotPiDX_iv (evCap0 o).px (capY_iv o)
def capY2Top_iv (o : Bool) : Iv := rotPiDY_iv (evCap0 o).px (capY_iv o)
def capDSq_iv (o : Bool) : Iv :=
  (((capX2Bot_iv o).sub (evCap0 o).px).divNat 2).sq.add
  (((capY2Bot_iv o).sub (capY_iv o).neg).divNat 2).sq
def capD_iv (o : Bool) : Iv :=
  if o then ⟨1876723122669404, 1876723122673306⟩ else ⟨810468333442674, 810468333444327⟩
def capZstar_iv : Iv := ((capZ_iv true).add z2Off_iv).add (Iv.ofRat clear_num clear_den)
def capNormUpSq_iv (second : Bool) : Iv :=
  if second then
    ((capX2Top_iv true).sub (evCap0 false).px).sq.add ((capY2Top_iv true).sub (capY_iv false)).sq
  else
    ((evCap0 true).px.sub (capX2Top_iv false)).sq.add ((capY_iv true).sub (capY2Top_iv false)).sq
def capNormUp_iv (second : Bool) : Iv :=
  if second then ⟨2472566235816639, 2472566235820388⟩ else ⟨2245899400216081, 2245899400220380⟩
def capTotalLen_iv : Iv :=
  let t1 := (((capQ_iv true).mul (capθ_iv true)).add ((capQ_iv false).mul (capθ_iv false))).scaleInt 4
  let t2 := (capZstar_iv.scaleInt 4).sub (((capZ_iv true).add (capZ_iv false)).scaleInt 2)
  let t3 := piIv.mul ((((capNormUp_iv false).add (capNormUp_iv true)).divNat 2).add ((capD_iv true).add (capD_iv false)))
  (t1.add t2).add t3
def lin37_iv (x y : Iv) : Iv := (x.scaleInt (-12)).add (y.scaleInt 35)

private abbrev CapCoreCert : Prop :=
  (0 < (capVnSq_iv true).lo) ∧ (0 < (capVnSq_iv false).lo) ∧
  (0 < (capVn_iv true).lo) ∧ (0 < (capVn_iv false).lo) ∧
  (0 < (evCap0 true).vy.lo) ∧ ((evCap0 false).vy.hi < 0) ∧
  (0 < (capCz_iv true).lo) ∧ ((capCz_iv true).hi < SCALE) ∧
  (0 < (capCz_iv false).lo) ∧ ((capCz_iv false).hi < SCALE) ∧
  (0 < z2Off_iv.lo) ∧ (z2Off_iv.hi < SCALE)

private abbrev CapXYBoundsCert : Prop :=
  (4 * SCALE < (evCap0 true).px.lo) ∧ (2 * SCALE < (evCap0 false).px.lo) ∧
  (2 * SCALE < ((evCap0 true).px.sub (evCap0 false).px).lo) ∧
  (4 * SCALE < (capY_iv true).lo) ∧ ((capY_iv true).hi < 5 * SCALE) ∧
  (-SCALE < (capY_iv false).lo) ∧ ((capY_iv false).hi < 0) ∧
  (0 < capCosDelta_iv.lo) ∧ (0 < capSinDelta_iv.lo) ∧
  ((capX2Bot_iv true).hi < -3 * SCALE) ∧ ((capX2Bot_iv false).hi < -2 * SCALE) ∧
  (80 * SCALE < (lin37_iv (evCap0 true).px (capY_iv true)).lo) ∧
  (80 * SCALE < (lin37_iv (capX2Top_iv false) (capY2Top_iv false)).lo) ∧
  ((lin37_iv (evCap0 false).px (capY_iv false)).hi < -62 * SCALE) ∧
  ((lin37_iv (capX2Top_iv true) (capY2Top_iv true)).hi < -62 * SCALE)

private abbrev CapZDLenCert : Prop :=
  (6 * SCALE < (capD_iv true).lo) ∧ (2 * SCALE < (capD_iv false).lo) ∧
  ((capD_iv false).hi < 3 * SCALE) ∧ (10 * SCALE < (capZ_iv true).lo) ∧
  (2 * SCALE < (capZ_iv false).lo) ∧ ((capZ_iv false).hi < 3 * SCALE) ∧
  (2 * SCALE < ((capZ_iv true).sub (capZ_iv false) |>.sub (capD_iv false) |>.sub z2Off_iv).lo) ∧
  (7 * SCALE < (capNormUp_iv false).lo) ∧ (8 * SCALE < (capNormUp_iv true).lo) ∧
  (13 * SCALE < capZstar_iv.lo) ∧ (capZstar_iv.hi < 15 * SCALE) ∧
  (capTotalLen_iv.hi ≤ 145 * SCALE) ∧
  (215 * SCALE < (capZ_iv false).lo * 100) ∧
  (109 * SCALE < (capZ_iv true).lo * 10)

private lemma cap_core_cert : CapCoreCert := by decide +kernel
private lemma cap_theta_cert_o :
    (0 ≤ thoCertIv.lo) ∧ (thoCertIv.lo ≤ thoCertIv.hi) ∧ (thoCertIv.hi ≤ piIv.lo) ∧
    ((capCz_iv true).hi ≤ (fcosSinIv ⟨thoCertIv.lo, thoCertIv.lo⟩).1.lo) ∧
    ((fcosSinIv ⟨thoCertIv.hi, thoCertIv.hi⟩).1.hi ≤ (capCz_iv true).lo) := by decide +kernel
private lemma cap_theta_cert_i :
    (0 ≤ thiCertIv.lo) ∧ (thiCertIv.lo ≤ thiCertIv.hi) ∧ (thiCertIv.hi ≤ piIv.lo) ∧
    ((capCz_iv false).hi ≤ (fcosSinIv ⟨thiCertIv.lo, thiCertIv.lo⟩).1.lo) ∧
    ((fcosSinIv ⟨thiCertIv.hi, thiCertIv.hi⟩).1.hi ≤ (capCz_iv false).lo) := by decide +kernel
private lemma cap_xy_cert : CapXYBoundsCert := by decide +kernel
private lemma cap_zdlen_cert : CapZDLenCert := by decide +kernel
private lemma cap_sqrt_vno :
    ((capVn_iv true).lo * (capVn_iv true).lo ≤ (capVnSq_iv true).lo * SCALE) ∧
    ((capVnSq_iv true).hi * SCALE ≤ (capVn_iv true).hi * (capVn_iv true).hi) := by decide +kernel
private lemma cap_sqrt_vni :
    ((capVn_iv false).lo * (capVn_iv false).lo ≤ (capVnSq_iv false).lo * SCALE) ∧
    ((capVnSq_iv false).hi * SCALE ≤ (capVn_iv false).hi * (capVn_iv false).hi) := by decide +kernel
private lemma cap_sqrt_do :
    ((capD_iv true).lo * (capD_iv true).lo ≤ (capDSq_iv true).lo * SCALE) ∧
    ((capDSq_iv true).hi * SCALE ≤ (capD_iv true).hi * (capD_iv true).hi) := by decide +kernel
private lemma cap_sqrt_di :
    ((capD_iv false).lo * (capD_iv false).lo ≤ (capDSq_iv false).lo * SCALE) ∧
    ((capDSq_iv false).hi * SCALE ≤ (capD_iv false).hi * (capD_iv false).hi) := by decide +kernel
private lemma cap_sqrt_nu0 :
    ((capNormUp_iv false).lo * (capNormUp_iv false).lo ≤ (capNormUpSq_iv false).lo * SCALE) ∧
    ((capNormUpSq_iv false).hi * SCALE ≤ (capNormUp_iv false).hi * (capNormUp_iv false).hi) := by decide +kernel
private lemma cap_sqrt_nu1 :
    ((capNormUp_iv true).lo * (capNormUp_iv true).lo ≤ (capNormUpSq_iv true).lo * SCALE) ∧
    ((capNormUpSq_iv true).hi * SCALE ≤ (capNormUp_iv true).hi * (capNormUp_iv true).hi) := by decide +kernel

lemma mem_evCap0 (o : Bool) : (evCap0 o).Mem 0 o 1 :=
  mem_fevalStrandFastExact o 1 (by unfold Iv.Mem; simp : (⟨0, 0⟩ : Iv).Mem 0)

lemma mem_capX (o : Bool) : (evCap0 o).px.Mem (capX o) :=
  (mem_evCap0 o).1

lemma mem_capQ (o : Bool) : (capQ_iv o).Mem (capQ o) := by
  cases o
  · exact Iv.mem_ofInt Qin_num
  · exact Iv.mem_ofRat Qout_num (by decide)

lemma mem_capVn (o : Bool) : (capVn_iv o).Mem (capVn o) := by
  have hs := mem_evCap0 o
  have hvx0 : strandVX o 1 0 = 0 := (strand_zero_bdy o).2.2
  have hvn_eq : capVn o = Real.sqrt (strandVY o 1 0 ^ 2 + strandVZ o 0 ^ 2) := by
    unfold capVn
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_R3]
    simp [strandVel, hvx0, sq]
  have hsq : (capVnSq_iv o).Mem (strandVY o 1 0 ^ 2 + strandVZ o 0 ^ 2) := by
    simpa only [capVnSq_iv, sq] using Iv.mem_add (Iv.mem_sq hs.2.2.2.2.1) (Iv.mem_sq hs.2.2.2.2.2.1)
  rw [hvn_eq]
  cases o
  · exact Iv.mem_sqrt_cert hsq (by decide) (by decide) cap_sqrt_vni.1 cap_sqrt_vni.2
  · exact Iv.mem_sqrt_cert hsq (by decide) (by decide) cap_sqrt_vno.1 cap_sqrt_vno.2

lemma mem_capCz (o : Bool) : (capCz_iv o).Mem (capCz o) := by
  have hs := mem_evCap0 o
  have hpos : 0 < (capVn_iv o).lo := by cases o <;> [exact cap_core_cert.2.2.2.1; exact cap_core_cert.2.2.1]
  exact Iv.mem_divPos hs.2.2.2.2.2.1 (mem_capVn o) hpos

lemma mem_capPy (o : Bool) : (capPy_iv o).Mem (capPy o) := by
  have hs := mem_evCap0 o
  have hpos : 0 < (capVn_iv o).lo := by cases o <;> [exact cap_core_cert.2.2.2.1; exact cap_core_cert.2.2.1]
  exact Iv.mem_divPos hs.2.2.2.2.1 (mem_capVn o) hpos

lemma mem_capθ (o : Bool) : (capθ_iv o).Mem (capΘ o) := by
  cases o
  · have hc := cap_theta_cert_i
    rw [fcosSinIv_eq, fcosSinIv_eq] at hc
    exact Iv.mem_arccos_cert (mem_capCz false) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
  · have hc := cap_theta_cert_o
    rw [fcosSinIv_eq, fcosSinIv_eq] at hc
    exact Iv.mem_arccos_cert (mem_capCz true) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2

lemma mem_capY (o : Bool) : (capY_iv o).Mem (capY o) := by
  have hd := Iv.mem_sub (Iv.mem_ofInt 1) (mem_capCz o)
  cases o
  · simpa [capY_iv, capY, capSgnPy] using Iv.mem_neg (Iv.mem_mul (mem_capQ false) hd)
  · simpa [capY_iv, capY, capSgnPy] using Iv.mem_mul (mem_capQ true) hd

lemma mem_capZ (o : Bool) : (capZ_iv o).Mem (capZ o) := by
  cases o
  · simpa [capZ_iv, capZ, capSgnPy] using Iv.mem_mul (mem_capQ false) (Iv.mem_neg (mem_capPy false))
  · simpa [capZ_iv, capZ, capSgnPy] using Iv.mem_mul (mem_capQ true) (mem_capPy true)

lemma mem_z2Off : z2Off_iv.Mem z2Off := by
  unfold z2Off_iv z2Off
  exact Iv.mem_mul (Iv.mem_mul (Iv.mem_mul mem_lam_iv mem_h_iv) mem_piIv) mem_invN_iv

lemma mem_capDelta : capDelta_iv.Mem capDelta :=
  Iv.mem_mul mem_piIv mem_invN_iv

lemma mem_capCosSinDelta :
    capCosDelta_iv.Mem (Real.cos capDelta) ∧ capSinDelta_iv.Mem (Real.sin capDelta) := by
  unfold capCosDelta_iv capSinDelta_iv
  rw [fcosSinIv_eq]
  exact mem_cosSinIv mem_capDelta

lemma mem_rotPiDX {x y : ℝ} {X Y : Iv} (hx : X.Mem x) (hy : Y.Mem y) :
    (rotPiDX_iv X Y).Mem (rotPiDX x y) := by
  unfold rotPiDX_iv rotPiDX
  exact Iv.mem_neg (Iv.mem_add (Iv.mem_mul hx mem_capCosSinDelta.1) (Iv.mem_mul hy mem_capCosSinDelta.2))

lemma mem_rotPiDY {x y : ℝ} {X Y : Iv} (hx : X.Mem x) (hy : Y.Mem y) :
    (rotPiDY_iv X Y).Mem (rotPiDY x y) := by
  unfold rotPiDY_iv rotPiDY
  exact Iv.mem_sub (Iv.mem_mul hx mem_capCosSinDelta.2) (Iv.mem_mul hy mem_capCosSinDelta.1)

lemma mem_capX2Bot (o : Bool) : (capX2Bot_iv o).Mem (capX2Bot o) :=
  mem_rotPiDX (mem_capX o) (Iv.mem_neg (mem_capY o))

lemma mem_capY2Bot (o : Bool) : (capY2Bot_iv o).Mem (capY2Bot o) :=
  mem_rotPiDY (mem_capX o) (Iv.mem_neg (mem_capY o))

lemma mem_capX2Top (o : Bool) : (capX2Top_iv o).Mem (capX2Top o) :=
  mem_rotPiDX (mem_capX o) (mem_capY o)

lemma mem_capY2Top (o : Bool) : (capY2Top_iv o).Mem (capY2Top o) :=
  mem_rotPiDY (mem_capX o) (mem_capY o)

lemma mem_capD (o : Bool) : (capD_iv o).Mem (capD o) := by
  have hx := Iv.mem_divNat (Iv.mem_sub (mem_capX2Bot o) (mem_capX o)) (by decide : 0 < 2)
  have hy := Iv.mem_divNat (Iv.mem_sub (mem_capY2Bot o) (Iv.mem_neg (mem_capY o))) (by decide : 0 < 2)
  have hsq : (capDSq_iv o).Mem (((capX2Bot o - capX o) / 2) ^ 2 + ((capY2Bot o - -capY o) / 2) ^ 2) := by
    simpa only [capDSq_iv, sq, Nat.cast_ofNat] using Iv.mem_add (Iv.mem_sq hx) (Iv.mem_sq hy)
  cases o
  · exact Iv.mem_sqrt_cert hsq (by decide) (by decide) cap_sqrt_di.1 cap_sqrt_di.2
  · exact Iv.mem_sqrt_cert hsq (by decide) (by decide) cap_sqrt_do.1 cap_sqrt_do.2

lemma mem_capZstar : capZstar_iv.Mem capZstar := by
  have hcl : (Iv.ofRat clear_num clear_den).Mem cClear := Iv.mem_ofRat clear_num (by decide)
  exact Iv.mem_add (Iv.mem_add (mem_capZ true) mem_z2Off) hcl

lemma mem_capNormUp (second : Bool) : (capNormUp_iv second).Mem (capNormUp second) := by
  cases second
  · have hx := Iv.mem_sub (mem_capX true) (mem_capX2Top false)
    have hy := Iv.mem_sub (mem_capY true) (mem_capY2Top false)
    have hsq : (capNormUpSq_iv false).Mem ((capX true - capX2Top false) ^ 2 + (capY true - capY2Top false) ^ 2) := by
      simpa only [capNormUpSq_iv, Bool.false_eq_true, ↓reduceIte, sq] using Iv.mem_add (Iv.mem_sq hx) (Iv.mem_sq hy)
    exact Iv.mem_sqrt_cert hsq (by decide) (by decide) cap_sqrt_nu0.1 cap_sqrt_nu0.2
  · have hx := Iv.mem_sub (mem_capX2Top true) (mem_capX false)
    have hy := Iv.mem_sub (mem_capY2Top true) (mem_capY false)
    have hsq : (capNormUpSq_iv true).Mem ((capX2Top true - capX false) ^ 2 + (capY2Top true - capY false) ^ 2) := by
      simpa only [capNormUpSq_iv, ↓reduceIte, sq] using Iv.mem_add (Iv.mem_sq hx) (Iv.mem_sq hy)
    exact Iv.mem_sqrt_cert hsq (by decide) (by decide) cap_sqrt_nu1.1 cap_sqrt_nu1.2

lemma mem_capTotalLen : capTotalLen_iv.Mem capTotalLen := by
  have ht1 : ((((capQ_iv true).mul (capθ_iv true)).add
      ((capQ_iv false).mul (capθ_iv false))).scaleInt 4).Mem
      (4 * (cQout * capΘ true + cQin * capΘ false)) := by
    simpa [capQ] using Iv.mem_scaleInt 4 (Iv.mem_add
      (Iv.mem_mul (mem_capQ true) (mem_capθ true))
      (Iv.mem_mul (mem_capQ false) (mem_capθ false)))
  have ht2 : ((capZstar_iv.scaleInt 4).sub (((capZ_iv true).add (capZ_iv false)).scaleInt 2)).Mem
      (4 * capZstar - 2 * (capZ true + capZ false)) := by
    simpa using Iv.mem_sub (Iv.mem_scaleInt 4 mem_capZstar)
      (Iv.mem_scaleInt 2 (Iv.mem_add (mem_capZ true) (mem_capZ false)))
  have hnu : (((capNormUp_iv false).add (capNormUp_iv true)).divNat 2).Mem
      ((capNormUp false + capNormUp true) / 2) := by
    simpa [Nat.cast_ofNat] using Iv.mem_divNat (Iv.mem_add (mem_capNormUp false) (mem_capNormUp true)) (by decide : 0 < 2)
  have ht3 : (piIv.mul ((((capNormUp_iv false).add (capNormUp_iv true)).divNat 2).add
      ((capD_iv true).add (capD_iv false)))).Mem
      (Real.pi * ((capNormUp false + capNormUp true) / 2 + capD true + capD false)) := by
    simpa only [add_assoc] using Iv.mem_mul mem_piIv (Iv.mem_add hnu (Iv.mem_add (mem_capD true) (mem_capD false)))
  have hall := Iv.mem_add (Iv.mem_add ht1 ht2) ht3
  have heq : 4 * (cQout * capΘ true + cQin * capΘ false) +
      (4 * capZstar - 2 * (capZ true + capZ false)) +
      Real.pi * ((capNormUp false + capNormUp true) / 2 + capD true + capD false) = capTotalLen := by
    unfold capTotalLen; ring
  rw [← heq]; exact hall

private lemma real_gt_int_of_iv_lo {x : ℝ} {I : Iv} (hmem : I.Mem x) {k : Int}
    (hlo : k * SCALE < I.lo) : (k : ℝ) < x := by
  have hS : 0 < scaleR := scaleR_pos
  have h1 : (k : ℝ) * scaleR < (I.lo : ℝ) := by unfold scaleR; exact_mod_cast hlo
  have h2 : (k : ℝ) < (I.lo : ℝ) / scaleR := (lt_div_iff₀ hS).mpr h1
  exact h2.trans_le hmem.1

private lemma real_lt_int_of_iv_hi {x : ℝ} {I : Iv} (hmem : I.Mem x) {k : Int}
    (hhi : I.hi < k * SCALE) : x < (k : ℝ) := by
  have hS : 0 < scaleR := scaleR_pos
  have h1 : (I.hi : ℝ) < (k : ℝ) * scaleR := by unfold scaleR; exact_mod_cast hhi
  have h2 : (I.hi : ℝ) / scaleR < (k : ℝ) := (div_lt_iff₀ hS).mpr h1
  exact hmem.2.trans_lt h2

lemma capQ_pos (o : Bool) : 0 < capQ o := by
  cases o <;> norm_num [capQ, cQin, cQout, Qin_num, Qout_num, Qout_den]

lemma z2Off_pos : 0 < z2Off :=
  (div_pos (by exact_mod_cast cap_core_cert.2.2.2.2.2.2.2.2.2.2.1) scaleR_pos).trans_le mem_z2Off.1

lemma z2Off_lt_one : z2Off < 1 := by
  simpa using real_lt_int_of_iv_hi mem_z2Off (k := 1) (by simpa using cap_core_cert.2.2.2.2.2.2.2.2.2.2.2)

lemma capCz_pos (o : Bool) : 0 < capCz o := by
  have hlo : 0 < (capCz_iv o).lo := by
    cases o <;> [exact cap_core_cert.2.2.2.2.2.2.2.2.1; exact cap_core_cert.2.2.2.2.2.2.1]
  exact (div_pos (by exact_mod_cast hlo) scaleR_pos).trans_le (mem_capCz o).1

lemma capCz_lt_one (o : Bool) : capCz o < 1 := by
  have hhi : (capCz_iv o).hi < 1 * SCALE := by
    cases o <;> [simpa using cap_core_cert.2.2.2.2.2.2.2.2.2.1; simpa using cap_core_cert.2.2.2.2.2.2.2.1]
  simpa using real_lt_int_of_iv_hi (mem_capCz o) hhi

lemma capΘ_pos (o : Bool) : 0 < capΘ o := by
  unfold capΘ; rw [Real.arccos_pos]; exact capCz_lt_one o

lemma capΘ_lt_pi_half (o : Bool) : capΘ o < Real.pi / 2 := by
  unfold capΘ; rw [Real.arccos_lt_pi_div_two]; exact capCz_pos o

lemma capPy_out_pos : 0 < capPy true := by
  have hvy : 0 < strandVY true 1 0 :=
    (div_pos (by exact_mod_cast cap_core_cert.2.2.2.2.1) scaleR_pos).trans_le (mem_evCap0 true).2.2.2.2.1.1
  exact div_pos hvy (capVn_pos true)

lemma capPy_in_neg : capPy false < 0 := by
  have hvy : strandVY false 1 0 < 0 :=
    (mem_evCap0 false).2.2.2.2.1.2.trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast cap_core_cert.2.2.2.2.2.1) scaleR_pos)
  exact div_neg_of_neg_of_pos hvy (capVn_pos false)

lemma capX_out_gt_four : 4 < capX true := by
  simpa using real_gt_int_of_iv_lo (mem_capX true) cap_xy_cert.1

lemma capX_in_gt_two : 2 < capX false := by
  simpa using real_gt_int_of_iv_lo (mem_capX false) cap_xy_cert.2.1

lemma capX_sep_gt_two : 2 < capX true - capX false := by
  simpa using real_gt_int_of_iv_lo (Iv.mem_sub (mem_capX true) (mem_capX false)) cap_xy_cert.2.2.1

lemma capY_out_gt_four : 4 < capY true := by
  simpa using real_gt_int_of_iv_lo (mem_capY true) cap_xy_cert.2.2.2.1

lemma capY_out_lt_five : capY true < 5 := by
  simpa using real_lt_int_of_iv_hi (mem_capY true) cap_xy_cert.2.2.2.2.1

lemma capY_in_gt_neg_one : -1 < capY false := by
  simpa using real_gt_int_of_iv_lo (mem_capY false) (k := -1) (by simpa using cap_xy_cert.2.2.2.2.2.1)

lemma capY_in_neg : capY false < 0 :=
  (mem_capY false).2.trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast cap_xy_cert.2.2.2.2.2.2.1) scaleR_pos)

lemma cos_capDelta_pos : 0 < Real.cos capDelta :=
  (div_pos (by exact_mod_cast cap_xy_cert.2.2.2.2.2.2.2.1) scaleR_pos).trans_le mem_capCosSinDelta.1.1

lemma sin_capDelta_pos : 0 < Real.sin capDelta :=
  (div_pos (by exact_mod_cast cap_xy_cert.2.2.2.2.2.2.2.2.1) scaleR_pos).trans_le mem_capCosSinDelta.2.1

lemma capX2Bot_out_lt_neg_three : capX2Bot true < -3 := by
  simpa using real_lt_int_of_iv_hi (mem_capX2Bot true) cap_xy_cert.2.2.2.2.2.2.2.2.2.1

lemma capX2Bot_in_lt_neg_two : capX2Bot false < -2 := by
  simpa using real_lt_int_of_iv_hi (mem_capX2Bot false) cap_xy_cert.2.2.2.2.2.2.2.2.2.2.1

lemma lin37_out1_gt : (80 : ℝ) < -12 * capX true + 35 * capY true := by
  have hm : (lin37_iv (evCap0 true).px (capY_iv true)).Mem (-12 * capX true + 35 * capY true) := by
    simpa [lin37_iv] using Iv.mem_add (Iv.mem_scaleInt (-12) (mem_capX true)) (Iv.mem_scaleInt 35 (mem_capY true))
  simpa using real_gt_int_of_iv_lo hm cap_xy_cert.2.2.2.2.2.2.2.2.2.2.2.1

lemma lin37_in2_gt : (80 : ℝ) < -12 * capX2Top false + 35 * capY2Top false := by
  have hm : (lin37_iv (capX2Top_iv false) (capY2Top_iv false)).Mem (-12 * capX2Top false + 35 * capY2Top false) := by
    simpa [lin37_iv] using Iv.mem_add (Iv.mem_scaleInt (-12) (mem_capX2Top false)) (Iv.mem_scaleInt 35 (mem_capY2Top false))
  simpa using real_gt_int_of_iv_lo hm cap_xy_cert.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma lin37_in1_lt : -12 * capX false + 35 * capY false < (-62 : ℝ) := by
  have hm : (lin37_iv (evCap0 false).px (capY_iv false)).Mem (-12 * capX false + 35 * capY false) := by
    simpa [lin37_iv] using Iv.mem_add (Iv.mem_scaleInt (-12) (mem_capX false)) (Iv.mem_scaleInt 35 (mem_capY false))
  simpa using real_lt_int_of_iv_hi hm cap_xy_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma lin37_out2_lt : -12 * capX2Top true + 35 * capY2Top true < (-62 : ℝ) := by
  have hm : (lin37_iv (capX2Top_iv true) (capY2Top_iv true)).Mem (-12 * capX2Top true + 35 * capY2Top true) := by
    simpa [lin37_iv] using Iv.mem_add (Iv.mem_scaleInt (-12) (mem_capX2Top true)) (Iv.mem_scaleInt 35 (mem_capY2Top true))
  simpa using real_lt_int_of_iv_hi hm cap_xy_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2

lemma capD_out_gt_six : 6 < capD true := by
  simpa using real_gt_int_of_iv_lo (mem_capD true) cap_zdlen_cert.1

lemma capD_in_gt_two : 2 < capD false := by
  simpa using real_gt_int_of_iv_lo (mem_capD false) cap_zdlen_cert.2.1

lemma capD_in_lt_three : capD false < 3 := by
  simpa using real_lt_int_of_iv_hi (mem_capD false) cap_zdlen_cert.2.2.1

lemma capZ_out_gt_ten : 10 < capZ true := by
  simpa using real_gt_int_of_iv_lo (mem_capZ true) cap_zdlen_cert.2.2.2.1

lemma capZ_in_gt_two : 2 < capZ false := by
  simpa using real_gt_int_of_iv_lo (mem_capZ false) cap_zdlen_cert.2.2.2.2.1

lemma capZ_in_lt_three : capZ false < 3 := by
  simpa using real_lt_int_of_iv_hi (mem_capZ false) cap_zdlen_cert.2.2.2.2.2.1

lemma capVertSep_gt_two : 2 < capZ true - capZ false - capD false - z2Off := by
  have hm := Iv.mem_sub (Iv.mem_sub (Iv.mem_sub (mem_capZ true) (mem_capZ false)) (mem_capD false)) mem_z2Off
  simpa using real_gt_int_of_iv_lo hm cap_zdlen_cert.2.2.2.2.2.2.1

lemma capNormUp_gt_seven (second : Bool) : 7 < capNormUp second := by
  cases second
  · simpa using real_gt_int_of_iv_lo (mem_capNormUp false) cap_zdlen_cert.2.2.2.2.2.2.2.1
  · have h8 : (8 : ℝ) < capNormUp true := by
      simpa using real_gt_int_of_iv_lo (mem_capNormUp true) cap_zdlen_cert.2.2.2.2.2.2.2.2.1
    linarith

lemma capZstar_gt_thirteen : 13 < capZstar := by
  simpa using real_gt_int_of_iv_lo mem_capZstar cap_zdlen_cert.2.2.2.2.2.2.2.2.2.1

lemma capZstar_lt_fifteen : capZstar < 15 := by
  simpa using real_lt_int_of_iv_hi mem_capZstar cap_zdlen_cert.2.2.2.2.2.2.2.2.2.2.1

lemma capTotalLen_le : capTotalLen ≤ c22bCapOverhead := by
  have h1 : (capTotalLen_iv.hi : ℝ) ≤ 145 * scaleR := by
    unfold scaleR; exact_mod_cast cap_zdlen_cert.2.2.2.2.2.2.2.2.2.2.2.1
  have h2 : (capTotalLen_iv.hi : ℝ) / scaleR ≤ 145 := (div_le_iff₀ scaleR_pos).mpr h1
  exact mem_capTotalLen.2.trans (by simpa [c22bCapOverhead] using h2)

lemma capZ_in_gt_215 : (215 : ℝ) / 100 < capZ false := by
  have h1 : (215 : ℝ) * scaleR < ((capZ_iv false).lo : ℝ) * 100 := by
    unfold scaleR; exact_mod_cast cap_zdlen_cert.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2 : (215 : ℝ) / 100 < ((capZ_iv false).lo : ℝ) / scaleR := by
    rw [div_lt_div_iff₀ (by norm_num) scaleR_pos]; linarith
  exact h2.trans_le (mem_capZ false).1

lemma capZ_out_gt_109 : (109 : ℝ) / 10 < capZ true := by
  have h1 : (109 : ℝ) * scaleR < ((capZ_iv true).lo : ℝ) * 10 := by
    unfold scaleR; exact_mod_cast cap_zdlen_cert.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h2 : (109 : ℝ) / 10 < ((capZ_iv true).lo : ℝ) / scaleR := by
    rw [div_lt_div_iff₀ (by norm_num) scaleR_pos]; linarith
  exact h2.trans_le (mem_capZ true).1

end TightKnotC22b
