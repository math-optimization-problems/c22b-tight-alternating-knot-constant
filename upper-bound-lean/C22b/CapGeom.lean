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
  have hT : (u + paramU n) * cinvN = u * cinvN + (kq : ℝ) * (2 * Real.pi) := by
    rw [add_mul, paramU_mul_cinvN]; simp [kq]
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
  · change strandZ o (u + paramU n) = strandZ o u + paramZ n
    unfold strandZ paramZ
    rw [hT, hU, fourierSin_add_int_two_pi, fourierSin_add_int_two_pi]
    simp [kq]; ring

lemma strandPos_paramU_sub (o : Bool) (cs : Int) (n : ℕ) (u : ℝ) :
    strandPos o cs (paramU n - u) =
      WithLp.toLp 2 ![strandX o cs u, -strandY o cs u, paramZ n - strandZ o u] := by
  let kp : Int := ((n * paramP : ℕ) : Int)
  let kq : Int := ((n * paramQ : ℕ) : Int)
  have hU : paramU n - u = (-u) + (kp : ℝ) * (2 * Real.pi) := by
    unfold paramU; simp [kp]; ring
  have hT : (paramU n - u) * cinvN = -(u * cinvN) + (kq : ℝ) * (2 * Real.pi) := by
    rw [sub_mul, paramU_mul_cinvN]; simp [kq]; ring
  ext i
  fin_cases i
  · change strandX o cs (paramU n - u) = strandX o cs u
    unfold strandX; dsimp only
    rw [show strandRad o (paramU n - u) = strandRad o u by
          unfold strandRad; rw [hU, fourierCos_add_int_two_pi, fourierCos_neg],
        show strandTan o (paramU n - u) = -strandTan o u by
          unfold strandTan; rw [hU, fourierSin_add_int_two_pi, fourierSin_add_int_two_pi,
            fourierSin_neg, fourierSin_neg]; ring,
        hT, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_neg, Real.sin_neg]
    ring
  · change strandY o cs (paramU n - u) = -strandY o cs u
    unfold strandY; dsimp only
    rw [show strandRad o (paramU n - u) = strandRad o u by
          unfold strandRad; rw [hU, fourierCos_add_int_two_pi, fourierCos_neg],
        show strandTan o (u) = strandTan o u from rfl,
        show strandTan o (paramU n - u) = -strandTan o u by
          unfold strandTan; rw [hU, fourierSin_add_int_two_pi, fourierSin_add_int_two_pi,
            fourierSin_neg, fourierSin_neg]; ring,
        hT, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_neg, Real.sin_neg]
    ring
  · change strandZ o (paramU n - u) = paramZ n - strandZ o u
    unfold strandZ paramZ
    rw [hT, hU, fourierSin_add_int_two_pi, fourierSin_add_int_two_pi,
        fourierSin_neg, fourierSin_neg]
    simp [kq]; ring

lemma strandVel_add_paramU (o : Bool) (cs : Int) (n : ℕ) (u : ℝ) :
    strandVel o cs (u + paramU n) = strandVel o cs u := by
  let kp : Int := ((n * paramP : ℕ) : Int)
  let kq : Int := ((n * paramQ : ℕ) : Int)
  have hU : u + paramU n = u + (kp : ℝ) * (2 * Real.pi) := by
    unfold paramU; simp [kp]
  have hT : (u + paramU n) * cinvN = u * cinvN + (kq : ℝ) * (2 * Real.pi) := by
    rw [add_mul, paramU_mul_cinvN]; simp [kq]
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
noncomputable def capSgnPy (o : Bool) : ℝ := if o then -1 else 1
noncomputable def capΘ (o : Bool) : ℝ := Real.arccos (capCz o)
noncomputable def capY (o : Bool) : ℝ := capSgnPy o * capQ o * (1 - capCz o)
noncomputable def capZ (o : Bool) : ℝ := capQ o * (capSgnPy o * capPy o)
noncomputable def capD (o : Bool) : ℝ := Real.sqrt (capX o ^ 2 + capY o ^ 2)
noncomputable def capZstar : ℝ := capZ true + cClear
noncomputable def capNormUp : ℝ :=
  Real.sqrt ((capX false + capX true) ^ 2 + (capY true + capY false) ^ 2)
noncomputable def capPlaneDist : ℝ :=
  2 * (capX false * (-capY true) + capX true * capY false) / capNormUp
noncomputable def capTotalLen : ℝ :=
  4 * (cQout * capΘ true + cQin * capΘ false) + 4 * capZstar -
    2 * (capZ true + capZ false) + Real.pi * (capNormUp + capD true + capD false)

lemma strandPos_zero_eq (o : Bool) (cs : Int) (_hcs : cs = 1 ∨ cs = -1) :
    strandPos o cs 0 = WithLp.toLp 2 ![(cs : ℝ) * capX o, 0, 0] := by
  have hb := strand_zero_bdy o cs
  ext i; fin_cases i
  · change strandX o cs 0 = (cs : ℝ) * strandX o 1 0
    unfold strandX; push_cast; ring
  · exact hb.1
  · exact hb.2.1

lemma capVn_pos (o : Bool) : 0 < capVn o :=
  (strand_curv_speed_rad o (Or.inl rfl) 0).1

lemma capCz_sq_add_capPy_sq (o : Bool) : capCz o ^ 2 + capPy o ^ 2 = 1 := by
  have hv : capVn o ≠ 0 := (capVn_pos o).ne'
  have hvx0 : strandVX o 1 0 = 0 := (strand_zero_bdy o 1).2.2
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
  if o then ⟨534469926257127, 534469926257878⟩ else ⟨94419918983091, 94419918983856⟩
def capCz_iv (o : Bool) : Iv := (evCap0 o).vz.divPos (capVn_iv o)
def capPy_iv (o : Bool) : Iv := (evCap0 o).vy.divPos (capVn_iv o)
def thoCertIv : Iv := ⟨442102826346718, 442102826347115⟩
def thiCertIv : Iv := ⟨8332640851554, 8332641003091⟩
def capθ_iv (o : Bool) : Iv := if o then thoCertIv else thiCertIv
def capY_iv (o : Bool) : Iv :=
  let d := (Iv.ofInt 1).sub (capCz_iv o)
  if o then (capQ_iv true).mul d |>.neg else (capQ_iv false).mul d
def capZ_iv (o : Bool) : Iv :=
  if o then (capQ_iv true).mul ((capPy_iv true).neg) else (capQ_iv false).mul (capPy_iv false)
def capDSq_iv (o : Bool) : Iv := (evCap0 o).px.sq.add (capY_iv o).sq
def capD_iv (o : Bool) : Iv :=
  if o then ⟨2129840181196230, 2129840181199160⟩ else ⟨847386297637883, 847386297642120⟩
def capZstar_iv : Iv := (capZ_iv true).add (Iv.ofRat clear_num clear_den)
def capNormUpSq_iv : Iv :=
  ((evCap0 false).px.add (evCap0 true).px).sq.add ((capY_iv true).add (capY_iv false)).sq
def capNormUp_iv : Iv := ⟨2386287200560560, 2386287200878963⟩
def capPlaneDist_iv : Iv :=
  let num := (((evCap0 false).px.mul (capY_iv true).neg).add
    ((evCap0 true).px.mul (capY_iv false))).scaleInt 2
  num.divPos capNormUp_iv
def capTotalLen_iv : Iv :=
  let t1 := (((capQ_iv true).mul (capθ_iv true)).add ((capQ_iv false).mul (capθ_iv false))).scaleInt 4
  let t2 := (capZstar_iv.scaleInt 4).sub (((capZ_iv true).add (capZ_iv false)).scaleInt 2)
  let t3 := piIv.mul ((capNormUp_iv.add (capD_iv true)).add (capD_iv false))
  (t1.add t2).add t3

private abbrev CapCoreCert : Prop :=
  let v2o := (((evCap0 true).vy.sq).add ((evCap0 true).vz.sq)).lo
  let v2i := (((evCap0 false).vy.sq).add ((evCap0 false).vz.sq)).lo
  (0 < v2o) ∧ (0 < v2i) ∧
  (0 < (capVn_iv true).lo) ∧ (0 < (capVn_iv false).lo) ∧
  ((evCap0 true).vy.hi < 0) ∧ (0 < (evCap0 false).vy.lo) ∧
  (0 < (capCz_iv true).lo) ∧ ((capCz_iv true).hi < SCALE) ∧
  (0 < (capCz_iv false).lo) ∧ ((capCz_iv false).hi < SCALE)

private abbrev CapThetaCert : Prop :=
  ((0 ≤ thoCertIv.lo) ∧ (thoCertIv.lo ≤ thoCertIv.hi) ∧ (thoCertIv.hi ≤ piIv.lo) ∧
    ((capCz_iv true).hi ≤ (fcosSinIv ⟨thoCertIv.lo, thoCertIv.lo⟩).1.lo) ∧
    ((fcosSinIv ⟨thoCertIv.hi, thoCertIv.hi⟩).1.hi ≤ (capCz_iv true).lo)) ∧
  ((0 ≤ thiCertIv.lo) ∧ (thiCertIv.lo ≤ thiCertIv.hi) ∧ (thiCertIv.hi ≤ piIv.lo) ∧
    ((capCz_iv false).hi ≤ (fcosSinIv ⟨thiCertIv.lo, thiCertIv.lo⟩).1.lo) ∧
    ((fcosSinIv ⟨thiCertIv.hi, thiCertIv.hi⟩).1.hi ≤ (capCz_iv false).lo))

private abbrev CapNonnegCert : Prop :=
  (0 ≤ ((evCap0 true).px.sq.add (capY_iv true).sq).lo) ∧
  (0 ≤ ((evCap0 false).px.sq.add (capY_iv false).sq).lo) ∧
  (0 ≤ (((evCap0 false).px.add (evCap0 true).px).sq.add ((capY_iv true).add (capY_iv false)).sq).lo) ∧
  (0 < capNormUp_iv.lo)

private abbrev CapXYBoundsCert : Prop :=
  (SCALE < (evCap0 true).px.lo) ∧ (2 * SCALE < (evCap0 false).px.lo) ∧
  (2 * SCALE < ((evCap0 false).px.sub (evCap0 true).px).lo) ∧
  ((capY_iv true).hi < -5 * SCALE) ∧ (0 < (capY_iv false).lo) ∧
  ((capY_iv false).hi * 10 < SCALE) ∧ (0 < ((capY_iv true).neg.sub (capY_iv false)).lo)

private abbrev CapZDLenCert : Prop :=
  (4 * SCALE < (capD_iv true).lo) ∧ (SCALE < (capD_iv false).lo) ∧
  ((capD_iv false).hi < 4 * SCALE) ∧ (0 < (capZ_iv true).lo) ∧
  (2 * SCALE < (capZ_iv false).lo) ∧ ((capZ_iv false).hi < 3 * SCALE) ∧
  (2 * SCALE < ((capZ_iv true).sub (capZ_iv false) |>.sub (capD_iv false)).lo) ∧
  (8 * SCALE < capNormUp_iv.lo) ∧ (2 * SCALE < capPlaneDist_iv.lo) ∧
  (9 * SCALE < capZstar_iv.lo) ∧ (capZstar_iv.hi < 10 * SCALE) ∧
  (capTotalLen_iv.hi * 10 ≤ 1352 * SCALE)

private abbrev CapSqrtCert : Prop :=
  ((capVn_iv true).lo * (capVn_iv true).lo ≤ (capVnSq_iv true).lo * SCALE) ∧
  ((capVnSq_iv true).hi * SCALE ≤ (capVn_iv true).hi * (capVn_iv true).hi) ∧
  ((capVn_iv false).lo * (capVn_iv false).lo ≤ (capVnSq_iv false).lo * SCALE) ∧
  ((capVnSq_iv false).hi * SCALE ≤ (capVn_iv false).hi * (capVn_iv false).hi) ∧
  ((capD_iv true).lo * (capD_iv true).lo ≤ (capDSq_iv true).lo * SCALE) ∧
  ((capDSq_iv true).hi * SCALE ≤ (capD_iv true).hi * (capD_iv true).hi) ∧
  ((capD_iv false).lo * (capD_iv false).lo ≤ (capDSq_iv false).lo * SCALE) ∧
  ((capDSq_iv false).hi * SCALE ≤ (capD_iv false).hi * (capD_iv false).hi) ∧
  (capNormUp_iv.lo * capNormUp_iv.lo ≤ capNormUpSq_iv.lo * SCALE) ∧
  (capNormUpSq_iv.hi * SCALE ≤ capNormUp_iv.hi * capNormUp_iv.hi)

private lemma cap_core_cert : CapCoreCert := by decide +kernel
private lemma cap_theta_cert_o :
    (0 ≤ thoCertIv.lo) ∧ (thoCertIv.lo ≤ thoCertIv.hi) ∧ (thoCertIv.hi ≤ piIv.lo) ∧
    ((capCz_iv true).hi ≤ (fcosSinIv ⟨thoCertIv.lo, thoCertIv.lo⟩).1.lo) ∧
    ((fcosSinIv ⟨thoCertIv.hi, thoCertIv.hi⟩).1.hi ≤ (capCz_iv true).lo) := by decide +kernel
private lemma cap_theta_cert_i :
    (0 ≤ thiCertIv.lo) ∧ (thiCertIv.lo ≤ thiCertIv.hi) ∧ (thiCertIv.hi ≤ piIv.lo) ∧
    ((capCz_iv false).hi ≤ (fcosSinIv ⟨thiCertIv.lo, thiCertIv.lo⟩).1.lo) ∧
    ((fcosSinIv ⟨thiCertIv.hi, thiCertIv.hi⟩).1.hi ≤ (capCz_iv false).lo) := by decide +kernel
private lemma cap_nonneg_cert : CapNonnegCert := by decide +kernel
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
private lemma cap_sqrt_nu :
    (capNormUp_iv.lo * capNormUp_iv.lo ≤ capNormUpSq_iv.lo * SCALE) ∧
    (capNormUpSq_iv.hi * SCALE ≤ capNormUp_iv.hi * capNormUp_iv.hi) := by decide +kernel

private lemma cap_cert_decide :
    CapCoreCert ∧ CapThetaCert ∧ CapNonnegCert ∧ CapXYBoundsCert ∧ CapZDLenCert ∧ CapSqrtCert :=
  ⟨cap_core_cert, ⟨cap_theta_cert_o, cap_theta_cert_i⟩, cap_nonneg_cert, cap_xy_cert,
   cap_zdlen_cert, ⟨cap_sqrt_vno.1, cap_sqrt_vno.2, cap_sqrt_vni.1, cap_sqrt_vni.2,
     cap_sqrt_do.1, cap_sqrt_do.2, cap_sqrt_di.1, cap_sqrt_di.2, cap_sqrt_nu.1, cap_sqrt_nu.2⟩⟩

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
  have hvx0 : strandVX o 1 0 = 0 := (strand_zero_bdy o 1).2.2
  have hvn_eq : capVn o = Real.sqrt (strandVY o 1 0 ^ 2 + strandVZ o 0 ^ 2) := by
    unfold capVn
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_R3]
    simp [strandVel, hvx0, sq]
  have hsq : (capVnSq_iv o).Mem (strandVY o 1 0 ^ 2 + strandVZ o 0 ^ 2) := by
    simpa only [capVnSq_iv, sq] using Iv.mem_add (Iv.mem_sq hs.2.2.2.2.1) (Iv.mem_sq hs.2.2.2.2.2.1)
  rw [hvn_eq]
  rcases cap_cert_decide.2.2.2.2.2 with ⟨ho1, ho2, hi1, hi2, _⟩
  cases o
  · exact Iv.mem_sqrt_cert hsq (by decide) (by decide) hi1 hi2
  · exact Iv.mem_sqrt_cert hsq (by decide) (by decide) ho1 ho2

lemma mem_capCz (o : Bool) : (capCz_iv o).Mem (capCz o) := by
  have hs := mem_evCap0 o
  rcases cap_cert_decide.1 with ⟨_, _, hvo, hvi, _⟩
  have hpos : 0 < (capVn_iv o).lo := by cases o <;> [exact hvi; exact hvo]
  exact Iv.mem_divPos hs.2.2.2.2.2.1 (mem_capVn o) hpos

lemma mem_capPy (o : Bool) : (capPy_iv o).Mem (capPy o) := by
  have hs := mem_evCap0 o
  rcases cap_cert_decide.1 with ⟨_, _, hvo, hvi, _⟩
  have hpos : 0 < (capVn_iv o).lo := by cases o <;> [exact hvi; exact hvo]
  exact Iv.mem_divPos hs.2.2.2.2.1 (mem_capVn o) hpos

lemma mem_capθ (o : Bool) : (capθ_iv o).Mem (capΘ o) := by
  cases o
  · have hc := cap_cert_decide.2.1.2
    rw [fcosSinIv_eq, fcosSinIv_eq] at hc
    exact Iv.mem_arccos_cert (mem_capCz false) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
  · have hc := cap_cert_decide.2.1.1
    rw [fcosSinIv_eq, fcosSinIv_eq] at hc
    exact Iv.mem_arccos_cert (mem_capCz true) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2

lemma mem_capY (o : Bool) : (capY_iv o).Mem (capY o) := by
  have hd := Iv.mem_sub (Iv.mem_ofInt 1) (mem_capCz o)
  cases o
  · simpa [capY_iv, capY, capSgnPy] using Iv.mem_mul (mem_capQ false) hd
  · simpa [capY_iv, capY, capSgnPy] using Iv.mem_neg (Iv.mem_mul (mem_capQ true) hd)

lemma mem_capZ (o : Bool) : (capZ_iv o).Mem (capZ o) := by
  cases o
  · simpa [capZ_iv, capZ, capSgnPy] using Iv.mem_mul (mem_capQ false) (mem_capPy false)
  · simpa [capZ_iv, capZ, capSgnPy] using Iv.mem_mul (mem_capQ true) (Iv.mem_neg (mem_capPy true))

lemma mem_capD (o : Bool) : (capD_iv o).Mem (capD o) := by
  have hsq : (capDSq_iv o).Mem (capX o ^ 2 + capY o ^ 2) := by
    simpa only [capDSq_iv, sq] using Iv.mem_add (Iv.mem_sq (mem_capX o)) (Iv.mem_sq (mem_capY o))
  rcases cap_cert_decide.2.2.2.2.2 with ⟨_, _, _, _, ho1, ho2, hi1, hi2, _⟩
  cases o
  · exact Iv.mem_sqrt_cert hsq (by decide) (by decide) hi1 hi2
  · exact Iv.mem_sqrt_cert hsq (by decide) (by decide) ho1 ho2

lemma mem_capZstar : capZstar_iv.Mem capZstar := by
  have hcl : (Iv.ofRat clear_num clear_den).Mem cClear := Iv.mem_ofRat clear_num (by decide)
  exact Iv.mem_add (mem_capZ true) hcl

lemma mem_capNormUp : capNormUp_iv.Mem capNormUp := by
  have hx := Iv.mem_add (mem_capX false) (mem_capX true)
  have hy := Iv.mem_add (mem_capY true) (mem_capY false)
  have hsq : capNormUpSq_iv.Mem
      ((capX false + capX true) ^ 2 + (capY true + capY false) ^ 2) := by
    simpa only [capNormUpSq_iv, sq] using Iv.mem_add (Iv.mem_sq hx) (Iv.mem_sq hy)
  rcases cap_cert_decide.2.2.2.2.2 with ⟨_, _, _, _, _, _, _, _, h1, h2⟩
  exact Iv.mem_sqrt_cert hsq (by decide) (by decide) h1 h2

lemma mem_capPlaneDist : capPlaneDist_iv.Mem capPlaneDist := by
  have hm1 := Iv.mem_mul (mem_capX false) (Iv.mem_neg (mem_capY true))
  have hm2 := Iv.mem_mul (mem_capX true) (mem_capY false)
  have hnum := Iv.mem_scaleInt 2 (Iv.mem_add hm1 hm2)
  have hpos : 0 < capNormUp_iv.lo := cap_cert_decide.2.2.1.2.2.2
  simpa [capPlaneDist, capPlaneDist_iv, mul_assoc] using Iv.mem_divPos hnum mem_capNormUp hpos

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
  have ht3 : (piIv.mul ((capNormUp_iv.add (capD_iv true)).add (capD_iv false))).Mem
      (Real.pi * (capNormUp + capD true + capD false)) := by
    simpa only [add_assoc] using Iv.mem_mul mem_piIv
      (Iv.mem_add (Iv.mem_add mem_capNormUp (mem_capD true)) (mem_capD false))
  have hall := Iv.mem_add (Iv.mem_add ht1 ht2) ht3
  have heq : 4 * (cQout * capΘ true + cQin * capΘ false) +
      (4 * capZstar - 2 * (capZ true + capZ false)) +
      Real.pi * (capNormUp + capD true + capD false) = capTotalLen := by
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

lemma capCz_pos (o : Bool) : 0 < capCz o := by
  rcases cap_cert_decide.1 with ⟨_, _, _, _, _, _, hco1, _, hci1, _⟩
  have hlo : 0 < (capCz_iv o).lo := by cases o <;> [exact hci1; exact hco1]
  have h1 : (0 : ℝ) < ((capCz_iv o).lo : ℝ) / scaleR := div_pos (by exact_mod_cast hlo) scaleR_pos
  exact h1.trans_le (mem_capCz o).1

lemma capCz_lt_one (o : Bool) : capCz o < 1 := by
  rcases cap_cert_decide.1 with ⟨_, _, _, _, _, _, _, hco2, _, hci2⟩
  have hhi : (capCz_iv o).hi < 1 * SCALE := by
    cases o
    · simpa using hci2
    · simpa using hco2
  simpa using real_lt_int_of_iv_hi (mem_capCz o) hhi

lemma capΘ_pos (o : Bool) : 0 < capΘ o := by
  unfold capΘ
  rw [Real.arccos_pos]
  exact capCz_lt_one o

lemma capΘ_lt_pi_half (o : Bool) : capΘ o < Real.pi / 2 := by
  unfold capΘ
  rw [Real.arccos_lt_pi_div_two]
  exact capCz_pos o

lemma capPy_out_neg : capPy true < 0 := by
  rcases cap_cert_decide.1 with ⟨_, _, _, _, hvy, _⟩
  have hvy_r : strandVY true 1 0 < 0 :=
    (mem_evCap0 true).2.2.2.2.1.2.trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast hvy) scaleR_pos)
  exact div_neg_of_neg_of_pos hvy_r (capVn_pos true)

lemma capPy_in_pos : 0 < capPy false := by
  rcases cap_cert_decide.1 with ⟨_, _, _, _, _, hvy, _⟩
  have hvy_r : 0 < strandVY false 1 0 :=
    (div_pos (by exact_mod_cast hvy) scaleR_pos).trans_le (mem_evCap0 false).2.2.2.2.1.1
  exact div_pos hvy_r (capVn_pos false)

lemma capX_out_gt_one : 1 < capX true := by
  rcases cap_cert_decide.2.2.2.1 with ⟨h, _⟩
  simpa using real_gt_int_of_iv_lo (mem_capX true) (k := 1) (by simpa using h)

lemma capX_in_gt_two : 2 < capX false := by
  rcases cap_cert_decide.2.2.2.1 with ⟨_, h, _⟩
  simpa using real_gt_int_of_iv_lo (mem_capX false) h

lemma capX_sep_gt_two : 2 < capX false - capX true := by
  rcases cap_cert_decide.2.2.2.1 with ⟨_, _, h, _⟩
  simpa using real_gt_int_of_iv_lo (Iv.mem_sub (mem_capX false) (mem_capX true)) h

lemma capY_out_lt_neg_five : capY true < -5 := by
  rcases cap_cert_decide.2.2.2.1 with ⟨_, _, _, h, _⟩
  simpa using real_lt_int_of_iv_hi (mem_capY true) h

lemma capY_in_pos : 0 < capY false := by
  rcases cap_cert_decide.2.2.2.1 with ⟨_, _, _, _, h, _⟩
  exact (div_pos (by exact_mod_cast h) scaleR_pos).trans_le (mem_capY false).1

lemma capY_in_lt_tenth : capY false < (1 : ℝ) / 10 := by
  rcases cap_cert_decide.2.2.2.1 with ⟨_, _, _, _, _, h, _⟩
  have h1 : ((capY_iv false).hi : ℝ) * 10 < scaleR := by unfold scaleR; exact_mod_cast h
  have h2 : ((capY_iv false).hi : ℝ) / scaleR < (1 : ℝ) / 10 := by
    rw [div_lt_div_iff₀ scaleR_pos (by norm_num)]; linarith
  exact (mem_capY false).2.trans_lt h2

lemma capY_sep : 0 < (-capY true) - capY false := by
  rcases cap_cert_decide.2.2.2.1 with ⟨_, _, _, _, _, _, h⟩
  have hm := Iv.mem_sub (Iv.mem_neg (mem_capY true)) (mem_capY false)
  exact (div_pos (by exact_mod_cast h) scaleR_pos).trans_le hm.1

lemma capD_out_gt_four : 4 < capD true := by
  rcases cap_cert_decide.2.2.2.2.1 with ⟨h, _⟩
  simpa using real_gt_int_of_iv_lo (mem_capD true) h

lemma capD_in_gt_one : 1 < capD false := by
  rcases cap_cert_decide.2.2.2.2.1 with ⟨_, h, _⟩
  simpa using real_gt_int_of_iv_lo (mem_capD false) (k := 1) (by simpa using h)

lemma capD_in_lt_four : capD false < 4 := by
  rcases cap_cert_decide.2.2.2.2.1 with ⟨_, _, h, _⟩
  simpa using real_lt_int_of_iv_hi (mem_capD false) h

lemma capZ_out_pos : 0 < capZ true := by
  rcases cap_cert_decide.2.2.2.2.1 with ⟨_, _, _, h, _⟩
  exact (div_pos (by exact_mod_cast h) scaleR_pos).trans_le (mem_capZ true).1

lemma capZ_in_gt_two : 2 < capZ false := by
  rcases cap_cert_decide.2.2.2.2.1 with ⟨_, _, _, _, h, _⟩
  simpa using real_gt_int_of_iv_lo (mem_capZ false) h

lemma capZ_in_lt_three : capZ false < 3 := by
  rcases cap_cert_decide.2.2.2.2.1 with ⟨_, _, _, _, _, h, _⟩
  simpa using real_lt_int_of_iv_hi (mem_capZ false) h

lemma capVertSep_gt_two : 2 < capZ true - capZ false - capD false := by
  rcases cap_cert_decide.2.2.2.2.1 with ⟨_, _, _, _, _, _, h, _⟩
  have hm := Iv.mem_sub (Iv.mem_sub (mem_capZ true) (mem_capZ false)) (mem_capD false)
  simpa using real_gt_int_of_iv_lo hm h

lemma capNormUp_gt_eight : 8 < capNormUp := by
  rcases cap_cert_decide.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, h, _⟩
  simpa using real_gt_int_of_iv_lo mem_capNormUp h

lemma capPlaneDist_gt_two : 2 < capPlaneDist := by
  rcases cap_cert_decide.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, h, _⟩
  simpa using real_gt_int_of_iv_lo mem_capPlaneDist h

lemma capZstar_gt_nine : 9 < capZstar := by
  rcases cap_cert_decide.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, h, _⟩
  simpa using real_gt_int_of_iv_lo mem_capZstar h

lemma capZstar_lt_ten : capZstar < 10 := by
  rcases cap_cert_decide.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩
  simpa using real_lt_int_of_iv_hi mem_capZstar h

lemma capTotalLen_le : capTotalLen ≤ c22bCapOverhead := by
  rcases cap_cert_decide.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩
  have h1 : (capTotalLen_iv.hi : ℝ) * 10 ≤ 1352 * scaleR := by unfold scaleR; exact_mod_cast h
  have h2 : (capTotalLen_iv.hi : ℝ) / scaleR ≤ (1352 : ℝ) / 10 := by
    rw [div_le_div_iff₀ scaleR_pos (by norm_num)]; linarith
  exact mem_capTotalLen.2.trans (by simpa [c22bCapOverhead] using h2)

private lemma cap_extra2_decide :
    (2 * SCALE < (capD_iv false).lo) ∧
    (231 * SCALE < (capZ_iv false).lo * 100) ∧
    (231 * SCALE < (capZ_iv true).lo * 100) := by
  decide +kernel

lemma capD_in_gt_two : 2 < capD false := by
  simpa using real_gt_int_of_iv_lo (mem_capD false) cap_extra2_decide.1

lemma capZ_in_gt_234 : (231 : ℝ) / 100 < capZ false := by
  have h1 : (231 : ℝ) * scaleR < ((capZ_iv false).lo : ℝ) * 100 := by
    unfold scaleR; exact_mod_cast cap_extra2_decide.2.1
  have h2 : (231 : ℝ) / 100 < ((capZ_iv false).lo : ℝ) / scaleR := by
    rw [div_lt_div_iff₀ (by norm_num) scaleR_pos]; linarith
  exact h2.trans_le (mem_capZ false).1

lemma capZ_out_gt_234 : (231 : ℝ) / 100 < capZ true := by
  have h1 : (231 : ℝ) * scaleR < ((capZ_iv true).lo : ℝ) * 100 := by
    unfold scaleR; exact_mod_cast cap_extra2_decide.2.2
  have h2 : (231 : ℝ) / 100 < ((capZ_iv true).lo : ℝ) / scaleR := by
    rw [div_lt_div_iff₀ (by norm_num) scaleR_pos]; linarith
  exact h2.trans_le (mem_capZ true).1

end TightKnotC22b
