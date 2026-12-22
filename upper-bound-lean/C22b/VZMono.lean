module

public import C22b.SuperhelixLenBase
import C22b.SuperhelixLenOutC


@[expose] public section

open Real MeasureTheory Finset

namespace TightKnotC22b

def ilt (a b : Int) : Bool := ile (a + 1) b

lemma ilt_eq_true_iff (a b : Int) : ilt a b = true ↔ a < b := by
  unfold ilt; rw [ile_eq_true_iff]; omega

def pi2Step128 : Int := (2 * piIv.hi + 127) / 128

def cCenterIv : Iv := fmul lam_iv_lit R_iv_lit
def cAlphaIv : Iv := fdivPos ⟨SCALE, SCALE⟩ (fmul lam_iv_lit h_iv_lit)

@[inline] def forceStrand {α : Type} (s : StrandIv) (k : StrandIv → α) : α :=
  match s with
  | ⟨a, b, c, d, e, f, g, h, i, j⟩ => k ⟨a, b, c, d, e, f, g, h, i, j⟩

private lemma forceStrand_eq {α : Type} (s : StrandIv) (k : StrandIv → α) :
    forceStrand s k = k s := by
  cases s; rfl

@[inline] def forceIvPair {α : Type} (p : Iv × Iv) (k : Iv → Iv → α) : α :=
  match p with
  | (a, b) => k a b

private lemma forceIvPair_eq {α : Type} (p : Iv × Iv) (k : Iv → Iv → α) :
    forceIvPair p k = k p.1 p.2 := by
  cases p; rfl

def checkBox128 (k : ℕ) : Bool :=
  let u0 : Int := (k : Int) * pi2Step128
  let u1 : Int := ((k + 1 : ℕ) : Int) * pi2Step128
  let U : Iv := ⟨u0, u1⟩
  let ei := fevalStrandFast false 1 U
  let eo := fevalStrandFast true 1 U
  let csu := fcosSinIv U
  let csi := fcosSinIv (fmul ei.pz cAlphaIv)
  let cso := fcosSinIv (fmul eo.pz cAlphaIv)
  let xi := fsub (fmul ei.px csi.1) (fmul ei.py csi.2)
  let yi := fsub (fneg (fmul ei.px csi.2)) (fmul ei.py csi.1)
  let xo := fsub (fmul eo.px cso.1) (fmul eo.py cso.2)
  let yo := fsub (fneg (fmul eo.px cso.2)) (fmul eo.py cso.1)
  let xic := fsub xi cCenterIv
  let xoc := fsub xo cCenterIv
  let rin2 := fadd (fsq xic) (fsq yi)
  let rout2 := fadd (fsq xoc) (fsq yo)
  let dotv := fsub (fmul xoc csu.1) (fmul yo csu.2)
  let duyo := fsub (fneg (fadd (fmul eo.vx cso.2) (fmul eo.vy cso.1))) (fmul xo (fmul eo.vz cAlphaIv))
  let duyi := fsub (fneg (fadd (fmul ei.vx csi.2) (fmul ei.vy csi.1))) (fmul xi (fmul ei.vz cAlphaIv))
  let svo := fadd eo.vz (fdivNat (fscale 11 duyo) 25)
  let svi := fadd ei.vz (fdivNat (fscale 11 duyi) 25)
  ilt (rin2.hi * 25) SCALE &&
  ilt (5 * SCALE) (rout2.lo * 2) &&
  ilt (rout2.hi * 2) (11 * SCALE) &&
  ilt SCALE dotv.lo &&
  ilt (4 * SCALE) (xo.lo * 5) &&
  ilt (4 * SCALE) (xi.lo * 5) &&
  ilt 0 svo.lo &&
  ilt 0 svi.lo &&
  ilt 0 ei.vz.lo &&
  (if k < 16 then ilt 0 eo.vz.lo else ilt 0 eo.pz.lo)

def checkBox128Strict (k : ℕ) : Bool :=
  forceInt ((k : Int) * pi2Step128) fun u0 =>
  forceInt (((k + 1 : ℕ) : Int) * pi2Step128) fun u1 =>
  let U : Iv := ⟨u0, u1⟩
  forceStrand (fevalStrandFast false 1 U) fun ei =>
  forceStrand (fevalStrandFast true 1 U) fun eo =>
  forceIvPair (fcosSinIv U) fun csu1 csu2 =>
  forceIvPair (fcosSinIv (fmul ei.pz cAlphaIv)) fun csi1 csi2 =>
  forceIvPair (fcosSinIv (fmul eo.pz cAlphaIv)) fun cso1 cso2 =>
  forceIv (fsub (fmul ei.px csi1) (fmul ei.py csi2)) fun xi =>
  forceIv (fsub (fneg (fmul ei.px csi2)) (fmul ei.py csi1)) fun yi =>
  forceIv (fsub (fmul eo.px cso1) (fmul eo.py cso2)) fun xo =>
  forceIv (fsub (fneg (fmul eo.px cso2)) (fmul eo.py cso1)) fun yo =>
  forceIv (fsub xi cCenterIv) fun xic =>
  forceIv (fsub xo cCenterIv) fun xoc =>
  forceIv (fadd (fsq xic) (fsq yi)) fun rin2 =>
  forceIv (fadd (fsq xoc) (fsq yo)) fun rout2 =>
  forceIv (fsub (fmul xoc csu1) (fmul yo csu2)) fun dotv =>
  forceIv (fsub (fneg (fadd (fmul eo.vx cso2) (fmul eo.vy cso1))) (fmul xo (fmul eo.vz cAlphaIv))) fun duyo =>
  forceIv (fsub (fneg (fadd (fmul ei.vx csi2) (fmul ei.vy csi1))) (fmul xi (fmul ei.vz cAlphaIv))) fun duyi =>
  forceIv (fadd eo.vz (fdivNat (fscale 11 duyo) 25)) fun svo =>
  forceIv (fadd ei.vz (fdivNat (fscale 11 duyi) 25)) fun svi =>
    ilt (rin2.hi * 25) SCALE &&
    ilt (5 * SCALE) (rout2.lo * 2) &&
    ilt (rout2.hi * 2) (11 * SCALE) &&
    ilt SCALE dotv.lo &&
    ilt (4 * SCALE) (xo.lo * 5) &&
    ilt (4 * SCALE) (xi.lo * 5) &&
    ilt 0 svo.lo &&
    ilt 0 svi.lo &&
    ilt 0 ei.vz.lo &&
    (if k < 16 then ilt 0 eo.vz.lo else ilt 0 eo.pz.lo)

private lemma checkBox128Strict_eq (k : ℕ) : checkBox128Strict k = checkBox128 k := by
  unfold checkBox128Strict checkBox128
  simp only [forceInt_eq, forceStrand_eq, forceIvPair_eq, forceIv_eq]

private lemma checkBox128_chunk0 :
    (List.range 32).all (fun k => checkBox128Strict k) = true := by decide +kernel
private lemma checkBox128_chunk1 :
    (List.range 32).all (fun k => checkBox128Strict (32 + k)) = true := by decide +kernel
private lemma checkBox128_chunk2 :
    (List.range 32).all (fun k => checkBox128Strict (64 + k)) = true := by decide +kernel
private lemma checkBox128_chunk3 :
    (List.range 32).all (fun k => checkBox128Strict (96 + k)) = true := by decide +kernel

private lemma checkBox128_all {k : ℕ} (hk : k < 128) : checkBox128 k = true := by
  rw [← checkBox128Strict_eq]
  by_cases h1 : k < 32
  · exact List.all_eq_true.mp checkBox128_chunk0 k (List.mem_range.mpr h1)
  · by_cases h2 : k < 64
    · have := List.all_eq_true.mp checkBox128_chunk1 (k - 32) (List.mem_range.mpr (by omega))
      rwa [show 32 + (k - 32) = k by omega] at this
    · by_cases h3 : k < 96
      · have := List.all_eq_true.mp checkBox128_chunk2 (k - 64) (List.mem_range.mpr (by omega))
        rwa [show 64 + (k - 64) = k by omega] at this
      · have := List.all_eq_true.mp checkBox128_chunk3 (k - 96) (List.mem_range.mpr (by omega))
        rwa [show 96 + (k - 96) = k by omega] at this

lemma lam_mul_h_iv_pos : 0 < (fmul lam_iv_lit h_iv_lit).lo := by decide

noncomputable def cCenter : ℝ := clam * cR
noncomputable def cAlpha : ℝ := 1 / (clam * ch)

noncomputable def unwoundX (o : Bool) (u : ℝ) : ℝ :=
  strandX o 1 u * Real.cos (strandZ o u * cAlpha) -
  strandY o 1 u * Real.sin (strandZ o u * cAlpha)

noncomputable def unwoundY (o : Bool) (u : ℝ) : ℝ :=
  -strandX o 1 u * Real.sin (strandZ o u * cAlpha) -
  strandY o 1 u * Real.cos (strandZ o u * cAlpha)

noncomputable def unwoundVY (o : Bool) (u : ℝ) : ℝ :=
  -(strandVX o 1 u * Real.sin (strandZ o u * cAlpha) +
    strandVY o 1 u * Real.cos (strandZ o u * cAlpha)) -
  unwoundX o u * (strandVZ o u * cAlpha)

noncomputable def shearZ (o : Bool) (u : ℝ) : ℝ :=
  strandZ o u + (11 : ℝ) / 25 * unwoundY o u

noncomputable def shearVZ (o : Bool) (u : ℝ) : ℝ :=
  strandVZ o u + (11 : ℝ) / 25 * unwoundVY o u

lemma hasDerivAt_unwoundY (o : Bool) (u : ℝ) :
    HasDerivAt (unwoundY o) (unwoundVY o u) u := by
  have hz : HasDerivAt (fun t => strandZ o t * cAlpha) (strandVZ o u * cAlpha) u :=
    (hasDerivAt_strandZ o u).mul_const cAlpha
  have h1 := ((hasDerivAt_strandX o 1 u).neg).mul hz.sin
  have h2 := (hasDerivAt_strandY o 1 u).mul hz.cos
  have hsub := h1.sub h2
  have hval : (-strandVX o 1 u * Real.sin (strandZ o u * cAlpha) +
      -strandX o 1 u * (Real.cos (strandZ o u * cAlpha) * (strandVZ o u * cAlpha))) -
      (strandVY o 1 u * Real.cos (strandZ o u * cAlpha) +
      strandY o 1 u * (-Real.sin (strandZ o u * cAlpha) * (strandVZ o u * cAlpha))) =
      unwoundVY o u := by
    unfold unwoundVY unwoundX; ring
  have hfn : unwoundY o =
      ((-strandX o 1 * fun x => Real.sin (strandZ o x * cAlpha)) -
       (strandY o 1 * fun x => Real.cos (strandZ o x * cAlpha))) := by
    ext t; simp [unwoundY]
  rw [hfn, ← hval]
  exact hsub

lemma hasDerivAt_shearZ (o : Bool) (u : ℝ) :
    HasDerivAt (shearZ o) (shearVZ o u) u := by
  unfold shearZ shearVZ
  exact (hasDerivAt_strandZ o u).add ((hasDerivAt_unwoundY o u).const_mul ((11 : ℝ) / 25))

private lemma exists_shift_Icc_two_pi (u : ℝ) :
    ∃ k : Int, ∃ v : ℝ, u = v + (k : ℝ) * (2 * Real.pi) ∧ 0 ≤ v ∧ v ≤ 2 * Real.pi := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  set k : Int := Int.floor (u / (2 * Real.pi))
  refine ⟨k, u - (k : ℝ) * (2 * Real.pi), by ring, ?_, ?_⟩
  · have := (le_div_iff₀ h2pi).mp (Int.floor_le (u / (2 * Real.pi))); linarith
  · have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (u / (2 * Real.pi))); linarith

private lemma mem_box128 {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 2 * Real.pi) :
    ∃ k : ℕ, k < 128 ∧ (⟨(k : Int) * pi2Step128, ((k + 1 : ℕ) : Int) * pi2Step128⟩ : Iv).Mem v := by
  have hS : 0 < scaleR := scaleR_pos
  have hstep_pos : (0 : ℝ) < (pi2Step128 : ℝ) / scaleR :=
    div_pos (by unfold pi2Step128 piIv; norm_num) hS
  have hcov : 2 * Real.pi ≤ (128 : ℝ) * ((pi2Step128 : ℝ) / scaleR) := by
    have h1 : 2 * piIv.hi ≤ 128 * pi2Step128 := by unfold pi2Step128 piIv; decide
    have h2 : (2 : ℝ) * ((piIv.hi : ℝ) / scaleR) ≤ (128 : ℝ) * ((pi2Step128 : ℝ) / scaleR) := by
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hS]
      exact_mod_cast h1
    linarith [mem_piIv.2]
  by_cases htop : v = (128 : ℝ) * ((pi2Step128 : ℝ) / scaleR)
  · refine ⟨127, by omega, ?_⟩
    unfold Iv.Mem; dsimp only; push_cast
    rw [mul_div_assoc, mul_div_assoc, htop]; constructor <;> nlinarith
  · have hv_lt : v < (128 : ℝ) * ((pi2Step128 : ℝ) / scaleR) :=
      lt_of_le_of_ne (hv1.trans hcov) htop
    set k : ℕ := Nat.floor (v / ((pi2Step128 : ℝ) / scaleR))
    have hk_lt : k < 128 := by
      rw [Nat.floor_lt (div_nonneg hv0 hstep_pos.le)]
      exact (div_lt_iff₀ hstep_pos).mpr (by linarith)
    refine ⟨k, hk_lt, ?_⟩
    have hlo := (le_div_iff₀ hstep_pos).mp (Nat.floor_le (div_nonneg hv0 hstep_pos.le))
    have hhi := (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one (v / ((pi2Step128 : ℝ) / scaleR)))
    unfold Iv.Mem; dsimp only; push_cast
    rw [mul_div_assoc, mul_div_assoc]
    exact ⟨hlo, hhi.le⟩

lemma unwound_shift (o : Bool) (u : ℝ) (k : Int) :
    unwoundX o (u + (k : ℝ) * (2 * Real.pi)) = unwoundX o u ∧
    unwoundY o (u + (k : ℝ) * (2 * Real.pi)) = unwoundY o u := by
  have hS : 0 < scaleR := scaleR_pos
  have hlamh : clam * ch ≠ 0 := by
    have hm : (fmul lam_iv_lit h_iv_lit).Mem (clam * ch) := by
      rw [fmul_eq]
      exact Iv.mem_mul (by rw [scalar_iv_lit_eq.2.1]; exact mem_lam_iv)
        (by rw [scalar_iv_lit_eq.2.2.1]; exact mem_h_iv)
    exact ((div_pos (by exact_mod_cast lam_mul_h_iv_pos) hS).trans_le hm.1).ne'
  set δ : ℝ := (k : ℝ) * (2 * Real.pi) * cinvN
  have hR : strandRad o (u + (k : ℝ) * (2 * Real.pi)) = strandRad o u := strandRad_add_int_two_pi o u k
  have hT : strandTan o (u + (k : ℝ) * (2 * Real.pi)) = strandTan o u := by
    unfold strandTan; rw [fourierSin_add_int_two_pi, fourierSin_add_int_two_pi]
  have hxy : strandX o 1 (u + (k : ℝ) * (2 * Real.pi)) =
      strandX o 1 u * Real.cos δ + strandY o 1 u * Real.sin δ ∧
      strandY o 1 (u + (k : ℝ) * (2 * Real.pi)) =
      -strandX o 1 u * Real.sin δ + strandY o 1 u * Real.cos δ := by
    unfold strandX strandY strandPhase; simp only [↓reduceIte]
    rw [hR, hT, show (u + (k : ℝ) * (2 * Real.pi)) * cinvN = u * cinvN + δ by dsimp only [δ]; ring,
      Real.cos_add, Real.sin_add]
    push_cast; constructor <;> ring
  have hz : strandZ o (u + (k : ℝ) * (2 * Real.pi)) * cAlpha = strandZ o u * cAlpha + δ := by
    have hz1 : strandZ o (u + (k : ℝ) * (2 * Real.pi)) = strandZ o u + clam * ch * δ := by
      unfold strandZ; rw [fourierSin_add_int_two_pi, fourierSin_add_int_two_pi]
      dsimp only [δ]; ring
    rw [hz1, cAlpha, add_mul,
      show clam * ch * δ * (1 / (clam * ch)) = (clam * ch) * (1 / (clam * ch)) * δ by ring,
      mul_one_div_cancel hlamh, one_mul]
  unfold unwoundX unwoundY
  rw [hxy.1, hxy.2, hz, Real.cos_add, Real.sin_add]
  have hcs := Real.cos_sq_add_sin_sq δ
  constructor
  · linear_combination (strandX o 1 u * Real.cos (strandZ o u * cAlpha) -
      strandY o 1 u * Real.sin (strandZ o u * cAlpha)) * hcs
  · linear_combination (-strandX o 1 u * Real.sin (strandZ o u * cAlpha) -
      strandY o 1 u * Real.cos (strandZ o u * cAlpha)) * hcs

lemma shearZ_add_int_two_pi (o : Bool) (u : ℝ) (k : Int) :
    shearZ o (u + (k : ℝ) * (2 * Real.pi)) =
      shearZ o u + clam * ch * ((k : ℝ) * (2 * Real.pi) * cinvN) := by
  unfold shearZ
  rw [(unwound_shift o u k).2]
  have hz1 : strandZ o (u + (k : ℝ) * (2 * Real.pi)) =
      strandZ o u + clam * ch * ((k : ℝ) * (2 * Real.pi) * cinvN) := by
    unfold strandZ; rw [fourierSin_add_int_two_pi, fourierSin_add_int_two_pi]; ring
  linarith

lemma shearVZ_add_int_two_pi (o : Bool) (u : ℝ) (k : Int) :
    shearVZ o (u + (k : ℝ) * (2 * Real.pi)) = shearVZ o u := by
  have hfn : (fun t => shearZ o (t + (k : ℝ) * (2 * Real.pi))) =
      fun t => shearZ o t + clam * ch * ((k : ℝ) * (2 * Real.pi) * cinvN) := by
    ext t; exact shearZ_add_int_two_pi o t k
  have h1 : HasDerivAt (fun t => shearZ o (t + (k : ℝ) * (2 * Real.pi)))
      (shearVZ o (u + (k : ℝ) * (2 * Real.pi))) u := by
    simpa only [Function.comp_def, id_eq, mul_one] using (hasDerivAt_shearZ o (u + (k : ℝ) * (2 * Real.pi))).comp u
      ((hasDerivAt_id u).add_const ((k : ℝ) * (2 * Real.pi)))
  have h2 : HasDerivAt (fun t => shearZ o t + clam * ch * ((k : ℝ) * (2 * Real.pi) * cinvN))
      (shearVZ o u) u :=
    (hasDerivAt_shearZ o u).add_const _
  rw [hfn] at h1
  exact h1.unique h2

lemma unwound_and_shear_bounds_Icc {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 2 * Real.pi) :
    (unwoundX false v - cCenter) ^ 2 + unwoundY false v ^ 2 < (1 : ℝ) / 25 ∧
    (5 : ℝ) / 2 < (unwoundX true v - cCenter) ^ 2 + unwoundY true v ^ 2 ∧
    (unwoundX true v - cCenter) ^ 2 + unwoundY true v ^ 2 < (11 : ℝ) / 2 ∧
    1 < (unwoundX true v - cCenter) * Real.cos v - unwoundY true v * Real.sin v ∧
    (4 : ℝ) / 5 < unwoundX true v ∧
    (4 : ℝ) / 5 < unwoundX false v ∧
    0 < shearVZ true v ∧
    0 < shearVZ false v ∧
    0 < strandVZ false v ∧
    (v ≤ (16 : ℝ) * ((pi2Step128 : ℝ) / scaleR) ∧ 0 < strandVZ true v ∨ 0 < strandZ true v) := by
  rcases mem_box128 hv0 hv1 with ⟨j, hj, hmem⟩
  set U : Iv := ⟨(j : Int) * pi2Step128, ((j + 1 : ℕ) : Int) * pi2Step128⟩
  have hall := checkBox128_all hj
  unfold checkBox128 at hall
  dsimp only at hall
  simp only [Bool.and_eq_true, ilt_eq_true_iff] at hall
  rcases hall with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  have hS : 0 < scaleR := scaleR_pos
  have hc0 : cCenterIv.Mem cCenter := by
    unfold cCenterIv cCenter; rw [fmul_eq]
    exact Iv.mem_mul (by rw [scalar_iv_lit_eq.2.1]; exact mem_lam_iv)
      (by rw [scalar_iv_lit_eq.1]; exact mem_R_iv)
  have halp : cAlphaIv.Mem cAlpha := by
    unfold cAlphaIv cAlpha; rw [fdivPos_eq]
    have h1m : (⟨SCALE, SCALE⟩ : Iv).Mem 1 := by
      unfold Iv.Mem scaleR; constructor <;> rw [div_self (by unfold SCALE; positivity)]
    have h2m : (fmul lam_iv_lit h_iv_lit).Mem (clam * ch) := by
      rw [fmul_eq]
      exact Iv.mem_mul (by rw [scalar_iv_lit_eq.2.1]; exact mem_lam_iv)
        (by rw [scalar_iv_lit_eq.2.2.1]; exact mem_h_iv)
    exact Iv.mem_divPos h1m h2m lam_mul_h_iv_pos
  have hei := mem_fevalStrandFast false 1 hmem
  have heo := mem_fevalStrandFast true 1 hmem
  set ei := fevalStrandFast false 1 U
  set eo := fevalStrandFast true 1 U
  have hcsi_raw : (fcosSinIv (fmul ei.pz cAlphaIv)).1.Mem (Real.cos (strandZ false v * cAlpha)) ∧
      (fcosSinIv (fmul ei.pz cAlphaIv)).2.Mem (Real.sin (strandZ false v * cAlpha)) := by
    rw [fcosSinIv_eq]; exact mem_cosSinIv (by rw [fmul_eq]; exact Iv.mem_mul hei.2.2.1 halp)
  have hcso_raw : (fcosSinIv (fmul eo.pz cAlphaIv)).1.Mem (Real.cos (strandZ true v * cAlpha)) ∧
      (fcosSinIv (fmul eo.pz cAlphaIv)).2.Mem (Real.sin (strandZ true v * cAlpha)) := by
    rw [fcosSinIv_eq]; exact mem_cosSinIv (by rw [fmul_eq]; exact Iv.mem_mul heo.2.2.1 halp)
  have hcsu_raw : (fcosSinIv U).1.Mem (Real.cos v) ∧ (fcosSinIv U).2.Mem (Real.sin v) := by
    rw [fcosSinIv_eq]; exact mem_cosSinIv hmem
  set ci := (fcosSinIv (fmul ei.pz cAlphaIv)).1
  set si := (fcosSinIv (fmul ei.pz cAlphaIv)).2
  set co := (fcosSinIv (fmul eo.pz cAlphaIv)).1
  set so := (fcosSinIv (fmul eo.pz cAlphaIv)).2
  set cu := (fcosSinIv U).1
  set su := (fcosSinIv U).2
  set xi := fsub (fmul ei.px ci) (fmul ei.py si)
  set yi := fsub (fneg (fmul ei.px si)) (fmul ei.py ci)
  set xo := fsub (fmul eo.px co) (fmul eo.py so)
  set yo := fsub (fneg (fmul eo.px so)) (fmul eo.py co)
  set xic := fsub xi cCenterIv
  set xoc := fsub xo cCenterIv
  set rin2 := fadd (fsq xic) (fsq yi)
  set rout2 := fadd (fsq xoc) (fsq yo)
  set dotv := fsub (fmul xoc cu) (fmul yo su)
  set duyo := fsub (fneg (fadd (fmul eo.vx so) (fmul eo.vy co))) (fmul xo (fmul eo.vz cAlphaIv))
  set duyi := fsub (fneg (fadd (fmul ei.vx si) (fmul ei.vy ci))) (fmul xi (fmul ei.vz cAlphaIv))
  set svo := fadd eo.vz (fdivNat (fscale 11 duyo) 25)
  set svi := fadd ei.vz (fdivNat (fscale 11 duyi) 25)
  have hxi : xi.Mem (unwoundX false v) := by
    dsimp only [xi]; rw [fsub_eq, fmul_eq, fmul_eq]
    exact Iv.mem_sub (Iv.mem_mul hei.1 hcsi_raw.1) (Iv.mem_mul hei.2.1 hcsi_raw.2)
  have hyi : yi.Mem (unwoundY false v) := by
    dsimp only [yi]; rw [fsub_eq, fneg_eq, fmul_eq, fmul_eq]
    simpa [unwoundY, neg_mul] using Iv.mem_sub (Iv.mem_neg (Iv.mem_mul hei.1 hcsi_raw.2)) (Iv.mem_mul hei.2.1 hcsi_raw.1)
  have hxo : xo.Mem (unwoundX true v) := by
    dsimp only [xo]; rw [fsub_eq, fmul_eq, fmul_eq]
    exact Iv.mem_sub (Iv.mem_mul heo.1 hcso_raw.1) (Iv.mem_mul heo.2.1 hcso_raw.2)
  have hyo : yo.Mem (unwoundY true v) := by
    dsimp only [yo]; rw [fsub_eq, fneg_eq, fmul_eq, fmul_eq]
    simpa [unwoundY, neg_mul] using Iv.mem_sub (Iv.mem_neg (Iv.mem_mul heo.1 hcso_raw.2)) (Iv.mem_mul heo.2.1 hcso_raw.1)
  have hxic : xic.Mem (unwoundX false v - cCenter) := by
    dsimp only [xic]; rw [fsub_eq]; exact Iv.mem_sub hxi hc0
  have hxoc : xoc.Mem (unwoundX true v - cCenter) := by
    dsimp only [xoc]; rw [fsub_eq]; exact Iv.mem_sub hxo hc0
  have hrin2 : rin2.Mem ((unwoundX false v - cCenter) ^ 2 + unwoundY false v ^ 2) := by
    dsimp only [rin2]; rw [fadd_eq, fsq_eq, fsq_eq]
    simpa only [sq] using Iv.mem_add (Iv.mem_sq hxic) (Iv.mem_sq hyi)
  have hrout2 : rout2.Mem ((unwoundX true v - cCenter) ^ 2 + unwoundY true v ^ 2) := by
    dsimp only [rout2]; rw [fadd_eq, fsq_eq, fsq_eq]
    simpa only [sq] using Iv.mem_add (Iv.mem_sq hxoc) (Iv.mem_sq hyo)
  have hdot : dotv.Mem ((unwoundX true v - cCenter) * Real.cos v - unwoundY true v * Real.sin v) := by
    dsimp only [dotv]; rw [fsub_eq, fmul_eq, fmul_eq]
    exact Iv.mem_sub (Iv.mem_mul hxoc hcsu_raw.1) (Iv.mem_mul hyo hcsu_raw.2)
  have hduyo : duyo.Mem (unwoundVY true v) := by
    dsimp only [duyo]; rw [fsub_eq, fneg_eq, fadd_eq, fmul_eq, fmul_eq, fmul_eq, fmul_eq]
    exact Iv.mem_sub (Iv.mem_neg (Iv.mem_add (Iv.mem_mul heo.2.2.2.1 hcso_raw.2)
      (Iv.mem_mul heo.2.2.2.2.1 hcso_raw.1))) (Iv.mem_mul hxo (Iv.mem_mul heo.2.2.2.2.2.1 halp))
  have hduyi : duyi.Mem (unwoundVY false v) := by
    dsimp only [duyi]; rw [fsub_eq, fneg_eq, fadd_eq, fmul_eq, fmul_eq, fmul_eq, fmul_eq]
    exact Iv.mem_sub (Iv.mem_neg (Iv.mem_add (Iv.mem_mul hei.2.2.2.1 hcsi_raw.2)
      (Iv.mem_mul hei.2.2.2.2.1 hcsi_raw.1))) (Iv.mem_mul hxi (Iv.mem_mul hei.2.2.2.2.2.1 halp))
  have hsvo : svo.Mem (shearVZ true v) := by
    dsimp only [svo]; rw [fadd_eq, fdivNat_eq, fscale_eq]
    have hq := Iv.mem_divNat (Iv.mem_scaleInt 11 hduyo) (by decide : 0 < 25)
    have heq : shearVZ true v = strandVZ true v + ((11 : Int) : ℝ) * unwoundVY true v / ((25 : ℕ) : ℝ) := by
      unfold shearVZ; push_cast; ring
    rw [heq]; exact Iv.mem_add heo.2.2.2.2.2.1 hq
  have hsvi : svi.Mem (shearVZ false v) := by
    dsimp only [svi]; rw [fadd_eq, fdivNat_eq, fscale_eq]
    have hq := Iv.mem_divNat (Iv.mem_scaleInt 11 hduyi) (by decide : 0 < 25)
    have heq : shearVZ false v = strandVZ false v + ((11 : Int) : ℝ) * unwoundVY false v / ((25 : ℕ) : ℝ) := by
      unfold shearVZ; push_cast; ring
    rw [heq]; exact Iv.mem_add hei.2.2.2.2.2.1 hq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1r : (rin2.hi : ℝ) * 25 < scaleR := by unfold scaleR; exact_mod_cast h1
    exact hrin2.2.trans_lt (by rw [div_lt_div_iff₀ hS (by norm_num)]; linarith)
  · have h2r : (5 : ℝ) * scaleR < (rout2.lo : ℝ) * 2 := by unfold scaleR; exact_mod_cast h2
    exact (by rw [div_lt_div_iff₀ (by norm_num) hS]; linarith : (5 : ℝ) / 2 < (rout2.lo : ℝ) / scaleR).trans_le hrout2.1
  · have h3r : (rout2.hi : ℝ) * 2 < 11 * scaleR := by unfold scaleR; exact_mod_cast h3
    exact hrout2.2.trans_lt (by rw [div_lt_div_iff₀ hS (by norm_num)]; linarith)
  · have h4r : scaleR < (dotv.lo : ℝ) := by unfold scaleR; exact_mod_cast h4
    exact ((one_lt_div hS).mpr h4r).trans_le hdot.1
  · have h5r : (4 : ℝ) * scaleR < (xo.lo : ℝ) * 5 := by unfold scaleR; exact_mod_cast h5
    exact (by rw [div_lt_div_iff₀ (by norm_num) hS]; linarith : (4 : ℝ) / 5 < (xo.lo : ℝ) / scaleR).trans_le hxo.1
  · have h6r : (4 : ℝ) * scaleR < (xi.lo : ℝ) * 5 := by unfold scaleR; exact_mod_cast h6
    exact (by rw [div_lt_div_iff₀ (by norm_num) hS]; linarith : (4 : ℝ) / 5 < (xi.lo : ℝ) / scaleR).trans_le hxi.1
  · exact (div_pos (by exact_mod_cast h7) hS).trans_le hsvo.1
  · exact (div_pos (by exact_mod_cast h8) hS).trans_le hsvi.1
  · exact (div_pos (by exact_mod_cast h9) hS).trans_le hei.2.2.2.2.2.1.1
  · by_cases hj16 : j < 16
    · left
      simp only [hj16, ↓reduceIte, ilt_eq_true_iff] at h10
      have hvle : v ≤ (16 : ℝ) * ((pi2Step128 : ℝ) / scaleR) := by
        have hstep_nn : (0 : ℝ) ≤ (pi2Step128 : ℝ) / scaleR :=
          div_nonneg (by unfold pi2Step128 piIv; norm_num) hS.le
        have hj1 : (j : ℝ) + 1 ≤ 16 := by exact_mod_cast hj16
        have h2 := hmem.2
        dsimp only [U] at h2; push_cast at h2; rw [mul_div_assoc] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right hj1 hstep_nn)
      exact ⟨hvle, (div_pos (by exact_mod_cast h10) hS).trans_le heo.2.2.2.2.2.1.1⟩
    · right
      simp only [hj16, ↓reduceIte, ilt_eq_true_iff] at h10
      exact (div_pos (by exact_mod_cast h10) hS).trans_le heo.2.2.1.1

lemma unwound_and_shear_bounds (u : ℝ) :
    (unwoundX false u - cCenter) ^ 2 + unwoundY false u ^ 2 < (1 : ℝ) / 25 ∧
    (5 : ℝ) / 2 < (unwoundX true u - cCenter) ^ 2 + unwoundY true u ^ 2 ∧
    (unwoundX true u - cCenter) ^ 2 + unwoundY true u ^ 2 < (11 : ℝ) / 2 ∧
    1 < (unwoundX true u - cCenter) * Real.cos u - unwoundY true u * Real.sin u ∧
    (4 : ℝ) / 5 < unwoundX true u ∧
    (4 : ℝ) / 5 < unwoundX false u ∧
    0 < shearVZ true u ∧
    0 < shearVZ false u := by
  rcases exists_shift_Icc_two_pi u with ⟨k, v, rfl, hv0, hv1⟩
  have hpi := unwound_shift false v k
  have hpo := unwound_shift true v k
  rw [hpi.1, hpi.2, hpo.1, hpo.2, shearVZ_add_int_two_pi true v k, shearVZ_add_int_two_pi false v k,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have h := unwound_and_shear_bounds_Icc hv0 hv1
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

lemma strandZ_nonneg_of_nonneg (o : Bool) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ strandZ o u := by
  by_cases hu0 : u = 0
  · subst hu0; rw [(strand_zero_bdy o).2.1]
  have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  rcases exists_shift_Icc_two_pi u with ⟨k, v, rfl, hv0, hv1⟩
  have hk0 : 0 ≤ k := by
    by_contra hk; push Not at hk
    have h1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    nlinarith [Real.pi_pos]
  have hshift : strandZ o (v + (k : ℝ) * (2 * Real.pi)) =
      strandZ o v + clam * ch * ((k : ℝ) * (2 * Real.pi) * cinvN) := by
    unfold strandZ; rw [fourierSin_add_int_two_pi, fourierSin_add_int_two_pi]; ring
  rw [hshift]
  have hstep_nn : 0 ≤ clam * ch * ((k : ℝ) * (2 * Real.pi) * cinvN) := by
    have hlam : 0 < clam := by unfold clam lam_num lam_den; norm_num
    have hh : 0 < ch := by unfold ch cN cb paramP paramQ b_num D11; norm_num
    have hinv : 0 < cinvN := by unfold cinvN paramP paramQ; norm_num
    have hkr : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    positivity
  suffices h0 : 0 ≤ strandZ o v by linarith
  cases o
  · have hmono : StrictMono (strandZ false) := strictMono_of_deriv_pos fun t => by
      rw [(hasDerivAt_strandZ false t).deriv]
      rcases exists_shift_Icc_two_pi t with ⟨m, w, rfl, hw0, hw1⟩
      have hper : strandVZ false (w + (m : ℝ) * (2 * Real.pi)) = strandVZ false w := by
        unfold strandVZ; rw [fourierSinDeriv_add_int_two_pi, fourierSinDeriv_add_int_two_pi]
      rw [hper]; exact (unwound_and_shear_bounds_Icc hw0 hw1).2.2.2.2.2.2.2.2.1
    have h0 := (strand_zero_bdy false).2.1
    exact h0 ▸ hmono.monotone hv0
  · rcases (unwound_and_shear_bounds_Icc hv0 hv1).2.2.2.2.2.2.2.2.2 with ⟨hvle, _⟩ | hpos
    · have h0 := (strand_zero_bdy true).2.1
      have hmono : StrictMonoOn (strandZ true) (Set.Icc 0 v) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc 0 v) ?_ fun t ht => ?_
        · exact (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_strandZ true s).continuousAt).continuousOn
        · rw [(hasDerivAt_strandZ true t).deriv]
          have ht0 : 0 ≤ t := (interior_subset ht).1
          have htv : t ≤ v := (interior_subset ht).2
          have ht2 : t ≤ 2 * Real.pi := htv.trans hv1
          rcases mem_box128 ht0 ht2 with ⟨j, hj, hmem⟩
          by_cases hj16 : j < 16
          · have hall := checkBox128_all hj
            unfold checkBox128 at hall; dsimp only at hall
            simp only [Bool.and_eq_true, hj16, ↓reduceIte, ilt_eq_true_iff] at hall
            exact (div_pos (by exact_mod_cast hall.2) scaleR_pos).trans_le
              (mem_fevalStrandFast true 1 hmem).2.2.2.2.2.1.1
          · exfalso
            have hstep_pos : (0 : ℝ) < (pi2Step128 : ℝ) / scaleR :=
              div_pos (by unfold pi2Step128 piIv; norm_num) scaleR_pos
            have hj_ge : (16 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.le_of_not_lt hj16
            have hlo := hmem.1; dsimp only at hlo; push_cast at hlo; rw [mul_div_assoc] at hlo
            have hlt : t < v := (interior_Icc (a := (0 : ℝ)) (b := v) ▸ ht).2
            nlinarith
      exact h0 ▸ hmono.monotoneOn ⟨le_rfl, hv0⟩ ⟨hv0, le_rfl⟩ hv0
    · exact hpos.le

lemma shearVZ_pos (o : Bool) (u : ℝ) : 0 < shearVZ o u := by
  cases o
  · exact (unwound_and_shear_bounds u).2.2.2.2.2.2.2
  · exact (unwound_and_shear_bounds u).2.2.2.2.2.2.1

lemma strictMono_shearZ (o : Bool) : StrictMono (shearZ o) :=
  strictMono_of_deriv_pos fun u => by
    rw [(hasDerivAt_shearZ o u).deriv]; exact shearVZ_pos o u

lemma unwound_bounds (u : ℝ) :
    (unwoundX false u - cCenter) ^ 2 + unwoundY false u ^ 2 < (1 : ℝ) / 25 ∧
    (5 : ℝ) / 2 < (unwoundX true u - cCenter) ^ 2 + unwoundY true u ^ 2 ∧
    (unwoundX true u - cCenter) ^ 2 + unwoundY true u ^ 2 < (11 : ℝ) / 2 ∧
    1 < (unwoundX true u - cCenter) * Real.cos u - unwoundY true u * Real.sin u ∧
    (4 : ℝ) / 5 < unwoundX true u ∧
    (4 : ℝ) / 5 < unwoundX false u :=
  let h := unwound_and_shear_bounds u
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

end TightKnotC22b
