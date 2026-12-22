module

public import C22b.CapCertSmall
public import C22b.CapCertOO
public import C22b.CapCertOI
public import C22b.CapCertIO


@[expose] public section

open Real Finset

namespace TightKnotC22b


def checkStrandZGeNegPt1 (o : Bool) : Bool :=
  (List.range 20).all fun k =>
    let u0 : Int := (k : Int) * (SCALE / 2)
    let u1 : Int := ((k + 1 : ℕ) : Int) * (SCALE / 2)
    ile (-SCALE) ((fevalStrandFast o 1 ⟨u0, u1⟩).pz.lo * 10)

def checkStrandXGeZero (o : Bool) : Bool :=
  (List.range 20).all fun k =>
    let u0 : Int := (k : Int) * (SCALE / 2)
    let u1 : Int := ((k + 1 : ℕ) : Int) * (SCALE / 2)
    ile 0 (fevalStrandFast o 1 ⟨u0, u1⟩).px.lo

def checkStrandXNegLeZero (o : Bool) : Bool :=
  (List.range 20).all fun k =>
    let u0 : Int := -(((k + 1 : ℕ) : Int) * (SCALE / 2))
    let u1 : Int := -((k : Int) * (SCALE / 2))
    ile (fevalStrandFast o (-1) ⟨u0, u1⟩).px.hi 0

private lemma strand_xneg_decide :
    (checkStrandXNegLeZero true = true) ∧ (checkStrandXNegLeZero false = true) := by
  decide +kernel

private lemma z_bounds_decide :
    (2 * SCALE < (fsub (fscale 10 zSlopeIv) (zDevBoundIv true)).lo) ∧
    (2 * SCALE < (fsub (fscale 10 zSlopeIv) (zDevBoundIv false)).lo) ∧
    (0 < zSlopeIv.lo) ∧
    (checkStrandZGeNegPt1 true = true) ∧
    (checkStrandZGeNegPt1 false = true) ∧
    (checkStrandXGeZero true = true) ∧
    (checkStrandXGeZero false = true) ∧
    (30 * SCALE < (fmul (fscale 32 piIv) zSlopeIv).lo) ∧
    ((capX2Top_iv false).hi < -2 * SCALE) ∧
    ((capX2Top_iv true).hi < -4 * SCALE) ∧
    (((evCap0 true).px.mul capCosDelta_iv).lo > 4 * SCALE) ∧
    (((evCap0 false).px.mul capCosDelta_iv).lo > 2 * SCALE) ∧
    ((((evCap0 false).px.mul capCosDelta_iv).sub ((capY_iv false).mul capSinDelta_iv)).lo > 2 * SCALE) := by
  decide +kernel

private lemma mem_zSlopeIv_cap : zSlopeIv.Mem (clam * ch * cinvN) :=
  Iv.mem_mul (Iv.mem_mul mem_lam_iv mem_h_iv) mem_invN_iv

lemma strandZ_gt_two_of_ten_le (o : Bool) {u : ℝ} (hu : 10 ≤ u) : 2 < strandZ o u := by
  have hS : 0 < scaleR := scaleR_pos
  have hslope_pos : 0 < clam * ch * cinvN :=
    (div_pos (by exact_mod_cast z_bounds_decide.2.2.1) hS).trans_le mem_zSlopeIv_cap.1
  have hdev := (abs_le.mp (abs_strandZ_dev_le o u)).1
  have hlo_gt : 2 * SCALE < (fsub (fscale 10 zSlopeIv) (zDevBoundIv o)).lo := by
    cases o <;> [exact z_bounds_decide.2.1; exact z_bounds_decide.1]
  have hlo_eq : (fsub (fscale 10 zSlopeIv) (zDevBoundIv o)).lo = 10 * zSlopeIv.lo - (zDevBoundIv o).hi := by
    rw [fsub_eq, fscale_eq]; rfl
  rw [hlo_eq] at hlo_gt
  have h1 : (2 : ℝ) * scaleR < (10 : ℝ) * (zSlopeIv.lo : ℝ) - ((zDevBoundIv o).hi : ℝ) := by
    unfold scaleR; exact_mod_cast hlo_gt
  have hgt2 : (2 : ℝ) < 10 * ((zSlopeIv.lo : ℝ) / scaleR) - ((zDevBoundIv o).hi : ℝ) / scaleR := by
    rw [← mul_div_assoc, ← sub_div, lt_div_iff₀ hS]; exact h1
  have hslope_ge : (zSlopeIv.lo : ℝ) / scaleR ≤ clam * ch * cinvN := mem_zSlopeIv_cap.1
  have hlin : 10 * (clam * ch * cinvN) ≤ clam * ch * cinvN * u := by
    nlinarith only [hu, hslope_pos]
  linarith only [hdev, hgt2, hslope_ge, hlin]

lemma strandZOf_ge_strandZ (o : Bool) (cs : Int) (u : ℝ) : strandZ o u ≤ strandZOf o cs u := by
  unfold strandZOf; split_ifs
  · exact le_rfl
  · linarith [z2Off_pos]

lemma strandZ_ge_neg_pt1 (o : Bool) {u : ℝ} (hu : 0 ≤ u) : -(1 : ℝ) / 10 ≤ strandZ o u := by
  by_cases h10 : 10 ≤ u
  · linarith [strandZ_gt_two_of_ten_le o h10]
  · push Not at h10
    have hchk : checkStrandZGeNegPt1 o = true := by
      cases o <;> [exact z_bounds_decide.2.2.2.2.1; exact z_bounds_decide.2.2.2.1]
    set k : ℕ := Nat.floor (2 * u)
    have hk_lt : k < 20 := by rw [Nat.floor_lt (by linarith)]; norm_cast; linarith
    have hk_lo : (k : ℝ) ≤ 2 * u := Nat.floor_le (by linarith)
    have hk_hi : 2 * u < ((k + 1 : ℕ) : ℝ) := by have := Nat.lt_floor_add_one (2 * u); push_cast; linarith
    have hall := List.all_eq_true.mp hchk k (List.mem_range.mpr hk_lt)
    dsimp only at hall; rw [ile_eq_true_iff] at hall
    have hS : 0 < scaleR := scaleR_pos
    have hhalf : ((SCALE / 2 : Int) : ℝ) / scaleR = (1 : ℝ) / 2 := by unfold scaleR SCALE; norm_num
    have hu_mem : (⟨(k : Int) * (SCALE / 2), ((k + 1 : ℕ) : Int) * (SCALE / 2)⟩ : Iv).Mem u := by
      unfold Iv.Mem; dsimp only; push_cast at hk_hi ⊢
      rw [mul_div_assoc, mul_div_assoc, hhalf]; constructor <;> linarith
    have hst := (mem_fevalStrandFast o 1 hu_mem).2.2.1
    have h1 : -(1 : ℝ) * scaleR ≤ (((fevalStrandFast o 1
        ⟨(k : Int) * (SCALE / 2), ((k + 1 : ℕ) : Int) * (SCALE / 2)⟩).pz.lo : ℝ)) * 10 := by
      unfold scaleR; exact_mod_cast hall
    have h2 : -(1 : ℝ) / 10 ≤ (((fevalStrandFast o 1
        ⟨(k : Int) * (SCALE / 2), ((k + 1 : ℕ) : Int) * (SCALE / 2)⟩).pz.lo : ℝ)) / scaleR := by
      rw [div_le_div_iff₀ (by norm_num) hS]; linarith
    exact h2.trans (by simpa [strandZOf] using hst.1)

lemma strandX_one_nonneg (o : Bool) {u : ℝ} (hu0 : 0 ≤ u) (hu10 : u < 10) : 0 ≤ strandX o 1 u := by
  have hchk : checkStrandXGeZero o = true := by
    cases o <;> [exact z_bounds_decide.2.2.2.2.2.2.1; exact z_bounds_decide.2.2.2.2.2.1]
  set k : ℕ := Nat.floor (2 * u)
  have hk_lt : k < 20 := by rw [Nat.floor_lt (by linarith)]; norm_cast; linarith
  have hk_lo : (k : ℝ) ≤ 2 * u := Nat.floor_le (by linarith)
  have hk_hi : 2 * u < ((k + 1 : ℕ) : ℝ) := by have := Nat.lt_floor_add_one (2 * u); push_cast; linarith
  have hall := List.all_eq_true.mp hchk k (List.mem_range.mpr hk_lt)
  dsimp only at hall; rw [ile_eq_true_iff] at hall
  have hhalf : ((SCALE / 2 : Int) : ℝ) / scaleR = (1 : ℝ) / 2 := by unfold scaleR SCALE; norm_num
  have hu_mem : (⟨(k : Int) * (SCALE / 2), ((k + 1 : ℕ) : Int) * (SCALE / 2)⟩ : Iv).Mem u := by
    unfold Iv.Mem; dsimp only; push_cast at hk_hi ⊢
    rw [mul_div_assoc, mul_div_assoc, hhalf]; constructor <;> linarith
  have hst := (mem_fevalStrandFast o 1 hu_mem).1
  have h0 : (0 : ℝ) ≤ ((fevalStrandFast o 1 ⟨(k : Int) * (SCALE / 2), ((k + 1 : ℕ) : Int) * (SCALE / 2)⟩).px.lo : ℝ) / scaleR :=
    div_nonneg (by exact_mod_cast hall) scaleR_pos.le
  exact h0.trans hst.1

lemma strandX_neg_nonpos (o : Bool) {v : ℝ} (hv0 : 0 ≤ v) (hv10 : v < 10) :
    strandX o (-1) (-v) ≤ 0 := by
  have hchk : checkStrandXNegLeZero o = true := by
    cases o <;> [exact strand_xneg_decide.2; exact strand_xneg_decide.1]
  set k : ℕ := Nat.floor (2 * v)
  have hk_lt : k < 20 := by rw [Nat.floor_lt (by linarith)]; norm_cast; linarith
  have hk_lo : (k : ℝ) ≤ 2 * v := Nat.floor_le (by linarith)
  have hk_hi : 2 * v < ((k + 1 : ℕ) : ℝ) := by have := Nat.lt_floor_add_one (2 * v); push_cast; linarith
  have hall := List.all_eq_true.mp hchk k (List.mem_range.mpr hk_lt)
  dsimp only at hall; rw [ile_eq_true_iff] at hall
  have hhalf : ((SCALE / 2 : Int) : ℝ) / scaleR = (1 : ℝ) / 2 := by unfold scaleR SCALE; norm_num
  have hu_mem : (⟨-(((k + 1 : ℕ) : Int) * (SCALE / 2)), -((k : Int) * (SCALE / 2))⟩ : Iv).Mem (-v) := by
    unfold Iv.Mem; dsimp only; push_cast at hk_hi ⊢
    rw [neg_div, neg_div, mul_div_assoc, mul_div_assoc, hhalf]; constructor <;> linarith
  have hst := (mem_fevalStrandFast o (-1) hu_mem).1
  have h0 : ((fevalStrandFast o (-1) ⟨-(((k + 1 : ℕ) : Int) * (SCALE / 2)), -((k : Int) * (SCALE / 2))⟩).px.hi : ℝ) / scaleR ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hall) scaleR_pos.le
  exact hst.2.trans h0

lemma paramZ_gt_thirty {n : ℕ} (hn : 1 ≤ n) : 30 < paramZ n := by
  have hS : 0 < scaleR := scaleR_pos
  have hm : (fmul (fscale 32 piIv) zSlopeIv).Mem (32 * Real.pi * (clam * ch * cinvN)) := by
    rw [fmul_eq, fscale_eq]
    simpa using Iv.mem_mul (Iv.mem_scaleInt 32 mem_piIv) mem_zSlopeIv_cap
  have h1 : (30 : ℝ) * scaleR < ((fmul (fscale 32 piIv) zSlopeIv).lo : ℝ) := by
    unfold scaleR; exact_mod_cast z_bounds_decide.2.2.2.2.2.2.2.1
  have h30 : (30 : ℝ) < 32 * Real.pi * (clam * ch * cinvN) :=
    ((lt_div_iff₀ hS).mpr h1).trans_le hm.1
  have heq : paramZ n = (n : ℝ) * (32 * Real.pi * (clam * ch * cinvN)) := by
    simp only [paramZ, cinvN, paramP, paramQ]; push_cast; ring
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [heq]; nlinarith

lemma paramZ_gt_twenty {n : ℕ} (hn : 1 ≤ n) : 20 < paramZ n := by
  linarith [paramZ_gt_thirty hn]

lemma bfPos1_z_nonpos (o : Bool) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o) :
    bfPos1 o φ 2 ≤ 0 := by
  simp only [bfPos1, PiLp.toLp_apply, Matrix.cons_val]
  have hsin : Real.sin φ ≤ Real.sin (capΘ o) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (capΘ_lt_pi_half o).le hφ1
  nlinarith [capQ_pos o]

lemma bfPos1_z_ge_neg_capZ (o : Bool) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o) :
    -capZ o ≤ bfPos1 o φ 2 := by
  simp only [bfPos1, PiLp.toLp_apply, Matrix.cons_val]
  rw [capZ_eq_mul_sin]
  have hsin0 : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [capΘ_lt_pi_half o, Real.pi_pos])
  nlinarith [capQ_pos o]

lemma bfPos_z_le_z2Off (o : Bool) (cs : Int) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o) :
    bfPos o cs φ 2 ≤ if cs = 1 then 0 else z2Off := by
  unfold bfPos; split_ifs
  · exact bfPos1_z_nonpos o hφ0 hφ1
  · change bfPos1 o φ 2 + z2Off ≤ z2Off; linarith [bfPos1_z_nonpos o hφ0 hφ1]

lemma bfPos_z_ge_neg_capZ (o : Bool) (cs : Int) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o) :
    -capZ o ≤ bfPos o cs φ 2 := by
  unfold bfPos; split_ifs
  · exact bfPos1_z_ge_neg_capZ o hφ0 hφ1
  · change -capZ o ≤ bfPos1 o φ 2 + z2Off; linarith [bfPos1_z_ge_neg_capZ o hφ0 hφ1, z2Off_pos]

private lemma norm_gt_two_of_coord_gt_two {p q : R3} (i : Fin 3) (h : 2 < |p i - q i|) :
    2 < ‖p - q‖ := by
  have h1 : |p i - q i| ≤ ‖p - q‖ := by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (p - q) i
  linarith

private lemma dist_bf_strand_pos (o_bf o_st : Bool) {cs_st : Int} (hcs : cs_st = 1 ∨ cs_st = -1)
    {φ u : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o_bf)
    (hu_lo : if cs_st = 1 then 0 ≤ u else -(2 * Real.pi) ≤ u)
    (hArc : o_bf = o_st ∧ cs_st = 1 →
      Real.pi ≤ capQ o_bf * (capΘ o_bf - φ) + vMaxReal o_bf * u) :
    2 < ‖bfPos o_bf 1 φ - strandPos o_st cs_st u‖ := by
  by_cases h10 : 10 ≤ u
  · apply norm_gt_two_of_coord_gt_two 2
    have hbz : bfPos o_bf 1 φ 2 ≤ 0 := bfPos1_z_nonpos o_bf hφ0 hφ1
    have hsz : 2 < strandZOf o_st cs_st u := lt_of_lt_of_le (strandZ_gt_two_of_ten_le o_st h10) (strandZOf_ge_strandZ o_st cs_st u)
    have hst2 : strandPos o_st cs_st u 2 = strandZOf o_st cs_st u := rfl
    rw [hst2, abs_of_neg (by linarith)]; linarith
  · push Not at h10
    have hφ_mem : (⟨0, (capθ_iv o_bf).hi⟩ : Iv).Mem φ :=
      ⟨by simpa using hφ0, hφ1.trans (mem_capθ o_bf).2⟩
    have hu10_le : u ≤ ((10 * SCALE : Int) : ℝ) / scaleR := by
      unfold scaleR; push_cast; rw [mul_div_cancel_right₀ _ (by unfold SCALE; norm_num)]; exact h10.le
    have h2pi_lo : ((-1768559438007112 : Int) : ℝ) / scaleR ≤ -(2 * Real.pi) := by
      have hpi := mem_piIv.2
      have heq : ((-1768559438007112 : Int) : ℝ) / scaleR = -(2 * ((piIv.hi : ℝ) / scaleR)) := by
        unfold piIv; push_cast; ring
      rw [heq]; linarith
    have hsq : 4 < ‖bfPos o_bf 1 φ - strandPos o_st cs_st u‖ ^ 2 := by
      rcases hcs with rfl | rfl
      · simp only [↓reduceIte] at hu_lo
        have hu_mem : (⟨0, 10 * SCALE⟩ : Iv).Mem u := ⟨by simpa using hu_lo, hu10_le⟩
        cases o_bf <;> cases o_st
        · exact capCert_II_pos φ u hφ_mem hu_mem (fun _ => hArc ⟨rfl, rfl⟩) hφ1
        · exact capCert_IO_pos φ u hφ_mem hu_mem (fun h => Bool.noConfusion h) hφ1
        · exact capCert_OI_pos φ u hφ_mem hu_mem (fun h => Bool.noConfusion h) hφ1
        · exact capCert_OO_pos φ u hφ_mem hu_mem (fun _ => hArc ⟨rfl, rfl⟩) hφ1
      · simp only [show ¬((-1 : Int) = 1) by decide, ↓reduceIte] at hu_lo
        have hu_mem : (⟨-1768559438007112, 10 * SCALE⟩ : Iv).Mem u := ⟨h2pi_lo.trans hu_lo, hu10_le⟩
        cases o_bf <;> cases o_st
        · exact capCert_II_neg φ u hφ_mem hu_mem (fun h => Bool.noConfusion h) hφ1
        · exact capCert_IO_neg φ u hφ_mem hu_mem (fun h => Bool.noConfusion h) hφ1
        · exact capCert_OI_neg φ u hφ_mem hu_mem (fun h => Bool.noConfusion h) hφ1
        · exact capCert_OO_neg φ u hφ_mem hu_mem (fun h => Bool.noConfusion h) hφ1
    nlinarith [norm_nonneg (bfPos o_bf 1 φ - strandPos o_st cs_st u)]

lemma dist_bf_strand_gt_two (o_bf o_st : Bool) {cs_bf cs_st : Int}
    (h1 : cs_bf = 1 ∨ cs_bf = -1) (h2 : cs_st = 1 ∨ cs_st = -1)
    {φ u : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o_bf) (hu0 : 0 ≤ u)
    (hArc : o_bf = o_st ∧ cs_bf = cs_st →
      Real.pi ≤ capQ o_bf * (capΘ o_bf - φ) + vMaxReal o_bf * u) :
    2 < ‖bfPos o_bf cs_bf φ - strandPos o_st cs_st u‖ := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact dist_bf_strand_pos o_bf o_st (Or.inl rfl) hφ0 hφ1 (by simpa using hu0) (fun h => hArc ⟨h.1, rfl⟩)
  · exact dist_bf_strand_pos o_bf o_st (Or.inr rfl) hφ0 hφ1 (by simp; linarith [Real.pi_pos]) (fun h => by omega)
  · rw [bfPos_neg, show strandPos o_st 1 u = screwPi (strandPos o_st (-1) (u - 2 * Real.pi)) by
      rw [screwPi_strandPos_neg, sub_add_cancel], norm_screwPi_sub]
    exact dist_bf_strand_pos o_bf o_st (Or.inr rfl) hφ0 hφ1 (by simp; linarith) (fun h => by omega)
  · rw [bfPos_neg, ← screwPi_strandPos_one o_st u, norm_screwPi_sub]
    exact dist_bf_strand_pos o_bf o_st (Or.inl rfl) hφ0 hφ1 (by simpa using hu0) (fun h => hArc ⟨h.1, rfl⟩)

lemma dist_tf_strand_gt_two (n : ℕ) (o_bf o_st : Bool) {cs_bf cs_st : Int}
    (h1 : cs_bf = 1 ∨ cs_bf = -1) (h2 : cs_st = 1 ∨ cs_st = -1)
    {φ u : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o_bf) (hu1 : u ≤ paramU n)
    (hArc : o_bf = o_st ∧ cs_bf = cs_st →
      Real.pi ≤ capQ o_bf * (capΘ o_bf - φ) + vMaxReal o_bf * (paramU n - u)) :
    2 < ‖tfPos n o_bf cs_bf φ - strandPos o_st cs_st u‖ := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · rw [← norm_tauTop_sub n, tfPos_one, tfPos1, tauTop_invol, tauTop_strandPos_one]
    exact dist_bf_strand_pos o_bf o_st (Or.inl rfl) hφ0 hφ1 (by simp; linarith) (fun h => hArc ⟨h.1, rfl⟩)
  · rw [← norm_tauTop_sub n, tfPos_one, tfPos1, tauTop_invol, tauTop_strandPos_neg]
    exact dist_bf_strand_pos o_bf o_st (Or.inr rfl) hφ0 hφ1 (by simp; linarith) (fun h => by omega)
  · rw [tfPos_neg, show strandPos o_st 1 u = screwPi (strandPos o_st (-1) (u - 2 * Real.pi)) by
      rw [screwPi_strandPos_neg, sub_add_cancel], norm_screwPi_sub,
      ← norm_tauTop_sub n, tfPos1, tauTop_invol, tauTop_strandPos_neg,
      show paramU n - 2 * Real.pi - (u - 2 * Real.pi) = paramU n - u by ring]
    exact dist_bf_strand_pos o_bf o_st (Or.inr rfl) hφ0 hφ1 (by simp; linarith [Real.pi_pos]) (fun h => by omega)
  · rw [tfPos_neg, ← screwPi_strandPos_one o_st u, norm_screwPi_sub,
      ← norm_tauTop_sub n, tfPos1, tauTop_invol, tauTop_strandPos_one]
    exact dist_bf_strand_pos o_bf o_st (Or.inl rfl) hφ0 hφ1 (by simp; linarith) (fun h => hArc ⟨h.1, rfl⟩)


private lemma bfPos_neg_x_lt_neg_two (o : Bool) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o) :
    bfPos o (-1) φ 0 < -2 := by
  have hcos_le : Real.cos φ ≤ 1 := Real.cos_le_one φ
  have hcos_ge : capCz o ≤ Real.cos φ := by
    rw [show capCz o = Real.cos (capΘ o) from (Real.cos_arccos (by linarith [capCz_pos o]) (by linarith [capCz_lt_one o])).symm]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hφ0 (by linarith [capΘ_lt_pi_half o, Real.pi_pos]) hφ1
  change -(capX o * Real.cos capDelta + capSgnPy o * capQ o * (capCz o - Real.cos φ) * Real.sin capDelta) < -2
  cases o
  · have hmul : 2 < capX false * Real.cos capDelta := by
      have hm := Iv.mem_mul (mem_capX false) mem_capCosSinDelta.1
      have h1 : (2 : ℝ) * scaleR < (((evCap0 false).px.mul capCosDelta_iv).lo : ℝ) := by
        unfold scaleR; exact_mod_cast z_bounds_decide.2.2.2.2.2.2.2.2.2.2.2.1
      exact ((lt_div_iff₀ scaleR_pos).mpr h1).trans_le hm.1
    have hy_nn : 0 ≤ capSgnPy false * capQ false * (capCz false - Real.cos φ) := by
      unfold capSgnPy; simp; nlinarith [capQ_pos false]
    nlinarith [sin_capDelta_pos]
  · have hbot := capX2Bot_out_lt_neg_three
    have hle : -capY true ≤ capSgnPy true * capQ true * (capCz true - Real.cos φ) := by
      unfold capY capSgnPy; simp; nlinarith [capQ_pos true]
    unfold capX2Bot rotPiDX at hbot
    nlinarith [sin_capDelta_pos]

private lemma tfPos_neg_x_lt_neg_two (n : ℕ) (o : Bool) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o) :
    tfPos n o (-1) φ 0 < -2 := by
  have hcos_le : Real.cos φ ≤ 1 := Real.cos_le_one φ
  have hcos_ge : capCz o ≤ Real.cos φ := by
    rw [show capCz o = Real.cos (capΘ o) from (Real.cos_arccos (by linarith [capCz_pos o]) (by linarith [capCz_lt_one o])).symm]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hφ0 (by linarith [capΘ_lt_pi_half o, Real.pi_pos]) hφ1
  change -(capX o * Real.cos capDelta + -(capSgnPy o * capQ o * (capCz o - Real.cos φ)) * Real.sin capDelta) < -2
  cases o
  · have htop : capX2Top false < -2 := by
      have h1 : ((capX2Top_iv false).hi : ℝ) < (-2 : ℝ) * scaleR := by
        unfold scaleR; exact_mod_cast z_bounds_decide.2.2.2.2.2.2.2.2.1
      exact (mem_capX2Top false).2.trans_lt ((div_lt_iff₀ scaleR_pos).mpr h1)
    have hge : capY false ≤ -(capSgnPy false * capQ false * (capCz false - Real.cos φ)) := by
      unfold capY capSgnPy; simp; nlinarith [capQ_pos false]
    unfold capX2Top rotPiDX at htop
    nlinarith [sin_capDelta_pos]
  · have hmul : 4 < capX true * Real.cos capDelta := by
      have hm := Iv.mem_mul (mem_capX true) mem_capCosSinDelta.1
      have h1 : (4 : ℝ) * scaleR < (((evCap0 true).px.mul capCosDelta_iv).lo : ℝ) := by
        unfold scaleR; exact_mod_cast z_bounds_decide.2.2.2.2.2.2.2.2.2.2.1
      exact ((lt_div_iff₀ scaleR_pos).mpr h1).trans_le hm.1
    have hy_nn : 0 ≤ -(capSgnPy true * capQ true * (capCz true - Real.cos φ)) := by
      unfold capSgnPy; simp; nlinarith [capQ_pos true]
    nlinarith [sin_capDelta_pos]

lemma dist_bf_bf_gt_two {o1 o2 : Bool} {cs1 cs2 : Int}
    (h1 : cs1 = 1 ∨ cs1 = -1) (h2 : cs2 = 1 ∨ cs2 = -1)
    (hne : ¬(o1 = o2 ∧ cs1 = cs2)) {φ1 φ2 : ℝ}
    (h1a : 0 ≤ φ1) (h1b : φ1 ≤ capΘ o1) (h2a : 0 ≤ φ2) (h2b : φ2 ≤ capΘ o2) :
    2 < ‖bfPos o1 cs1 φ1 - bfPos o2 cs2 φ2‖ := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · apply norm_gt_two_of_coord_gt_two 0
    cases o1 <;> cases o2
    · exact absurd ⟨rfl, rfl⟩ hne
    · change 2 < |capX false - capX true|; rw [abs_of_neg (by linarith [capX_sep_gt_two])]; linarith [capX_sep_gt_two]
    · change 2 < |capX true - capX false|; rw [abs_of_pos (by linarith [capX_sep_gt_two])]; linarith [capX_sep_gt_two]
    · exact absurd ⟨rfl, rfl⟩ hne
  · apply norm_gt_two_of_coord_gt_two 0
    have hx1 : 2 < bfPos o1 1 φ1 0 := by
      simp only [bfPos_one, bfPos1, PiLp.toLp_apply, Matrix.cons_val_zero]
      cases o1 <;> [exact capX_in_gt_two; linarith [capX_out_gt_four]]
    have hx2 : bfPos o2 (-1) φ2 0 < -2 := bfPos_neg_x_lt_neg_two o2 h2a h2b
    rw [abs_of_pos (by linarith)]; linarith
  · apply norm_gt_two_of_coord_gt_two 0
    have hx1 : bfPos o1 (-1) φ1 0 < -2 := bfPos_neg_x_lt_neg_two o1 h1a h1b
    have hx2 : 2 < bfPos o2 1 φ2 0 := by
      simp only [bfPos_one, bfPos1, PiLp.toLp_apply, Matrix.cons_val_zero]
      cases o2 <;> [exact capX_in_gt_two; linarith [capX_out_gt_four]]
    rw [abs_of_neg (by linarith)]; linarith
  · rw [bfPos_neg, bfPos_neg, norm_screwPi_sub]
    apply norm_gt_two_of_coord_gt_two 0
    cases o1 <;> cases o2
    · exact absurd ⟨rfl, rfl⟩ hne
    · change 2 < |capX false - capX true|; rw [abs_of_neg (by linarith [capX_sep_gt_two])]; linarith [capX_sep_gt_two]
    · change 2 < |capX true - capX false|; rw [abs_of_pos (by linarith [capX_sep_gt_two])]; linarith [capX_sep_gt_two]
    · exact absurd ⟨rfl, rfl⟩ hne

lemma dist_tf_tf_gt_two (n : ℕ) {o1 o2 : Bool} {cs1 cs2 : Int}
    (h1 : cs1 = 1 ∨ cs1 = -1) (h2 : cs2 = 1 ∨ cs2 = -1)
    (hne : ¬(o1 = o2 ∧ cs1 = cs2)) {φ1 φ2 : ℝ}
    (h1a : 0 ≤ φ1) (h1b : φ1 ≤ capΘ o1) (h2a : 0 ≤ φ2) (h2b : φ2 ≤ capΘ o2) :
    2 < ‖tfPos n o1 cs1 φ1 - tfPos n o2 cs2 φ2‖ := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · rw [← norm_tauTop_sub n, tfPos_one, tfPos_one, tfPos1, tfPos1, tauTop_invol, tauTop_invol]
    exact dist_bf_bf_gt_two (Or.inl rfl) (Or.inl rfl) hne h1a h1b h2a h2b
  · apply norm_gt_two_of_coord_gt_two 0
    have hx1 : 2 < tfPos n o1 1 φ1 0 := by
      simp only [tfPos_one, tfPos1, tauTop, bfPos1, PiLp.toLp_apply, Matrix.cons_val_zero]
      cases o1 <;> [exact capX_in_gt_two; linarith [capX_out_gt_four]]
    have hx2 : tfPos n o2 (-1) φ2 0 < -2 := tfPos_neg_x_lt_neg_two n o2 h2a h2b
    rw [abs_of_pos (by linarith)]; linarith
  · apply norm_gt_two_of_coord_gt_two 0
    have hx1 : tfPos n o1 (-1) φ1 0 < -2 := tfPos_neg_x_lt_neg_two n o1 h1a h1b
    have hx2 : 2 < tfPos n o2 1 φ2 0 := by
      simp only [tfPos_one, tfPos1, tauTop, bfPos1, PiLp.toLp_apply, Matrix.cons_val_zero]
      cases o2 <;> [exact capX_in_gt_two; linarith [capX_out_gt_four]]
    rw [abs_of_neg (by linarith)]; linarith
  · rw [tfPos_neg, tfPos_neg, norm_screwPi_sub, ← norm_tauTop_sub n, tfPos1, tfPos1, tauTop_invol, tauTop_invol]
    exact dist_bf_bf_gt_two (Or.inl rfl) (Or.inl rfl) (fun h => hne ⟨h.1, rfl⟩) h1a h1b h2a h2b

lemma dist_tv_tv_gt_two (n : ℕ) {o1 o2 : Bool} {cs1 cs2 : Int}
    (h1 : cs1 = 1 ∨ cs1 = -1) (h2 : cs2 = 1 ∨ cs2 = -1)
    (hne : ¬(o1 = o2 ∧ cs1 = cs2)) (s1 s2 : ℝ) :
    2 < ‖tvPos n o1 cs1 s1 - tvPos n o2 cs2 s2‖ := by
  have hxt2 : ∀ o, capX2Top o < -2 := fun o => by
    cases o
    · have h1 : ((capX2Top_iv false).hi : ℝ) < (-2 : ℝ) * scaleR := by
        unfold scaleR; exact_mod_cast z_bounds_decide.2.2.2.2.2.2.2.2.1
      exact (mem_capX2Top false).2.trans_lt ((div_lt_iff₀ scaleR_pos).mpr h1)
    · have h1 : ((capX2Top_iv true).hi : ℝ) < (-4 : ℝ) * scaleR := by
        unfold scaleR; exact_mod_cast z_bounds_decide.2.2.2.2.2.2.2.2.2.1
      linarith [(mem_capX2Top true).2.trans_lt ((div_lt_iff₀ scaleR_pos).mpr h1)]
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · apply norm_gt_two_of_coord_gt_two 0
    cases o1 <;> cases o2
    · exact absurd ⟨rfl, rfl⟩ hne
    · change 2 < |capX false - capX true|; rw [abs_of_neg (by linarith [capX_sep_gt_two])]; linarith [capX_sep_gt_two]
    · change 2 < |capX true - capX false|; rw [abs_of_pos (by linarith [capX_sep_gt_two])]; linarith [capX_sep_gt_two]
    · exact absurd ⟨rfl, rfl⟩ hne
  · apply norm_gt_two_of_coord_gt_two 0
    have hx1 : 2 < capX o1 := by cases o1 <;> [exact capX_in_gt_two; linarith [capX_out_gt_four]]
    have hx2 := hxt2 o2
    change 2 < |capX o1 - capX2Top o2|; rw [abs_of_pos (by linarith)]; linarith
  · apply norm_gt_two_of_coord_gt_two 0
    have hx1 := hxt2 o1
    have hx2 : 2 < capX o2 := by cases o2 <;> [exact capX_in_gt_two; linarith [capX_out_gt_four]]
    change 2 < |capX2Top o1 - capX o2|; rw [abs_of_neg (by linarith)]; linarith
  · have hrew : ∀ o s, tvPos n o (-1) s = screwPi (WithLp.toLp 2 ![capX o, capY o, paramZ n + capZ o + s]) := fun o s => by
      ext i; fin_cases i <;> simp [tvPos, screwPi, capX2Top, capY2Top, rotPiDX, rotPiDY, capDelta]; ring
    rw [hrew o1 s1, hrew o2 s2, norm_screwPi_sub]
    apply norm_gt_two_of_coord_gt_two 0
    cases o1 <;> cases o2
    · exact absurd ⟨rfl, rfl⟩ hne
    · change 2 < |capX false - capX true|; rw [abs_of_neg (by linarith [capX_sep_gt_two])]; linarith [capX_sep_gt_two]
    · change 2 < |capX true - capX false|; rw [abs_of_pos (by linarith [capX_sep_gt_two])]; linarith [capX_sep_gt_two]
    · exact absurd ⟨rfl, rfl⟩ hne

lemma dist_tv_tf_diff_gt_two (n : ℕ) {o1 o2 : Bool} {cs1 cs2 : Int}
    (h1 : cs1 = 1 ∨ cs1 = -1) (h2 : cs2 = 1 ∨ cs2 = -1)
    (hne : ¬(o1 = o2 ∧ cs1 = cs2)) {s φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o2) :
    2 < ‖tvPos n o1 cs1 s - tfPos n o2 cs2 φ‖ := by
  have hxt2 : ∀ o, capX2Top o < -2 := fun o => by
    cases o
    · have h1 : ((capX2Top_iv false).hi : ℝ) < (-2 : ℝ) * scaleR := by
        unfold scaleR; exact_mod_cast z_bounds_decide.2.2.2.2.2.2.2.2.1
      exact (mem_capX2Top false).2.trans_lt ((div_lt_iff₀ scaleR_pos).mpr h1)
    · have h1 : ((capX2Top_iv true).hi : ℝ) < (-4 : ℝ) * scaleR := by
        unfold scaleR; exact_mod_cast z_bounds_decide.2.2.2.2.2.2.2.2.2.1
      linarith [(mem_capX2Top true).2.trans_lt ((div_lt_iff₀ scaleR_pos).mpr h1)]
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · apply norm_gt_two_of_coord_gt_two 0
    cases o1 <;> cases o2
    · exact absurd ⟨rfl, rfl⟩ hne
    · change 2 < |capX false - capX true|; rw [abs_of_neg (by linarith [capX_sep_gt_two])]; linarith [capX_sep_gt_two]
    · change 2 < |capX true - capX false|; rw [abs_of_pos (by linarith [capX_sep_gt_two])]; linarith [capX_sep_gt_two]
    · exact absurd ⟨rfl, rfl⟩ hne
  · apply norm_gt_two_of_coord_gt_two 0
    have hx1 : 2 < capX o1 := by cases o1 <;> [exact capX_in_gt_two; linarith [capX_out_gt_four]]
    have hx2 := tfPos_neg_x_lt_neg_two n o2 hφ0 hφ1
    change 2 < |capX o1 - tfPos n o2 (-1) φ 0|; rw [abs_of_pos (by linarith)]; linarith
  · apply norm_gt_two_of_coord_gt_two 0
    have hx1 := hxt2 o1
    have hx2 : 2 < capX o2 := by cases o2 <;> [exact capX_in_gt_two; linarith [capX_out_gt_four]]
    change 2 < |capX2Top o1 - capX o2|; rw [abs_of_neg (by linarith)]; linarith
  · have hrew : tvPos n o1 (-1) s = screwPi (WithLp.toLp 2 ![capX o1, capY o1, paramZ n + capZ o1 + s]) := by
      ext i; fin_cases i <;> simp [tvPos, screwPi, capX2Top, capY2Top, rotPiDX, rotPiDY, capDelta]; ring
    rw [hrew, tfPos_neg, norm_screwPi_sub]
    apply norm_gt_two_of_coord_gt_two 0
    cases o1 <;> cases o2
    · exact absurd ⟨rfl, rfl⟩ hne
    · change 2 < |capX false - capX true|; rw [abs_of_neg (by linarith [capX_sep_gt_two])]; linarith [capX_sep_gt_two]
    · change 2 < |capX true - capX false|; rw [abs_of_pos (by linarith [capX_sep_gt_two])]; linarith [capX_sep_gt_two]
    · exact absurd ⟨rfl, rfl⟩ hne

lemma dist_br_br_gt_two (s1 s2 : ℝ) : 2 < ‖brPos true s1 - brPos false s2‖ := by
  rw [screwPi_brPos_eq, screwPi_brPos_eq, norm_screwPi_sub]
  apply norm_gt_two_of_coord_gt_two 0
  change 2 < |capX true - capX false|
  rw [abs_of_pos (by linarith [capX_sep_gt_two])]; linarith [capX_sep_gt_two]

lemma dist_br_bf_diff_gt_two {o1 o2 : Bool} {cs2 : Int} (h2 : cs2 = 1 ∨ cs2 = -1)
    (hne : ¬(o1 = o2 ∧ cs2 = -1)) (s φ : ℝ) :
    2 < ‖brPos o1 s - bfPos o2 cs2 φ‖ := by
  rcases h2 with rfl | rfl
  · apply norm_gt_two_of_coord_gt_two 0
    have hx1 : capX2Bot o1 < -2 := by cases o1 <;> [exact capX2Bot_in_lt_neg_two; linarith [capX2Bot_out_lt_neg_three]]
    have hx2 : 2 < capX o2 := by cases o2 <;> [exact capX_in_gt_two; linarith [capX_out_gt_four]]
    change 2 < |capX2Bot o1 - capX o2|; rw [abs_of_neg (by linarith)]; linarith
  · rw [screwPi_brPos_eq, bfPos_neg, norm_screwPi_sub]
    apply norm_gt_two_of_coord_gt_two 0
    cases o1 <;> cases o2
    · exact absurd ⟨rfl, rfl⟩ hne
    · change 2 < |capX false - capX true|; rw [abs_of_neg (by linarith [capX_sep_gt_two])]; linarith [capX_sep_gt_two]
    · change 2 < |capX true - capX false|; rw [abs_of_pos (by linarith [capX_sep_gt_two])]; linarith [capX_sep_gt_two]
    · exact absurd ⟨rfl, rfl⟩ hne

lemma dist_br_strand_gt_two (o1 o2 : Bool) {cs2 : Int} (h2 : cs2 = 1 ∨ cs2 = -1)
    {s u : ℝ} (hs0 : 0 ≤ s) (hu0 : 0 ≤ u) :
    2 < ‖brPos o1 s - strandPos o2 cs2 u‖ := by
  cases o1
  · rcases h2 with rfl | rfl
    · by_cases h10 : 10 ≤ u
      · apply norm_gt_two_of_coord_gt_two 2
        have hz1 : brPos false s 2 ≤ -capZ false + z2Off := by change -capZ false + z2Off - s ≤ _; linarith
        have hz2 : 2 < strandZ o2 u := strandZ_gt_two_of_ten_le o2 h10
        have hst2 : strandPos o2 1 u 2 = strandZ o2 u := rfl
        rw [hst2, abs_of_neg (by linarith [capZ_in_gt_two, z2Off_lt_one])]; linarith [capZ_in_gt_two, z2Off_lt_one]
      · push Not at h10
        apply norm_gt_two_of_coord_gt_two 0
        have hx1 : brPos false s 0 < -2 := capX2Bot_in_lt_neg_two
        have hx2 : 0 ≤ strandPos o2 1 u 0 := strandX_one_nonneg o2 hu0 h10
        rw [abs_of_neg (by linarith)]; linarith
    · apply norm_gt_two_of_coord_gt_two 2
      have hz1 : brPos false s 2 ≤ -capZ false + z2Off := by change -capZ false + z2Off - s ≤ _; linarith
      have hz2 : -(1 : ℝ) / 10 + z2Off ≤ strandPos o2 (-1) u 2 := by
        change -(1 : ℝ) / 10 + z2Off ≤ strandZ o2 u + z2Off
        linarith [strandZ_ge_neg_pt1 o2 hu0]
      rw [abs_of_neg (by linarith [capZ_in_gt_215])]; linarith [capZ_in_gt_215]
  · apply norm_gt_two_of_coord_gt_two 2
    have hz1 : brPos true s 2 ≤ -capZ true + z2Off := by change -capZ true + z2Off - s ≤ _; linarith
    have hz2 : -(1 : ℝ) / 10 ≤ strandPos o2 cs2 u 2 :=
      (strandZ_ge_neg_pt1 o2 hu0).trans (strandZOf_ge_strandZ o2 cs2 u)
    rw [abs_of_neg (by linarith [capZ_out_gt_ten, z2Off_lt_one])]; linarith [capZ_out_gt_ten, z2Off_lt_one]

lemma dist_bs_strand_gt_two (o1 o2 : Bool) (cs2 : Int) {α u : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi) (hu0 : 0 ≤ u) :
    2 < ‖bsPos o1 α - strandPos o2 cs2 u‖ := by
  apply norm_gt_two_of_coord_gt_two 2
  have hsin : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hα1
  have hz1 : bsPos o1 α 2 ≤ -capZ o1 := by
    simp only [bsPos, PiLp.toLp_apply, Matrix.cons_val]; nlinarith [capD_pos o1]
  have hcapZ : (215 : ℝ) / 100 < capZ o1 := by
    cases o1 <;> [exact capZ_in_gt_215; linarith [capZ_out_gt_ten]]
  have hz2 : -(1 : ℝ) / 10 ≤ strandPos o2 cs2 u 2 :=
    (strandZ_ge_neg_pt1 o2 hu0).trans (strandZOf_ge_strandZ o2 cs2 u)
  rw [abs_of_neg (by linarith)]; linarith

lemma dist_tv_strand_gt_two (n : ℕ) (o1 o2 : Bool) {cs1 cs2 : Int}
    (h1 : cs1 = 1 ∨ cs1 = -1) (h2 : cs2 = 1 ∨ cs2 = -1) {s u : ℝ}
    (hs0 : 0 ≤ s) (hu1 : u ≤ paramU n) :
    2 < ‖tvPos n o1 cs1 s - strandPos o2 cs2 u‖ := by
  have hcapZ : (215 : ℝ) / 100 < capZ o1 := by
    cases o1 <;> [exact capZ_in_gt_215; linarith [capZ_out_gt_ten]]
  have hsz_ub : strandPos o2 cs2 u 2 ≤ paramZ n + (if cs2 = 1 then 0 else z2Off) + (1 : ℝ) / 10 := by
    have htau := congrArg (fun p : R3 => p 2) (tauTop_strandPos_one o2 n (paramU n - u))
    rw [sub_sub_cancel] at htau
    have hge := strandZ_ge_neg_pt1 o2 (sub_nonneg.mpr hu1)
    change paramZ n - strandZ o2 (paramU n - u) = strandZ o2 u at htau
    rcases h2 with rfl | rfl
    · change strandZ o2 u ≤ paramZ n + 0 + 1 / 10; linarith
    · change strandZ o2 u + z2Off ≤ paramZ n + z2Off + 1 / 10; linarith
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · apply norm_gt_two_of_coord_gt_two 2
    have hz1 : paramZ n + capZ o1 ≤ tvPos n o1 1 s 2 := by change _ ≤ paramZ n + capZ o1 + s; linarith
    simp only [↓reduceIte, add_zero] at hsz_ub
    rw [abs_of_pos (by linarith)]; linarith
  · cases o1
    · by_cases h10 : 10 ≤ paramU n - u
      · apply norm_gt_two_of_coord_gt_two 2
        have htau := congrArg (fun p : R3 => p 2) (tauTop_strandPos_one o2 n (paramU n - u))
        rw [sub_sub_cancel] at htau
        change paramZ n - strandZ o2 (paramU n - u) = strandZ o2 u at htau
        have hgt := strandZ_gt_two_of_ten_le o2 h10
        have hz1 : paramZ n + capZ false ≤ tvPos n false 1 s 2 := by change _ ≤ paramZ n + capZ false + s; linarith
        have hz2 : strandPos o2 (-1) u 2 < paramZ n - 2 + z2Off := by change strandZ o2 u + z2Off < _; linarith
        rw [abs_of_pos (by linarith [capZ_in_gt_two, z2Off_lt_one])]; linarith [capZ_in_gt_two, z2Off_lt_one]
      · push Not at h10
        apply norm_gt_two_of_coord_gt_two 0
        have hper := congrArg (fun p : R3 => p 0) (strandPos_add_paramU o2 (-1) n (-(paramU n - u)))
        have hu_eq : -(paramU n - u) + paramU n = u := by ring
        rw [hu_eq] at hper
        have hx2 : strandPos o2 (-1) u 0 ≤ 0 := by
          rw [hper]
          change strandX o2 (-1) (-(paramU n - u)) + 0 ≤ 0
          rw [add_zero]
          exact strandX_neg_nonpos o2 (sub_nonneg.mpr hu1) h10
        have hx1 : 2 < tvPos n false 1 s 0 := capX_in_gt_two
        rw [abs_of_pos (by linarith)]; linarith
    · apply norm_gt_two_of_coord_gt_two 2
      have hz1 : paramZ n + capZ true ≤ tvPos n true 1 s 2 := by change _ ≤ paramZ n + capZ true + s; linarith
      simp only [show ¬((-1 : Int) = 1) by decide, ↓reduceIte] at hsz_ub
      rw [abs_of_pos (by linarith [capZ_out_gt_ten, z2Off_lt_one])]; linarith [capZ_out_gt_ten, z2Off_lt_one]
  · apply norm_gt_two_of_coord_gt_two 2
    have hz1 : paramZ n + capZ o1 + z2Off ≤ tvPos n o1 (-1) s 2 := by change _ ≤ paramZ n + capZ o1 + z2Off + s; linarith
    simp only [↓reduceIte, add_zero] at hsz_ub
    rw [abs_of_pos (by linarith [z2Off_pos])]; linarith [z2Off_pos]
  · apply norm_gt_two_of_coord_gt_two 2
    have hz1 : paramZ n + capZ o1 + z2Off ≤ tvPos n o1 (-1) s 2 := by change _ ≤ paramZ n + capZ o1 + z2Off + s; linarith
    simp only [show ¬((-1 : Int) = 1) by decide, ↓reduceIte] at hsz_ub
    rw [abs_of_pos (by linarith)]; linarith

lemma dist_bs_bs_gt_two {α1 α2 : ℝ} (h1a : 0 ≤ α1) (h1b : α1 ≤ Real.pi)
    (_h2a : 0 ≤ α2) (_h2b : α2 ≤ Real.pi) :
    2 < ‖bsPos true α1 - bsPos false α2‖ := by
  apply norm_gt_two_of_coord_gt_two 2
  have hs1 : 0 ≤ Real.sin α1 := Real.sin_nonneg_of_nonneg_of_le_pi h1a h1b
  have hs2 : Real.sin α2 ≤ 1 := Real.sin_le_one α2
  have hz1 : bsPos true α1 2 ≤ -capZ true := by
    simp only [bsPos, PiLp.toLp_apply, Matrix.cons_val]; nlinarith [capD_pos true]
  have hz2 : -capZ false - capD false ≤ bsPos false α2 2 := by
    simp only [bsPos, PiLp.toLp_apply, Matrix.cons_val]; nlinarith [capD_pos false]
  have hsep := capVertSep_gt_two
  rw [abs_of_neg (by linarith [z2Off_pos])]; linarith [z2Off_pos]

lemma dist_bs_br_diff_gt_two {o1 o2 : Bool} (hne : o1 ≠ o2) {α s : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi) (hs0 : 0 ≤ s) (hs1 : s ≤ z2Off) :
    2 < ‖bsPos o1 α - brPos o2 s‖ := by
  cases o1 <;> cases o2
  · exact absurd rfl hne
  · apply norm_gt_two_of_coord_gt_two 2
    have hs : Real.sin α ≤ 1 := Real.sin_le_one α
    have hz1 : -capZ false - capD false ≤ bsPos false α 2 := by
      simp only [bsPos, PiLp.toLp_apply, Matrix.cons_val]; nlinarith [capD_pos false]
    have hz2 : brPos true s 2 ≤ -capZ true + z2Off := by change -capZ true + z2Off - s ≤ _; linarith
    have hsep := capVertSep_gt_two
    rw [abs_of_pos (by linarith)]; linarith
  · apply norm_gt_two_of_coord_gt_two 2
    have hsin : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hα1
    have hz1 : bsPos true α 2 ≤ -capZ true := by
      simp only [bsPos, PiLp.toLp_apply, Matrix.cons_val]; nlinarith [capD_pos true]
    have hz2 : -capZ false ≤ brPos false s 2 := by change -capZ false ≤ -capZ false + z2Off - s; linarith
    have hsep := capVertSep_gt_two
    rw [abs_of_neg (by linarith [capD_pos false, z2Off_pos])]; linarith [capD_pos false, z2Off_pos]
  · exact absurd rfl hne

lemma dist_bs_bf_diff_gt_two {o1 o2 : Bool} (hne : o1 ≠ o2) {cs2 : Int}
    (hcs : cs2 = 1 ∨ cs2 = -1) {α φ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o2) :
    2 < ‖bsPos o1 α - bfPos o2 cs2 φ‖ := by
  cases o1 <;> cases o2
  · exact absurd rfl hne
  · rcases hcs with rfl | rfl
    · apply norm_gt_two_of_coord_gt_two 0
      have hcos_le : Real.cos α ≤ 1 := Real.cos_le_one α
      have hcos_ge : -1 ≤ Real.cos α := Real.neg_one_le_cos α
      have hx_bs : bsPos false α 0 ≤ capX false := by
        change (capX2Bot false + capX false) / 2 + Real.cos α * ((capX2Bot false - capX false) / 2) ≤ capX false
        have hlt : capX2Bot false < capX false := by linarith [capX2Bot_in_lt_neg_two, capX_in_gt_two]
        nlinarith
      have hx_bf : bfPos true 1 φ 0 = capX true := rfl
      rw [hx_bf, abs_of_neg (by linarith [capX_sep_gt_two])]; linarith [capX_sep_gt_two]
    · -- Apply `screwPi⁻¹` to both: `screwPi⁻¹(bfPos true (-1))` has `x = capX true`,
      -- while `screwPi⁻¹(bsPos false α)` is a convex comb of `(capX false, -capY false)` and `rotScrew⁻¹(capX false, -capY false)`!
      let q : R3 := WithLp.toLp 2 ![
        (capX false + (-(capX false * Real.cos capDelta - (-capY false) * Real.sin capDelta))) / 2 +
          Real.cos α * ((capX false - (-(capX false * Real.cos capDelta - (-capY false) * Real.sin capDelta))) / 2),
        (-capY false + (-(capX false * Real.sin capDelta + (-capY false) * Real.cos capDelta))) / 2 +
          Real.cos α * ((-capY false - (-(capX false * Real.sin capDelta + (-capY false) * Real.cos capDelta))) / 2),
        -capZ false - capD false * Real.sin α - z2Off ]
      have hsq_bs : screwPi q = bsPos false α := by
        have htrig := Real.cos_sq_add_sin_sq capDelta
        ext i; fin_cases i
        · change -(q 0 * Real.cos capDelta + q 1 * Real.sin capDelta) = bsPos false α 0
          simp only [q, bsPos, capX2Bot, capY2Bot, rotPiDX, rotPiDY,
            PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination ((1 - Real.cos α) / 2 * capX false) * htrig
        · change q 0 * Real.sin capDelta - q 1 * Real.cos capDelta = bsPos false α 1
          simp only [q, bsPos, capX2Bot, capY2Bot, rotPiDX, rotPiDY,
            PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination ((1 - Real.cos α) / 2 * (-capY false)) * htrig
        · change q 2 + z2Off = bsPos false α 2
          simp only [q, bsPos, PiLp.toLp_apply, Matrix.cons_val]; ring
      rw [← hsq_bs, bfPos_neg, norm_screwPi_sub]
      apply norm_gt_two_of_coord_gt_two 0
      have hrot_neg : -(capX false * Real.cos capDelta - (-capY false) * Real.sin capDelta) < -2 := by
        have htop : capX2Top false < -2 := by
          have h1 : ((capX2Top_iv false).hi : ℝ) < (-2 : ℝ) * scaleR := by
            unfold scaleR; exact_mod_cast z_bounds_decide.2.2.2.2.2.2.2.2.1
          exact (mem_capX2Top false).2.trans_lt ((div_lt_iff₀ scaleR_pos).mpr h1)
        unfold capX2Top rotPiDX at htop
        linarith
      have hq0_le : q 0 ≤ capX false := by
        have hcos_le : Real.cos α ≤ 1 := Real.cos_le_one α
        simp only [q, Matrix.cons_val_zero]
        nlinarith [capX_in_gt_two, hrot_neg]
      have hbf0 : bfPos1 true φ 0 = capX true := rfl
      rw [hbf0, abs_of_neg (by linarith [capX_sep_gt_two])]; linarith [capX_sep_gt_two]
  · apply norm_gt_two_of_coord_gt_two 2
    have hsinα : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hα1
    have hz1 : bsPos true α 2 ≤ -capZ true := by
      simp only [bsPos, PiLp.toLp_apply, Matrix.cons_val]; nlinarith [capD_pos true]
    have hz2 : -capZ false ≤ bfPos false cs2 φ 2 := bfPos_z_ge_neg_capZ false cs2 hφ0 hφ1
    have hsep := capVertSep_gt_two
    rw [abs_of_neg (by linarith [capD_pos false, z2Off_pos])]; linarith [capD_pos false, z2Off_pos]
  · exact absurd rfl hne

lemma dist_ts_strand_gt_two (second : Bool) (n : ℕ) (o : Bool) (cs : Int) {α u : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi) (hu1 : u ≤ paramU n) :
    2 < ‖tsPos second n α - strandPos o cs u‖ := by
  apply norm_gt_two_of_coord_gt_two 2
  have hsin : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hα1
  have hz1 : paramZ n + capZstar ≤ tsPos second n α 2 := by
    simp only [tsPos, PiLp.toLp_apply, Matrix.cons_val]; nlinarith [capNormUp_pos second]
  have htau := congrArg (fun p : R3 => p 2) (tauTop_strandPos_one o n (paramU n - u))
  rw [sub_sub_cancel] at htau
  change paramZ n - strandZ o (paramU n - u) = strandZ o u at htau
  have hge := strandZ_ge_neg_pt1 o (sub_nonneg.mpr hu1)
  have hz2 : strandPos o cs u 2 ≤ paramZ n + z2Off + (1 : ℝ) / 10 := by
    change strandZOf o cs u ≤ _; unfold strandZOf; split_ifs <;> linarith [z2Off_pos]
  rw [abs_of_pos (by linarith [capZstar_gt_thirteen, z2Off_lt_one])]; linarith [capZstar_gt_thirteen, z2Off_lt_one]

lemma dist_ts_tf_gt_two (second : Bool) (n : ℕ) (o : Bool) (cs : Int) {α φ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o) :
    2 < ‖tsPos second n α - tfPos n o cs φ‖ := by
  apply norm_gt_two_of_coord_gt_two 2
  have hsin : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hα1
  have hz1 : paramZ n + capZstar ≤ tsPos second n α 2 := by
    simp only [tsPos, PiLp.toLp_apply, Matrix.cons_val]; nlinarith [capNormUp_pos second]
  have hz2 : tfPos n o cs φ 2 ≤ paramZ n + capZ o + z2Off := by
    unfold tfPos; split_ifs
    · change paramZ n - bfPos1 o φ 2 ≤ _; linarith [bfPos1_z_ge_neg_capZ o hφ0 hφ1, z2Off_pos]
    · change paramZ n - bfPos1 o φ 2 + z2Off ≤ _; linarith [bfPos1_z_ge_neg_capZ o hφ0 hφ1]
  have hZo : capZ o ≤ capZ true := by
    cases o <;> [linarith [capZ_in_lt_three, capZ_out_gt_ten]; exact le_rfl]
  have hcl : (21 : ℝ) / 10 = cClear := by unfold cClear clear_num clear_den; norm_num
  have hgap : (21 : ℝ) / 10 ≤ capZstar - (capZ o + z2Off) := by
    unfold capZstar; linarith
  rw [abs_of_pos (by linarith)]; linarith

private lemma norm_gt_two_of_lin37 {p q : R3}
    (hp : (80 : ℝ) < -12 * p 0 + 35 * p 1) (hq : -12 * q 0 + 35 * q 1 < (-62 : ℝ)) :
    2 < ‖p - q‖ := by
  have hdot : (142 : ℝ) < (-12) * (p 0 - q 0) + 35 * (p 1 - q 1) := by linarith
  have hcs : ((-12) * (p 0 - q 0) + 35 * (p 1 - q 1)) ^ 2 ≤
      ((-12 : ℝ) ^ 2 + 35 ^ 2) * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
    nlinarith [sq_nonneg ((-12) * (p 1 - q 1) - 35 * (p 0 - q 0))]
  have hnorm2 : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ≤ ‖p - q‖ ^ 2 := by
    rw [norm_sq_R3]; simp only [PiLp.sub_apply]; nlinarith [sq_nonneg (p 2 - q 2)]
  nlinarith [norm_nonneg (p - q)]

private lemma lin37_ts_false (n : ℕ) (α : ℝ) : (80 : ℝ) < -12 * tsPos false n α 0 + 35 * tsPos false n α 1 := by
  have h1 := lin37_out1_gt; have h2 := lin37_in2_gt
  have hc1 := Real.neg_one_le_cos α; have hc2 := Real.cos_le_one α
  change (80 : ℝ) < -12 * ((capX true + capX2Top false) / 2 + Real.cos α * ((capX true - capX2Top false) / 2)) +
    35 * ((capY true + capY2Top false) / 2 + Real.cos α * ((capY true - capY2Top false) / 2))
  have hrew : -12 * ((capX true + capX2Top false) / 2 + Real.cos α * ((capX true - capX2Top false) / 2)) +
      35 * ((capY true + capY2Top false) / 2 + Real.cos α * ((capY true - capY2Top false) / 2)) =
      ((1 + Real.cos α) / 2) * (-12 * capX true + 35 * capY true) +
      ((1 - Real.cos α) / 2) * (-12 * capX2Top false + 35 * capY2Top false) := by ring
  rw [hrew]
  have hwa : 0 ≤ (1 + Real.cos α) / 2 := by linarith
  have hwb : 0 ≤ (1 - Real.cos α) / 2 := by linarith
  have h1' : 0 < (-12 * capX true + 35 * capY true) - 80 := by linarith
  have h2' : 0 < (-12 * capX2Top false + 35 * capY2Top false) - 80 := by linarith
  have hsum : 0 < ((1 + Real.cos α) / 2) * ((-12 * capX true + 35 * capY true) - 80) +
      ((1 - Real.cos α) / 2) * ((-12 * capX2Top false + 35 * capY2Top false) - 80) := by
    rcases eq_or_lt_of_le hwa with h0 | hpos
    · have hwb_pos : 0 < (1 - Real.cos α) / 2 := by linarith
      rw [← h0, zero_mul, zero_add]; exact mul_pos hwb_pos h2'
    · exact add_pos_of_pos_of_nonneg (mul_pos hpos h1') (mul_nonneg hwb h2'.le)
  linarith

private lemma lin37_ts_true (n : ℕ) (α : ℝ) : -12 * tsPos true n α 0 + 35 * tsPos true n α 1 < (-62 : ℝ) := by
  have h1 := lin37_out2_lt; have h2 := lin37_in1_lt
  have hc1 := Real.neg_one_le_cos α; have hc2 := Real.cos_le_one α
  change -12 * ((capX2Top true + capX false) / 2 + Real.cos α * ((capX2Top true - capX false) / 2)) +
    35 * ((capY2Top true + capY false) / 2 + Real.cos α * ((capY2Top true - capY false) / 2)) < (-62 : ℝ)
  have hrew : -12 * ((capX2Top true + capX false) / 2 + Real.cos α * ((capX2Top true - capX false) / 2)) +
      35 * ((capY2Top true + capY false) / 2 + Real.cos α * ((capY2Top true - capY false) / 2)) =
      ((1 + Real.cos α) / 2) * (-12 * capX2Top true + 35 * capY2Top true) +
      ((1 - Real.cos α) / 2) * (-12 * capX false + 35 * capY false) := by ring
  rw [hrew]
  have hwa : 0 ≤ (1 + Real.cos α) / 2 := by linarith
  have hwb : 0 ≤ (1 - Real.cos α) / 2 := by linarith
  have h1' : 0 < (-62 : ℝ) - (-12 * capX2Top true + 35 * capY2Top true) := by linarith
  have h2' : 0 < (-62 : ℝ) - (-12 * capX false + 35 * capY false) := by linarith
  have hsum : 0 < ((1 + Real.cos α) / 2) * ((-62 : ℝ) - (-12 * capX2Top true + 35 * capY2Top true)) +
      ((1 - Real.cos α) / 2) * ((-62 : ℝ) - (-12 * capX false + 35 * capY false)) := by
    rcases eq_or_lt_of_le hwa with h0 | hpos
    · have hwb_pos : 0 < (1 - Real.cos α) / 2 := by linarith
      rw [← h0, zero_mul, zero_add]; exact mul_pos hwb_pos h2'
    · exact add_pos_of_pos_of_nonneg (mul_pos hpos h1') (mul_nonneg hwb h2'.le)
  linarith

lemma dist_ts_ts_gt_two (n : ℕ) (α1 α2 : ℝ) :
    2 < ‖tsPos false n α1 - tsPos true n α2‖ :=
  norm_gt_two_of_lin37 (lin37_ts_false n α1) (lin37_ts_true n α2)

lemma dist_ts_tv_opp_plane_gt_two (second : Bool) (n : ℕ) (o : Bool) {cs : Int}
    (hopp : (second = false ∧ ((o = true ∧ cs = -1) ∨ (o = false ∧ cs = 1))) ∨
            (second = true ∧ ((o = true ∧ cs = 1) ∨ (o = false ∧ cs = -1))))
    (α s : ℝ) :
    2 < ‖tsPos second n α - tvPos n o cs s‖ := by
  rcases hopp with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact norm_gt_two_of_lin37 (lin37_ts_false n α) (by simpa [tvPos] using lin37_out2_lt)
  · exact norm_gt_two_of_lin37 (lin37_ts_false n α) (by simpa [tvPos] using lin37_in1_lt)
  · rw [norm_sub_rev]
    exact norm_gt_two_of_lin37 (by simpa [tvPos] using lin37_out1_gt) (lin37_ts_true n α)
  · rw [norm_sub_rev]
    exact norm_gt_two_of_lin37 (by simpa [tvPos] using lin37_in2_gt) (lin37_ts_true n α)

lemma dist_bot_top_gt_two {n : ℕ} (hn : 1 ≤ n) {p q : R3}
    (hp : p 2 ≤ 1) (hq : paramZ n ≤ q 2) :
    2 < ‖p - q‖ := by
  apply norm_gt_two_of_coord_gt_two 2
  have hz := paramZ_gt_thirty hn
  rw [abs_of_neg (by linarith)]; linarith

end TightKnotC22b
