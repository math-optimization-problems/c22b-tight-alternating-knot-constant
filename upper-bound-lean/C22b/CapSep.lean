module

public import C22b.CapCertSmall
public import C22b.CapCertOO
public import C22b.CapCertOI
public import C22b.CapCertIO


@[expose] public section

open Real Finset

namespace TightKnotC22b


def checkStrandZGeNegPt3 (o : Bool) : Bool :=
  (List.range 18).all fun k =>
    let u0 : Int := (k : Int) * (SCALE / 2)
    let u1 : Int := ((k + 1 : ℕ) : Int) * (SCALE / 2)
    ile (-3 * SCALE) ((fevalStrandFast o 1 ⟨u0, u1⟩).pz.lo * 10)

private lemma z_bounds_decide :
    (2 * SCALE < (fsub (fscale 9 zSlopeIv) (zDevBoundIv true)).lo) ∧
    (2 * SCALE < (fsub (fscale 9 zSlopeIv) (zDevBoundIv false)).lo) ∧
    (0 < zSlopeIv.lo) ∧
    (checkStrandZGeNegPt3 true = true) ∧
    (checkStrandZGeNegPt3 false = true) ∧
    (20 * SCALE < (fmul (fscale 2440 piIv) zSlopeIv).lo) ∧
    ((capCz_iv true).hi * 1000 < SCALE) := by
  decide +kernel

private lemma mem_zSlopeIv_cap : zSlopeIv.Mem (clam * ch * cinvN) := by
  unfold zSlopeIv
  exact Iv.mem_mul (Iv.mem_mul mem_lam_iv mem_h_iv) mem_invN_iv

lemma strandZ_gt_two_of_nine_le (o : Bool) {u : ℝ} (hu : 9 ≤ u) : 2 < strandZ o u := by
  have hS : 0 < scaleR := scaleR_pos
  have hslope_pos : 0 < clam * ch * cinvN :=
    (div_pos (by exact_mod_cast z_bounds_decide.2.2.1) hS).trans_le mem_zSlopeIv_cap.1
  have hdev := (abs_le.mp (abs_strandZ_dev_le o u)).1
  have hlo_gt : 2 * SCALE < (fsub (fscale 9 zSlopeIv) (zDevBoundIv o)).lo := by
    cases o <;> [exact z_bounds_decide.2.1; exact z_bounds_decide.1]
  have hlo_eq : (fsub (fscale 9 zSlopeIv) (zDevBoundIv o)).lo = 9 * zSlopeIv.lo - (zDevBoundIv o).hi := by
    rw [fsub_eq, fscale_eq]; rfl
  rw [hlo_eq] at hlo_gt
  have h1 : (2 : ℝ) * scaleR < (9 : ℝ) * (zSlopeIv.lo : ℝ) - ((zDevBoundIv o).hi : ℝ) := by
    unfold scaleR; exact_mod_cast hlo_gt
  have hgt2 : (2 : ℝ) < 9 * ((zSlopeIv.lo : ℝ) / scaleR) - ((zDevBoundIv o).hi : ℝ) / scaleR := by
    rw [← mul_div_assoc, ← sub_div, lt_div_iff₀ hS]; exact h1
  have hslope_ge : (zSlopeIv.lo : ℝ) / scaleR ≤ clam * ch * cinvN := mem_zSlopeIv_cap.1
  have hlin : 9 * (clam * ch * cinvN) ≤ clam * ch * cinvN * u := by
    nlinarith only [hu, hslope_pos]
  linarith only [hdev, hgt2, hslope_ge, hlin]

lemma strandZ_ge_neg_pt3 (o : Bool) {u : ℝ} (hu : 0 ≤ u) : -(3 : ℝ) / 10 ≤ strandZ o u := by
  by_cases h9 : 9 ≤ u
  · linarith [strandZ_gt_two_of_nine_le o h9]
  · push Not at h9
    have hchk : checkStrandZGeNegPt3 o = true := by
      cases o <;> [exact z_bounds_decide.2.2.2.2.1; exact z_bounds_decide.2.2.2.1]
    set k : ℕ := Nat.floor (2 * u)
    have hk_lt : k < 18 := by
      rw [Nat.floor_lt (by linarith)]
      norm_cast; linarith
    have hk_lo : (k : ℝ) ≤ 2 * u := Nat.floor_le (by linarith)
    have hk_hi : 2 * u < ((k + 1 : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one (2 * u)
      push_cast; linarith
    have hall := List.all_eq_true.mp hchk k (List.mem_range.mpr hk_lt)
    dsimp only at hall
    rw [ile_eq_true_iff] at hall
    have hS : 0 < scaleR := scaleR_pos
    have hhalf : ((SCALE / 2 : Int) : ℝ) / scaleR = (1 : ℝ) / 2 := by
      unfold scaleR SCALE; norm_num
    have hu_mem : (⟨(k : Int) * (SCALE / 2), ((k + 1 : ℕ) : Int) * (SCALE / 2)⟩ : Iv).Mem u := by
      unfold Iv.Mem; dsimp only; push_cast at hk_hi ⊢
      rw [mul_div_assoc, mul_div_assoc, hhalf]
      constructor <;> linarith
    have hst := (mem_fevalStrandFast o 1 hu_mem).2.2.1
    have h1 : -(3 : ℝ) * scaleR ≤ (((fevalStrandFast o 1
        ⟨(k : Int) * (SCALE / 2), ((k + 1 : ℕ) : Int) * (SCALE / 2)⟩).pz.lo : ℝ)) * 10 := by
      unfold scaleR; exact_mod_cast hall
    have h2 : -(3 : ℝ) / 10 ≤ (((fevalStrandFast o 1
        ⟨(k : Int) * (SCALE / 2), ((k + 1 : ℕ) : Int) * (SCALE / 2)⟩).pz.lo : ℝ)) / scaleR := by
      rw [div_le_div_iff₀ (by norm_num) hS]; linarith
    exact h2.trans hst.1

lemma paramZ_gt_twenty {n : ℕ} (hn : 1 ≤ n) : 20 < paramZ n := by
  have hS : 0 < scaleR := scaleR_pos
  have hm : (fmul (fscale 2440 piIv) zSlopeIv).Mem (2440 * Real.pi * (clam * ch * cinvN)) := by
    rw [fmul_eq, fscale_eq]
    simpa using Iv.mem_mul (Iv.mem_scaleInt 2440 mem_piIv) mem_zSlopeIv_cap
  have h1 : (20 : ℝ) * scaleR < ((fmul (fscale 2440 piIv) zSlopeIv).lo : ℝ) := by
    unfold scaleR; exact_mod_cast z_bounds_decide.2.2.2.2.2.1
  have h20 : (20 : ℝ) < 2440 * Real.pi * (clam * ch * cinvN) :=
    ((lt_div_iff₀ hS).mpr h1).trans_le hm.1
  have heq : paramZ n = (n : ℝ) * (2440 * Real.pi * (clam * ch * cinvN)) := by
    simp only [paramZ, cinvN, paramP, paramQ]; push_cast; ring
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [heq]
  nlinarith


lemma bfPos_z_nonpos (o : Bool) (cs : Int) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o) :
    bfPos o cs φ 2 ≤ 0 := by
  simp only [bfPos, PiLp.toLp_apply, Matrix.cons_val]
  have hsin : Real.sin φ ≤ Real.sin (capΘ o) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (capΘ_lt_pi_half o).le hφ1
  nlinarith [capQ_pos o]

lemma bfPos_z_ge_neg_capZ (o : Bool) (cs : Int) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o) :
    -capZ o ≤ bfPos o cs φ 2 := by
  simp only [bfPos, PiLp.toLp_apply, Matrix.cons_val]
  rw [capZ_eq_mul_sin]
  have hsin0 : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [capΘ_lt_pi_half o, Real.pi_pos])
  nlinarith [capQ_pos o]

private lemma norm_gt_two_of_coord_gt_two {p q : R3} (i : Fin 3) (h : 2 < |p i - q i|) :
    2 < ‖p - q‖ := by
  have h1 : |p i - q i| ≤ ‖p - q‖ := by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (p - q) i
  linarith

private lemma dist_bf_strand_pos (o_bf o_st : Bool) {cs_st : Int} (hcs : cs_st = 1 ∨ cs_st = -1)
    {φ u : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o_bf) (hu0 : 0 ≤ u)
    (hArc : o_bf = o_st ∧ cs_st = 1 →
      Real.pi ≤ capQ o_bf * (capΘ o_bf - φ) + vMaxReal o_bf * u) :
    2 < ‖bfPos o_bf 1 φ - strandPos o_st cs_st u‖ := by
  by_cases h9 : 9 ≤ u
  · apply norm_gt_two_of_coord_gt_two 2
    have hbz := bfPos_z_nonpos o_bf 1 hφ0 hφ1
    have hsz := strandZ_gt_two_of_nine_le o_st h9
    have hst2 : strandPos o_st cs_st u 2 = strandZ o_st u := rfl
    rw [hst2, abs_of_neg (by linarith)]; linarith
  · push Not at h9
    have hφ_mem : (⟨0, (capθ_iv o_bf).hi⟩ : Iv).Mem φ :=
      ⟨by simpa using hφ0, hφ1.trans (mem_capθ o_bf).2⟩
    have hu_mem : (⟨0, 9 * SCALE⟩ : Iv).Mem u := by
      refine ⟨by simpa using hu0, ?_⟩
      unfold scaleR; push_cast; rw [mul_div_cancel_right₀ _ (by unfold SCALE; norm_num)]
      exact h9.le
    have hsq : 4 < ‖bfPos o_bf 1 φ - strandPos o_st cs_st u‖ ^ 2 := by
      cases o_bf <;> cases o_st <;> rcases hcs with rfl | rfl
      · exact capCert_II_pos φ u hφ_mem hu_mem (fun _ => hArc ⟨rfl, rfl⟩) hφ1 hu0
      · exact capCert_II_neg φ u hφ_mem hu_mem (fun h => Bool.noConfusion h) hφ1 hu0
      · exact capCert_IO_pos φ u hφ_mem hu_mem (fun h => Bool.noConfusion h) hφ1 hu0
      · exact capCert_IO_neg φ u hφ_mem hu_mem (fun h => Bool.noConfusion h) hφ1 hu0
      · exact capCert_OI_pos φ u hφ_mem hu_mem (fun h => Bool.noConfusion h) hφ1 hu0
      · exact capCert_OI_neg φ u hφ_mem hu_mem (fun h => Bool.noConfusion h) hφ1 hu0
      · exact capCert_OO_pos φ u hφ_mem hu_mem (fun _ => hArc ⟨rfl, rfl⟩) hφ1 hu0
      · exact capCert_OO_neg φ u hφ_mem hu_mem (fun h => Bool.noConfusion h) hφ1 hu0
    nlinarith [norm_nonneg (bfPos o_bf 1 φ - strandPos o_st cs_st u)]

lemma dist_bf_strand_gt_two (o_bf o_st : Bool) {cs_bf cs_st : Int}
    (h1 : cs_bf = 1 ∨ cs_bf = -1) (h2 : cs_st = 1 ∨ cs_st = -1)
    {φ u : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o_bf) (hu0 : 0 ≤ u)
    (hArc : o_bf = o_st ∧ cs_bf = cs_st →
      Real.pi ≤ capQ o_bf * (capΘ o_bf - φ) + vMaxReal o_bf * u) :
    2 < ‖bfPos o_bf cs_bf φ - strandPos o_st cs_st u‖ := by
  rcases h1 with rfl | rfl
  · exact dist_bf_strand_pos o_bf o_st h2 hφ0 hφ1 hu0 (fun h => hArc ⟨h.1, h.2.symm⟩)
  · rw [← norm_rotZPi_sub, rotZPi_bfPos, rotZPi_strandPos]
    have h2' : -cs_st = 1 ∨ -cs_st = -1 := by rcases h2 with rfl | rfl <;> simp
    have hArc' : o_bf = o_st ∧ -cs_st = 1 →
        Real.pi ≤ capQ o_bf * (capΘ o_bf - φ) + vMaxReal o_bf * u := by
      rintro ⟨ho, hcs⟩; exact hArc ⟨ho, by omega⟩
    simpa using dist_bf_strand_pos o_bf o_st h2' hφ0 hφ1 hu0 hArc'

lemma dist_tf_strand_gt_two (n : ℕ) (o_bf o_st : Bool) {cs_bf cs_st : Int}
    (h1 : cs_bf = 1 ∨ cs_bf = -1) (h2 : cs_st = 1 ∨ cs_st = -1)
    {φ u : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o_bf) (hu1 : u ≤ paramU n)
    (hArc : o_bf = o_st ∧ cs_bf = cs_st →
      Real.pi ≤ capQ o_bf * (capΘ o_bf - φ) + vMaxReal o_bf * (paramU n - u)) :
    2 < ‖tfPos n o_bf cs_bf φ - strandPos o_st cs_st u‖ := by
  rw [← norm_tauTop_sub n, tfPos, tauTop_invol, tauTop_strandPos]
  exact dist_bf_strand_gt_two o_bf o_st h1 h2 hφ0 hφ1 (sub_nonneg.mpr hu1) hArc


private lemma abs_cs_capX_diff_gt_two {o1 o2 : Bool} {cs1 cs2 : Int}
    (h1 : cs1 = 1 ∨ cs1 = -1) (h2 : cs2 = 1 ∨ cs2 = -1)
    (hne : ¬(o1 = o2 ∧ cs1 = cs2)) :
    2 < |(cs1 : ℝ) * capX o1 - (cs2 : ℝ) * capX o2| := by
  have hx1 := capX_out_gt_one
  have hx2 := capX_in_gt_two
  have hsep := capX_sep_gt_two
  cases o1 <;> cases o2 <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd ⟨rfl, rfl⟩ hne
  · push_cast; rw [abs_of_pos (by linarith)]; linarith
  · push_cast; rw [abs_of_neg (by linarith)]; linarith
  · exact absurd ⟨rfl, rfl⟩ hne
  · push_cast; rw [abs_of_pos (by linarith)]; linarith
  · push_cast; rw [abs_of_pos (by linarith)]; linarith
  · push_cast; rw [abs_of_neg (by linarith)]; linarith
  · push_cast; rw [abs_of_neg (by linarith)]; linarith
  · push_cast; rw [abs_of_neg (by linarith)]; linarith
  · push_cast; rw [abs_of_pos (by linarith)]; linarith
  · push_cast; rw [abs_of_neg (by linarith)]; linarith
  · push_cast; rw [abs_of_pos (by linarith)]; linarith
  · exact absurd ⟨rfl, rfl⟩ hne
  · push_cast; rw [abs_of_pos (by linarith)]; linarith
  · push_cast; rw [abs_of_neg (by linarith)]; linarith
  · exact absurd ⟨rfl, rfl⟩ hne

lemma dist_bf_bf_gt_two {o1 o2 : Bool} {cs1 cs2 : Int}
    (h1 : cs1 = 1 ∨ cs1 = -1) (h2 : cs2 = 1 ∨ cs2 = -1)
    (hne : ¬(o1 = o2 ∧ cs1 = cs2)) (φ1 φ2 : ℝ) :
    2 < ‖bfPos o1 cs1 φ1 - bfPos o2 cs2 φ2‖ :=
  norm_gt_two_of_coord_gt_two 0 (by simpa [bfPos] using abs_cs_capX_diff_gt_two h1 h2 hne)

lemma dist_tf_tf_gt_two (n : ℕ) {o1 o2 : Bool} {cs1 cs2 : Int}
    (h1 : cs1 = 1 ∨ cs1 = -1) (h2 : cs2 = 1 ∨ cs2 = -1)
    (hne : ¬(o1 = o2 ∧ cs1 = cs2)) (φ1 φ2 : ℝ) :
    2 < ‖tfPos n o1 cs1 φ1 - tfPos n o2 cs2 φ2‖ := by
  rw [← norm_tauTop_sub n, tfPos, tfPos, tauTop_invol, tauTop_invol]
  exact dist_bf_bf_gt_two h1 h2 hne φ1 φ2

lemma dist_tv_tv_gt_two (n : ℕ) {o1 o2 : Bool} {cs1 cs2 : Int}
    (h1 : cs1 = 1 ∨ cs1 = -1) (h2 : cs2 = 1 ∨ cs2 = -1)
    (hne : ¬(o1 = o2 ∧ cs1 = cs2)) (s1 s2 : ℝ) :
    2 < ‖tvPos n o1 cs1 s1 - tvPos n o2 cs2 s2‖ :=
  norm_gt_two_of_coord_gt_two 0 (by simpa [tvPos] using abs_cs_capX_diff_gt_two h1 h2 hne)

lemma dist_tv_tf_diff_gt_two (n : ℕ) {o1 o2 : Bool} {cs1 cs2 : Int}
    (h1 : cs1 = 1 ∨ cs1 = -1) (h2 : cs2 = 1 ∨ cs2 = -1)
    (hne : ¬(o1 = o2 ∧ cs1 = cs2)) (s φ : ℝ) :
    2 < ‖tvPos n o1 cs1 s - tfPos n o2 cs2 φ‖ :=
  norm_gt_two_of_coord_gt_two 0 (by simpa [tvPos, tfPos, tauTop, bfPos] using abs_cs_capX_diff_gt_two h1 h2 hne)

lemma dist_bs_strand_gt_two (o1 o2 : Bool) (cs2 : Int) {α u : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi) (hu0 : 0 ≤ u) :
    2 < ‖bsPos o1 α - strandPos o2 cs2 u‖ := by
  apply norm_gt_two_of_coord_gt_two 2
  have hsin : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hα1
  have hz1 : bsPos o1 α 2 ≤ -capZ o1 := by
    simp only [bsPos, PiLp.toLp_apply, Matrix.cons_val]
    nlinarith [capD_pos o1]
  have hcapZ : (231 : ℝ) / 100 < capZ o1 := by
    cases o1 <;> [exact capZ_in_gt_234; exact capZ_out_gt_234]
  have hz2 : -(3 : ℝ) / 10 ≤ strandPos o2 cs2 u 2 := strandZ_ge_neg_pt3 o2 hu0
  rw [abs_of_neg (by linarith)]; linarith

lemma dist_tv_strand_gt_two (n : ℕ) (o1 o2 : Bool) (cs1 cs2 : Int) {s u : ℝ}
    (hs0 : 0 ≤ s) (hu1 : u ≤ paramU n) :
    2 < ‖tvPos n o1 cs1 s - strandPos o2 cs2 u‖ := by
  rw [← norm_tauTop_sub n, tauTop_strandPos]
  apply norm_gt_two_of_coord_gt_two 2
  have hcapZ : (231 : ℝ) / 100 < capZ o1 := by
    cases o1 <;> [exact capZ_in_gt_234; exact capZ_out_gt_234]
  have hz1 : tauTop n (tvPos n o1 cs1 s) 2 = -capZ o1 - s := by
    simp [tauTop, tvPos]; ring
  have hz2 : -(3 : ℝ) / 10 ≤ strandPos o2 cs2 (paramU n - u) 2 :=
    strandZ_ge_neg_pt3 o2 (sub_nonneg.mpr hu1)
  rw [hz1, abs_of_neg (by linarith)]; linarith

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
  rw [abs_of_neg (by linarith)]; linarith

lemma dist_bs_bf_diff_gt_two {o1 o2 : Bool} (hne : o1 ≠ o2) {cs2 : Int}
    (hcs : cs2 = 1 ∨ cs2 = -1) {α φ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o2) :
    2 < ‖bsPos o1 α - bfPos o2 cs2 φ‖ := by
  cases o1 <;> cases o2
  · exact absurd rfl hne
  ·
    have hsinα : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hα1
    have hbsz : bsPos false α 2 ≤ -capZ false := by
      simp only [bsPos, PiLp.toLp_apply, Matrix.cons_val]; nlinarith [capD_pos false]
    by_cases hcut : -(61 : ℝ) / 200 ≤ bfPos true cs2 φ 2
    · apply norm_gt_two_of_coord_gt_two 2
      have := capZ_in_gt_234
      rw [abs_of_neg (by linarith)]; linarith
    · push Not at hcut
      apply norm_gt_two_of_coord_gt_two 1
      have hQ : capQ true = (15 : ℝ) / 2 := by
        unfold capQ cQout Qout_num Qout_den; norm_num
      have hsinφ_ub : Real.sin φ < 1439 / 1500 := by
        have hbfz : bfPos true cs2 φ 2 = -capQ true * (Real.sin (capΘ true) - Real.sin φ) := rfl
        have hs1 : Real.sin (capΘ true) ≤ 1 := Real.sin_le_one _
        rw [hbfz, hQ] at hcut; linarith
      have hsinφ_nn : 0 ≤ Real.sin φ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [capΘ_lt_pi_half true, Real.pi_pos])
      have hcosφ_nn : 0 ≤ Real.cos φ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [capΘ_lt_pi_half true]⟩
      have hcosφ_gt : (282 : ℝ) / 1000 < Real.cos φ := by
        have hsq : (282 / 1000 : ℝ) ^ 2 < Real.cos φ ^ 2 := by
          have := Real.sin_sq_add_cos_sq φ; nlinarith
        nlinarith
      have hcz_lt : capCz true < (1 : ℝ) / 1000 := by
        have h1 : ((capCz_iv true).hi : ℝ) * 1000 < scaleR := by
          unfold scaleR; exact_mod_cast z_bounds_decide.2.2.2.2.2.2
        have h2 : ((capCz_iv true).hi : ℝ) / scaleR < (1 : ℝ) / 1000 := by
          rw [div_lt_div_iff₀ scaleR_pos (by norm_num)]; linarith
        exact (mem_capCz true).2.trans_lt h2
      have hbfy_abs : (2105 : ℝ) / 1000 < |bfPos true cs2 φ 1| := by
        have hbfy : bfPos true cs2 φ 1 = (cs2 : ℝ) * (-1) * capQ true * (capCz true - Real.cos φ) := rfl
        rw [hbfy, hQ]
        have hcs_abs : |(cs2 : ℝ)| = 1 := by rcases hcs with rfl | rfl <;> norm_num
        rw [show (cs2 : ℝ) * (-1) * (15 / 2) * (capCz true - Real.cos φ) =
            (cs2 : ℝ) * ((15 / 2) * (Real.cos φ - capCz true)) by ring, abs_mul, hcs_abs, one_mul,
            abs_of_pos (by linarith)]
        linarith
      have hbsy_abs : |bsPos false α 1| < (1 : ℝ) / 10 := by
        have hbsy : bsPos false α 1 = Real.cos α * capY false := rfl
        rw [hbsy, abs_mul, abs_of_pos capY_in_pos]
        nlinarith [Real.abs_cos_le_one α, capY_in_lt_tenth, capY_in_pos]
      have htri : |bfPos true cs2 φ 1| - |bsPos false α 1| ≤ |bsPos false α 1 - bfPos true cs2 φ 1| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
      linarith
  ·
    apply norm_gt_two_of_coord_gt_two 2
    have hsinα : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hα1
    have hz1 : bsPos true α 2 ≤ -capZ true := by
      simp only [bsPos, PiLp.toLp_apply, Matrix.cons_val]; nlinarith [capD_pos true]
    have hz2 : -capZ false ≤ bfPos false cs2 φ 2 := bfPos_z_ge_neg_capZ false cs2 hφ0 hφ1
    have hsep := capVertSep_gt_two
    have hd := capD_pos false
    rw [abs_of_neg (by linarith)]; linarith
  · exact absurd rfl hne

lemma dist_ts_strand_gt_two (second : Bool) (n : ℕ) (o : Bool) (cs : Int) {α u : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi) (hu1 : u ≤ paramU n) :
    2 < ‖tsPos second n α - strandPos o cs u‖ := by
  apply norm_gt_two_of_coord_gt_two 2
  have hsin : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hα1
  have hz1 : paramZ n + capZstar ≤ tsPos second n α 2 := by
    cases second <;> simp only [tsPos, rotZPi, Bool.false_eq_true, ↓reduceIte,
      PiLp.toLp_apply, Matrix.cons_val] <;> nlinarith [capNormUp_pos]
  have htau : strandPos o cs u 2 = paramZ n - strandZ o (paramU n - u) := by
    have h := tauTop_strandPos o cs n (paramU n - u)
    rw [sub_sub_cancel] at h
    have hz := congrArg (fun p : R3 => p 2) h
    change paramZ n - strandZ o (paramU n - u) = strandPos o cs u 2 at hz
    exact hz.symm
  have hz2 : strandPos o cs u 2 ≤ paramZ n + (3 : ℝ) / 10 := by
    rw [htau]; linarith [strandZ_ge_neg_pt3 o (sub_nonneg.mpr hu1)]
  have hzs := capZstar_gt_nine
  rw [abs_of_pos (by linarith)]; linarith

lemma dist_ts_tf_gt_two (second : Bool) (n : ℕ) (o : Bool) (cs : Int) {α φ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o) :
    2 < ‖tsPos second n α - tfPos n o cs φ‖ := by
  apply norm_gt_two_of_coord_gt_two 2
  have hsin : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hα1
  have hz1 : paramZ n + capZ true + cClear ≤ tsPos second n α 2 := by
    cases second <;> simp only [tsPos, rotZPi, Bool.false_eq_true, ↓reduceIte,
      PiLp.toLp_apply, Matrix.cons_val, capZstar] <;> nlinarith [capNormUp_pos]
  have hz2 : tfPos n o cs φ 2 ≤ paramZ n + capZ o := by
    simp only [tfPos, tauTop, PiLp.toLp_apply, Matrix.cons_val]
    linarith [bfPos_z_ge_neg_capZ o cs hφ0 hφ1]
  have hZo : capZ o ≤ capZ true := by
    cases o
    · linarith [capVertSep_gt_two, capD_pos false]
    · exact le_rfl
  have hcl : (2 : ℝ) < cClear := by unfold cClear clear_num clear_den; norm_num
  rw [abs_of_pos (by linarith)]; linarith

private lemma norm_gt_two_of_top_plane {p q : R3}
    (hp : ((capY true + capY false) * p 0 - (capX true + capX false) * p 1) / capNormUp =
      capPlaneDist / 2)
    (hq : ((capY true + capY false) * q 0 - (capX true + capX false) * q 1) / capNormUp =
      -(capPlaneDist / 2)) :
    2 < ‖p - q‖ := by
  have hn : 0 < capNormUp := capNormUp_pos
  set nx : ℝ := (capY true + capY false) / capNormUp
  set ny : ℝ := -(capX true + capX false) / capNormUp
  have hunit : nx ^ 2 + ny ^ 2 = 1 := by
    have hsq : (capX false + capX true) ^ 2 + (capY true + capY false) ^ 2 = capNormUp ^ 2 := by
      unfold capNormUp; exact (Real.sq_sqrt (by positivity)).symm
    dsimp only [nx, ny]; field_simp [hn.ne']; nlinarith
  have hdot : nx * (p 0 - q 0) + ny * (p 1 - q 1) = capPlaneDist := by
    have h1 : nx * p 0 + ny * p 1 = capPlaneDist / 2 := by
      dsimp only [nx, ny]; rw [← hp]; field_simp [hn.ne']; ring
    have h2 : nx * q 0 + ny * q 1 = -(capPlaneDist / 2) := by
      dsimp only [nx, ny]; rw [← hq]; field_simp [hn.ne']; ring
    linarith
  have hcs : (nx * (p 0 - q 0) + ny * (p 1 - q 1)) ^ 2 ≤
      (nx ^ 2 + ny ^ 2) * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
    nlinarith [sq_nonneg (nx * (p 1 - q 1) - ny * (p 0 - q 0))]
  have hnorm2 : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ≤ ‖p - q‖ ^ 2 := by
    rw [norm_sq_R3]; simp only [PiLp.sub_apply]; nlinarith [sq_nonneg (p 2 - q 2)]
  rw [hdot, hunit, one_mul] at hcs
  have hpd := capPlaneDist_gt_two
  nlinarith [norm_nonneg (p - q)]

private lemma plane_val_ts (second : Bool) (n : ℕ) (α : ℝ) :
    ((capY true + capY false) * tsPos second n α 0 -
      (capX true + capX false) * tsPos second n α 1) / capNormUp =
      if second then -(capPlaneDist / 2) else capPlaneDist / 2 := by
  have hn : capNormUp ≠ 0 := capNormUp_pos.ne'
  cases second <;> simp only [tsPos, rotZPi, Bool.false_eq_true, ↓reduceIte,
    PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, capPlaneDist] <;>
    field_simp [hn] <;> ring

private lemma plane_val_tv (n : ℕ) (o : Bool) (cs : Int) (s : ℝ) :
    ((capY true + capY false) * tvPos n o cs s 0 -
      (capX true + capX false) * tvPos n o cs s 1) / capNormUp =
      (if o then (cs : ℝ) else -(cs : ℝ)) * (capPlaneDist / 2) := by
  have hn : capNormUp ≠ 0 := capNormUp_pos.ne'
  cases o <;> simp only [tvPos, Bool.false_eq_true, ↓reduceIte,
    PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, capPlaneDist] <;>
    field_simp [hn] <;> ring

lemma dist_ts_ts_gt_two (n : ℕ) (α1 α2 : ℝ) :
    2 < ‖tsPos false n α1 - tsPos true n α2‖ :=
  norm_gt_two_of_top_plane (by simpa using plane_val_ts false n α1)
    (by simpa using plane_val_ts true n α2)

lemma dist_ts_tv_opp_plane_gt_two (second : Bool) (n : ℕ) (o : Bool) {cs : Int}
    (hopp : (second = false ∧ ((o = true ∧ cs = -1) ∨ (o = false ∧ cs = 1))) ∨
            (second = true ∧ ((o = true ∧ cs = 1) ∨ (o = false ∧ cs = -1))))
    (α s : ℝ) :
    2 < ‖tsPos second n α - tvPos n o cs s‖ := by
  rcases hopp with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact norm_gt_two_of_top_plane (by simpa using plane_val_ts false n α)
      (by simpa using plane_val_tv n true (-1) s)
  · exact norm_gt_two_of_top_plane (by simpa using plane_val_ts false n α)
      (by simpa using plane_val_tv n false 1 s)
  · rw [norm_sub_rev]
    exact norm_gt_two_of_top_plane (by simpa using plane_val_tv n true 1 s)
      (by simpa using plane_val_ts true n α)
  · rw [norm_sub_rev]
    exact norm_gt_two_of_top_plane (by simpa using plane_val_tv n false (-1) s)
      (by simpa using plane_val_ts true n α)

lemma dist_bot_top_gt_two {n : ℕ} (hn : 1 ≤ n) {p q : R3}
    (hp : p 2 ≤ 0) (hq : paramZ n ≤ q 2) :
    2 < ‖p - q‖ := by
  apply norm_gt_two_of_coord_gt_two 2
  have hz := paramZ_gt_twenty hn
  rw [abs_of_neg (by linarith)]; linarith

end TightKnotC22b
