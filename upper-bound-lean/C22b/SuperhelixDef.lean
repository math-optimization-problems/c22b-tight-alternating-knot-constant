module

public import C22b.HarmTable
public import C22b.OctantTrigFast

@[expose] public section

open Real MeasureTheory Finset

namespace TightKnotC22b

def fevalStrandFastFromHarm (cs : Int) (U : Iv) (h : HarmAcc) : StrandIv :=
  match fphaseIv cs U with
  | ⟨tlo, thi⟩ =>
    let T_iv : Iv := ⟨tlo, thi⟩
    match fcosSinIv T_iv with
    | (⟨ct1, ct2⟩, ⟨st1, st2⟩) =>
      fevalStrandFromHarm cs T_iv ⟨ct1, ct2⟩ ⟨st1, st2⟩ h

lemma mem_fevalStrandFastFromHarm (isOuter : Bool) (cs : Int) {u : ℝ} {U : Iv} {h : HarmAcc}
    (hU : U.Mem u) (hh : HarmMem isOuter u h) :
    (fevalStrandFastFromHarm cs U h).Mem u isOuter cs := by
  unfold fevalStrandFastFromHarm
  rw [fphaseIv_eq]
  have hT_iv : (phaseIv cs U).Mem (strandPhase cs u) := mem_phaseIv cs hU
  cases hT : phaseIv cs U with | mk tlo thi =>
  rw [hT] at hT_iv
  dsimp only
  have hcst := mem_cosSinIv hT_iv
  rw [fcosSinIv_eq]
  cases hcs : cosSinIv ⟨tlo, thi⟩ with | mk ct st =>
  cases ct with | mk ct1 ct2 => cases st with | mk st1 st2 =>
  rw [hcs] at hcst
  dsimp only
  rw [fevalStrandFromHarm_eq]
  rcases hh with ⟨hA', hdA', hddA', hB', hdB', hddB', hT', hdT', hddT'⟩
  have hrad := Iv.mem_sub mem_R_iv hA'
  have htan := Iv.mem_sub (Iv.mem_mul mem_hs_iv hB') (Iv.mem_mul mem_Rs_iv hT')
  have hrad' := Iv.mem_neg hdA'
  have htan' := Iv.mem_sub (Iv.mem_mul mem_hs_iv hdB') (Iv.mem_mul mem_Rs_iv hdT')
  have hrad'' := Iv.mem_neg hddA'
  have htan'' := Iv.mem_sub (Iv.mem_mul mem_hs_iv hddB') (Iv.mem_mul mem_Rs_iv hddT')
  have hlamCs : (lam_iv.scaleInt cs).Mem (clam * (cs : ℝ)) := by
    simpa [mul_comm] using Iv.mem_scaleInt cs mem_lam_iv
  have hdR := Iv.mem_add hrad' (Iv.mem_mul mem_invN_iv htan)
  have hdT_v := Iv.mem_sub htan' (Iv.mem_mul mem_invN_iv hrad)
  have hddR : ((h.ddA.neg.add ((invN_iv.mul ((hs_iv.mul h.dB).sub (Rs_iv.mul h.dT))).scaleInt 2)).sub (invN2_iv.mul (R_iv.sub h.A))).Mem
      (strandRad'' isOuter u + 2 * cinvN * strandTan' isOuter u - cinvN ^ 2 * strandRad isOuter u) := by
    have h2t := Iv.mem_scaleInt 2 (Iv.mem_mul mem_invN_iv htan')
    have hn2 := Iv.mem_mul mem_invN2_iv hrad
    have hres := Iv.mem_sub (Iv.mem_add hrad'' h2t) hn2
    have he : strandRad'' isOuter u + 2 * cinvN * strandTan' isOuter u - cinvN ^ 2 * strandRad isOuter u =
        -fourierCosDeriv2 (strandAs isOuter) u + ((2 : Int) : ℝ) * (cinvN * (chs * fourierSinDeriv (strandBs isOuter) u - cRs * fourierSinDeriv (strandTs isOuter) u)) -
        (cinvN * cinvN) * (cR - fourierCos (strandA0 isOuter) (strandAs isOuter) u) := by
      unfold strandRad'' strandTan' strandRad; push_cast; ring
    exact he ▸ hres
  have hddT_v : ((((hs_iv.mul h.ddB).sub (Rs_iv.mul h.ddT)).sub ((invN_iv.mul h.dA.neg).scaleInt 2)).sub (invN2_iv.mul ((hs_iv.mul h.B).sub (Rs_iv.mul h.T)))).Mem
      (strandTan'' isOuter u - 2 * cinvN * strandRad' isOuter u - cinvN ^ 2 * strandTan isOuter u) := by
    have h2r := Iv.mem_scaleInt 2 (Iv.mem_mul mem_invN_iv hrad')
    have hn2 := Iv.mem_mul mem_invN2_iv htan
    have hres := Iv.mem_sub (Iv.mem_sub htan'' h2r) hn2
    have he : strandTan'' isOuter u - 2 * cinvN * strandRad' isOuter u - cinvN ^ 2 * strandTan isOuter u =
        (chs * fourierSinDeriv2 (strandBs isOuter) u - cRs * fourierSinDeriv2 (strandTs isOuter) u) -
        ((2 : Int) : ℝ) * (cinvN * (-fourierCosDeriv (strandAs isOuter) u)) -
        (cinvN * cinvN) * (chs * fourierSin (strandBs isOuter) u - cRs * fourierSin (strandTs isOuter) u) := by
      unfold strandTan'' strandRad' strandTan; push_cast; ring
    exact he ▸ hres
  unfold StrandIv.Mem
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrad⟩
  · exact Iv.mem_mul hlamCs (Iv.mem_add (Iv.mem_mul hrad hcst.1) (Iv.mem_mul htan hcst.2))
  · convert Iv.mem_mul hlamCs (Iv.mem_add (Iv.mem_mul (Iv.mem_neg hrad) hcst.2) (Iv.mem_mul htan hcst.1)) using 1
    unfold strandY strandRad strandTan; ring
  · rw [strandZOf_eq]
    exact Iv.mem_mul mem_lam_iv (Iv.mem_add (Iv.mem_add (Iv.mem_mul mem_h_iv hT_iv) (Iv.mem_mul mem_Rs_iv hB'))
      (Iv.mem_mul mem_hs_iv hT'))
  · exact Iv.mem_mul hlamCs (Iv.mem_add (Iv.mem_mul hdR hcst.1) (Iv.mem_mul hdT_v hcst.2))
  · convert Iv.mem_mul hlamCs (Iv.mem_add (Iv.mem_mul (Iv.mem_neg hdR) hcst.2) (Iv.mem_mul hdT_v hcst.1)) using 1
    unfold strandVY strandRad' strandTan' strandRad strandTan; ring
  · exact Iv.mem_mul mem_lam_iv (Iv.mem_add (Iv.mem_add (Iv.mem_mul mem_h_iv mem_invN_iv) (Iv.mem_mul mem_Rs_iv hdB'))
      (Iv.mem_mul mem_hs_iv hdT'))
  · exact Iv.mem_mul hlamCs (Iv.mem_add (Iv.mem_mul hddR hcst.1) (Iv.mem_mul hddT_v hcst.2))
  · convert Iv.mem_mul hlamCs (Iv.mem_add (Iv.mem_mul (Iv.mem_neg hddR) hcst.2) (Iv.mem_mul hddT_v hcst.1)) using 1
    unfold strandAY strandRad'' strandTan'' strandRad' strandTan' strandRad strandTan; ring
  · exact Iv.mem_mul mem_lam_iv (Iv.mem_add (Iv.mem_mul mem_Rs_iv hddB') (Iv.mem_mul mem_hs_iv hddT'))

def fevalStrandFastExact (isOuter : Bool) (cs : Int) (U : Iv) : StrandIv :=
  fevalStrandFastFromHarm cs U (evalHarm24Fast isOuter U)

lemma mem_fevalStrandFastExact (isOuter : Bool) (cs : Int) {u : ℝ} {U : Iv} (hU : U.Mem u) :
    (fevalStrandFastExact isOuter cs U).Mem u isOuter cs :=
  mem_fevalStrandFastFromHarm isOuter cs hU (mem_evalHarm24Fast isOuter hU)

def fevalStrandFastTabFromHarm (cs : Int) (U : Iv) (h : HarmAcc) : StrandIv :=
  match fphaseIv cs U with
  | ⟨tlo, thi⟩ =>
    let T_iv : Iv := ⟨tlo, thi⟩
    match fcosSinTab T_iv with
    | (⟨ct1, ct2⟩, ⟨st1, st2⟩) =>
      fevalStrandFromHarm cs T_iv ⟨ct1, ct2⟩ ⟨st1, st2⟩ h

lemma mem_fevalStrandFastTabFromHarm (isOuter : Bool) (cs : Int) {u : ℝ} {U : Iv} {h : HarmAcc}
    (hU : U.Mem u) (hh : HarmMem isOuter u h) :
    (fevalStrandFastTabFromHarm cs U h).Mem u isOuter cs := by
  unfold fevalStrandFastTabFromHarm
  rw [fphaseIv_eq]
  have hT_iv : (phaseIv cs U).Mem (strandPhase cs u) := mem_phaseIv cs hU
  cases hT : phaseIv cs U with | mk tlo thi =>
  rw [hT] at hT_iv; dsimp only
  have hcst := mem_fcosSinTab hT_iv
  cases hcs : fcosSinTab ⟨tlo, thi⟩ with | mk ct st =>
  cases ct with | mk ct1 ct2 => cases st with | mk st1 st2 =>
  rw [hcs] at hcst; dsimp only
  rw [fevalStrandFromHarm_eq]
  rcases hh with ⟨hA', hdA', hddA', hB', hdB', hddB', hT', hdT', hddT'⟩
  have hrad := Iv.mem_sub mem_R_iv hA'
  have htan := Iv.mem_sub (Iv.mem_mul mem_hs_iv hB') (Iv.mem_mul mem_Rs_iv hT')
  have hrad' := Iv.mem_neg hdA'
  have htan' := Iv.mem_sub (Iv.mem_mul mem_hs_iv hdB') (Iv.mem_mul mem_Rs_iv hdT')
  have hrad'' := Iv.mem_neg hddA'
  have htan'' := Iv.mem_sub (Iv.mem_mul mem_hs_iv hddB') (Iv.mem_mul mem_Rs_iv hddT')
  have hlamCs : (lam_iv.scaleInt cs).Mem (clam * (cs : ℝ)) := by
    simpa [mul_comm] using Iv.mem_scaleInt cs mem_lam_iv
  have hdR := Iv.mem_add hrad' (Iv.mem_mul mem_invN_iv htan)
  have hdT_v := Iv.mem_sub htan' (Iv.mem_mul mem_invN_iv hrad)
  have hddR : ((h.ddA.neg.add ((invN_iv.mul ((hs_iv.mul h.dB).sub (Rs_iv.mul h.dT))).scaleInt 2)).sub (invN2_iv.mul (R_iv.sub h.A))).Mem
      (strandRad'' isOuter u + 2 * cinvN * strandTan' isOuter u - cinvN ^ 2 * strandRad isOuter u) := by
    have h2t := Iv.mem_scaleInt 2 (Iv.mem_mul mem_invN_iv htan')
    have hn2 := Iv.mem_mul mem_invN2_iv hrad
    have hres := Iv.mem_sub (Iv.mem_add hrad'' h2t) hn2
    have he : strandRad'' isOuter u + 2 * cinvN * strandTan' isOuter u - cinvN ^ 2 * strandRad isOuter u =
        -fourierCosDeriv2 (strandAs isOuter) u + ((2 : Int) : ℝ) * (cinvN * (chs * fourierSinDeriv (strandBs isOuter) u - cRs * fourierSinDeriv (strandTs isOuter) u)) -
        (cinvN * cinvN) * (cR - fourierCos (strandA0 isOuter) (strandAs isOuter) u) := by
      unfold strandRad'' strandTan' strandRad; push_cast; ring
    exact he ▸ hres
  have hddT_v : ((((hs_iv.mul h.ddB).sub (Rs_iv.mul h.ddT)).sub ((invN_iv.mul h.dA.neg).scaleInt 2)).sub (invN2_iv.mul ((hs_iv.mul h.B).sub (Rs_iv.mul h.T)))).Mem
      (strandTan'' isOuter u - 2 * cinvN * strandRad' isOuter u - cinvN ^ 2 * strandTan isOuter u) := by
    have h2r := Iv.mem_scaleInt 2 (Iv.mem_mul mem_invN_iv hrad')
    have hn2 := Iv.mem_mul mem_invN2_iv htan
    have hres := Iv.mem_sub (Iv.mem_sub htan'' h2r) hn2
    have he : strandTan'' isOuter u - 2 * cinvN * strandRad' isOuter u - cinvN ^ 2 * strandTan isOuter u =
        (chs * fourierSinDeriv2 (strandBs isOuter) u - cRs * fourierSinDeriv2 (strandTs isOuter) u) -
        ((2 : Int) : ℝ) * (cinvN * (-fourierCosDeriv (strandAs isOuter) u)) -
        (cinvN * cinvN) * (chs * fourierSin (strandBs isOuter) u - cRs * fourierSin (strandTs isOuter) u) := by
      unfold strandTan'' strandRad' strandTan; push_cast; ring
    exact he ▸ hres
  unfold StrandIv.Mem
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrad⟩
  · exact Iv.mem_mul hlamCs (Iv.mem_add (Iv.mem_mul hrad hcst.1) (Iv.mem_mul htan hcst.2))
  · convert Iv.mem_mul hlamCs (Iv.mem_add (Iv.mem_mul (Iv.mem_neg hrad) hcst.2) (Iv.mem_mul htan hcst.1)) using 1
    unfold strandY strandRad strandTan; ring
  · rw [strandZOf_eq]
    exact Iv.mem_mul mem_lam_iv (Iv.mem_add (Iv.mem_add (Iv.mem_mul mem_h_iv hT_iv) (Iv.mem_mul mem_Rs_iv hB'))
      (Iv.mem_mul mem_hs_iv hT'))
  · exact Iv.mem_mul hlamCs (Iv.mem_add (Iv.mem_mul hdR hcst.1) (Iv.mem_mul hdT_v hcst.2))
  · convert Iv.mem_mul hlamCs (Iv.mem_add (Iv.mem_mul (Iv.mem_neg hdR) hcst.2) (Iv.mem_mul hdT_v hcst.1)) using 1
    unfold strandVY strandRad' strandTan' strandRad strandTan; ring
  · exact Iv.mem_mul mem_lam_iv (Iv.mem_add (Iv.mem_add (Iv.mem_mul mem_h_iv mem_invN_iv) (Iv.mem_mul mem_Rs_iv hdB'))
      (Iv.mem_mul mem_hs_iv hdT'))
  · exact Iv.mem_mul hlamCs (Iv.mem_add (Iv.mem_mul hddR hcst.1) (Iv.mem_mul hddT_v hcst.2))
  · convert Iv.mem_mul hlamCs (Iv.mem_add (Iv.mem_mul (Iv.mem_neg hddR) hcst.2) (Iv.mem_mul hddT_v hcst.1)) using 1
    unfold strandAY strandRad'' strandTan'' strandRad' strandTan' strandRad strandTan; ring
  · exact Iv.mem_mul mem_lam_iv (Iv.mem_add (Iv.mem_mul mem_Rs_iv hddB') (Iv.mem_mul mem_hs_iv hddT'))

def fevalStrandFast (isOuter : Bool) (cs : Int) (U : Iv) : StrandIv :=
  fevalStrandFastTabFromHarm cs U (evalHarmTable isOuter U)

lemma mem_fevalStrandFast (isOuter : Bool) (cs : Int) {u : ℝ} {U : Iv} (hU : U.Mem u) :
    (fevalStrandFast isOuter cs U).Mem u isOuter cs :=
  mem_fevalStrandFastTabFromHarm isOuter cs hU (mem_evalHarmTable isOuter hU)

def evalRotInvFromHarm (H : HarmAcc) : Iv × Iv :=
  match H with
  | ⟨hA, hdA, hddA, hB, hdB, hddB, hT, hdT, hddT⟩ =>
    match fsub R_iv_lit hA,
          fsub (fmulSign hs_iv_lit hB) (fmulSign Rs_iv_lit hT),
          fneg hdA,
          fsub (fmulSign hs_iv_lit hdB) (fmulSign Rs_iv_lit hdT),
          fneg hddA,
          fsub (fmulSign hs_iv_lit hddB) (fmulSign Rs_iv_lit hddT),
          fsq lam_iv_lit with
    | ⟨r1, r2⟩, ⟨t1, t2⟩, ⟨dr1, dr2⟩, ⟨dt1, dt2⟩, ⟨ddr1, ddr2⟩, ⟨ddt1, ddt2⟩, ⟨l2a, l2b⟩ =>
      let rad : Iv := ⟨r1, r2⟩; let tan : Iv := ⟨t1, t2⟩
      let rad' : Iv := ⟨dr1, dr2⟩; let tan' : Iv := ⟨dt1, dt2⟩
      let rad'' : Iv := ⟨ddr1, ddr2⟩; let tan'' : Iv := ⟨ddt1, ddt2⟩
      let lam2 : Iv := ⟨l2a, l2b⟩
      match fadd rad' (fmulSign invN_iv_lit tan),
            fsub tan' (fmulSign invN_iv_lit rad),
            fadd (fadd (fmulSign h_iv_lit invN_iv_lit) (fmulSign Rs_iv_lit hdB)) (fmulSign hs_iv_lit hdT),
            fadd rad'' (fmulSign invN_iv_lit tan'),
            fsub tan'' (fmulSign invN_iv_lit rad'),
            fadd (fmulSign Rs_iv_lit hddB) (fmulSign hs_iv_lit hddT) with
      | ⟨dR1, dR2⟩, ⟨dT1, dT2⟩, ⟨vz1, vz2⟩, ⟨dR'1, dR'2⟩, ⟨dT'1, dT'2⟩, ⟨az1, az2⟩ =>
        let dR : Iv := ⟨dR1, dR2⟩; let dT : Iv := ⟨dT1, dT2⟩; let vz0 : Iv := ⟨vz1, vz2⟩
        let v2 := fmulSign lam2 (fadd (fadd (fsq dR) (fsq dT)) (fsq vz0))
        let gp := fscale 2 (fmulSign lam2 (fadd (fadd (fmul dR ⟨dR'1, dR'2⟩) (fmul dT ⟨dT'1, dT'2⟩)) (fmul vz0 ⟨az1, az2⟩)))
        (v2, gp)

lemma mem_evalRotInvFromHarm (isOuter : Bool) {u : ℝ} {H : HarmAcc} (hharm : HarmMem isOuter u H) :
    (evalRotInvFromHarm H).1.Mem (‖strandVel isOuter 1 u‖ ^ 2) ∧
    (evalRotInvFromHarm H).2.Mem
      (2 * (strandVX isOuter 1 u * strandAX isOuter 1 u +
            strandVY isOuter 1 u * strandAY isOuter 1 u +
            strandVZ isOuter u * strandAZ isOuter u)) := by
  unfold evalRotInvFromHarm
  rcases hharm with ⟨hA', hdA', hddA', hB', hdB', hddB', hT', hdT', hddT'⟩
  have hR_m : R_iv_lit.Mem cR := by rw [scalar_iv_lit_eq.1]; exact mem_R_iv
  have hlam_m : lam_iv_lit.Mem clam := by rw [scalar_iv_lit_eq.2.1]; exact mem_lam_iv
  have hh_m : h_iv_lit.Mem ch := by rw [scalar_iv_lit_eq.2.2.1]; exact mem_h_iv
  have hhs_m : hs_iv_lit.Mem chs := by rw [scalar_iv_lit_eq.2.2.2.1]; exact mem_hs_iv
  have hRs_m : Rs_iv_lit.Mem cRs := by rw [scalar_iv_lit_eq.2.2.2.2.1]; exact mem_Rs_iv
  have hinvN_m : invN_iv_lit.Mem cinvN := by rw [scalar_iv_lit_eq.2.2.2.2.2.1]; exact mem_invN_iv
  cases H with | mk hA hdA hddA hB hdB hddB hT hdT hddT =>
  dsimp only at hA' hdA' hddA' hB' hdB' hddB' hT' hdT' hddT' ⊢
  have hrad : (fsub R_iv_lit hA).Mem (strandRad isOuter u) := by
    rw [fsub_eq]; exact Iv.mem_sub hR_m hA'
  have htan : (fsub (fmulSign hs_iv_lit hB) (fmulSign Rs_iv_lit hT)).Mem (strandTan isOuter u) := by
    rw [fsub_eq]; exact Iv.mem_sub (mem_fmulSign hhs_m hB') (mem_fmulSign hRs_m hT')
  have hrad' : (fneg hdA).Mem (strandRad' isOuter u) := by rw [fneg_eq]; exact Iv.mem_neg hdA'
  have htan' : (fsub (fmulSign hs_iv_lit hdB) (fmulSign Rs_iv_lit hdT)).Mem (strandTan' isOuter u) := by
    rw [fsub_eq]; exact Iv.mem_sub (mem_fmulSign hhs_m hdB') (mem_fmulSign hRs_m hdT')
  have hrad'' : (fneg hddA).Mem (strandRad'' isOuter u) := by rw [fneg_eq]; exact Iv.mem_neg hddA'
  have htan'' : (fsub (fmulSign hs_iv_lit hddB) (fmulSign Rs_iv_lit hddT)).Mem (strandTan'' isOuter u) := by
    rw [fsub_eq]; exact Iv.mem_sub (mem_fmulSign hhs_m hddB') (mem_fmulSign hRs_m hddT')
  have hlam2 : (fsq lam_iv_lit).Mem (clam * clam) := by rw [fsq_eq]; exact Iv.mem_sq hlam_m
  rcases hrad_iv : fsub R_iv_lit hA with ⟨r1, r2⟩
  rcases htan_iv : fsub (fmulSign hs_iv_lit hB) (fmulSign Rs_iv_lit hT) with ⟨t1, t2⟩
  rcases hrad'_iv : fneg hdA with ⟨rp1, rp2⟩
  rcases htan'_iv : fsub (fmulSign hs_iv_lit hdB) (fmulSign Rs_iv_lit hdT) with ⟨tp1, tp2⟩
  rcases hrad''_iv : fneg hddA with ⟨rpp1, rpp2⟩
  rcases htan''_iv : fsub (fmulSign hs_iv_lit hddB) (fmulSign Rs_iv_lit hddT) with ⟨tpp1, tpp2⟩
  rcases hlam2_iv : fsq lam_iv_lit with ⟨l1, l2⟩
  rw [hrad_iv] at hrad; rw [htan_iv] at htan; rw [hrad'_iv] at hrad'; rw [htan'_iv] at htan'
  rw [hrad''_iv] at hrad''; rw [htan''_iv] at htan''; rw [hlam2_iv] at hlam2
  dsimp only
  set dR_r : ℝ := strandRad' isOuter u + cinvN * strandTan isOuter u
  set dT_r : ℝ := strandTan' isOuter u - cinvN * strandRad isOuter u
  set vz0_r : ℝ := ch * cinvN + cRs * fourierSinDeriv (strandBs isOuter) u + chs * fourierSinDeriv (strandTs isOuter) u
  set dR'_r : ℝ := strandRad'' isOuter u + cinvN * strandTan' isOuter u
  set dT'_r : ℝ := strandTan'' isOuter u - cinvN * strandRad' isOuter u
  set az0_r : ℝ := cRs * fourierSinDeriv2 (strandBs isOuter) u + chs * fourierSinDeriv2 (strandTs isOuter) u
  have hdR_m : (fadd ⟨rp1, rp2⟩ (fmulSign invN_iv_lit ⟨t1, t2⟩)).Mem dR_r := by
    rw [fadd_eq]; exact Iv.mem_add hrad' (mem_fmulSign hinvN_m htan)
  have hdT_m : (fsub ⟨tp1, tp2⟩ (fmulSign invN_iv_lit ⟨r1, r2⟩)).Mem dT_r := by
    rw [fsub_eq]; exact Iv.mem_sub htan' (mem_fmulSign hinvN_m hrad)
  have hvz0_m : (fadd (fadd (fmulSign h_iv_lit invN_iv_lit) (fmulSign Rs_iv_lit hdB)) (fmulSign hs_iv_lit hdT)).Mem vz0_r := by
    rw [fadd_eq, fadd_eq]
    exact Iv.mem_add (Iv.mem_add (mem_fmulSign hh_m hinvN_m) (mem_fmulSign hRs_m hdB')) (mem_fmulSign hhs_m hdT')
  have hdR'_m : (fadd ⟨rpp1, rpp2⟩ (fmulSign invN_iv_lit ⟨tp1, tp2⟩)).Mem dR'_r := by
    rw [fadd_eq]; exact Iv.mem_add hrad'' (mem_fmulSign hinvN_m htan')
  have hdT'_m : (fsub ⟨tpp1, tpp2⟩ (fmulSign invN_iv_lit ⟨rp1, rp2⟩)).Mem dT'_r := by
    rw [fsub_eq]; exact Iv.mem_sub htan'' (mem_fmulSign hinvN_m hrad')
  have haz0_m : (fadd (fmulSign Rs_iv_lit hddB) (fmulSign hs_iv_lit hddT)).Mem az0_r := by
    rw [fadd_eq]; exact Iv.mem_add (mem_fmulSign hRs_m hddB') (mem_fmulSign hhs_m hddT')
  rcases hdR_iv : fadd ⟨rp1, rp2⟩ (fmulSign invN_iv_lit ⟨t1, t2⟩) with ⟨dR1, dR2⟩
  rcases hdT_iv : fsub ⟨tp1, tp2⟩ (fmulSign invN_iv_lit ⟨r1, r2⟩) with ⟨dT1, dT2⟩
  rcases hvz_iv : fadd (fadd (fmulSign h_iv_lit invN_iv_lit) (fmulSign Rs_iv_lit hdB)) (fmulSign hs_iv_lit hdT) with ⟨vz1, vz2⟩
  rcases hdR'_iv : fadd ⟨rpp1, rpp2⟩ (fmulSign invN_iv_lit ⟨tp1, tp2⟩) with ⟨dR'1, dR'2⟩
  rcases hdT'_iv : fsub ⟨tpp1, tpp2⟩ (fmulSign invN_iv_lit ⟨rp1, rp2⟩) with ⟨dT'1, dT'2⟩
  rcases haz_iv : fadd (fmulSign Rs_iv_lit hddB) (fmulSign hs_iv_lit hddT) with ⟨az1, az2⟩
  rw [hdR_iv] at hdR_m; rw [hdT_iv] at hdT_m; rw [hvz_iv] at hvz0_m
  rw [hdR'_iv] at hdR'_m; rw [hdT'_iv] at hdT'_m; rw [haz_iv] at haz0_m
  dsimp only
  have hv2_m : (fmulSign ⟨l1, l2⟩ (fadd (fadd (fsq ⟨dR1, dR2⟩) (fsq ⟨dT1, dT2⟩)) (fsq ⟨vz1, vz2⟩))).Mem
      ((clam * clam) * (dR_r * dR_r + dT_r * dT_r + vz0_r * vz0_r)) := by
    apply mem_fmulSign hlam2
    rw [fadd_eq, fadd_eq, fsq_eq, fsq_eq, fsq_eq]
    exact Iv.mem_add (Iv.mem_add (Iv.mem_sq hdR_m) (Iv.mem_sq hdT_m)) (Iv.mem_sq hvz0_m)
  have hgp_m : (fscale 2 (fmulSign ⟨l1, l2⟩ (fadd (fadd (fmul ⟨dR1, dR2⟩ ⟨dR'1, dR'2⟩) (fmul ⟨dT1, dT2⟩ ⟨dT'1, dT'2⟩)) (fmul ⟨vz1, vz2⟩ ⟨az1, az2⟩)))).Mem
      (((2 : Int) : ℝ) * ((clam * clam) * (dR_r * dR'_r + dT_r * dT'_r + vz0_r * az0_r))) := by
    rw [fscale_eq]
    apply Iv.mem_scaleInt 2
    apply mem_fmulSign hlam2
    rw [fadd_eq, fadd_eq, fmul_eq, fmul_eq, fmul_eq]
    exact Iv.mem_add (Iv.mem_add (Iv.mem_mul hdR_m hdR'_m) (Iv.mem_mul hdT_m hdT'_m)) (Iv.mem_mul hvz0_m haz0_m)
  have hcs2 : Real.sin (u * cinvN) ^ 2 + Real.cos (u * cinvN) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  constructor
  · have hv2_eq : ‖strandVel isOuter 1 u‖ ^ 2 = (clam * clam) * (dR_r * dR_r + dT_r * dT_r + vz0_r * vz0_r) := by
      rw [norm_sq_R3]
      simp only [strandVel, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      unfold strandVX strandVY strandVZ strandPhase
      simp only [↓reduceIte]
      dsimp only [dR_r, dT_r, vz0_r]
      have h1 : (clam * (1 : Int) * (dR_r * Real.cos (u * cinvN) + dT_r * Real.sin (u * cinvN))) ^ 2 +
          (clam * (1 : Int) * (-dR_r * Real.sin (u * cinvN) + dT_r * Real.cos (u * cinvN))) ^ 2 =
          (clam * clam) * (dR_r * dR_r + dT_r * dT_r) * (Real.sin (u * cinvN) ^ 2 + Real.cos (u * cinvN) ^ 2) := by
        push_cast; ring
      have h2 : (clam * (1 : Int) * ((strandRad' isOuter u + cinvN * strandTan isOuter u) * Real.cos (u * cinvN) +
          (strandTan' isOuter u - cinvN * strandRad isOuter u) * Real.sin (u * cinvN))) ^ 2 +
          (clam * (1 : Int) * (-(strandRad' isOuter u + cinvN * strandTan isOuter u) * Real.sin (u * cinvN) +
          (strandTan' isOuter u - cinvN * strandRad isOuter u) * Real.cos (u * cinvN))) ^ 2 =
          (clam * clam) * (dR_r * dR_r + dT_r * dT_r) := by
        dsimp only [dR_r, dT_r] at h1 ⊢; rw [h1, hcs2, mul_one]
      rw [h2]; ring
    exact hv2_eq.symm ▸ hv2_m
  · have hgp_eq : 2 * (strandVX isOuter 1 u * strandAX isOuter 1 u +
        strandVY isOuter 1 u * strandAY isOuter 1 u + strandVZ isOuter u * strandAZ isOuter u) =
        ((2 : Int) : ℝ) * ((clam * clam) * (dR_r * dR'_r + dT_r * dT'_r + vz0_r * az0_r)) := by
      unfold strandVX strandVY strandVZ strandAX strandAY strandAZ strandPhase
      simp only [↓reduceIte]
      have hxy : (clam * ((1 : Int) : ℝ) * (dR_r * Real.cos (u * cinvN) + dT_r * Real.sin (u * cinvN))) *
          (clam * ((1 : Int) : ℝ) * ((dR'_r + cinvN * dT_r) * Real.cos (u * cinvN) + (dT'_r - cinvN * dR_r) * Real.sin (u * cinvN))) +
          (clam * ((1 : Int) : ℝ) * (-dR_r * Real.sin (u * cinvN) + dT_r * Real.cos (u * cinvN))) *
          (clam * ((1 : Int) : ℝ) * (-(dR'_r + cinvN * dT_r) * Real.sin (u * cinvN) + (dT'_r - cinvN * dR_r) * Real.cos (u * cinvN))) =
          (clam * clam) * (dR_r * dR'_r + dT_r * dT'_r) * (Real.sin (u * cinvN) ^ 2 + Real.cos (u * cinvN) ^ 2) := by
        push_cast; ring
      rw [hcs2, mul_one] at hxy
      have hddR : strandRad'' isOuter u + 2 * cinvN * strandTan' isOuter u - cinvN ^ 2 * strandRad isOuter u = dR'_r + cinvN * dT_r := by
        dsimp only [dR'_r, dT_r]; ring
      have hddT : strandTan'' isOuter u - 2 * cinvN * strandRad' isOuter u - cinvN ^ 2 * strandTan isOuter u = dT'_r - cinvN * dR_r := by
        dsimp only [dT'_r, dR_r]; ring
      rw [hddR, hddT]
      change 2 * ((clam * ((1 : Int) : ℝ) * (dR_r * Real.cos (u * cinvN) + dT_r * Real.sin (u * cinvN))) *
          (clam * ((1 : Int) : ℝ) * ((dR'_r + cinvN * dT_r) * Real.cos (u * cinvN) + (dT'_r - cinvN * dR_r) * Real.sin (u * cinvN))) +
          (clam * ((1 : Int) : ℝ) * (-dR_r * Real.sin (u * cinvN) + dT_r * Real.cos (u * cinvN))) *
          (clam * ((1 : Int) : ℝ) * (-(dR'_r + cinvN * dT_r) * Real.sin (u * cinvN) + (dT'_r - cinvN * dR_r) * Real.cos (u * cinvN))) +
          (clam * vz0_r) * (clam * az0_r)) = _
      rw [hxy]; push_cast; ring
    exact hgp_eq.symm ▸ hgp_m

def evalRotInvFast (isOuter : Bool) (U : Iv) : Iv × Iv :=
  evalRotInvFromHarm (evalHarmTable isOuter U)

lemma mem_evalRotInvFast (isOuter : Bool) {u : ℝ} {U : Iv} (hU : U.Mem u) :
    (evalRotInvFast isOuter U).1.Mem (‖strandVel isOuter 1 u‖ ^ 2) ∧
    (evalRotInvFast isOuter U).2.Mem
      (2 * (strandVX isOuter 1 u * strandAX isOuter 1 u +
            strandVY isOuter 1 u * strandAY isOuter 1 u +
            strandVZ isOuter u * strandAZ isOuter u)) :=
  mem_evalRotInvFromHarm isOuter (mem_evalHarmTable isOuter hU)

def fcheckBox2DWith (ev : Bool → Int → Iv → StrandIv) (o1 : Bool) (c1 : Int) (o2 : Bool) (c2 : Int)
    (uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv : Iv) : Bool :=
  match ev o1 c1 uBox, ev o2 c2 vBox with
  | ⟨p1x, p1y, p1z, v1x, v1y, v1z, a1x, a1y, a1z, _⟩,
    ⟨p2x, p2y, p2z, v2x, v2y, v2z, a2x, a2y, a2z, _⟩ =>
    match fsub p1x p2x, fsub p1y p2y, fsub p1z p2z with
    | ⟨dx1, dx2⟩, ⟨dy1, dy2⟩, ⟨dz1, dz2⟩ =>
      let dx : Iv := ⟨dx1, dx2⟩; let dy : Iv := ⟨dy1, dy2⟩; let dz : Iv := ⟨dz1, dz2⟩
      let d2Nat := fdot3Iv dx dy dz dx dy dz
      if ile (Int.add (Int.mul 4 SCALE) 1) d2Nat.lo then true
      else
        match ev o1 c1 uMid, ev o2 c2 vMid with
        | ⟨m1px, m1py, m1pz, m1vx, m1vy, m1vz, _, _, _, _⟩,
          ⟨m2px, m2py, m2pz, m2vx, m2vy, m2vz, _, _, _, _⟩ =>
          match fsub m1px m2px, fsub m1py m2py, fsub m1pz m2pz,
                fsub m1vx m2vx, fsub m1vy m2vy, fsub m1vz m2vz,
                fneg m2vx, fneg m2vy, fneg m2vz with
          | ⟨dmx1, dmx2⟩, ⟨dmy1, dmy2⟩, ⟨dmz1, dmz2⟩,
            ⟨dUx1, dUx2⟩, ⟨dUy1, dUy2⟩, ⟨dUz1, dUz2⟩,
            ⟨dLx1, dLx2⟩, ⟨dLy1, dLy2⟩, ⟨dLz1, dLz2⟩ =>
            let dmx : Iv := ⟨dmx1, dmx2⟩; let dmy : Iv := ⟨dmy1, dmy2⟩; let dmz : Iv := ⟨dmz1, dmz2⟩
            let f0 := fdot3Iv dmx dmy dmz dmx dmy dmz
            let gu := fscale 2 (fdot3Iv dmx dmy dmz ⟨dUx1, dUx2⟩ ⟨dUy1, dUy2⟩ ⟨dUz1, dUz2⟩)
            let gl := fscale 2 (fdot3Iv dmx dmy dmz ⟨dLx1, dLx2⟩ ⟨dLy1, dLy2⟩ ⟨dLz1, dLz2⟩)
            match fsub v1x v2x, fsub v1y v2y, fsub v1z v2z,
                  fneg v2x, fneg v2y, fneg v2z,
                  fsub a1x a2x, fsub a1y a2y, fsub a1z a2z,
                  fneg a2x, fneg a2y, fneg a2z with
            | ⟨u1, u2⟩, ⟨u3, u4⟩, ⟨u5, u6⟩,
              ⟨l1, l2⟩, ⟨l3, l4⟩, ⟨l5, l6⟩,
              ⟨uu1, uu2⟩, ⟨uu3, uu4⟩, ⟨uu5, uu6⟩,
              ⟨ul1, ul2⟩, ⟨ul3, ul4⟩, ⟨ul5, ul6⟩ =>
              let dUbx : Iv := ⟨u1, u2⟩; let dUby : Iv := ⟨u3, u4⟩; let dUbz : Iv := ⟨u5, u6⟩
              let dLbx : Iv := ⟨l1, l2⟩; let dLby : Iv := ⟨l3, l4⟩; let dLbz : Iv := ⟨l5, l6⟩
              let dULx : Iv := ⟨ul1, ul2⟩; let dULy : Iv := ⟨ul3, ul4⟩; let dULz : Iv := ⟨ul5, ul6⟩
              let huu := fadd (fdot3Iv dUbx dUby dUbz dUbx dUby dUbz) (fdot3Iv dx dy dz ⟨uu1, uu2⟩ ⟨uu3, uu4⟩ ⟨uu5, uu6⟩)
              let hul := fscale 2 (fadd (fdot3Iv dUbx dUby dUbz dLbx dLby dLbz) (fdot3Iv dx dy dz dULx dULy dULz))
              let hll := fadd (fdot3Iv dLbx dLby dLbz dLbx dLby dLbz) (fdot3Iv dx dy dz dULx dULy dULz)
              let dudl := fmul duIv dlIv
              let d2Q := fadd (fadd (fadd (fadd (fadd f0 (fmul gu duIv)) (fmul gl dlIv)) (fmul huu du2Iv)) (fmul hul dudl)) (fmul hll dl2Iv)
              ile (Int.add (Int.mul 4 SCALE) 1) d2Q.lo

lemma fcheckBox2DWith_eq (ev : Bool → Int → Iv → StrandIv) (o1 : Bool) (c1 : Int) (o2 : Bool) (c2 : Int)
    (uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv : Iv) :
    fcheckBox2DWith ev o1 c1 o2 c2 uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv =
    checkBox2DWith ev o1 c1 o2 c2 uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv := by
  unfold fcheckBox2DWith checkBox2DWith
  simp only [fdot3Iv_eq, fadd_eq, fsub_eq, fneg_eq, fscale_eq, fmul_eq, ile_eq_decide]
  have hlt_iff : ∀ x : Int, decide (Int.add (Int.mul 4 SCALE) 1 ≤ x) = decide (4 * SCALE < x) := by
    intro x
    by_cases h : 4 * SCALE < x
    · have h1 : Int.add (Int.mul 4 SCALE) 1 ≤ x := by change 4 * SCALE + 1 ≤ x; omega
      rw [decide_eq_true h1, decide_eq_true h]
    · have h1 : ¬ Int.add (Int.mul 4 SCALE) 1 ≤ x := by change ¬ (4 * SCALE + 1 ≤ x); omega
      rw [decide_eq_false h1, decide_eq_false h]
  cases ev o1 c1 uBox with | mk p1x p1y p1z v1x v1y v1z a1x a1y a1z rad1 =>
  cases ev o2 c2 vBox with | mk p2x p2y p2z v2x v2y v2z a2x a2y a2z rad2 =>
  dsimp only
  cases p1x.sub p2x with | mk dx1 dx2 =>
  cases p1y.sub p2y with | mk dy1 dy2 =>
  cases p1z.sub p2z with | mk dz1 dz2 =>
  dsimp only
  rw [hlt_iff]
  by_cases hnat : 4 * SCALE < (dot3Iv ⟨dx1, dx2⟩ ⟨dy1, dy2⟩ ⟨dz1, dz2⟩ ⟨dx1, dx2⟩ ⟨dy1, dy2⟩ ⟨dz1, dz2⟩).lo
  · simp only [hnat, decide_true, ↓reduceIte]
  · simp only [hnat, decide_false, Bool.false_eq_true, ↓reduceIte]
    cases ev o1 c1 uMid with | mk m1px m1py m1pz m1vx m1vy m1vz m1ax m1ay m1az m1r =>
    cases ev o2 c2 vMid with | mk m2px m2py m2pz m2vx m2vy m2vz m2ax m2ay m2az m2r =>
    dsimp only
    cases m1px.sub m2px with | mk dmx1 dmx2 =>
    cases m1py.sub m2py with | mk dmy1 dmy2 =>
    cases m1pz.sub m2pz with | mk dmz1 dmz2 =>
    cases m1vx.sub m2vx with | mk dUx1 dUx2 =>
    cases m1vy.sub m2vy with | mk dUy1 dUy2 =>
    cases m1vz.sub m2vz with | mk dUz1 dUz2 =>
    cases m2vx.neg with | mk dLx1 dLx2 =>
    cases m2vy.neg with | mk dLy1 dLy2 =>
    cases m2vz.neg with | mk dLz1 dLz2 =>
    dsimp only
    cases v1x.sub v2x with | mk u1 u2 =>
    cases v1y.sub v2y with | mk u3 u4 =>
    cases v1z.sub v2z with | mk u5 u6 =>
    cases v2x.neg with | mk l1 l2 =>
    cases v2y.neg with | mk l3 l4 =>
    cases v2z.neg with | mk l5 l6 =>
    cases a1x.sub a2x with | mk uu1 uu2 =>
    cases a1y.sub a2y with | mk uu3 uu4 =>
    cases a1z.sub a2z with | mk uu5 uu6 =>
    cases a2x.neg with | mk ul1 ul2 =>
    cases a2y.neg with | mk ul3 ul4 =>
    cases a2z.neg with | mk ul5 ul6 =>
    dsimp only
    exact hlt_iff _

def fcheckBox2DFast (o1 : Bool) (c1 : Int) (o2 : Bool) (c2 : Int)
    (uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv : Iv) : Bool :=
  fcheckBox2DWith fevalStrandFast o1 c1 o2 c2 uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv ||
  fcheckBox2DWith fevalStrandFastExact o1 c1 o2 c2 uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv ||
  fcheckBox2DWith fevalStrandIv o1 c1 o2 c2 uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv

lemma dist_sq_gt_four_of_fcheckBox2DFast
    {o1 o2 : Bool} {c1 c2 : Int} {uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv : Iv}
    {um lm u L : ℝ}
    (hcheck : fcheckBox2DFast o1 c1 o2 c2 uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv = true)
    (hum : uMid.Mem um) (hvm : vMid.Mem (um + lm))
    (hu_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, uBox.Mem (um + t * (u - um)))
    (hv_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, vBox.Mem ((um + lm) + t * ((u - um) + (L - lm))))
    (hdu : duIv.Mem (u - um)) (hdl : dlIv.Mem (L - lm))
    (hdu2 : du2Iv.Mem ((u - um) * (u - um))) (hdl2 : dl2Iv.Mem ((L - lm) * (L - lm))) :
    4 < ‖strandPos o1 c1 u - strandPos o2 c2 (u + L)‖ ^ 2 := by
  unfold fcheckBox2DFast at hcheck
  simp only [Bool.or_eq_true, fcheckBox2DWith_eq] at hcheck
  rcases hcheck with (hfast | hexact) | hslow
  · exact dist_sq_gt_four_of_checkBox2DWith (fun o c _ _ h => mem_fevalStrandFast o c h)
      hfast hum hvm hu_seg hv_seg hdu hdl hdu2 hdl2
  · exact dist_sq_gt_four_of_checkBox2DWith (fun o c _ _ h => mem_fevalStrandFastExact o c h)
      hexact hum hvm hu_seg hv_seg hdu hdl hdu2 hdl2
  · exact dist_sq_gt_four_of_checkBox2DWith (fun o c _ _ h => by rw [fevalStrandIv_eq]; exact mem_evalStrandIv o c h)
      hslow hum hvm hu_seg hv_seg hdu hdl hdu2 hdl2

def fcheckCurv1DWith (ev : Bool → Int → Iv → StrandIv) (isOuter : Bool) (v2Max : Int) (U : Iv) : Bool :=
  match ev isOuter 1 U with
  | ⟨_, _, _, vx, vy, vz, ax, ay, az, rad⟩ =>
    match fdot3Iv vx vy vz vx vy vz, fcross3Iv vx vy vz ax ay az with
    | ⟨v2lo, v2hi⟩, (cx, cy, cz) =>
      let v2 : Iv := ⟨v2lo, v2hi⟩
      let cr2 := fdot3Iv cx cy cz cx cy cz
      let km := fsub (fmul (fmul v2 v2) v2) cr2
      let lrad := fmulSign lam_iv_lit rad
      ile 1 v2lo && ile v2hi v2Max && ile 1 km.lo && ile (Int.add SCALE 1) lrad.lo

def fcheckCurv1DFast (isOuter : Bool) (v2Max : Int) (U : Iv) : Bool :=
  fcheckCurv1DWith fevalStrandFast isOuter v2Max U ||
  fcheckCurv1DWith fevalStrandFastExact isOuter v2Max U ||
  fcheckCurv1DWith fevalStrandIv isOuter v2Max U

lemma speed_curv_rad_of_fcheckCurv1DWith {ev : Bool → Int → Iv → StrandIv}
    (hev : ∀ (o : Bool) (c : Int) {u : ℝ} {U : Iv}, U.Mem u → (ev o c U).Mem u o c)
    {isOuter : Bool} {v2Max : Int} {U : Iv} {u : ℝ}
    (hcheck : fcheckCurv1DWith ev isOuter v2Max U = true) (hu : U.Mem u) :
    0 < ‖strandVel isOuter 1 u‖ ∧
    ‖strandVel isOuter 1 u‖ ^ 2 ≤ (v2Max : ℝ) / scaleR ∧
    ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ < ‖strandVel isOuter 1 u‖ ^ 3 ∧
    1 < clam * strandRad isOuter u := by
  have hS : 0 < scaleR := scaleR_pos
  have hs := hev isOuter 1 hu
  unfold fcheckCurv1DWith at hcheck
  cases hevU : ev isOuter 1 U with | mk px py pz vx vy vz ax ay az rad =>
  rw [hevU] at hs hcheck
  dsimp only at hcheck
  rw [fdot3Iv_eq, fcross3Iv_eq] at hcheck
  cases hv2 : dot3Iv vx vy vz vx vy vz with | mk v2lo v2hi =>
  rw [hv2] at hcheck
  dsimp only at hcheck
  simp only [Bool.and_eq_true, ile_eq_true_iff, fdot3Iv_eq, fsub_eq, fmul_eq, and_assoc] at hcheck
  rcases hcheck with ⟨hvlo, hvhi, hkm, hrad_gt⟩
  have hdot : ∀ {x1 x2 x3 y1 y2 y3 : ℝ} {A1 A2 A3 B1 B2 B3 : Iv},
      A1.Mem x1 → A2.Mem x2 → A3.Mem x3 → B1.Mem y1 → B2.Mem y2 → B3.Mem y3 →
      (dot3Iv A1 A2 A3 B1 B2 B3).Mem (x1 * y1 + x2 * y2 + x3 * y3) :=
    fun h1 h2 h3 g1 g2 g3 => Iv.mem_add (Iv.mem_add (Iv.mem_mul h1 g1) (Iv.mem_mul h2 g2)) (Iv.mem_mul h3 g3)
  have hv2_m : (⟨v2lo, v2hi⟩ : Iv).Mem
      (strandVX isOuter 1 u * strandVX isOuter 1 u + strandVY isOuter 1 u * strandVY isOuter 1 u +
       strandVZ isOuter u * strandVZ isOuter u) :=
    hv2 ▸ hdot hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1
  have hcx := Iv.mem_sub (Iv.mem_mul hs.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.1) (Iv.mem_mul hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1)
  have hcy := Iv.mem_sub (Iv.mem_mul hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1) (Iv.mem_mul hs.2.2.2.1 hs.2.2.2.2.2.2.2.2.1)
  have hcz := Iv.mem_sub (Iv.mem_mul hs.2.2.2.1 hs.2.2.2.2.2.2.2.1) (Iv.mem_mul hs.2.2.2.2.1 hs.2.2.2.2.2.2.1)
  have hcr2_m := hdot hcx hcy hcz hcx hcy hcz
  have hkm_m := Iv.mem_sub (Iv.mem_mul (Iv.mem_mul hv2_m hv2_m) hv2_m) hcr2_m
  have hlam_m : lam_iv_lit.Mem clam := by rw [scalar_iv_lit_eq.2.1]; exact mem_lam_iv
  have hlrad_m := mem_fmulSign hlam_m hs.2.2.2.2.2.2.2.2.2
  have hv2_eq : ‖strandVel isOuter 1 u‖ ^ 2 =
      strandVX isOuter 1 u * strandVX isOuter 1 u +
      strandVY isOuter 1 u * strandVY isOuter 1 u +
      strandVZ isOuter u * strandVZ isOuter u := by
    rw [norm_sq_R3]
    simp only [strandVel, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hcr2_eq : ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ ^ 2 =
      (strandVY isOuter 1 u * strandAZ isOuter u - strandVZ isOuter u * strandAY isOuter 1 u) *
      (strandVY isOuter 1 u * strandAZ isOuter u - strandVZ isOuter u * strandAY isOuter 1 u) +
      (strandVZ isOuter u * strandAX isOuter 1 u - strandVX isOuter 1 u * strandAZ isOuter u) *
      (strandVZ isOuter u * strandAX isOuter 1 u - strandVX isOuter 1 u * strandAZ isOuter u) +
      (strandVX isOuter 1 u * strandAY isOuter 1 u - strandVY isOuter 1 u * strandAX isOuter 1 u) *
      (strandVX isOuter 1 u * strandAY isOuter 1 u - strandVY isOuter 1 u * strandAX isOuter 1 u) := by
    rw [norm_sq_R3]
    simp only [cross3, strandVel, strandAcc, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hv2_pos : 0 < ‖strandVel isOuter 1 u‖ ^ 2 := by
    rw [hv2_eq]
    have h0 : (0 : ℝ) < (v2lo : ℝ) / scaleR := div_pos (by exact_mod_cast (by omega : (0 : Int) < v2lo)) hS
    exact lt_of_lt_of_le h0 hv2_m.1
  have hv_pos : 0 < ‖strandVel isOuter 1 u‖ := by nlinarith [norm_nonneg (strandVel isOuter 1 u)]
  have hv2_ub : ‖strandVel isOuter 1 u‖ ^ 2 ≤ (v2Max : ℝ) / scaleR := by
    rw [hv2_eq]
    exact hv2_m.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hvhi) hS.le)
  have hkm_pos : 0 < (‖strandVel isOuter 1 u‖ ^ 2) ^ 3 - ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ ^ 2 := by
    rw [hv2_eq, hcr2_eq]
    have h0 : (0 : ℝ) < (((((⟨v2lo, v2hi⟩ : Iv).mul ⟨v2lo, v2hi⟩).mul ⟨v2lo, v2hi⟩).sub _).lo : ℝ) / scaleR :=
      div_pos (by exact_mod_cast (lt_of_lt_of_le (by decide : (0 : Int) < 1) hkm)) hS
    have h1 := lt_of_lt_of_le h0 hkm_m.1
    linarith [show (strandVX isOuter 1 u * strandVX isOuter 1 u + strandVY isOuter 1 u * strandVY isOuter 1 u +
        strandVZ isOuter u * strandVZ isOuter u) ^ 3 =
        (strandVX isOuter 1 u * strandVX isOuter 1 u + strandVY isOuter 1 u * strandVY isOuter 1 u +
        strandVZ isOuter u * strandVZ isOuter u) *
        (strandVX isOuter 1 u * strandVX isOuter 1 u + strandVY isOuter 1 u * strandVY isOuter 1 u +
        strandVZ isOuter u * strandVZ isOuter u) *
        (strandVX isOuter 1 u * strandVX isOuter 1 u + strandVY isOuter 1 u * strandVY isOuter 1 u +
        strandVZ isOuter u * strandVZ isOuter u) by ring]
  have hcurv : ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ < ‖strandVel isOuter 1 u‖ ^ 3 := by
    have hsq : ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ ^ 2 < (‖strandVel isOuter 1 u‖ ^ 3) ^ 2 := by
      have : (‖strandVel isOuter 1 u‖ ^ 2) ^ 3 = (‖strandVel isOuter 1 u‖ ^ 3) ^ 2 := by ring
      linarith
    nlinarith [norm_nonneg (cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)), pow_pos hv_pos 3]
  have hrad_one : 1 < clam * strandRad isOuter u := by
    have h1 : (1 : ℝ) < ((fmulSign lam_iv_lit rad).lo : ℝ) / scaleR := by
      rw [lt_div_iff₀ hS, one_mul]; unfold scaleR
      have hgt : SCALE < (fmulSign lam_iv_lit rad).lo := by change SCALE + 1 ≤ _ at hrad_gt; omega
      exact_mod_cast hgt
    exact lt_of_lt_of_le h1 hlrad_m.1
  exact ⟨hv_pos, hv2_ub, hcurv, hrad_one⟩

lemma speed_curv_rad_of_fcheckCurv1DFast {isOuter : Bool} {v2Max : Int} {U : Iv} {u : ℝ}
    (hcheck : fcheckCurv1DFast isOuter v2Max U = true) (hu : U.Mem u) :
    0 < ‖strandVel isOuter 1 u‖ ∧
    ‖strandVel isOuter 1 u‖ ^ 2 ≤ (v2Max : ℝ) / scaleR ∧
    ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ < ‖strandVel isOuter 1 u‖ ^ 3 ∧
    1 < clam * strandRad isOuter u := by
  unfold fcheckCurv1DFast at hcheck
  simp only [Bool.or_eq_true] at hcheck
  rcases hcheck with (hfast | hexact) | hslow
  · exact speed_curv_rad_of_fcheckCurv1DWith (fun o c _ _ h => mem_fevalStrandFast o c h) hfast hu
  · exact speed_curv_rad_of_fcheckCurv1DWith (fun o c _ _ h => mem_fevalStrandFastExact o c h) hexact hu
  · exact speed_curv_rad_of_fcheckCurv1DWith (fun o c _ _ h => by rw [fevalStrandIv_eq]; exact mem_evalStrandIv o c h) hslow hu


def checkCurvRotInvFromHarm (v2Max : Int) (H : HarmAcc) : Bool :=
  match H with
  | ⟨hA, hdA, hddA, hB, hdB, hddB, hT, hdT, hddT⟩ =>
    match fsub R_iv_lit hA,
          fsub (fmulSign hs_iv_lit hB) (fmulSign Rs_iv_lit hT),
          fneg hdA,
          fsub (fmulSign hs_iv_lit hdB) (fmulSign Rs_iv_lit hdT),
          fneg hddA,
          fsub (fmulSign hs_iv_lit hddB) (fmulSign Rs_iv_lit hddT),
          fsq lam_iv_lit with
    | ⟨r1, r2⟩, ⟨t1, t2⟩, ⟨dr1, dr2⟩, ⟨dt1, dt2⟩, ⟨ddr1, ddr2⟩, ⟨ddt1, ddt2⟩, ⟨l2a, l2b⟩ =>
      let rad : Iv := ⟨r1, r2⟩; let tan : Iv := ⟨t1, t2⟩
      let rad' : Iv := ⟨dr1, dr2⟩; let tan' : Iv := ⟨dt1, dt2⟩
      let rad'' : Iv := ⟨ddr1, ddr2⟩; let tan'' : Iv := ⟨ddt1, ddt2⟩
      let lam2 : Iv := ⟨l2a, l2b⟩
      match fadd rad' (fmulSign invN_iv_lit tan),
            fsub tan' (fmulSign invN_iv_lit rad),
            fadd (fadd (fmulSign h_iv_lit invN_iv_lit) (fmulSign Rs_iv_lit hdB)) (fmulSign hs_iv_lit hdT),
            fadd rad'' (fmulSign invN_iv_lit tan'),
            fsub tan'' (fmulSign invN_iv_lit rad'),
            fadd (fmulSign Rs_iv_lit hddB) (fmulSign hs_iv_lit hddT) with
      | ⟨dR1, dR2⟩, ⟨dT1, dT2⟩, ⟨vz1, vz2⟩, ⟨dR'1, dR'2⟩, ⟨dT'1, dT'2⟩, ⟨az1, az2⟩ =>
        let dR : Iv := ⟨dR1, dR2⟩; let dT : Iv := ⟨dT1, dT2⟩; let vz0 : Iv := ⟨vz1, vz2⟩
        let ddR : Iv := fadd ⟨dR'1, dR'2⟩ (fmulSign invN_iv_lit dT)
        let ddT : Iv := fsub ⟨dT'1, dT'2⟩ (fmulSign invN_iv_lit dR)
        let az0 : Iv := ⟨az1, az2⟩
        match fmulSign lam2 (fadd (fadd (fsq dR) (fsq dT)) (fsq vz0)) with
        | ⟨v2lo, v2hi⟩ =>
          let v2 : Iv := ⟨v2lo, v2hi⟩
          let cx0 := fsub (fmul dT az0) (fmul vz0 ddT)
          let cy0 := fsub (fmul vz0 ddR) (fmul dR az0)
          let cz0 := fsub (fmul dR ddT) (fmul dT ddR)
          let cr2 := fmulSign (fsq lam2) (fadd (fadd (fsq cx0) (fsq cy0)) (fsq cz0))
          let km := fsub (fmul (fmul v2 v2) v2) cr2
          let lrad := fmulSign lam_iv_lit rad
          ile 1 v2lo && ile v2hi v2Max && ile 1 km.lo && ile 225179981368525 lrad.lo

private lemma rot_inv_vel_sq (lam dR dT vz c s : ℝ) (hcs : s ^ 2 + c ^ 2 = 1) :
    (lam * ((1 : Int) : ℝ) * (dR * c + dT * s)) ^ 2 +
    (lam * ((1 : Int) : ℝ) * (-dR * s + dT * c)) ^ 2 +
    (lam * vz) ^ 2 =
    (lam * lam) * (dR * dR + dT * dT + vz * vz) := by
  have h1 : (lam * ((1 : Int) : ℝ) * (dR * c + dT * s)) ^ 2 +
      (lam * ((1 : Int) : ℝ) * (-dR * s + dT * c)) ^ 2 =
      (lam * lam) * (dR * dR + dT * dT) * (s ^ 2 + c ^ 2) := by push_cast; ring
  rw [hcs, mul_one] at h1
  have hvz : (lam * vz) ^ 2 = (lam * lam) * (vz * vz) := by ring
  linarith only [h1, hvz]

private lemma rot_inv_cross_sq (lam dR dT ddR ddT vz az c s : ℝ) (hcs : s ^ 2 + c ^ 2 = 1) :
    ((lam * ((1 : Int) : ℝ) * (-dR * s + dT * c)) * (lam * az) -
     (lam * vz) * (lam * ((1 : Int) : ℝ) * (-ddR * s + ddT * c))) ^ 2 +
    ((lam * vz) * (lam * ((1 : Int) : ℝ) * (ddR * c + ddT * s)) -
     (lam * ((1 : Int) : ℝ) * (dR * c + dT * s)) * (lam * az)) ^ 2 +
    ((lam * ((1 : Int) : ℝ) * (dR * c + dT * s)) * (lam * ((1 : Int) : ℝ) * (-ddR * s + ddT * c)) -
     (lam * ((1 : Int) : ℝ) * (-dR * s + dT * c)) * (lam * ((1 : Int) : ℝ) * (ddR * c + ddT * s))) ^ 2 =
    ((lam * lam) * (lam * lam)) *
      ((dT * az - vz * ddT) * (dT * az - vz * ddT) +
       (vz * ddR - dR * az) * (vz * ddR - dR * az) +
       (dR * ddT - dT * ddR) * (dR * ddT - dT * ddR)) := by
  have h1 :
      ((lam * ((1 : Int) : ℝ) * (-dR * s + dT * c)) * (lam * az) -
       (lam * vz) * (lam * ((1 : Int) : ℝ) * (-ddR * s + ddT * c))) ^ 2 +
      ((lam * vz) * (lam * ((1 : Int) : ℝ) * (ddR * c + ddT * s)) -
       (lam * ((1 : Int) : ℝ) * (dR * c + dT * s)) * (lam * az)) ^ 2 +
      ((lam * ((1 : Int) : ℝ) * (dR * c + dT * s)) * (lam * ((1 : Int) : ℝ) * (-ddR * s + ddT * c)) -
       (lam * ((1 : Int) : ℝ) * (-dR * s + dT * c)) * (lam * ((1 : Int) : ℝ) * (ddR * c + ddT * s))) ^ 2 =
      ((lam * lam) * (lam * lam)) *
      (((dT * az - vz * ddT) ^ 2 + (vz * ddR - dR * az) ^ 2) * (s ^ 2 + c ^ 2) +
       (dR * ddT - dT * ddR) ^ 2 * (s ^ 2 + c ^ 2) ^ 2) := by push_cast; ring
  rw [hcs, one_pow, mul_one, mul_one] at h1
  rw [h1]; ring

private lemma real_pow_three_mul (x : ℝ) : x ^ 3 = (x * x) * x := by ring

lemma speed_curv_rad_of_checkCurvRotInvFromHarm (isOuter : Bool) {v2Max : Int} {u : ℝ} {H : HarmAcc}
    (hcheck : checkCurvRotInvFromHarm v2Max H = true) (hharm : HarmMem isOuter u H) :
    0 < ‖strandVel isOuter 1 u‖ ∧
    ‖strandVel isOuter 1 u‖ ^ 2 ≤ (v2Max : ℝ) / scaleR ∧
    ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ < ‖strandVel isOuter 1 u‖ ^ 3 ∧
    (4 / 5 : ℝ) < clam * strandRad isOuter u := by
  have hS : 0 < scaleR := scaleR_pos
  have hR_m : R_iv_lit.Mem cR := by rw [scalar_iv_lit_eq.1]; exact mem_R_iv
  have hlam_m : lam_iv_lit.Mem clam := by rw [scalar_iv_lit_eq.2.1]; exact mem_lam_iv
  have hh_m : h_iv_lit.Mem ch := by rw [scalar_iv_lit_eq.2.2.1]; exact mem_h_iv
  have hhs_m : hs_iv_lit.Mem chs := by rw [scalar_iv_lit_eq.2.2.2.1]; exact mem_hs_iv
  have hRs_m : Rs_iv_lit.Mem cRs := by rw [scalar_iv_lit_eq.2.2.2.2.1]; exact mem_Rs_iv
  have hinvN_m : invN_iv_lit.Mem cinvN := by rw [scalar_iv_lit_eq.2.2.2.2.2.1]; exact mem_invN_iv
  unfold checkCurvRotInvFromHarm at hcheck
  cases H with | mk hA hdA hddA hB hdB hddB hT hdT hddT =>
  rcases hharm with ⟨hA', hdA', hddA', hB', hdB', hddB', hT', hdT', hddT'⟩
  dsimp only at hA' hdA' hddA' hB' hdB' hddB' hT' hdT' hddT' hcheck
  have hrad : (fsub R_iv_lit hA).Mem (strandRad isOuter u) := by rw [fsub_eq]; exact Iv.mem_sub hR_m hA'
  have htan : (fsub (fmulSign hs_iv_lit hB) (fmulSign Rs_iv_lit hT)).Mem (strandTan isOuter u) := by
    rw [fsub_eq]; exact Iv.mem_sub (mem_fmulSign hhs_m hB') (mem_fmulSign hRs_m hT')
  have hrad' : (fneg hdA).Mem (strandRad' isOuter u) := by rw [fneg_eq]; exact Iv.mem_neg hdA'
  have htan' : (fsub (fmulSign hs_iv_lit hdB) (fmulSign Rs_iv_lit hdT)).Mem (strandTan' isOuter u) := by
    rw [fsub_eq]; exact Iv.mem_sub (mem_fmulSign hhs_m hdB') (mem_fmulSign hRs_m hdT')
  have hrad'' : (fneg hddA).Mem (strandRad'' isOuter u) := by rw [fneg_eq]; exact Iv.mem_neg hddA'
  have htan'' : (fsub (fmulSign hs_iv_lit hddB) (fmulSign Rs_iv_lit hddT)).Mem (strandTan'' isOuter u) := by
    rw [fsub_eq]; exact Iv.mem_sub (mem_fmulSign hhs_m hddB') (mem_fmulSign hRs_m hddT')
  have hlam2 : (fsq lam_iv_lit).Mem (clam * clam) := by rw [fsq_eq]; exact Iv.mem_sq hlam_m
  rcases hrad_iv : fsub R_iv_lit hA with ⟨r1, r2⟩
  rcases htan_iv : fsub (fmulSign hs_iv_lit hB) (fmulSign Rs_iv_lit hT) with ⟨t1, t2⟩
  rcases hrad'_iv : fneg hdA with ⟨rp1, rp2⟩
  rcases htan'_iv : fsub (fmulSign hs_iv_lit hdB) (fmulSign Rs_iv_lit hdT) with ⟨tp1, tp2⟩
  rcases hrad''_iv : fneg hddA with ⟨rpp1, rpp2⟩
  rcases htan''_iv : fsub (fmulSign hs_iv_lit hddB) (fmulSign Rs_iv_lit hddT) with ⟨tpp1, tpp2⟩
  rcases hlam2_iv : fsq lam_iv_lit with ⟨l1, l2⟩
  rw [hrad_iv] at hrad hcheck; rw [htan_iv] at htan hcheck; rw [hrad'_iv] at hrad' hcheck
  rw [htan'_iv] at htan' hcheck; rw [hrad''_iv] at hrad'' hcheck; rw [htan''_iv] at htan'' hcheck
  rw [hlam2_iv] at hlam2 hcheck
  dsimp only at hcheck
  set dR_r : ℝ := strandRad' isOuter u + cinvN * strandTan isOuter u
  set dT_r : ℝ := strandTan' isOuter u - cinvN * strandRad isOuter u
  set vz0_r : ℝ := ch * cinvN + cRs * fourierSinDeriv (strandBs isOuter) u + chs * fourierSinDeriv (strandTs isOuter) u
  set dR'_r : ℝ := strandRad'' isOuter u + cinvN * strandTan' isOuter u
  set dT'_r : ℝ := strandTan'' isOuter u - cinvN * strandRad' isOuter u
  set az0_r : ℝ := cRs * fourierSinDeriv2 (strandBs isOuter) u + chs * fourierSinDeriv2 (strandTs isOuter) u
  have hdR_m : (fadd ⟨rp1, rp2⟩ (fmulSign invN_iv_lit ⟨t1, t2⟩)).Mem dR_r := by
    rw [fadd_eq]; exact Iv.mem_add hrad' (mem_fmulSign hinvN_m htan)
  have hdT_m : (fsub ⟨tp1, tp2⟩ (fmulSign invN_iv_lit ⟨r1, r2⟩)).Mem dT_r := by
    rw [fsub_eq]; exact Iv.mem_sub htan' (mem_fmulSign hinvN_m hrad)
  have hvz0_m : (fadd (fadd (fmulSign h_iv_lit invN_iv_lit) (fmulSign Rs_iv_lit hdB)) (fmulSign hs_iv_lit hdT)).Mem vz0_r := by
    rw [fadd_eq, fadd_eq]
    exact Iv.mem_add (Iv.mem_add (mem_fmulSign hh_m hinvN_m) (mem_fmulSign hRs_m hdB')) (mem_fmulSign hhs_m hdT')
  have hdR'_m : (fadd ⟨rpp1, rpp2⟩ (fmulSign invN_iv_lit ⟨tp1, tp2⟩)).Mem dR'_r := by
    rw [fadd_eq]; exact Iv.mem_add hrad'' (mem_fmulSign hinvN_m htan')
  have hdT'_m : (fsub ⟨tpp1, tpp2⟩ (fmulSign invN_iv_lit ⟨rp1, rp2⟩)).Mem dT'_r := by
    rw [fsub_eq]; exact Iv.mem_sub htan'' (mem_fmulSign hinvN_m hrad')
  have haz0_m : (fadd (fmulSign Rs_iv_lit hddB) (fmulSign hs_iv_lit hddT)).Mem az0_r := by
    rw [fadd_eq]; exact Iv.mem_add (mem_fmulSign hRs_m hddB') (mem_fmulSign hhs_m hddT')
  rcases hdR_iv : fadd ⟨rp1, rp2⟩ (fmulSign invN_iv_lit ⟨t1, t2⟩) with ⟨dR1, dR2⟩
  rcases hdT_iv : fsub ⟨tp1, tp2⟩ (fmulSign invN_iv_lit ⟨r1, r2⟩) with ⟨dT1, dT2⟩
  rcases hvz_iv : fadd (fadd (fmulSign h_iv_lit invN_iv_lit) (fmulSign Rs_iv_lit hdB)) (fmulSign hs_iv_lit hdT) with ⟨vz1, vz2⟩
  rcases hdR'_iv : fadd ⟨rpp1, rpp2⟩ (fmulSign invN_iv_lit ⟨tp1, tp2⟩) with ⟨dR'1, dR'2⟩
  rcases hdT'_iv : fsub ⟨tpp1, tpp2⟩ (fmulSign invN_iv_lit ⟨rp1, rp2⟩) with ⟨dT'1, dT'2⟩
  rcases haz_iv : fadd (fmulSign Rs_iv_lit hddB) (fmulSign hs_iv_lit hddT) with ⟨az1, az2⟩
  rw [hdR_iv] at hdR_m hcheck; rw [hdT_iv] at hdT_m hcheck; rw [hvz_iv] at hvz0_m hcheck
  rw [hdR'_iv] at hdR'_m hcheck; rw [hdT'_iv] at hdT'_m hcheck; rw [haz_iv] at haz0_m hcheck
  dsimp only at hcheck
  set ddR_r : ℝ := dR'_r + cinvN * dT_r
  set ddT_r : ℝ := dT'_r - cinvN * dR_r
  have hddR_m : (fadd ⟨dR'1, dR'2⟩ (fmulSign invN_iv_lit ⟨dT1, dT2⟩)).Mem ddR_r := by
    rw [fadd_eq]; exact Iv.mem_add hdR'_m (mem_fmulSign hinvN_m hdT_m)
  have hddT_m : (fsub ⟨dT'1, dT'2⟩ (fmulSign invN_iv_lit ⟨dR1, dR2⟩)).Mem ddT_r := by
    rw [fsub_eq]; exact Iv.mem_sub hdT'_m (mem_fmulSign hinvN_m hdR_m)
  have hv2_m0 : (fmulSign ⟨l1, l2⟩ (fadd (fadd (fsq ⟨dR1, dR2⟩) (fsq ⟨dT1, dT2⟩)) (fsq ⟨vz1, vz2⟩))).Mem
      ((clam * clam) * (dR_r * dR_r + dT_r * dT_r + vz0_r * vz0_r)) := by
    apply mem_fmulSign hlam2
    rw [fadd_eq, fadd_eq, fsq_eq, fsq_eq, fsq_eq]
    exact Iv.mem_add (Iv.mem_add (Iv.mem_sq hdR_m) (Iv.mem_sq hdT_m)) (Iv.mem_sq hvz0_m)
  rcases hv2_iv : fmulSign ⟨l1, l2⟩ (fadd (fadd (fsq ⟨dR1, dR2⟩) (fsq ⟨dT1, dT2⟩)) (fsq ⟨vz1, vz2⟩)) with ⟨v2lo, v2hi⟩
  rw [hv2_iv] at hv2_m0 hcheck
  dsimp only at hcheck
  simp only [Bool.and_eq_true, ile_eq_true_iff, and_assoc] at hcheck
  rcases hcheck with ⟨hvlo, hvhi, hkm, hrad_gt⟩
  set cx0Iv := fsub (fmul ⟨dT1, dT2⟩ ⟨az1, az2⟩) (fmul ⟨vz1, vz2⟩ (fsub ⟨dT'1, dT'2⟩ (fmulSign invN_iv_lit ⟨dR1, dR2⟩)))
  set cy0Iv := fsub (fmul ⟨vz1, vz2⟩ (fadd ⟨dR'1, dR'2⟩ (fmulSign invN_iv_lit ⟨dT1, dT2⟩))) (fmul ⟨dR1, dR2⟩ ⟨az1, az2⟩)
  set cz0Iv := fsub (fmul ⟨dR1, dR2⟩ (fsub ⟨dT'1, dT'2⟩ (fmulSign invN_iv_lit ⟨dR1, dR2⟩)))
                    (fmul ⟨dT1, dT2⟩ (fadd ⟨dR'1, dR'2⟩ (fmulSign invN_iv_lit ⟨dT1, dT2⟩)))
  have hcx_m : cx0Iv.Mem (dT_r * az0_r - vz0_r * ddT_r) := by
    dsimp only [cx0Iv]; rw [fsub_eq, fmul_eq, fmul_eq]; exact Iv.mem_sub (Iv.mem_mul hdT_m haz0_m) (Iv.mem_mul hvz0_m hddT_m)
  have hcy_m : cy0Iv.Mem (vz0_r * ddR_r - dR_r * az0_r) := by
    dsimp only [cy0Iv]; rw [fsub_eq, fmul_eq, fmul_eq]; exact Iv.mem_sub (Iv.mem_mul hvz0_m hddR_m) (Iv.mem_mul hdR_m haz0_m)
  have hcz_m : cz0Iv.Mem (dR_r * ddT_r - dT_r * ddR_r) := by
    dsimp only [cz0Iv]; rw [fsub_eq, fmul_eq, fmul_eq]; exact Iv.mem_sub (Iv.mem_mul hdR_m hddT_m) (Iv.mem_mul hdT_m hddR_m)
  have hlam4 : (fsq ⟨l1, l2⟩).Mem ((clam * clam) * (clam * clam)) := by rw [fsq_eq]; exact Iv.mem_sq hlam2
  set cr2Iv := fmulSign (fsq ⟨l1, l2⟩) (fadd (fadd (fsq cx0Iv) (fsq cy0Iv)) (fsq cz0Iv))
  have hcr2_m : cr2Iv.Mem
      (((clam * clam) * (clam * clam)) *
        ((dT_r * az0_r - vz0_r * ddT_r) * (dT_r * az0_r - vz0_r * ddT_r) +
         (vz0_r * ddR_r - dR_r * az0_r) * (vz0_r * ddR_r - dR_r * az0_r) +
         (dR_r * ddT_r - dT_r * ddR_r) * (dR_r * ddT_r - dT_r * ddR_r))) := by
    dsimp only [cr2Iv]
    apply mem_fmulSign hlam4
    rw [fadd_eq, fadd_eq, fsq_eq, fsq_eq, fsq_eq]
    exact Iv.mem_add (Iv.mem_add (Iv.mem_sq hcx_m) (Iv.mem_sq hcy_m)) (Iv.mem_sq hcz_m)
  set kmIv := fsub (fmul (fmul ⟨v2lo, v2hi⟩ ⟨v2lo, v2hi⟩) ⟨v2lo, v2hi⟩) cr2Iv
  have hkm_m : kmIv.Mem
      ((((clam * clam) * (dR_r * dR_r + dT_r * dT_r + vz0_r * vz0_r)) *
        ((clam * clam) * (dR_r * dR_r + dT_r * dT_r + vz0_r * vz0_r))) *
       ((clam * clam) * (dR_r * dR_r + dT_r * dT_r + vz0_r * vz0_r)) -
       (((clam * clam) * (clam * clam)) *
        ((dT_r * az0_r - vz0_r * ddT_r) * (dT_r * az0_r - vz0_r * ddT_r) +
         (vz0_r * ddR_r - dR_r * az0_r) * (vz0_r * ddR_r - dR_r * az0_r) +
         (dR_r * ddT_r - dT_r * ddR_r) * (dR_r * ddT_r - dT_r * ddR_r)))) := by
    dsimp only [kmIv]; rw [fsub_eq, fmul_eq, fmul_eq]
    exact Iv.mem_sub (Iv.mem_mul (Iv.mem_mul hv2_m0 hv2_m0) hv2_m0) hcr2_m
  have hlrad_m := mem_fmulSign hlam_m hrad
  have hcs2 : Real.sin (u * cinvN) ^ 2 + Real.cos (u * cinvN) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hv2_eq : ‖strandVel isOuter 1 u‖ ^ 2 = (clam * clam) * (dR_r * dR_r + dT_r * dT_r + vz0_r * vz0_r) := by
    rw [norm_sq_R3]
    simp only [strandVel, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    unfold strandVX strandVY strandVZ
    exact rot_inv_vel_sq clam dR_r dT_r vz0_r (Real.cos (u * cinvN)) (Real.sin (u * cinvN)) hcs2
  have hcr2_eq : ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ ^ 2 =
      ((clam * clam) * (clam * clam)) *
        ((dT_r * az0_r - vz0_r * ddT_r) * (dT_r * az0_r - vz0_r * ddT_r) +
         (vz0_r * ddR_r - dR_r * az0_r) * (vz0_r * ddR_r - dR_r * az0_r) +
         (dR_r * ddT_r - dT_r * ddR_r) * (dR_r * ddT_r - dT_r * ddR_r)) := by
    rw [norm_sq_R3]
    simp only [cross3, strandVel, strandAcc, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    unfold strandVX strandVY strandVZ strandAX strandAY strandAZ
    have hddR_eq : strandRad'' isOuter u + 2 * cinvN * strandTan' isOuter u - cinvN ^ 2 * strandRad isOuter u = ddR_r := by
      dsimp only [ddR_r, dR'_r, dT_r]; ring
    have hddT_eq : strandTan'' isOuter u - 2 * cinvN * strandRad' isOuter u - cinvN ^ 2 * strandTan isOuter u = ddT_r := by
      dsimp only [ddT_r, dT'_r, dR_r]; ring
    rw [hddR_eq, hddT_eq]
    exact rot_inv_cross_sq clam dR_r dT_r ddR_r ddT_r vz0_r az0_r (Real.cos (u * cinvN)) (Real.sin (u * cinvN)) hcs2
  have hv2_pos : 0 < ‖strandVel isOuter 1 u‖ ^ 2 := by
    rw [hv2_eq]
    have h0 : (0 : ℝ) < (v2lo : ℝ) / scaleR := div_pos (by exact_mod_cast (by omega : (0 : Int) < v2lo)) hS
    exact lt_of_lt_of_le h0 hv2_m0.1
  have hv_pos : 0 < ‖strandVel isOuter 1 u‖ := by
    nlinarith only [hv2_pos, norm_nonneg (strandVel isOuter 1 u)]
  have hv2_ub : ‖strandVel isOuter 1 u‖ ^ 2 ≤ (v2Max : ℝ) / scaleR := by
    rw [hv2_eq]; exact hv2_m0.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hvhi) hS.le)
  have hkm_pos : 0 < (‖strandVel isOuter 1 u‖ ^ 2) ^ 3 - ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ ^ 2 := by
    rw [hv2_eq, hcr2_eq]
    have hkm' : 1 ≤ kmIv.lo := hkm
    have h0 : (0 : ℝ) < (kmIv.lo : ℝ) / scaleR :=
      div_pos (by exact_mod_cast (by omega : (0 : Int) < kmIv.lo)) hS
    have h1 := lt_of_lt_of_le h0 hkm_m.1
    rw [real_pow_three_mul]
    exact h1
  have hcurv : ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ < ‖strandVel isOuter 1 u‖ ^ 3 := by
    have hsq : ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ ^ 2 < (‖strandVel isOuter 1 u‖ ^ 3) ^ 2 := by
      have hp : (‖strandVel isOuter 1 u‖ ^ 2) ^ 3 = (‖strandVel isOuter 1 u‖ ^ 3) ^ 2 := by ring
      linarith only [hkm_pos, hp]
    nlinarith only [hsq, norm_nonneg (cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)), pow_pos hv_pos 3]
  have hrad_one : (4 / 5 : ℝ) < clam * strandRad isOuter u := by
    have h1 : (4 / 5 : ℝ) < ((fmulSign lam_iv_lit ⟨r1, r2⟩).lo : ℝ) / scaleR := by
      have hgt : (225179981368525 : Int) ≤ (fmulSign lam_iv_lit ⟨r1, r2⟩).lo := hrad_gt
      have hgtR : (225179981368525 : ℝ) ≤ ((fmulSign lam_iv_lit ⟨r1, r2⟩).lo : ℝ) := by exact_mod_cast hgt
      have hnum : (4 / 5 : ℝ) < (225179981368525 : ℝ) / scaleR := by unfold scaleR SCALE; norm_num
      exact hnum.trans_le (div_le_div_of_nonneg_right hgtR hS.le)
    exact lt_of_lt_of_le h1 hlrad_m.1
  exact ⟨hv_pos, hv2_ub, hcurv, hrad_one⟩

def checkCurvSub (isOuter : Bool) (v2Max : Int) : Nat → Int → Int → Bool
  | 0, lo, hi =>
    checkCurvRotInvFromHarm v2Max (evalHarm24Fast isOuter ⟨lo, hi⟩)
  | d + 1, lo, hi =>
    checkCurvRotInvFromHarm v2Max (evalHarm24Fast isOuter ⟨lo, hi⟩) ||
    let mid := (lo + hi) / 2
    checkCurvSub isOuter v2Max d lo mid && checkCurvSub isOuter v2Max d mid hi

lemma checkCurvSub_sound (isOuter : Bool) {v2Max : Int} :
    ∀ d lo hi (u : ℝ), checkCurvSub isOuter v2Max d lo hi = true → (⟨lo, hi⟩ : Iv).Mem u →
      0 < ‖strandVel isOuter 1 u‖ ∧
      ‖strandVel isOuter 1 u‖ ^ 2 ≤ (v2Max : ℝ) / scaleR ∧
      ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ < ‖strandVel isOuter 1 u‖ ^ 3 ∧
      (4 / 5 : ℝ) < clam * strandRad isOuter u
  | 0, lo, hi, u, h, hu => by
    unfold checkCurvSub at h
    exact speed_curv_rad_of_checkCurvRotInvFromHarm isOuter h (mem_evalHarm24Fast isOuter hu)
  | d + 1, lo, hi, u, h, hu => by
    unfold checkCurvSub at h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h1 | ⟨hL, hR⟩
    · exact speed_curv_rad_of_checkCurvRotInvFromHarm isOuter h1 (mem_evalHarm24Fast isOuter hu)
    · set mid : Int := (lo + hi) / 2
      by_cases hle : u ≤ (mid : ℝ) / scaleR
      · exact checkCurvSub_sound isOuter d lo mid u hL ⟨hu.1, hle⟩
      · exact checkCurvSub_sound isOuter d mid hi u hR ⟨le_of_not_ge hle, hu.2⟩

def checkCurvLeaf512 (isOuter : Bool) (v2Max : Int) (k : Nat) : Bool :=
  checkCurvRotInvFromHarm v2Max (segNode isOuter (512 + k)) ||
  checkCurvSub isOuter v2Max 3 (Int.mul (Int.ofNat k) stepLo) (Int.mul (Int.ofNat (k + 1)) stepHi)

lemma checkCurvLeaf512_sound (isOuter : Bool) {v2Max : Int} (k : Nat) (hk : k < 512) {u : ℝ}
    (hchk : checkCurvLeaf512 isOuter v2Max k = true)
    (hlo : (k : ℝ) * (2 * Real.pi / 512) ≤ u) (hhi : u ≤ ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / 512)) :
    0 < ‖strandVel isOuter 1 u‖ ∧
    ‖strandVel isOuter 1 u‖ ^ 2 ≤ (v2Max : ℝ) / scaleR ∧
    ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ < ‖strandVel isOuter 1 u‖ ^ 3 ∧
    (4 / 5 : ℝ) < clam * strandRad isOuter u := by
  unfold checkCurvLeaf512 at hchk
  simp only [Bool.or_eq_true] at hchk
  rcases hchk with h1 | h2
  · exact speed_curv_rad_of_checkCurvRotInvFromHarm isOuter h1 (mem_segLeaf isOuter k hk hlo hhi)
  · have hstep_m : stepIv.Mem (2 * Real.pi / 512) := by
      unfold stepIv twoPiIv
      rw [fdivNat_eq, fscale_eq]
      exact Iv.mem_divNat (by simpa using Iv.mem_scaleInt 2 mem_piIv) (by norm_num)
    have hmem_u : (⟨Int.mul (Int.ofNat k) stepLo, Int.mul (Int.ofNat (k + 1)) stepHi⟩ : Iv).Mem u := by
      constructor
      · change (((k : Int) * stepLo : Int) : ℝ) / scaleR ≤ u
        rw [Int.cast_mul, Int.cast_natCast, mul_div_assoc]
        exact (mul_le_mul_of_nonneg_left hstep_m.1 (Nat.cast_nonneg k)).trans hlo
      · change u ≤ ((((k + 1 : ℕ) : Int) * stepHi : Int) : ℝ) / scaleR
        rw [Int.cast_mul, Int.cast_natCast, mul_div_assoc]
        exact hhi.trans (mul_le_mul_of_nonneg_left hstep_m.2 (Nat.cast_nonneg (k + 1)))
    exact checkCurvSub_sound isOuter 3 _ _ u h2 hmem_u

def checkCurv512Range (isOuter : Bool) (v2Max : Int) : Nat → Nat → Bool
  | _, 0 => true
  | k, n + 1 =>
    checkCurvLeaf512 isOuter v2Max k &&
    checkCurv512Range isOuter v2Max (k + 1) n

lemma checkCurv512Range_sound (isOuter : Bool) (v2Max : Int) :
    ∀ n k0 k, checkCurv512Range isOuter v2Max k0 n = true → k0 ≤ k → k < k0 + n →
      checkCurvLeaf512 isOuter v2Max k = true
  | 0, _, _, _, _, hlt => by omega
  | n + 1, k0, k, h, hle, hlt => by
    unfold checkCurv512Range at h
    simp only [Bool.and_eq_true] at h
    by_cases hk : k = k0
    · subst hk; exact h.1
    · exact checkCurv512Range_sound isOuter v2Max n (k0 + 1) k h.2 (by omega) (by omega)

end TightKnotC22b
