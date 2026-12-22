module

public import C22b.LoopClose
public import C22b.CapArcSep
public import C22b.SuperhelixLenCurv


@[expose] public section

open Real MeasureTheory Finset

namespace TightKnotC22b


lemma paramU_pos {n : ℕ} (hn : 1 ≤ n) : 0 < paramU n := by
  unfold paramU paramP
  have hn1 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  push_cast; positivity

lemma hasDerivAt_strandPos (o : Bool) (cs : Int) (u : ℝ) :
    HasDerivAt (strandPos o cs) (strandVel o cs u) u :=
  hasDerivAt_toLp3 (hasDerivAt_strandX o cs u) (hasDerivAt_strandY o cs u) (hasDerivAt_strandZOf o cs u)

lemma hasDerivAt_strandVel (o : Bool) (cs : Int) (u : ℝ) :
    HasDerivAt (strandVel o cs) (strandAcc o cs u) u :=
  hasDerivAt_toLp3 (hasDerivAt_strandVX o cs u) (hasDerivAt_strandVY o cs u) (hasDerivAt_strandVZ o u)

lemma strandVel_neg_eq_rotScrew (o : Bool) (u : ℝ) :
    strandVel o (-1) u = rotScrew (strandVel o 1 u) := by
  have h1 : HasDerivAt (strandPos o (-1)) (strandVel o (-1) u) u := hasDerivAt_strandPos o (-1) u
  have h2 : HasDerivAt (fun s => screwPi (strandPos o 1 s)) (rotScrew (strandVel o 1 u)) u :=
    hasDerivAt_screwPi (hasDerivAt_strandPos o 1 u)
  have hfn : (fun s => screwPi (strandPos o 1 s)) = strandPos o (-1) := funext (screwPi_strandPos_one o)
  rw [hfn] at h2
  exact h1.unique h2

lemma continuous_strandAcc (o : Bool) (cs : Int) : Continuous (strandAcc o cs) := by
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun u => ∑ i ∈ s, f i u) := fun s f hf => by
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      have h := Continuous.add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
      exact h.congr fun u => by simp [Finset.sum_insert ha]
  have hcCos : ∀ a0 as, Continuous (fourierCos a0 as) := fun a0 as => by
    unfold fourierCos
    exact continuous_const.add (hsum (Finset.range as.length)
      (fun k u => ((as.getD k 0 : Int) : ℝ) / (D11 : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * u))
      fun k _ => continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hcCos1 : ∀ as, Continuous (fourierCosDeriv as) := fun as => by
    unfold fourierCosDeriv
    exact (hsum (Finset.range as.length)
      (fun k u => ((k + 1 : ℕ) : ℝ) * (((as.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.sin (((k + 1 : ℕ) : ℝ) * u))
      fun k _ => continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg
  have hcCos2 : ∀ as, Continuous (fourierCosDeriv2 as) := fun as => by
    unfold fourierCosDeriv2
    exact (hsum (Finset.range as.length)
      (fun k u => (((k + 1 : ℕ) : ℝ) ^ 2) * (((as.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * u))
      fun k _ => continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).neg
  have hcSin : ∀ bs, Continuous (fourierSin bs) := fun bs => by
    unfold fourierSin
    exact hsum (Finset.range bs.length)
      (fun k u => ((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ) * Real.sin (((k + 1 : ℕ) : ℝ) * u))
      fun k _ => continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hcSin1 : ∀ bs, Continuous (fourierSinDeriv bs) := fun bs => by
    unfold fourierSinDeriv
    exact hsum (Finset.range bs.length)
      (fun k u => ((k + 1 : ℕ) : ℝ) * (((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * u))
      fun k _ => continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hcSin2 : ∀ bs, Continuous (fourierSinDeriv2 bs) := fun bs => by
    unfold fourierSinDeriv2
    exact (hsum (Finset.range bs.length)
      (fun k u => (((k + 1 : ℕ) : ℝ) ^ 2) * (((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.sin (((k + 1 : ℕ) : ℝ) * u))
      fun k _ => continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg
  have hR : Continuous (strandRad o) := continuous_const.sub (hcCos _ _)
  have hT : Continuous (strandTan o) := (continuous_const.mul (hcSin _)).sub (continuous_const.mul (hcSin _))
  have hR1 : Continuous (strandRad' o) := (hcCos1 _).neg
  have hT1 : Continuous (strandTan' o) := (continuous_const.mul (hcSin1 _)).sub (continuous_const.mul (hcSin1 _))
  have hR2 : Continuous (strandRad'' o) := (hcCos2 _).neg
  have hT2 : Continuous (strandTan'' o) := (continuous_const.mul (hcSin2 _)).sub (continuous_const.mul (hcSin2 _))
  have hph : Continuous (strandPhase cs) := by
    unfold strandPhase; split_ifs
    · exact continuous_id.mul continuous_const
    · exact (continuous_id.add continuous_const).mul continuous_const
  have hc : Continuous (fun u : ℝ => Real.cos (strandPhase cs u)) := Real.continuous_cos.comp hph
  have hs : Continuous (fun u : ℝ => Real.sin (strandPhase cs u)) := Real.continuous_sin.comp hph
  have hddR : Continuous (fun u => strandRad'' o u + 2 * cinvN * strandTan' o u - cinvN ^ 2 * strandRad o u) :=
    (hR2.add (continuous_const.mul hT1)).sub (continuous_const.mul hR)
  have hddT : Continuous (fun u => strandTan'' o u - 2 * cinvN * strandRad' o u - cinvN ^ 2 * strandTan o u) :=
    (hT2.sub (continuous_const.mul hR1)).sub (continuous_const.mul hT)
  have hAX : Continuous (strandAX o cs) := by
    unfold strandAX; exact continuous_const.mul ((hddR.mul hc).add (hddT.mul hs))
  have hAY : Continuous (strandAY o cs) := by
    unfold strandAY; exact continuous_const.mul ((hddR.neg.mul hs).add (hddT.mul hc))
  have hAZ : Continuous (strandAZ o) := by
    unfold strandAZ
    exact continuous_const.mul ((continuous_const.mul (hcSin2 _)).add (continuous_const.mul (hcSin2 _)))
  have hpi : Continuous (fun u => ![strandAX o cs u, strandAY o cs u, strandAZ o u]) := by
    rw [continuous_pi_iff]; intro i; fin_cases i <;> simpa using ‹_›
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp hpi

lemma strandVel_paramU (o : Bool) (cs : Int) (n : ℕ) :
    strandVel o cs (paramU n) = strandVel o cs 0 := by
  simpa [zero_add] using strandVel_add_paramU o cs n 0

lemma strandUnitVel_zero (o : Bool) {cs : Int} (hcs : cs = 1 ∨ cs = -1) :
    ‖strandVel o cs 0‖⁻¹ • strandVel o cs 0 = bfUnitVel o cs (capΘ o) := by
  have h1 : ‖strandVel o 1 0‖⁻¹ • strandVel o 1 0 = bfUnitVel1 o (capΘ o) := by
    have hvn : ‖strandVel o 1 0‖ = capVn o := rfl
    have hvx0 : strandVX o 1 0 = 0 := (strand_zero_bdy o).2.2
    have hcos : Real.cos (capΘ o) = capCz o :=
      Real.cos_arccos (by linarith [capCz_pos o]) (by linarith [capCz_lt_one o])
    have hsin : Real.sin (capΘ o) = capSgnPy o * capPy o := sin_capΘ o
    have hsgn2 : capSgnPy o ^ 2 = 1 := by cases o <;> simp [capSgnPy]
    ext i; fin_cases i
    · simp [strandVel, bfUnitVel1, hvx0]
    · change ‖strandVel o 1 0‖⁻¹ * strandVY o 1 0 = capSgnPy o * Real.sin (capΘ o)
      rw [hvn, hsin]; unfold capPy
      have : capSgnPy o * (capSgnPy o * (strandVY o 1 0 / capVn o)) =
          capSgnPy o ^ 2 * (strandVY o 1 0 / capVn o) := by ring
      rw [this, hsgn2]; ring
    · change ‖strandVel o 1 0‖⁻¹ * strandVZ o 0 = Real.cos (capΘ o)
      rw [hvn, hcos]; unfold capCz; ring
  rcases hcs with rfl | rfl
  · exact h1
  · rw [strandVel_neg_eq_rotScrew, norm_rotScrew, ← rotScrew_smul, h1]; rfl

lemma arcLen_strand_eq (o : Bool) {cs : Int} (hcs : cs = 1 ∨ cs = -1) (n : ℕ) :
    arcLenFn (strandVel o cs) (paramU n) =
      ((n * paramP : ℕ) : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), ‖strandVel o 1 u‖ := by
  have hnorm : ∀ u, ‖strandVel o cs u‖ = ‖strandVel o 1 u‖ := fun u => by
    rcases hcs with rfl | rfl
    · rfl
    · exact norm_strandVel_neg_cs o u
  have hcont := continuous_norm_strandVel o 1
  have hstep : ∀ m : ℕ, ∫ u in (0 : ℝ)..((m : ℝ) * (2 * Real.pi)), ‖strandVel o 1 u‖ =
      (m : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), ‖strandVel o 1 u‖ := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have ha : ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
        push_cast; ring
      rw [ha, ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 ((k : ℝ) * (2 * Real.pi)))
        (hcont.intervalIntegrable ((k : ℝ) * (2 * Real.pi)) ((k : ℝ) * (2 * Real.pi) + 2 * Real.pi)),
        ih]
      have hshift : ∫ u in ((k : ℝ) * (2 * Real.pi))..((k : ℝ) * (2 * Real.pi) + 2 * Real.pi),
          ‖strandVel o 1 u‖ = ∫ u in (0 : ℝ)..(2 * Real.pi), ‖strandVel o 1 u‖ := by
        have hcomp := intervalIntegral.integral_comp_add_right
          (fun u => ‖strandVel o 1 u‖) ((k : ℝ) * (2 * Real.pi)) (a := (0 : ℝ)) (b := 2 * Real.pi)
        rw [zero_add, add_comm (2 * Real.pi)] at hcomp
        rw [← hcomp]
        apply intervalIntegral.integral_congr; intro u _
        simpa using norm_strandVel_shift o 1 u (k : Int)
      rw [hshift]; push_cast; ring
  unfold arcLenFn paramU
  have hcongr : ∫ u in (0 : ℝ)..(((n * paramP : ℕ) : ℝ) * (2 * Real.pi)), ‖strandVel o cs u‖ =
      ∫ u in (0 : ℝ)..(((n * paramP : ℕ) : ℝ) * (2 * Real.pi)), ‖strandVel o 1 u‖ :=
    intervalIntegral.integral_congr fun u _ => hnorm u
  rw [hcongr, hstep (n * paramP)]


noncomputable def pieceStrand (n : ℕ) (hn : 1 ≤ n) (o : Bool) (cs : Int)
    (hcs : cs = 1 ∨ cs = -1) : ArcPiece :=
  ArcPiece.ofSmooth (paramU_pos hn) (strandPos o cs) (strandVel o cs) (strandAcc o cs)
    (hasDerivAt_strandPos o cs) (hasDerivAt_strandVel o cs) (continuous_strandAcc o cs)
    (fun u => (strand_curv_speed_rad o hcs u).1)
    (fun u => (strand_curv_speed_rad o hcs u).2.2.1.le)

noncomputable def bfAcc1 (o : Bool) (φ : ℝ) : R3 :=
  WithLp.toLp 2 ![0, capSgnPy o * Real.cos φ, -Real.sin φ]

private lemma hasDerivAt_bfUnitVel1 (o : Bool) (φ : ℝ) :
    HasDerivAt (bfUnitVel1 o) (bfAcc1 o φ) φ := by
  have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 φ := hasDerivAt_const φ 0
  have h1 : HasDerivAt (fun t => capSgnPy o * Real.sin t) (capSgnPy o * Real.cos φ) φ := by
    simpa using (Real.hasDerivAt_sin φ).const_mul (capSgnPy o)
  exact hasDerivAt_toLp3 h0 h1 (Real.hasDerivAt_cos φ)

private lemma continuous_bfAcc1 (o : Bool) : Continuous (bfAcc1 o) := by
  have hpi : Continuous (fun φ => ![(0 : ℝ), capSgnPy o * Real.cos φ, -Real.sin φ]) := by
    rw [continuous_pi_iff]; intro i; fin_cases i
    · exact continuous_const
    · exact continuous_const.mul Real.continuous_cos
    · exact Real.continuous_sin.neg
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp hpi

private lemma norm_bfAcc1 (o : Bool) (φ : ℝ) : ‖bfAcc1 o φ‖ = 1 := by
  have hsgn2 : capSgnPy o ^ 2 = 1 := by cases o <;> simp [capSgnPy]
  have hsq : ‖bfAcc1 o φ‖ ^ 2 = 1 := by
    rw [norm_sq_R3]; simp only [bfAcc1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc (0 : ℝ) ^ 2 + (capSgnPy o * Real.cos φ) ^ 2 + (-Real.sin φ) ^ 2
        = capSgnPy o ^ 2 * Real.cos φ ^ 2 + Real.sin φ ^ 2 := by ring
      _ = Real.cos φ ^ 2 + Real.sin φ ^ 2 := by rw [hsgn2]; ring
      _ = 1 := Real.cos_sq_add_sin_sq φ
  nlinarith [norm_nonneg (bfAcc1 o φ)]

private lemma inner_bfUnitVel1_bfAcc1 (o : Bool) (φ : ℝ) :
    inner ℝ (bfUnitVel1 o φ) (bfAcc1 o φ) = 0 := by
  rw [inner_R3]; simp only [bfUnitVel1, bfAcc1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsgn2 : capSgnPy o ^ 2 = 1 := by cases o <;> simp [capSgnPy]
  calc (0 : ℝ) * 0 + capSgnPy o * Real.sin φ * (capSgnPy o * Real.cos φ) + Real.cos φ * -Real.sin φ
      = (capSgnPy o ^ 2 - 1) * Real.sin φ * Real.cos φ := by ring
    _ = 0 := by rw [hsgn2]; ring

noncomputable def pieceBF (o : Bool) (cs : Int) (_hcs : cs = 1 ∨ cs = -1) : ArcPiece :=
  ArcPiece.ofConstSpeed (R := capQ o) (Tmax := capΘ o)
    (by cases o <;> unfold capQ cQin cQout Qin_num Qout_num Qout_den <;> norm_num)
    (capΘ_pos o)
    (bfPos o cs) (bfUnitVel o cs)
    (fun φ => if cs = 1 then bfAcc1 o φ else rotScrew (bfAcc1 o φ))
    (hasDerivAt_bfPos o cs)
    (fun φ => by
      unfold bfUnitVel; split_ifs
      · exact hasDerivAt_bfUnitVel1 o φ
      · exact hasDerivAt_rotScrew (hasDerivAt_bfUnitVel1 o φ))
    (by
      split_ifs
      · exact continuous_bfAcc1 o
      · exact continuous_rotScrew.comp (continuous_bfAcc1 o))
    (norm_bfUnitVel o cs)
    (fun φ => by
      split_ifs
      · exact (norm_bfAcc1 o φ).le
      · rw [norm_rotScrew]; exact (norm_bfAcc1 o φ).le)
    (fun φ => by
      unfold bfUnitVel; split_ifs
      · exact inner_bfUnitVel1_bfAcc1 o φ
      · rw [inner_rotScrew]; exact inner_bfUnitVel1_bfAcc1 o φ)

noncomputable def pieceBR (o : Bool) : ArcPiece :=
  ArcPiece.ofConstSpeed (R := 1) (Tmax := z2Off) le_rfl z2Off_pos
    (brPos o) (fun _ => -bfUnitVel true 1 0) (fun _ => 0)
    (fun s => by simpa [one_smul] using hasDerivAt_brPos o s)
    (fun s => hasDerivAt_const s _) continuous_const
    (fun _ => by rw [norm_neg]; exact norm_bfUnitVel true 1 0)
    (fun _ => by simp) (fun _ => by simp)

noncomputable def pieceTF (n : ℕ) (o : Bool) (cs : Int) (_hcs : cs = 1 ∨ cs = -1) : ArcPiece :=
  ArcPiece.ofConstSpeed (R := capQ o) (Tmax := capΘ o)
    (by cases o <;> unfold capQ cQin cQout Qin_num Qout_num Qout_den <;> norm_num)
    (capΘ_pos o)
    (tfPos n o cs) (fun φ => -bfUnitVel o cs φ)
    (fun φ => -(if cs = 1 then bfAcc1 o φ else rotScrew (bfAcc1 o φ)))
    (fun φ => by simpa [smul_neg, neg_smul] using hasDerivAt_tfPos n o cs φ)
    (fun φ => by
      unfold bfUnitVel; split_ifs
      · exact (hasDerivAt_bfUnitVel1 o φ).neg
      · exact (hasDerivAt_rotScrew (hasDerivAt_bfUnitVel1 o φ)).neg)
    (by
      split_ifs
      · exact (continuous_bfAcc1 o).neg
      · exact (continuous_rotScrew.comp (continuous_bfAcc1 o)).neg)
    (fun φ => by rw [norm_neg]; exact norm_bfUnitVel o cs φ)
    (fun φ => by
      rw [norm_neg]; split_ifs
      · exact (norm_bfAcc1 o φ).le
      · rw [norm_rotScrew]; exact (norm_bfAcc1 o φ).le)
    (fun φ => by
      rw [inner_neg_left, inner_neg_right, neg_neg]
      unfold bfUnitVel; split_ifs
      · exact inner_bfUnitVel1_bfAcc1 o φ
      · rw [inner_rotScrew]; exact inner_bfUnitVel1_bfAcc1 o φ)

noncomputable def pieceTV (n : ℕ) (o : Bool) (cs : Int) : ArcPiece :=
  ArcPiece.ofConstSpeed (R := 1) (Tmax := tvLen o cs) le_rfl (tvLen_pos o cs)
    (tvPos n o cs) (fun _ => bfUnitVel true 1 0) (fun _ => 0)
    (fun s => by simpa [one_smul] using hasDerivAt_tvPos n o cs s)
    (fun s => hasDerivAt_const s _) continuous_const
    (fun _ => norm_bfUnitVel true 1 0)
    (fun _ => by simp) (fun _ => by simp)

noncomputable def pieceBS (o : Bool) : ArcPiece :=
  let hx : ℝ := (capX2Bot o - capX o) / 2
  let hy : ℝ := (capY2Bot o - (-capY o)) / 2
  ArcPiece.ofConstSpeed (R := capD o) (Tmax := Real.pi)
    (by cases o <;> linarith [capD_in_gt_two, capD_out_gt_six])
    Real.pi_pos
    (bsPos o) (bsUnitVel o)
    (fun α => (1 / capD o) • WithLp.toLp 2 ![-Real.cos α * hx, -Real.cos α * hy, capD o * Real.sin α])
    (hasDerivAt_bsPos o)
    (fun α => by
      have h0 : HasDerivAt (fun t => -Real.sin t * hx) (-Real.cos α * hx) α :=
        (Real.hasDerivAt_sin α).neg.mul_const hx
      have h1 : HasDerivAt (fun t => -Real.sin t * hy) (-Real.cos α * hy) α :=
        (Real.hasDerivAt_sin α).neg.mul_const hy
      have h2 : HasDerivAt (fun t => -capD o * Real.cos t) (capD o * Real.sin α) α := by
        convert (Real.hasDerivAt_cos α).const_mul (-capD o) using 1; ring
      exact (hasDerivAt_toLp3 h0 h1 h2).const_smul (1 / capD o))
    (by
      have hpi : Continuous (fun α => ![-Real.cos α * hx, -Real.cos α * hy, capD o * Real.sin α]) := by
        rw [continuous_pi_iff]; intro i; fin_cases i
        · exact Real.continuous_cos.neg.mul continuous_const
        · exact Real.continuous_cos.neg.mul continuous_const
        · exact continuous_const.mul Real.continuous_sin
      exact (continuous_const (y := (1 / capD o : ℝ))).smul
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp hpi))
    (norm_bsUnitVel o)
    (fun α => by
      have hd : 0 < capD o := capD_pos o
      have hD2 : hx ^ 2 + hy ^ 2 = capD o ^ 2 := by unfold capD; exact (Real.sq_sqrt (by positivity)).symm
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hd.le)]
      have hsq : ‖WithLp.toLp 2 ![-Real.cos α * hx, -Real.cos α * hy, capD o * Real.sin α]‖ ^ 2 = capD o ^ 2 := by
        rw [norm_sq_R3]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        calc _ = Real.cos α ^ 2 * (hx ^ 2 + hy ^ 2) + capD o ^ 2 * Real.sin α ^ 2 := by ring
          _ = capD o ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by rw [hD2]; ring
          _ = capD o ^ 2 := by rw [Real.cos_sq_add_sin_sq]; ring
      have hn : ‖WithLp.toLp 2 ![-Real.cos α * hx, -Real.cos α * hy, capD o * Real.sin α]‖ = capD o := by
        nlinarith [norm_nonneg (WithLp.toLp 2 ![-Real.cos α * hx, -Real.cos α * hy, capD o * Real.sin α])]
      rw [hn, one_div_mul_cancel hd.ne'])
    (fun α => by
      have hD2 : hx ^ 2 + hy ^ 2 = capD o ^ 2 := by unfold capD; exact (Real.sq_sqrt (by positivity)).symm
      unfold bsUnitVel
      rw [inner_smul_left, inner_smul_right, inner_R3]
      simp only [conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hz : (-Real.sin α * hx) * (-Real.cos α * hx) + (-Real.sin α * hy) * (-Real.cos α * hy) +
          (-capD o * Real.cos α) * (capD o * Real.sin α) =
          Real.sin α * Real.cos α * (hx ^ 2 + hy ^ 2 - capD o ^ 2) := by ring
      dsimp only [hx, hy] at hz ⊢; rw [hz, hD2]; ring)

noncomputable def pieceTS (second : Bool) (n : ℕ) : ArcPiece :=
  let a := tsEnd0 second; let b := tsEndPi second
  let hx : ℝ := (a.1 - b.1) / 2; let hy : ℝ := (a.2 - b.2) / 2
  ArcPiece.ofConstSpeed (R := capNormUp second / 2) (Tmax := Real.pi)
    (by linarith [capNormUp_gt_seven second])
    Real.pi_pos
    (tsPos second n) (tsUnitVel second)
    (fun α => (2 / capNormUp second) •
      WithLp.toLp 2 ![-Real.cos α * hx, -Real.cos α * hy, -(capNormUp second / 2) * Real.sin α])
    (hasDerivAt_tsPos second n)
    (fun α => by
      have h0 : HasDerivAt (fun t => -Real.sin t * hx) (-Real.cos α * hx) α :=
        (Real.hasDerivAt_sin α).neg.mul_const hx
      have h1 : HasDerivAt (fun t => -Real.sin t * hy) (-Real.cos α * hy) α :=
        (Real.hasDerivAt_sin α).neg.mul_const hy
      have h2 : HasDerivAt (fun t => (capNormUp second / 2) * Real.cos t)
          (-(capNormUp second / 2) * Real.sin α) α := by
        convert (Real.hasDerivAt_cos α).const_mul (capNormUp second / 2) using 1; ring
      exact (hasDerivAt_toLp3 h0 h1 h2).const_smul (2 / capNormUp second))
    (by
      have hpi : Continuous (fun α => ![-Real.cos α * hx, -Real.cos α * hy, -(capNormUp second / 2) * Real.sin α]) := by
        rw [continuous_pi_iff]; intro i; fin_cases i
        · exact Real.continuous_cos.neg.mul continuous_const
        · exact Real.continuous_cos.neg.mul continuous_const
        · exact continuous_const.mul Real.continuous_sin
      exact (continuous_const (y := (2 / capNormUp second : ℝ))).smul
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp hpi))
    (norm_tsUnitVel second)
    (fun α => by
      have hn : 0 < capNormUp second := capNormUp_pos second
      have hN2 : hx ^ 2 + hy ^ 2 = (capNormUp second / 2) ^ 2 := tsHalf_sq second
      let w0 := WithLp.toLp 2 ![-Real.cos α * hx, -Real.cos α * hy, -(capNormUp second / 2) * Real.sin α]
      have hw2 : ‖w0‖ ^ 2 = (capNormUp second / 2) ^ 2 := by
        rw [norm_sq_R3]; simp only [w0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        calc _ = Real.cos α ^ 2 * (hx ^ 2 + hy ^ 2) + (capNormUp second / 2) ^ 2 * Real.sin α ^ 2 := by ring
          _ = (capNormUp second / 2) ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by rw [hN2]; ring
          _ = (capNormUp second / 2) ^ 2 := by rw [Real.cos_sq_add_sin_sq]; ring
      have hw : ‖w0‖ = capNormUp second / 2 := by nlinarith [norm_nonneg w0]
      have h1 : ‖(2 / capNormUp second) • w0‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hw]; field_simp [hn.ne']
      exact h1.le)
    (fun α => by
      have hN2 : hx ^ 2 + hy ^ 2 = (capNormUp second / 2) ^ 2 := tsHalf_sq second
      unfold tsUnitVel
      rw [inner_smul_left, inner_smul_right, inner_R3]
      simp only [conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hz : (-Real.sin α * hx) * (-Real.cos α * hx) + (-Real.sin α * hy) * (-Real.cos α * hy) +
          (capNormUp second / 2 * Real.cos α) * (-(capNormUp second / 2) * Real.sin α) =
          Real.sin α * Real.cos α * (hx ^ 2 + hy ^ 2 - (capNormUp second / 2) ^ 2) := by ring
      dsimp only [a, b, hx, hy] at hz ⊢; rw [hz, hN2]; ring)

end TightKnotC22b
