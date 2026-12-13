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
  hasDerivAt_toLp3 (hasDerivAt_strandX o cs u) (hasDerivAt_strandY o cs u) (hasDerivAt_strandZ o u)

lemma hasDerivAt_strandVel (o : Bool) (cs : Int) (u : ℝ) :
    HasDerivAt (strandVel o cs) (strandAcc o cs u) u :=
  hasDerivAt_toLp3 (hasDerivAt_strandVX o cs u) (hasDerivAt_strandVY o cs u) (hasDerivAt_strandVZ o u)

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
  have hc : Continuous (fun u : ℝ => Real.cos (u * cinvN)) :=
    Real.continuous_cos.comp (continuous_id.mul continuous_const)
  have hs : Continuous (fun u : ℝ => Real.sin (u * cinvN)) :=
    Real.continuous_sin.comp (continuous_id.mul continuous_const)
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
  have hu : paramU n = 0 + (((n * paramP : ℕ) : Int) : ℝ) * (2 * Real.pi) := by
    unfold paramU; push_cast; ring
  have hR : strandRad o (paramU n) = strandRad o 0 := by rw [hu, strandRad_add_int_two_pi]
  have hR' : strandRad' o (paramU n) = strandRad' o 0 := by
    unfold strandRad'; rw [hu, fourierCosDeriv_add_int_two_pi]
  have hT : strandTan o (paramU n) = strandTan o 0 := by
    unfold strandTan; rw [hu, fourierSin_add_int_two_pi, fourierSin_add_int_two_pi]
  have hT' : strandTan' o (paramU n) = strandTan' o 0 := by
    unfold strandTan'; rw [hu, fourierSinDeriv_add_int_two_pi, fourierSinDeriv_add_int_two_pi]
  have hcos : Real.cos (paramU n * cinvN) = 1 := by
    rw [paramU_mul_cinvN]
    simpa [zero_add] using Real.cos_add_int_mul_two_pi 0 ((n * paramQ : ℕ) : Int)
  have hsin : Real.sin (paramU n * cinvN) = 0 := by
    rw [paramU_mul_cinvN]
    simpa [zero_add] using Real.sin_add_int_mul_two_pi 0 ((n * paramQ : ℕ) : Int)
  ext i; fin_cases i
  · change strandVX o cs (paramU n) = strandVX o cs 0
    unfold strandVX; dsimp only; rw [hR, hR', hT, hT', hcos, hsin, zero_mul, Real.cos_zero, Real.sin_zero]
  · change strandVY o cs (paramU n) = strandVY o cs 0
    unfold strandVY; dsimp only; rw [hR, hR', hT, hT', hcos, hsin, zero_mul, Real.cos_zero, Real.sin_zero]
  · change strandVZ o (paramU n) = strandVZ o 0
    unfold strandVZ; rw [hu, fourierSinDeriv_add_int_two_pi, fourierSinDeriv_add_int_two_pi]

lemma strandUnitVel_zero (o : Bool) {cs : Int} (hcs : cs = 1 ∨ cs = -1) :
    ‖strandVel o cs 0‖⁻¹ • strandVel o cs 0 = bfUnitVel o cs (capΘ o) := by
  have hvn : ‖strandVel o cs 0‖ = capVn o := by
    unfold capVn
    rcases hcs with rfl | rfl
    · rfl
    · exact norm_strandVel_neg_cs o 0
  have hvx0 : strandVX o cs 0 = 0 := (strand_zero_bdy o cs).2.2
  have hvy : strandVY o cs 0 = (cs : ℝ) * strandVY o 1 0 := by
    unfold strandVY; push_cast; ring
  have hcos : Real.cos (capΘ o) = capCz o :=
    Real.cos_arccos (by linarith [capCz_pos o]) (by linarith [capCz_lt_one o])
  have hsin : Real.sin (capΘ o) = capSgnPy o * capPy o := sin_capΘ o
  have hsgn2 : capSgnPy o ^ 2 = 1 := by cases o <;> simp [capSgnPy]
  ext i; fin_cases i
  · simp [strandVel, bfUnitVel, hvx0]
  · change ‖strandVel o cs 0‖⁻¹ * strandVY o cs 0 = (cs : ℝ) * capSgnPy o * Real.sin (capΘ o)
    rw [hvn, hvy, hsin]
    unfold capPy
    have : (cs : ℝ) * capSgnPy o * (capSgnPy o * (strandVY o 1 0 / capVn o)) =
        (cs : ℝ) * capSgnPy o ^ 2 * (strandVY o 1 0 / capVn o) := by ring
    rw [this, hsgn2]; ring
  · change ‖strandVel o cs 0‖⁻¹ * strandVZ o 0 = Real.cos (capΘ o)
    rw [hvn, hcos]
    unfold capCz; ring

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

noncomputable def pieceBF (o : Bool) (cs : Int) (hcs : cs = 1 ∨ cs = -1) : ArcPiece :=
  ArcPiece.ofConstSpeed (R := capQ o) (Tmax := capΘ o)
    (by cases o <;> unfold capQ cQin cQout Qin_num Qout_num Qout_den <;> norm_num)
    (capΘ_pos o)
    (bfPos o cs) (bfUnitVel o cs)
    (fun φ => WithLp.toLp 2 ![0, (cs : ℝ) * capSgnPy o * Real.cos φ, -Real.sin φ])
    (hasDerivAt_bfPos o cs)
    (fun φ => by
      have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 φ := hasDerivAt_const φ 0
      have h1 : HasDerivAt (fun t => (cs : ℝ) * capSgnPy o * Real.sin t)
          ((cs : ℝ) * capSgnPy o * Real.cos φ) φ := by
        simpa using (Real.hasDerivAt_sin φ).const_mul ((cs : ℝ) * capSgnPy o)
      exact hasDerivAt_toLp3 h0 h1 (Real.hasDerivAt_cos φ))
    (by
      have hpi : Continuous (fun φ => ![(0 : ℝ), (cs : ℝ) * capSgnPy o * Real.cos φ, -Real.sin φ]) := by
        rw [continuous_pi_iff]; intro i; fin_cases i
        · exact continuous_const
        · exact continuous_const.mul Real.continuous_cos
        · exact Real.continuous_sin.neg
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp hpi)
    (norm_bfUnitVel o hcs)
    (fun φ => by
      have hcs2 : (cs : ℝ) ^ 2 = 1 := by rcases hcs with rfl | rfl <;> norm_num
      have hsgn2 : capSgnPy o ^ 2 = 1 := by cases o <;> simp [capSgnPy]
      have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), (cs : ℝ) * capSgnPy o * Real.cos φ, -Real.sin φ]‖ ^ 2 = 1 := by
        rw [norm_sq_R3]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        calc (0 : ℝ) ^ 2 + ((cs : ℝ) * capSgnPy o * Real.cos φ) ^ 2 + (-Real.sin φ) ^ 2
            = (cs : ℝ) ^ 2 * capSgnPy o ^ 2 * Real.cos φ ^ 2 + Real.sin φ ^ 2 := by ring
          _ = Real.cos φ ^ 2 + Real.sin φ ^ 2 := by rw [hcs2, hsgn2]; ring
          _ = 1 := Real.cos_sq_add_sin_sq φ
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), (cs : ℝ) * capSgnPy o * Real.cos φ, -Real.sin φ])])
    (fun φ => by
      rw [inner_R3]; simp only [bfUnitVel, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      have hcs2 : (cs : ℝ) ^ 2 = 1 := by rcases hcs with rfl | rfl <;> norm_num
      have hsgn2 : capSgnPy o ^ 2 = 1 := by cases o <;> simp [capSgnPy]
      calc (0 : ℝ) * 0 + (cs : ℝ) * capSgnPy o * Real.sin φ * ((cs : ℝ) * capSgnPy o * Real.cos φ) +
            Real.cos φ * -Real.sin φ
          = ((cs : ℝ) ^ 2 * capSgnPy o ^ 2 - 1) * Real.sin φ * Real.cos φ := by ring
        _ = 0 := by rw [hcs2, hsgn2]; ring)

noncomputable def pieceTF (n : ℕ) (o : Bool) (cs : Int) (hcs : cs = 1 ∨ cs = -1) : ArcPiece :=
  ArcPiece.ofConstSpeed (R := capQ o) (Tmax := capΘ o)
    (by cases o <;> unfold capQ cQin cQout Qin_num Qout_num Qout_den <;> norm_num)
    (capΘ_pos o)
    (tfPos n o cs) (fun φ => -bfUnitVel o cs φ)
    (fun φ => -(WithLp.toLp 2 ![0, (cs : ℝ) * capSgnPy o * Real.cos φ, -Real.sin φ]))
    (fun φ => by simpa [smul_neg, neg_smul] using hasDerivAt_tfPos n o cs φ)
    (fun φ => by
      have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 φ := hasDerivAt_const φ 0
      have h1 : HasDerivAt (fun t => (cs : ℝ) * capSgnPy o * Real.sin t)
          ((cs : ℝ) * capSgnPy o * Real.cos φ) φ := by
        simpa using (Real.hasDerivAt_sin φ).const_mul ((cs : ℝ) * capSgnPy o)
      exact (hasDerivAt_toLp3 h0 h1 (Real.hasDerivAt_cos φ)).neg)
    (by
      have hpi : Continuous (fun φ => ![(0 : ℝ), (cs : ℝ) * capSgnPy o * Real.cos φ, -Real.sin φ]) := by
        rw [continuous_pi_iff]; intro i; fin_cases i
        · exact continuous_const
        · exact continuous_const.mul Real.continuous_cos
        · exact Real.continuous_sin.neg
      exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp hpi).neg)
    (fun φ => by rw [norm_neg]; exact norm_bfUnitVel o hcs φ)
    (fun φ => by
      rw [norm_neg]
      have hcs2 : (cs : ℝ) ^ 2 = 1 := by rcases hcs with rfl | rfl <;> norm_num
      have hsgn2 : capSgnPy o ^ 2 = 1 := by cases o <;> simp [capSgnPy]
      have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), (cs : ℝ) * capSgnPy o * Real.cos φ, -Real.sin φ]‖ ^ 2 = 1 := by
        rw [norm_sq_R3]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        calc _ = (cs : ℝ) ^ 2 * capSgnPy o ^ 2 * Real.cos φ ^ 2 + Real.sin φ ^ 2 := by ring
          _ = Real.cos φ ^ 2 + Real.sin φ ^ 2 := by rw [hcs2, hsgn2]; ring
          _ = 1 := Real.cos_sq_add_sin_sq φ
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), (cs : ℝ) * capSgnPy o * Real.cos φ, -Real.sin φ])])
    (fun φ => by
      rw [inner_neg_left, inner_neg_right, neg_neg, inner_R3]
      simp only [bfUnitVel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hcs2 : (cs : ℝ) ^ 2 = 1 := by rcases hcs with rfl | rfl <;> norm_num
      have hsgn2 : capSgnPy o ^ 2 = 1 := by cases o <;> simp [capSgnPy]
      calc _ = ((cs : ℝ) ^ 2 * capSgnPy o ^ 2 - 1) * Real.sin φ * Real.cos φ := by ring
        _ = 0 := by rw [hcs2, hsgn2]; ring)

noncomputable def pieceTV (n : ℕ) (o : Bool) (cs : Int) : ArcPiece :=
  ArcPiece.ofConstSpeed (R := 1) (Tmax := capZstar - capZ o) le_rfl
    (by cases o
        · linarith [capZstar_gt_nine, capZ_in_lt_three]
        · unfold capZstar cClear clear_num clear_den; norm_num)
    (tvPos n o cs) (fun _ => bfUnitVel true 1 0) (fun _ => 0)
    (fun s => by
      have h := hasDerivAt_tvPos n o cs s
      have heq : bfUnitVel o cs 0 = bfUnitVel true 1 0 := by
        ext i; fin_cases i <;> simp [bfUnitVel]
      simpa [heq, one_smul] using h)
    (fun s => hasDerivAt_const s _) continuous_const
    (fun _ => norm_bfUnitVel true (Or.inl rfl) 0)
    (fun _ => by simp) (fun _ => by simp)

noncomputable def pieceBS (o : Bool) : ArcPiece :=
  ArcPiece.ofConstSpeed (R := capD o) (Tmax := Real.pi)
    (by cases o <;> linarith [capD_in_gt_two, capD_out_gt_four])
    Real.pi_pos
    (bsPos o) (bsUnitVel o)
    (fun α => (1 / capD o) • WithLp.toLp 2 ![Real.cos α * capX o, -Real.cos α * capY o, capD o * Real.sin α])
    (hasDerivAt_bsPos o)
    (fun α => by
      have h0 : HasDerivAt (fun t => Real.sin t * capX o) (Real.cos α * capX o) α :=
        (Real.hasDerivAt_sin α).mul_const (capX o)
      have h1 : HasDerivAt (fun t => -Real.sin t * capY o) (-Real.cos α * capY o) α := by
        convert (Real.hasDerivAt_sin α).neg.mul_const (capY o) using 1
      have h2 : HasDerivAt (fun t => -capD o * Real.cos t) (capD o * Real.sin α) α := by
        convert (Real.hasDerivAt_cos α).const_mul (-capD o) using 1; ring
      exact (hasDerivAt_toLp3 h0 h1 h2).const_smul (1 / capD o))
    (by
      have hpi : Continuous (fun α => ![Real.cos α * capX o, -Real.cos α * capY o, capD o * Real.sin α]) := by
        rw [continuous_pi_iff]; intro i; fin_cases i
        · exact Real.continuous_cos.mul continuous_const
        · exact Real.continuous_cos.neg.mul continuous_const
        · exact continuous_const.mul Real.continuous_sin
      exact (continuous_const (y := (1 / capD o : ℝ))).smul
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp hpi))
    (norm_bsUnitVel o)
    (fun α => by
      have hd : 0 < capD o := capD_pos o
      have hD2 : capX o ^ 2 + capY o ^ 2 = capD o ^ 2 := by unfold capD; exact (Real.sq_sqrt (by positivity)).symm
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hd.le)]
      have hsq : ‖WithLp.toLp 2 ![Real.cos α * capX o, -Real.cos α * capY o, capD o * Real.sin α]‖ ^ 2 = capD o ^ 2 := by
        rw [norm_sq_R3]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        calc _ = Real.cos α ^ 2 * (capX o ^ 2 + capY o ^ 2) + capD o ^ 2 * Real.sin α ^ 2 := by ring
          _ = capD o ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by rw [hD2]; ring
          _ = capD o ^ 2 := by rw [Real.cos_sq_add_sin_sq]; ring
      have hn : ‖WithLp.toLp 2 ![Real.cos α * capX o, -Real.cos α * capY o, capD o * Real.sin α]‖ = capD o := by
        nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos α * capX o, -Real.cos α * capY o, capD o * Real.sin α])]
      rw [hn, one_div_mul_cancel hd.ne'])
    (fun α => by
      have hD2 : capX o ^ 2 + capY o ^ 2 = capD o ^ 2 := by unfold capD; exact (Real.sq_sqrt (by positivity)).symm
      unfold bsUnitVel
      rw [inner_smul_left, inner_smul_right, inner_R3]
      simp only [conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hz : Real.sin α * capX o * (Real.cos α * capX o) +
          -Real.sin α * capY o * (-Real.cos α * capY o) +
          -capD o * Real.cos α * (capD o * Real.sin α) =
          Real.sin α * Real.cos α * (capX o ^ 2 + capY o ^ 2 - capD o ^ 2) := by ring
      rw [hz, hD2]; ring)

noncomputable def pieceTS (second : Bool) (n : ℕ) : ArcPiece :=
  ArcPiece.ofConstSpeed (R := capNormUp / 2) (Tmax := Real.pi)
    (by linarith [capNormUp_gt_eight])
    Real.pi_pos
    (tsPos second n) (tsUnitVel second)
    (fun α =>
      let hx := (capX true + capX false) / 2
      let hy := (capY true + capY false) / 2
      let w := (2 / capNormUp) • WithLp.toLp 2 ![-Real.cos α * hx, -Real.cos α * hy, -(capNormUp / 2) * Real.sin α]
      if second then rotZPi w else w)
    (hasDerivAt_tsPos second n)
    (fun α => by
      let hx := (capX true + capX false) / 2
      let hy := (capY true + capY false) / 2
      have h0 : HasDerivAt (fun t => -Real.sin t * hx) (-Real.cos α * hx) α :=
        (Real.hasDerivAt_sin α).neg.mul_const hx
      have h1 : HasDerivAt (fun t => -Real.sin t * hy) (-Real.cos α * hy) α :=
        (Real.hasDerivAt_sin α).neg.mul_const hy
      have h2 : HasDerivAt (fun t => (capNormUp / 2) * Real.cos t) (-(capNormUp / 2) * Real.sin α) α := by
        convert (Real.hasDerivAt_cos α).const_mul (capNormUp / 2) using 1; ring
      have hv0 : HasDerivAt (tsUnitVel false)
          ((2 / capNormUp) • WithLp.toLp 2 ![-Real.cos α * hx, -Real.cos α * hy, -(capNormUp / 2) * Real.sin α]) α := by
        exact (hasDerivAt_toLp3 h0 h1 h2).const_smul (2 / capNormUp)
      cases second
      · exact hv0
      · have hrot0 := ((EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt α hv0).neg
        have hrot1 := ((EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt α hv0).neg
        have hrot2 := (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt α hv0
        exact hasDerivAt_toLp3 hrot0 hrot1 hrot2)
    (by
      let hx := (capX true + capX false) / 2
      let hy := (capY true + capY false) / 2
      have hpi : Continuous (fun α => ![-Real.cos α * hx, -Real.cos α * hy, -(capNormUp / 2) * Real.sin α]) := by
        rw [continuous_pi_iff]; intro i; fin_cases i
        · exact Real.continuous_cos.neg.mul continuous_const
        · exact Real.continuous_cos.neg.mul continuous_const
        · exact continuous_const.mul Real.continuous_sin
      have hw := (continuous_const (y := (2 / capNormUp : ℝ))).smul
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp hpi)
      cases second
      · exact hw
      · simp only [↓reduceIte]
        have hrot : Continuous rotZPi := by
          have hpi2 : Continuous (fun p : R3 => ![-p 0, -p 1, p 2]) := by
            rw [continuous_pi_iff]; intro i; fin_cases i
            · exact (EuclideanSpace.proj (0 : Fin 3)).continuous.neg
            · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.neg
            · exact (EuclideanSpace.proj (2 : Fin 3)).continuous
          exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp hpi2
        exact hrot.comp hw)
    (norm_tsUnitVel second)
    (fun α => by
      have hn : 0 < capNormUp := capNormUp_pos
      let hx := (capX true + capX false) / 2
      let hy := (capY true + capY false) / 2
      have hN2 : hx ^ 2 + hy ^ 2 = (capNormUp / 2) ^ 2 := by
        have h0 : (capX false + capX true) ^ 2 + (capY true + capY false) ^ 2 = capNormUp ^ 2 := by
          unfold capNormUp; exact (Real.sq_sqrt (by positivity)).symm
        dsimp only [hx, hy]; linarith
      let w0 := WithLp.toLp 2 ![-Real.cos α * hx, -Real.cos α * hy, -(capNormUp / 2) * Real.sin α]
      have hw2 : ‖w0‖ ^ 2 = (capNormUp / 2) ^ 2 := by
        rw [norm_sq_R3]; simp only [w0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        calc _ = Real.cos α ^ 2 * (hx ^ 2 + hy ^ 2) + (capNormUp / 2) ^ 2 * Real.sin α ^ 2 := by ring
          _ = (capNormUp / 2) ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by rw [hN2]; ring
          _ = (capNormUp / 2) ^ 2 := by rw [Real.cos_sq_add_sin_sq]; ring
      have hw : ‖w0‖ = capNormUp / 2 := by nlinarith [norm_nonneg w0]
      have h1 : ‖(2 / capNormUp) • w0‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hw]; field_simp [hn.ne']
      cases second
      · simpa [w0, hx, hy] using h1.le
      · simpa [w0, hx, hy, norm_rotZPi] using h1.le)
    (fun α => by
      let hx := (capX true + capX false) / 2
      let hy := (capY true + capY false) / 2
      have hN2 : hx ^ 2 + hy ^ 2 = (capNormUp / 2) ^ 2 := by
        have h0 : (capX false + capX true) ^ 2 + (capY true + capY false) ^ 2 = capNormUp ^ 2 := by
          unfold capNormUp; exact (Real.sq_sqrt (by positivity)).symm
        dsimp only [hx, hy]; linarith
      have hrot_in : ∀ u v : R3, inner ℝ (rotZPi u) (rotZPi v) = inner ℝ u v := fun u v => by
        rw [inner_R3, inner_R3]; simp only [rotZPi, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; ring
      unfold tsUnitVel
      cases second <;> simp only [Bool.false_eq_true, ↓reduceIte, hrot_in,
        inner_smul_left, inner_smul_right, conj_trivial, inner_R3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · have : -Real.sin α * hx * (-Real.cos α * hx) + -Real.sin α * hy * (-Real.cos α * hy) +
            capNormUp / 2 * Real.cos α * (-(capNormUp / 2) * Real.sin α) =
            Real.sin α * Real.cos α * (hx ^ 2 + hy ^ 2 - (capNormUp / 2) ^ 2) := by ring
        rw [this, hN2]; ring
      · have : -Real.sin α * hx * (-Real.cos α * hx) + -Real.sin α * hy * (-Real.cos α * hy) +
            capNormUp / 2 * Real.cos α * (-(capNormUp / 2) * Real.sin α) =
            Real.sin α * Real.cos α * (hx ^ 2 + hy ^ 2 - (capNormUp / 2) ^ 2) := by ring
        rw [this, hN2]; ring)

end TightKnotC22b
