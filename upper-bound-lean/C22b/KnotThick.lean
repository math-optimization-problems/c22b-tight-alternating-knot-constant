module

public import C22b.ArcLength


@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b


private lemma rawLoop_len_sum (n : ℕ) (hn : 1 ≤ n) :
    (rawLoop n hn).len =
      let Lo := arcLenFn (strandVel true 1) (paramU n)
      let Li := arcLenFn (strandVel false 1) (paramU n)
      let Fo := capQ true * capΘ true
      let Fi := capQ false * capΘ false
      let Vo1 := tvLen true 1
      let Vo2 := tvLen true (-1)
      let Vi1 := tvLen false 1
      let Vi2 := tvLen false (-1)
      let Ts0 := (capNormUp false / 2) * Real.pi
      let Ts1 := (capNormUp true / 2) * Real.pi
      let Bi := capD false * Real.pi
      let Bo := capD true * Real.pi
      Lo + Fo + Vo1 + Ts0 + Vi2 + Fi + Li + Fi + z2Off + Bi + Fi + Li + Fi + Vi1 + Ts1 + Vo2 + Fo + Lo + Fo + z2Off + Bo + Fo := by
  simp only [rawLoop, quadA, quadB, quadC, quadD, ArcPiece.append, ArcPiece.reverse,
    pieceStrand, ArcPiece.ofSmooth, pieceTF, pieceTV, pieceTS, pieceBF, pieceBR, pieceBS,
    ArcPiece.ofConstSpeed, arcLen_strand_neg_cs]
  ring

private lemma bfPos_z_le_one (o : Bool) (cs : Int) {φ : ℝ}
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ capΘ o) : bfPos o cs φ 2 ≤ 1 :=
  (bfPos_z_le_z2Off o cs hφ0 hφ1).trans (by split_ifs <;> linarith [z2Off_lt_one])

private lemma rawPt_bot_z_le_one {n : ℕ} {p : RawPt n}
    (hbot : (∃ o cs hcs φ hφ, p = .bf o cs hcs φ hφ) ∨
            (∃ o s hs, p = .br o s hs) ∨
            (∃ o α hα, p = .bs o α hα)) :
    p.pos 2 ≤ 1 := by
  rcases hbot with ⟨o, cs, hcs, φ, hφ, rfl⟩ | ⟨o, s, hs, rfl⟩ | ⟨o, α, hα, rfl⟩
  · exact bfPos_z_le_one o cs hφ.1 hφ.2
  · simp only [RawPt.pos, brPos, PiLp.toLp_apply, Matrix.cons_val]
    have hz : 2 < capZ o := by cases o <;> [exact capZ_in_gt_two; linarith [capZ_out_gt_ten]]
    linarith [hs.1, z2Off_lt_one]
  · simp only [RawPt.pos, bsPos, PiLp.toLp_apply, Matrix.cons_val]
    have hsin : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2
    have hz : 2 < capZ o := by cases o <;> [exact capZ_in_gt_two; linarith [capZ_out_gt_ten]]
    nlinarith [capD_pos o]

private lemma rawPt_top_z_ge {n : ℕ} {p : RawPt n}
    (htop : (∃ o cs hcs φ hφ, p = .tf o cs hcs φ hφ) ∨
            (∃ o cs hcs s hs, p = .tv o cs hcs s hs) ∨
            (∃ sec α hα, p = .ts sec α hα)) :
    paramZ n ≤ p.pos 2 := by
  rcases htop with ⟨o, cs, hcs, φ, hφ, rfl⟩ | ⟨o, cs, hcs, s, hs, rfl⟩ | ⟨sec, α, hα, rfl⟩
  · simp only [RawPt.pos]; unfold tfPos; split_ifs
    · change paramZ n ≤ paramZ n - bfPos1 o φ 2; linarith [bfPos1_z_nonpos o hφ.1 hφ.2]
    · change paramZ n ≤ paramZ n - bfPos1 o φ 2 + z2Off; linarith [bfPos1_z_nonpos o hφ.1 hφ.2, z2Off_pos]
  · simp only [RawPt.pos]; unfold tvPos; split_ifs
    · have hz : 2 < capZ o := by cases o <;> [exact capZ_in_gt_two; linarith [capZ_out_gt_ten]]
      change paramZ n ≤ paramZ n + capZ o + s; linarith [hs.1]
    · have hz : 2 < capZ o := by cases o <;> [exact capZ_in_gt_two; linarith [capZ_out_gt_ten]]
      change paramZ n ≤ paramZ n + capZ o + z2Off + s; linarith [hs.1, z2Off_pos]
  · have hsin : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2
    simp only [RawPt.pos, tsPos, PiLp.toLp_apply, Matrix.cons_val]
    nlinarith [capZstar_gt_thirteen, capNormUp_pos sec]


private lemma dist_strand_same_of_arc {o : Bool} {cs : Int} (hcs : cs = 1 ∨ cs = -1)
    {u1 u2 : ℝ} (harc : Real.pi ≤ |arcLenFn (strandVel o 1) u2 - arcLenFn (strandVel o 1) u1|) :
    2 ≤ ‖strandPos o cs u1 - strandPos o cs u2‖ := by
  have hsm : StrictMono (arcLenFn (strandVel o 1)) :=
    strictMono_of_deriv_pos fun u => by
      have hc : Continuous (strandVel o 1) :=
        continuous_iff_continuousAt.mpr fun t => (hasDerivAt_strandVel o 1 t).continuousAt
      have hd : HasDerivAt (arcLenFn (strandVel o 1)) ‖strandVel o 1 u‖ u :=
        intervalIntegral.integral_hasDerivAt_right (hc.norm.intervalIntegrable 0 u)
          (hc.norm.stronglyMeasurableAtFilter volume (nhds u)) hc.norm.continuousAt
      rw [hd.deriv]; exact (strand_curv_speed_rad o (Or.inl rfl) u).1
  have hv_le : Real.pi ≤ vMaxReal o * |u2 - u1| := by
    rcases le_total u1 u2 with h12 | h21
    · rw [abs_of_nonneg (sub_nonneg.mpr (hsm.monotone h12))] at harc
      rw [abs_of_nonneg (sub_nonneg.mpr h12)]
      exact harc.trans (arcLen_sub_le_vMax o h12)
    · rw [abs_of_nonpos (sub_nonpos.mpr (hsm.monotone h21)), neg_sub] at harc
      rw [abs_of_nonpos (sub_nonpos.mpr h21), neg_sub]
      exact harc.trans (arcLen_sub_le_vMax o h21)
  cases o
  · have hsep : (682 / 100 : ℝ) ≤ |u2 - u1| := by
      simp only [vMaxReal, Bool.false_eq_true, ↓reduceIte] at hv_le
      linarith [Real.pi_gt_d2]
    exact (dist_same_inner hcs u1 u2 hsep).le
  · have hsep : (165 / 100 : ℝ) ≤ |u2 - u1| := by
      simp only [vMaxReal, ↓reduceIte] at hv_le
      linarith [Real.pi_gt_d2]
    exact (dist_same_outer hcs u1 u2 hsep).le

private lemma dist_bf_strand_pair {n : ℕ} (hn : 1 ≤ n)
    {o1 o2 : Bool} {cs1 cs2 : Int} (h1 : cs1 = 1 ∨ cs1 = -1) (h2 : cs2 = 1 ∨ cs2 = -1)
    {φ u : ℝ} (hφ : φ ∈ Set.Icc 0 (capΘ o1)) (hu : u ∈ Set.Icc 0 (paramU n))
    (hcd : Real.pi ≤ circDist (rawLoop n hn).len
      ((RawPt.bf o1 cs1 h1 φ hφ).param hn) ((RawPt.strand o2 cs2 h2 u hu).param hn))
    (hp1 : (RawPt.bf o1 cs1 h1 φ hφ).param hn ∈ Set.Icc 0 (rawLoop n hn).len)
    (hp2 : (RawPt.strand o2 cs2 h2 u hu).param hn ∈ Set.Icc 0 (rawLoop n hn).len) :
    2 ≤ ‖bfPos o1 cs1 φ - strandPos o2 cs2 u‖ := by
  have hb := circDist_le_bounds (rawLoop n hn).hlen hp1 hp2
  apply (dist_bf_strand_gt_two o1 o2 h1 h2 hφ.1 hφ.2 hu.1 _).le
  rintro ⟨rfl, rfl⟩
  have harc_u : arcLenFn (strandVel o1 1) u ≤ vMaxReal o1 * u := by
    simpa [arcLenFn] using arcLen_sub_le_vMax o1 hu.1
  have hQ_nn : 0 ≤ capQ o1 * (capΘ o1 - φ) := mul_nonneg (capQ_pos o1).le (sub_nonneg.mpr hφ.2)
  have hu_nn : 0 ≤ arcLenFn (strandVel o1 1) u := by
    unfold arcLenFn; exact intervalIntegral.integral_nonneg hu.1 (fun _ _ => norm_nonneg _)
  cases o1 <;> rcases h1 with rfl | rfl
  · have hdiff : (RawPt.strand false 1 (Or.inl rfl) u hu).param hn -
        (RawPt.bf false 1 (Or.inl rfl) φ hφ).param hn =
        capQ false * (capΘ false - φ) + arcLenFn (strandVel false 1) u := by
      simp [RawPt.param]; ring
    have habs : |(RawPt.strand false 1 (Or.inl rfl) u hu).param hn -
        (RawPt.bf false 1 (Or.inl rfl) φ hφ).param hn| =
        capQ false * (capΘ false - φ) + arcLenFn (strandVel false 1) u := by
      rw [hdiff, abs_of_nonneg (by linarith)]
    linarith [hb.1]
  · have hdiff : (RawPt.bf false (-1) (Or.inr rfl) φ hφ).param hn -
        (RawPt.strand false (-1) (Or.inr rfl) u hu).param hn =
        capQ false * (capΘ false - φ) + arcLenFn (strandVel false 1) u := by
      simp [RawPt.param]; ring
    have habs : |(RawPt.strand false (-1) (Or.inr rfl) u hu).param hn -
        (RawPt.bf false (-1) (Or.inr rfl) φ hφ).param hn| =
        capQ false * (capΘ false - φ) + arcLenFn (strandVel false 1) u := by
      rw [abs_sub_comm, hdiff, abs_of_nonneg (by linarith)]
    linarith [hb.1]
  · have hL := rawLoop_len_sum n hn
    have hdiff : (rawLoop n hn).len - ((RawPt.bf true 1 (Or.inl rfl) φ hφ).param hn -
        (RawPt.strand true 1 (Or.inl rfl) u hu).param hn) =
        capQ true * (capΘ true - φ) + arcLenFn (strandVel true 1) u := by
      rw [hL]; simp [RawPt.param]; ring
    have hge : (RawPt.strand true 1 (Or.inl rfl) u hu).param hn ≤
        (RawPt.bf true 1 (Or.inl rfl) φ hφ).param hn := by
      have hu_le : arcLenFn (strandVel true 1) u ≤ arcLenFn (strandVel true 1) (paramU n) := by
        unfold arcLenFn
        have hcont := continuous_norm_strandVel true 1
        have := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hcont.intervalIntegrable 0 u) (hcont.intervalIntegrable u (paramU n))
        have hnn : 0 ≤ ∫ t in u..(paramU n), ‖strandVel true 1 t‖ :=
          intervalIntegral.integral_nonneg hu.2 (fun _ _ => norm_nonneg _)
        linarith
      simp only [RawPt.param, decide_true]
      have hpos_rest : 0 ≤ capQ true * capΘ true + tvLen true 1 + (capNormUp false / 2) * Real.pi +
          tvLen false (-1) + capQ false * capΘ false + arcLenFn (strandVel false 1) (paramU n) +
          capQ false * capΘ false + z2Off + capD false * Real.pi + capQ false * capΘ false +
          arcLenFn (strandVel false 1) (paramU n) + capQ false * capΘ false + tvLen false 1 +
          (capNormUp true / 2) * Real.pi + tvLen true (-1) + capQ true * capΘ true +
          arcLenFn (strandVel true 1) (paramU n) + capQ true * capΘ true + z2Off + capD true * Real.pi +
          capQ true * φ := by
        have hli : 0 ≤ arcLenFn (strandVel false 1) (paramU n) := by
          unfold arcLenFn; exact intervalIntegral.integral_nonneg (paramU_pos hn).le (fun _ _ => norm_nonneg _)
        have hlo : 0 ≤ arcLenFn (strandVel true 1) (paramU n) := by
          unfold arcLenFn; exact intervalIntegral.integral_nonneg (paramU_pos hn).le (fun _ _ => norm_nonneg _)
        have hvo1 := (tvLen_pos true 1).le; have hvo2 := (tvLen_pos true (-1)).le
        have hvi1 := (tvLen_pos false 1).le; have hvi2 := (tvLen_pos false (-1)).le
        have hq1 := (capQ_pos true).le; have hq2 := (capQ_pos false).le
        have hth1 := (capΘ_pos true).le; have hth2 := (capΘ_pos false).le
        have hd1 := (capD_pos true).le; have hd2 := (capD_pos false).le
        have hn0 := (capNormUp_pos false).le; have hn1 := (capNormUp_pos true).le
        have hz := z2Off_pos.le; have hpi := Real.pi_pos.le
        nlinarith [hφ.1]
      linarith
    have habs : |(RawPt.strand true 1 (Or.inl rfl) u hu).param hn -
        (RawPt.bf true 1 (Or.inl rfl) φ hφ).param hn| =
        (RawPt.bf true 1 (Or.inl rfl) φ hφ).param hn -
        (RawPt.strand true 1 (Or.inl rfl) u hu).param hn := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)]
    linarith [hb.2]
  · have hdiff : (RawPt.bf true (-1) (Or.inr rfl) φ hφ).param hn -
        (RawPt.strand true (-1) (Or.inr rfl) u hu).param hn =
        capQ true * (capΘ true - φ) + arcLenFn (strandVel true 1) u := by
      simp [RawPt.param]; ring
    have habs : |(RawPt.strand true (-1) (Or.inr rfl) u hu).param hn -
        (RawPt.bf true (-1) (Or.inr rfl) φ hφ).param hn| =
        capQ true * (capΘ true - φ) + arcLenFn (strandVel true 1) u := by
      rw [abs_sub_comm, hdiff, abs_of_nonneg (by linarith)]
    linarith [hb.1]

private lemma dist_tf_strand_pair {n : ℕ} (hn : 1 ≤ n)
    {o1 o2 : Bool} {cs1 cs2 : Int} (h1 : cs1 = 1 ∨ cs1 = -1) (h2 : cs2 = 1 ∨ cs2 = -1)
    {φ u : ℝ} (hφ : φ ∈ Set.Icc 0 (capΘ o1)) (hu : u ∈ Set.Icc 0 (paramU n))
    (hcd : Real.pi ≤ circDist (rawLoop n hn).len
      ((RawPt.tf o1 cs1 h1 φ hφ).param hn) ((RawPt.strand o2 cs2 h2 u hu).param hn))
    (hp1 : (RawPt.tf o1 cs1 h1 φ hφ).param hn ∈ Set.Icc 0 (rawLoop n hn).len)
    (hp2 : (RawPt.strand o2 cs2 h2 u hu).param hn ∈ Set.Icc 0 (rawLoop n hn).len) :
    2 ≤ ‖tfPos n o1 cs1 φ - strandPos o2 cs2 u‖ := by
  have hb := circDist_le_bounds (rawLoop n hn).hlen hp1 hp2
  apply (dist_tf_strand_gt_two n o1 o2 h1 h2 hφ.1 hφ.2 hu.2 _).le
  rintro ⟨rfl, rfl⟩
  have harc_rem : arcLenFn (strandVel o1 1) (paramU n) - arcLenFn (strandVel o1 1) u ≤
      vMaxReal o1 * (paramU n - u) := arcLen_sub_le_vMax o1 hu.2
  have hQ_nn : 0 ≤ capQ o1 * (capΘ o1 - φ) := mul_nonneg (capQ_pos o1).le (sub_nonneg.mpr hφ.2)
  have hrem_nn : 0 ≤ arcLenFn (strandVel o1 1) (paramU n) - arcLenFn (strandVel o1 1) u := by
    unfold arcLenFn
    have hcont := continuous_norm_strandVel o1 1
    have := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable 0 u) (hcont.intervalIntegrable u (paramU n))
    have hnn : 0 ≤ ∫ t in u..(paramU n), ‖strandVel o1 1 t‖ :=
      intervalIntegral.integral_nonneg hu.2 (fun _ _ => norm_nonneg _)
    linarith
  cases o1 <;> rcases h1 with rfl | rfl
  · have hdiff : (RawPt.tf false 1 (Or.inl rfl) φ hφ).param hn -
        (RawPt.strand false 1 (Or.inl rfl) u hu).param hn =
        capQ false * (capΘ false - φ) + (arcLenFn (strandVel false 1) (paramU n) - arcLenFn (strandVel false 1) u) := by
      simp [RawPt.param]; ring
    have habs : |(RawPt.strand false 1 (Or.inl rfl) u hu).param hn -
        (RawPt.tf false 1 (Or.inl rfl) φ hφ).param hn| =
        capQ false * (capΘ false - φ) + (arcLenFn (strandVel false 1) (paramU n) - arcLenFn (strandVel false 1) u) := by
      rw [abs_sub_comm, hdiff, abs_of_nonneg (by linarith)]
    linarith [hb.1]
  · have hdiff : (RawPt.strand false (-1) (Or.inr rfl) u hu).param hn -
        (RawPt.tf false (-1) (Or.inr rfl) φ hφ).param hn =
        capQ false * (capΘ false - φ) + (arcLenFn (strandVel false 1) (paramU n) - arcLenFn (strandVel false 1) u) := by
      simp [RawPt.param]; ring
    have habs : |(RawPt.strand false (-1) (Or.inr rfl) u hu).param hn -
        (RawPt.tf false (-1) (Or.inr rfl) φ hφ).param hn| =
        capQ false * (capΘ false - φ) + (arcLenFn (strandVel false 1) (paramU n) - arcLenFn (strandVel false 1) u) := by
      rw [hdiff, abs_of_nonneg (by linarith)]
    linarith [hb.1]
  · have hdiff : (RawPt.tf true 1 (Or.inl rfl) φ hφ).param hn -
        (RawPt.strand true 1 (Or.inl rfl) u hu).param hn =
        capQ true * (capΘ true - φ) + (arcLenFn (strandVel true 1) (paramU n) - arcLenFn (strandVel true 1) u) := by
      simp [RawPt.param]; ring
    have habs : |(RawPt.strand true 1 (Or.inl rfl) u hu).param hn -
        (RawPt.tf true 1 (Or.inl rfl) φ hφ).param hn| =
        capQ true * (capΘ true - φ) + (arcLenFn (strandVel true 1) (paramU n) - arcLenFn (strandVel true 1) u) := by
      rw [abs_sub_comm, hdiff, abs_of_nonneg (by linarith)]
    linarith [hb.1]
  · have hdiff : (RawPt.strand true (-1) (Or.inr rfl) u hu).param hn -
        (RawPt.tf true (-1) (Or.inr rfl) φ hφ).param hn =
        capQ true * (capΘ true - φ) + (arcLenFn (strandVel true 1) (paramU n) - arcLenFn (strandVel true 1) u) := by
      simp [RawPt.param]; ring
    have habs : |(RawPt.strand true (-1) (Or.inr rfl) u hu).param hn -
        (RawPt.tf true (-1) (Or.inr rfl) φ hφ).param hn| =
        capQ true * (capΘ true - φ) + (arcLenFn (strandVel true 1) (paramU n) - arcLenFn (strandVel true 1) u) := by
      rw [hdiff, abs_of_nonneg (by linarith)]
    linarith [hb.1]

lemma rawPt_far_chord {n : ℕ} (hn : 1 ≤ n) (p1 p2 : RawPt n)
    (hp1 : p1.param hn ∈ Set.Icc 0 (rawLoop n hn).len)
    (hp2 : p2.param hn ∈ Set.Icc 0 (rawLoop n hn).len)
    (hcd : Real.pi ≤ circDist (rawLoop n hn).len (p1.param hn) (p2.param hn)) :
    2 ≤ ‖p1.pos - p2.pos‖ := by
  have hb := circDist_le_bounds (rawLoop n hn).hlen hp1 hp2
  have hpi_le_abs : Real.pi ≤ |p2.param hn - p1.param hn| := hcd.trans hb.1
  have hcd_sym : Real.pi ≤ circDist (rawLoop n hn).len (p2.param hn) (p1.param hn) := by
    rwa [circDist_symm (rawLoop n hn).hlen] at hcd
  cases p1 with
  | strand o1 cs1 h1 u1 hu1 =>
    cases p2 with
    | strand o2 cs2 h2 u2 hu2 =>
      by_cases heq : o1 = o2 ∧ cs1 = cs2
      · rcases heq with ⟨rfl, rfl⟩
        apply dist_strand_same_of_arc h1
        cases o1 <;> rcases h1 with rfl | rfl <;>
          simp [RawPt.param] at hpi_le_abs
        · exact hpi_le_abs
        · rwa [abs_sub_comm] at hpi_le_abs
        · exact hpi_le_abs
        · rwa [abs_sub_comm] at hpi_le_abs
      · have hne : o1 ≠ o2 ∨ cs1 ≠ cs2 := by tauto
        exact (dist_distinct_strands h1 h2 hne u1 u2).le
    | bf o2 cs2 h2 φ2 hφ2 =>
      rw [norm_sub_rev]; exact dist_bf_strand_pair hn h2 h1 hφ2 hu1 hcd_sym hp2 hp1
    | br o2 s2 hs2 =>
      rw [norm_sub_rev]; exact (dist_br_strand_gt_two o2 o1 h1 hs2.1 hu1.1).le
    | bs o2 α2 hα2 =>
      rw [norm_sub_rev]; exact (dist_bs_strand_gt_two o2 o1 cs1 hα2.1 hα2.2 hu1.1).le
    | tf o2 cs2 h2 φ2 hφ2 =>
      rw [norm_sub_rev]; exact dist_tf_strand_pair hn h2 h1 hφ2 hu1 hcd_sym hp2 hp1
    | tv o2 cs2 h2 s2 hs2 =>
      rw [norm_sub_rev]; exact (dist_tv_strand_gt_two n o2 o1 h2 h1 hs2.1 hu1.2).le
    | ts sec2 α2 hα2 =>
      rw [norm_sub_rev]; exact (dist_ts_strand_gt_two sec2 n o1 cs1 hα2.1 hα2.2 hu1.2).le
  | bf o1 cs1 h1 φ1 hφ1 =>
    cases p2 with
    | strand o2 cs2 h2 u2 hu2 =>
      exact dist_bf_strand_pair hn h1 h2 hφ1 hu2 hcd hp1 hp2
    | bf o2 cs2 h2 φ2 hφ2 =>
      by_cases heq : o1 = o2 ∧ cs1 = cs2
      · rcases heq with ⟨rfl, rfl⟩
        apply dist_bf_same_ge_two o1 h1 hφ1.1 hφ1.2 hφ2.1 hφ2.2
        have hQ : 0 < capQ o1 := capQ_pos o1
        cases o1 <;> rcases h1 with rfl | rfl <;>
          simp [RawPt.param] at hpi_le_abs
        · have : |capQ false * φ2 - capQ false * φ1| = capQ false * |φ1 - φ2| := by
            rw [← mul_sub, abs_mul, abs_of_pos hQ, abs_sub_comm]
          linarith
        · have : |capQ false * φ1 - capQ false * φ2| = capQ false * |φ1 - φ2| := by
            rw [← mul_sub, abs_mul, abs_of_pos hQ]
          linarith
        · have : |capQ true * φ2 - capQ true * φ1| = capQ true * |φ1 - φ2| := by
            rw [← mul_sub, abs_mul, abs_of_pos hQ, abs_sub_comm]
          linarith
        · have : |capQ true * φ1 - capQ true * φ2| = capQ true * |φ1 - φ2| := by
            rw [← mul_sub, abs_mul, abs_of_pos hQ]
          linarith
      · exact (dist_bf_bf_gt_two h1 h2 heq hφ1.1 hφ1.2 hφ2.1 hφ2.2).le
    | br o2 s2 hs2 =>
      rw [norm_sub_rev]
      by_cases heq : o2 = o1 ∧ cs1 = -1
      · rcases heq with ⟨rfl, rfl⟩
        apply dist_br_bf_same_ge_two o2 hs2.1 hφ1.1 hφ1.2
        have hnn : 0 ≤ s2 + capQ o2 * φ1 := add_nonneg hs2.1 (mul_nonneg (capQ_pos o2).le hφ1.1)
        cases o2
        · rwa [show (RawPt.br false s2 hs2).param hn - (RawPt.bf false (-1) (Or.inr rfl) φ1 hφ1).param hn =
            s2 + capQ false * φ1 by simp [RawPt.param]; ring, abs_of_nonneg hnn] at hpi_le_abs
        · rwa [show (RawPt.br true s2 hs2).param hn - (RawPt.bf true (-1) (Or.inr rfl) φ1 hφ1).param hn =
            s2 + capQ true * φ1 by simp [RawPt.param]; ring, abs_of_nonneg hnn] at hpi_le_abs
      · exact (dist_br_bf_diff_gt_two h1 heq s2 φ1).le
    | bs o2 α2 hα2 =>
      rw [norm_sub_rev]
      by_cases heq : o2 = o1
      · subst heq
        apply dist_bs_bf_same_ge_two o2 h1 hα2.1 hα2.2 hφ1.1 hφ1.2
        cases o2 <;> rcases h1 with rfl | rfl <;>
          simp only [show ¬((1 : Int) = -1) by decide, ↓reduceIte]
        · have hnn : 0 ≤ capD false * (Real.pi - α2) + capQ false * φ1 :=
            add_nonneg (mul_nonneg (capD_pos false).le (sub_nonneg.mpr hα2.2)) (mul_nonneg (capQ_pos false).le hφ1.1)
          rwa [show (RawPt.bs false α2 hα2).param hn - (RawPt.bf false 1 (Or.inl rfl) φ1 hφ1).param hn =
            -(capD false * (Real.pi - α2) + capQ false * φ1) by simp [RawPt.param]; ring,
            abs_neg, abs_of_nonneg hnn] at hpi_le_abs
        · have hnn : 0 ≤ capD false * α2 + z2Off + capQ false * φ1 := by
            nlinarith [capD_pos false, hα2.1, z2Off_pos, capQ_pos false, hφ1.1]
          rwa [show (RawPt.bs false α2 hα2).param hn - (RawPt.bf false (-1) (Or.inr rfl) φ1 hφ1).param hn =
            capD false * α2 + z2Off + capQ false * φ1 by simp [RawPt.param]; ring,
            abs_of_nonneg hnn] at hpi_le_abs
        · have hnn : 0 ≤ capD true * (Real.pi - α2) + capQ true * φ1 :=
            add_nonneg (mul_nonneg (capD_pos true).le (sub_nonneg.mpr hα2.2)) (mul_nonneg (capQ_pos true).le hφ1.1)
          rwa [show (RawPt.bs true α2 hα2).param hn - (RawPt.bf true 1 (Or.inl rfl) φ1 hφ1).param hn =
            -(capD true * (Real.pi - α2) + capQ true * φ1) by simp [RawPt.param]; ring,
            abs_neg, abs_of_nonneg hnn] at hpi_le_abs
        · have hnn : 0 ≤ capD true * α2 + z2Off + capQ true * φ1 := by
            nlinarith [capD_pos true, hα2.1, z2Off_pos, capQ_pos true, hφ1.1]
          rwa [show (RawPt.bs true α2 hα2).param hn - (RawPt.bf true (-1) (Or.inr rfl) φ1 hφ1).param hn =
            capD true * α2 + z2Off + capQ true * φ1 by simp [RawPt.param]; ring,
            abs_of_nonneg hnn] at hpi_le_abs
      · exact (dist_bs_bf_diff_gt_two heq h1 hα2.1 hα2.2 hφ1.1 hφ1.2).le
    | tf o2 cs2 h2 φ2 hφ2 =>
      exact (dist_bot_top_gt_two hn (bfPos_z_le_one o1 cs1 hφ1.1 hφ1.2)
        (rawPt_top_z_ge (Or.inl ⟨o2, cs2, h2, φ2, hφ2, rfl⟩))).le
    | tv o2 cs2 h2 s2 hs2 =>
      exact (dist_bot_top_gt_two hn (bfPos_z_le_one o1 cs1 hφ1.1 hφ1.2)
        (rawPt_top_z_ge (Or.inr (Or.inl ⟨o2, cs2, h2, s2, hs2, rfl⟩)))).le
    | ts sec2 α2 hα2 =>
      exact (dist_bot_top_gt_two hn (bfPos_z_le_one o1 cs1 hφ1.1 hφ1.2)
        (rawPt_top_z_ge (Or.inr (Or.inr ⟨sec2, α2, hα2, rfl⟩)))).le
  | br o1 s1 hs1 =>
    cases p2 with
    | strand o2 cs2 h2 u2 hu2 => exact (dist_br_strand_gt_two o1 o2 h2 hs1.1 hu2.1).le
    | bf o2 cs2 h2 φ2 hφ2 =>
      by_cases heq : o1 = o2 ∧ cs2 = -1
      · rcases heq with ⟨rfl, rfl⟩
        apply dist_br_bf_same_ge_two o1 hs1.1 hφ2.1 hφ2.2
        have hnn : 0 ≤ s1 + capQ o1 * φ2 := add_nonneg hs1.1 (mul_nonneg (capQ_pos o1).le hφ2.1)
        cases o1
        · rwa [show (RawPt.bf false (-1) (Or.inr rfl) φ2 hφ2).param hn - (RawPt.br false s1 hs1).param hn =
            -(s1 + capQ false * φ2) by simp [RawPt.param]; ring, abs_neg, abs_of_nonneg hnn] at hpi_le_abs
        · rwa [show (RawPt.bf true (-1) (Or.inr rfl) φ2 hφ2).param hn - (RawPt.br true s1 hs1).param hn =
            -(s1 + capQ true * φ2) by simp [RawPt.param]; ring, abs_neg, abs_of_nonneg hnn] at hpi_le_abs
      · exact (dist_br_bf_diff_gt_two h2 heq s1 φ2).le
    | br o2 s2 hs2 =>
      cases o1 <;> cases o2
      · apply dist_br_same_ge_two false
        rwa [show (RawPt.br false s2 hs2).param hn - (RawPt.br false s1 hs1).param hn = s2 - s1 by simp [RawPt.param],
          abs_sub_comm] at hpi_le_abs
      · rw [norm_sub_rev]; exact (dist_br_br_gt_two s2 s1).le
      · exact (dist_br_br_gt_two s1 s2).le
      · apply dist_br_same_ge_two true
        rwa [show (RawPt.br true s2 hs2).param hn - (RawPt.br true s1 hs1).param hn = s2 - s1 by simp [RawPt.param],
          abs_sub_comm] at hpi_le_abs
    | bs o2 α2 hα2 =>
      rw [norm_sub_rev]
      by_cases heq : o2 = o1
      · subst heq
        apply dist_bs_br_same_ge_two o2 hα2.1 hα2.2 hs1.2
        have hnn : 0 ≤ (z2Off - s1) + capD o2 * α2 :=
          add_nonneg (sub_nonneg.mpr hs1.2) (mul_nonneg (capD_pos o2).le hα2.1)
        cases o2
        · rwa [show (RawPt.bs false α2 hα2).param hn - (RawPt.br false s1 hs1).param hn =
            (z2Off - s1) + capD false * α2 by simp [RawPt.param]; ring, abs_of_nonneg hnn] at hpi_le_abs
        · rwa [show (RawPt.bs true α2 hα2).param hn - (RawPt.br true s1 hs1).param hn =
            (z2Off - s1) + capD true * α2 by simp [RawPt.param]; ring, abs_of_nonneg hnn] at hpi_le_abs
      · exact (dist_bs_br_diff_gt_two heq hα2.1 hα2.2 hs1.1 hs1.2).le
    | tf o2 cs2 h2 φ2 hφ2 =>
      exact (dist_bot_top_gt_two hn (rawPt_bot_z_le_one (Or.inr (Or.inl ⟨o1, s1, hs1, rfl⟩)))
        (rawPt_top_z_ge (Or.inl ⟨o2, cs2, h2, φ2, hφ2, rfl⟩))).le
    | tv o2 cs2 h2 s2 hs2 =>
      exact (dist_bot_top_gt_two hn (rawPt_bot_z_le_one (Or.inr (Or.inl ⟨o1, s1, hs1, rfl⟩)))
        (rawPt_top_z_ge (Or.inr (Or.inl ⟨o2, cs2, h2, s2, hs2, rfl⟩)))).le
    | ts sec2 α2 hα2 =>
      exact (dist_bot_top_gt_two hn (rawPt_bot_z_le_one (Or.inr (Or.inl ⟨o1, s1, hs1, rfl⟩)))
        (rawPt_top_z_ge (Or.inr (Or.inr ⟨sec2, α2, hα2, rfl⟩)))).le
  | bs o1 α1 hα1 =>
    cases p2 with
    | strand o2 cs2 h2 u2 hu2 => exact (dist_bs_strand_gt_two o1 o2 cs2 hα1.1 hα1.2 hu2.1).le
    | bf o2 cs2 h2 φ2 hφ2 =>
      by_cases heq : o1 = o2
      · subst heq
        apply dist_bs_bf_same_ge_two o1 h2 hα1.1 hα1.2 hφ2.1 hφ2.2
        cases o1 <;> rcases h2 with rfl | rfl <;>
          simp only [show ¬((1 : Int) = -1) by decide, ↓reduceIte]
        · have hnn : 0 ≤ capD false * (Real.pi - α1) + capQ false * φ2 :=
            add_nonneg (mul_nonneg (capD_pos false).le (sub_nonneg.mpr hα1.2)) (mul_nonneg (capQ_pos false).le hφ2.1)
          rwa [show (RawPt.bf false 1 (Or.inl rfl) φ2 hφ2).param hn - (RawPt.bs false α1 hα1).param hn =
            capD false * (Real.pi - α1) + capQ false * φ2 by simp [RawPt.param]; ring,
            abs_of_nonneg hnn] at hpi_le_abs
        · have hnn : 0 ≤ capD false * α1 + z2Off + capQ false * φ2 := by
            nlinarith [capD_pos false, hα1.1, z2Off_pos, capQ_pos false, hφ2.1]
          rwa [show (RawPt.bf false (-1) (Or.inr rfl) φ2 hφ2).param hn - (RawPt.bs false α1 hα1).param hn =
            -(capD false * α1 + z2Off + capQ false * φ2) by simp [RawPt.param]; ring,
            abs_neg, abs_of_nonneg hnn] at hpi_le_abs
        · have hnn : 0 ≤ capD true * (Real.pi - α1) + capQ true * φ2 :=
            add_nonneg (mul_nonneg (capD_pos true).le (sub_nonneg.mpr hα1.2)) (mul_nonneg (capQ_pos true).le hφ2.1)
          rwa [show (RawPt.bf true 1 (Or.inl rfl) φ2 hφ2).param hn - (RawPt.bs true α1 hα1).param hn =
            capD true * (Real.pi - α1) + capQ true * φ2 by simp [RawPt.param]; ring,
            abs_of_nonneg hnn] at hpi_le_abs
        · have hnn : 0 ≤ capD true * α1 + z2Off + capQ true * φ2 := by
            nlinarith [capD_pos true, hα1.1, z2Off_pos, capQ_pos true, hφ2.1]
          rwa [show (RawPt.bf true (-1) (Or.inr rfl) φ2 hφ2).param hn - (RawPt.bs true α1 hα1).param hn =
            -(capD true * α1 + z2Off + capQ true * φ2) by simp [RawPt.param]; ring,
            abs_neg, abs_of_nonneg hnn] at hpi_le_abs
      · exact (dist_bs_bf_diff_gt_two heq h2 hα1.1 hα1.2 hφ2.1 hφ2.2).le
    | br o2 s2 hs2 =>
      by_cases heq : o1 = o2
      · subst heq
        apply dist_bs_br_same_ge_two o1 hα1.1 hα1.2 hs2.2
        have hnn : 0 ≤ (z2Off - s2) + capD o1 * α1 :=
          add_nonneg (sub_nonneg.mpr hs2.2) (mul_nonneg (capD_pos o1).le hα1.1)
        cases o1
        · rwa [show (RawPt.br false s2 hs2).param hn - (RawPt.bs false α1 hα1).param hn =
            -((z2Off - s2) + capD false * α1) by simp [RawPt.param]; ring, abs_neg, abs_of_nonneg hnn] at hpi_le_abs
        · rwa [show (RawPt.br true s2 hs2).param hn - (RawPt.bs true α1 hα1).param hn =
            -((z2Off - s2) + capD true * α1) by simp [RawPt.param]; ring, abs_neg, abs_of_nonneg hnn] at hpi_le_abs
      · exact (dist_bs_br_diff_gt_two heq hα1.1 hα1.2 hs2.1 hs2.2).le
    | bs o2 α2 hα2 =>
      cases o1 <;> cases o2
      · apply dist_bs_same_ge_two false hα1.1 hα1.2 hα2.1 hα2.2
        have : |(RawPt.bs false α2 hα2).param hn - (RawPt.bs false α1 hα1).param hn| =
            capD false * |α1 - α2| := by
          rw [show (RawPt.bs false α2 hα2).param hn - (RawPt.bs false α1 hα1).param hn =
            capD false * (α2 - α1) by simp [RawPt.param]; ring,
            abs_mul, abs_of_pos (capD_pos false), abs_sub_comm]
        linarith
      · rw [norm_sub_rev]; exact (dist_bs_bs_gt_two hα2.1 hα2.2 hα1.1 hα1.2).le
      · exact (dist_bs_bs_gt_two hα1.1 hα1.2 hα2.1 hα2.2).le
      · apply dist_bs_same_ge_two true hα1.1 hα1.2 hα2.1 hα2.2
        have : |(RawPt.bs true α2 hα2).param hn - (RawPt.bs true α1 hα1).param hn| =
            capD true * |α1 - α2| := by
          rw [show (RawPt.bs true α2 hα2).param hn - (RawPt.bs true α1 hα1).param hn =
            capD true * (α2 - α1) by simp [RawPt.param]; ring,
            abs_mul, abs_of_pos (capD_pos true), abs_sub_comm]
        linarith
    | tf o2 cs2 h2 φ2 hφ2 =>
      exact (dist_bot_top_gt_two hn (rawPt_bot_z_le_one (Or.inr (Or.inr ⟨o1, α1, hα1, rfl⟩)))
        (rawPt_top_z_ge (Or.inl ⟨o2, cs2, h2, φ2, hφ2, rfl⟩))).le
    | tv o2 cs2 h2 s2 hs2 =>
      exact (dist_bot_top_gt_two hn (rawPt_bot_z_le_one (Or.inr (Or.inr ⟨o1, α1, hα1, rfl⟩)))
        (rawPt_top_z_ge (Or.inr (Or.inl ⟨o2, cs2, h2, s2, hs2, rfl⟩)))).le
    | ts sec2 α2 hα2 =>
      exact (dist_bot_top_gt_two hn (rawPt_bot_z_le_one (Or.inr (Or.inr ⟨o1, α1, hα1, rfl⟩)))
        (rawPt_top_z_ge (Or.inr (Or.inr ⟨sec2, α2, hα2, rfl⟩)))).le
  | tf o1 cs1 h1 φ1 hφ1 =>
    cases p2 with
    | strand o2 cs2 h2 u2 hu2 => exact dist_tf_strand_pair hn h1 h2 hφ1 hu2 hcd hp1 hp2
    | bf o2 cs2 h2 φ2 hφ2 =>
      rw [norm_sub_rev]
      exact (dist_bot_top_gt_two hn (bfPos_z_le_one o2 cs2 hφ2.1 hφ2.2)
        (rawPt_top_z_ge (Or.inl ⟨o1, cs1, h1, φ1, hφ1, rfl⟩))).le
    | br o2 s2 hs2 =>
      rw [norm_sub_rev]
      exact (dist_bot_top_gt_two hn (rawPt_bot_z_le_one (Or.inr (Or.inl ⟨o2, s2, hs2, rfl⟩)))
        (rawPt_top_z_ge (Or.inl ⟨o1, cs1, h1, φ1, hφ1, rfl⟩))).le
    | bs o2 α2 hα2 =>
      rw [norm_sub_rev]
      exact (dist_bot_top_gt_two hn (rawPt_bot_z_le_one (Or.inr (Or.inr ⟨o2, α2, hα2, rfl⟩)))
        (rawPt_top_z_ge (Or.inl ⟨o1, cs1, h1, φ1, hφ1, rfl⟩))).le
    | tf o2 cs2 h2 φ2 hφ2 =>
      by_cases heq : o1 = o2 ∧ cs1 = cs2
      · rcases heq with ⟨rfl, rfl⟩
        apply dist_tf_same_ge_two n o1 h1 hφ1.1 hφ1.2 hφ2.1 hφ2.2
        have hQ := capQ_pos o1
        cases o1 <;> rcases h1 with rfl | rfl
        · have : |(RawPt.tf false 1 (Or.inl rfl) φ2 hφ2).param hn -
              (RawPt.tf false 1 (Or.inl rfl) φ1 hφ1).param hn| = capQ false * |φ1 - φ2| := by
            rw [show (RawPt.tf false 1 (Or.inl rfl) φ2 hφ2).param hn -
              (RawPt.tf false 1 (Or.inl rfl) φ1 hφ1).param hn = capQ false * (φ1 - φ2) by simp [RawPt.param]; ring,
              abs_mul, abs_of_pos hQ]
          linarith
        · have : |(RawPt.tf false (-1) (Or.inr rfl) φ2 hφ2).param hn -
              (RawPt.tf false (-1) (Or.inr rfl) φ1 hφ1).param hn| = capQ false * |φ1 - φ2| := by
            rw [show (RawPt.tf false (-1) (Or.inr rfl) φ2 hφ2).param hn -
              (RawPt.tf false (-1) (Or.inr rfl) φ1 hφ1).param hn = capQ false * (φ2 - φ1) by
                simp [RawPt.param]; ring,
              abs_mul, abs_of_pos hQ, abs_sub_comm]
          linarith
        · have : |(RawPt.tf true 1 (Or.inl rfl) φ2 hφ2).param hn -
              (RawPt.tf true 1 (Or.inl rfl) φ1 hφ1).param hn| = capQ true * |φ1 - φ2| := by
            rw [show (RawPt.tf true 1 (Or.inl rfl) φ2 hφ2).param hn -
              (RawPt.tf true 1 (Or.inl rfl) φ1 hφ1).param hn = capQ true * (φ1 - φ2) by simp [RawPt.param]; ring,
              abs_mul, abs_of_pos hQ]
          linarith
        · have : |(RawPt.tf true (-1) (Or.inr rfl) φ2 hφ2).param hn -
              (RawPt.tf true (-1) (Or.inr rfl) φ1 hφ1).param hn| = capQ true * |φ1 - φ2| := by
            rw [show (RawPt.tf true (-1) (Or.inr rfl) φ2 hφ2).param hn -
              (RawPt.tf true (-1) (Or.inr rfl) φ1 hφ1).param hn = capQ true * (φ2 - φ1) by
                simp [RawPt.param]; ring,
              abs_mul, abs_of_pos hQ, abs_sub_comm]
          linarith
      · exact (dist_tf_tf_gt_two n h1 h2 heq hφ1.1 hφ1.2 hφ2.1 hφ2.2).le
    | tv o2 cs2 h2 s2 hs2 =>
      rw [norm_sub_rev]
      by_cases heq : o2 = o1 ∧ cs2 = cs1
      · rcases heq with ⟨rfl, rfl⟩
        apply dist_tv_tf_same_ge_two n o2 h2 hs2.1 hφ1.1 hφ1.2
        have hnn : 0 ≤ s2 + capQ o2 * φ1 := add_nonneg hs2.1 (mul_nonneg (capQ_pos o2).le hφ1.1)
        cases o2 <;> rcases h2 with rfl | rfl
        · rwa [show (RawPt.tv false 1 (Or.inl rfl) s2 hs2).param hn -
            (RawPt.tf false 1 (Or.inl rfl) φ1 hφ1).param hn = s2 + capQ false * φ1 by simp [RawPt.param]; ring,
            abs_of_nonneg hnn] at hpi_le_abs
        · rwa [show (RawPt.tv false (-1) (Or.inr rfl) s2 hs2).param hn -
            (RawPt.tf false (-1) (Or.inr rfl) φ1 hφ1).param hn = -(s2 + capQ false * φ1) by
              simp [RawPt.param]; ring,
            abs_neg, abs_of_nonneg hnn] at hpi_le_abs
        · rwa [show (RawPt.tv true 1 (Or.inl rfl) s2 hs2).param hn -
            (RawPt.tf true 1 (Or.inl rfl) φ1 hφ1).param hn = s2 + capQ true * φ1 by simp [RawPt.param]; ring,
            abs_of_nonneg hnn] at hpi_le_abs
        · rwa [show (RawPt.tv true (-1) (Or.inr rfl) s2 hs2).param hn -
            (RawPt.tf true (-1) (Or.inr rfl) φ1 hφ1).param hn = -(s2 + capQ true * φ1) by
              simp [RawPt.param]; ring,
            abs_neg, abs_of_nonneg hnn] at hpi_le_abs
      · exact (dist_tv_tf_diff_gt_two n h2 h1 heq hφ1.1 hφ1.2).le
    | ts sec2 α2 hα2 =>
      rw [norm_sub_rev]; exact (dist_ts_tf_gt_two sec2 n o1 cs1 hα2.1 hα2.2 hφ1.1 hφ1.2).le
  | tv o1 cs1 h1 s1 hs1 =>
    cases p2 with
    | strand o2 cs2 h2 u2 hu2 => exact (dist_tv_strand_gt_two n o1 o2 h1 h2 hs1.1 hu2.2).le
    | bf o2 cs2 h2 φ2 hφ2 =>
      rw [norm_sub_rev]
      exact (dist_bot_top_gt_two hn (bfPos_z_le_one o2 cs2 hφ2.1 hφ2.2)
        (rawPt_top_z_ge (Or.inr (Or.inl ⟨o1, cs1, h1, s1, hs1, rfl⟩)))).le
    | br o2 s2 hs2 =>
      rw [norm_sub_rev]
      exact (dist_bot_top_gt_two hn (rawPt_bot_z_le_one (Or.inr (Or.inl ⟨o2, s2, hs2, rfl⟩)))
        (rawPt_top_z_ge (Or.inr (Or.inl ⟨o1, cs1, h1, s1, hs1, rfl⟩)))).le
    | bs o2 α2 hα2 =>
      rw [norm_sub_rev]
      exact (dist_bot_top_gt_two hn (rawPt_bot_z_le_one (Or.inr (Or.inr ⟨o2, α2, hα2, rfl⟩)))
        (rawPt_top_z_ge (Or.inr (Or.inl ⟨o1, cs1, h1, s1, hs1, rfl⟩)))).le
    | tf o2 cs2 h2 φ2 hφ2 =>
      by_cases heq : o1 = o2 ∧ cs1 = cs2
      · rcases heq with ⟨rfl, rfl⟩
        apply dist_tv_tf_same_ge_two n o1 h1 hs1.1 hφ2.1 hφ2.2
        have hnn : 0 ≤ s1 + capQ o1 * φ2 := add_nonneg hs1.1 (mul_nonneg (capQ_pos o1).le hφ2.1)
        cases o1 <;> rcases h1 with rfl | rfl
        · rwa [show (RawPt.tf false 1 (Or.inl rfl) φ2 hφ2).param hn -
            (RawPt.tv false 1 (Or.inl rfl) s1 hs1).param hn = -(s1 + capQ false * φ2) by simp [RawPt.param]; ring,
            abs_neg, abs_of_nonneg hnn] at hpi_le_abs
        · rwa [show (RawPt.tf false (-1) (Or.inr rfl) φ2 hφ2).param hn -
            (RawPt.tv false (-1) (Or.inr rfl) s1 hs1).param hn = s1 + capQ false * φ2 by
              simp [RawPt.param]; ring,
            abs_of_nonneg hnn] at hpi_le_abs
        · rwa [show (RawPt.tf true 1 (Or.inl rfl) φ2 hφ2).param hn -
            (RawPt.tv true 1 (Or.inl rfl) s1 hs1).param hn = -(s1 + capQ true * φ2) by simp [RawPt.param]; ring,
            abs_neg, abs_of_nonneg hnn] at hpi_le_abs
        · rwa [show (RawPt.tf true (-1) (Or.inr rfl) φ2 hφ2).param hn -
            (RawPt.tv true (-1) (Or.inr rfl) s1 hs1).param hn = s1 + capQ true * φ2 by
              simp [RawPt.param]; ring,
            abs_of_nonneg hnn] at hpi_le_abs
      · exact (dist_tv_tf_diff_gt_two n h1 h2 heq hφ2.1 hφ2.2).le
    | tv o2 cs2 h2 s2 hs2 =>
      by_cases heq : o1 = o2 ∧ cs1 = cs2
      · rcases heq with ⟨rfl, rfl⟩
        apply dist_tv_same_ge_two n o1 cs1
        cases o1 <;> rcases h1 with rfl | rfl
        · rwa [show (RawPt.tv false 1 (Or.inl rfl) s2 hs2).param hn -
            (RawPt.tv false 1 (Or.inl rfl) s1 hs1).param hn = s2 - s1 by simp [RawPt.param],
            abs_sub_comm] at hpi_le_abs
        · rwa [show (RawPt.tv false (-1) (Or.inr rfl) s2 hs2).param hn -
            (RawPt.tv false (-1) (Or.inr rfl) s1 hs1).param hn = s1 - s2 by
              simp [RawPt.param]] at hpi_le_abs
        · rwa [show (RawPt.tv true 1 (Or.inl rfl) s2 hs2).param hn -
            (RawPt.tv true 1 (Or.inl rfl) s1 hs1).param hn = s2 - s1 by simp [RawPt.param],
            abs_sub_comm] at hpi_le_abs
        · rwa [show (RawPt.tv true (-1) (Or.inr rfl) s2 hs2).param hn -
            (RawPt.tv true (-1) (Or.inr rfl) s1 hs1).param hn = s1 - s2 by
              simp [RawPt.param]] at hpi_le_abs
      · exact (dist_tv_tv_gt_two n h1 h2 heq s1 s2).le
    | ts sec2 α2 hα2 =>
      rw [norm_sub_rev]
      cases sec2 <;> cases o1 <;> rcases h1 with rfl | rfl
      · exact (dist_ts_tv_opp_plane_gt_two false n false (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩) α2 s1).le
      · apply dist_ts_tv_same_legPi_ge_two false n hα2.1 hα2.2 hs1.2
        have hnn : 0 ≤ (tvLen false (-1) - s1) + (capNormUp false / 2) * (Real.pi - α2) :=
          add_nonneg (sub_nonneg.mpr hs1.2) (mul_nonneg (by linarith [capNormUp_pos false]) (sub_nonneg.mpr hα2.2))
        rwa [show (RawPt.ts false α2 hα2).param hn - (RawPt.tv false (-1) (Or.inr rfl) s1 hs1).param hn =
          -((tvLen false (-1) - s1) + (capNormUp false / 2) * (Real.pi - α2)) by
            simp [RawPt.param]; ring,
          abs_neg, abs_of_nonneg hnn] at hpi_le_abs
      · apply dist_ts_tv_same_leg0_ge_two false n hα2.1 hα2.2 hs1.2
        have hnn : 0 ≤ (tvLen true 1 - s1) + (capNormUp false / 2) * α2 :=
          add_nonneg (sub_nonneg.mpr hs1.2) (mul_nonneg (by linarith [capNormUp_pos false]) hα2.1)
        rwa [show (RawPt.ts false α2 hα2).param hn - (RawPt.tv true 1 (Or.inl rfl) s1 hs1).param hn =
          (tvLen true 1 - s1) + (capNormUp false / 2) * α2 by simp [RawPt.param]; ring,
          abs_of_nonneg hnn] at hpi_le_abs
      · exact (dist_ts_tv_opp_plane_gt_two false n true (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩) α2 s1).le
      · apply dist_ts_tv_same_legPi_ge_two true n hα2.1 hα2.2 hs1.2
        have hnn : 0 ≤ (tvLen false 1 - s1) + (capNormUp true / 2) * (Real.pi - α2) :=
          add_nonneg (sub_nonneg.mpr hs1.2) (mul_nonneg (by linarith [capNormUp_pos true]) (sub_nonneg.mpr hα2.2))
        rwa [show (RawPt.ts true α2 hα2).param hn - (RawPt.tv false 1 (Or.inl rfl) s1 hs1).param hn =
          (tvLen false 1 - s1) + (capNormUp true / 2) * (Real.pi - α2) by simp [RawPt.param]; ring,
          abs_of_nonneg hnn] at hpi_le_abs
      · exact (dist_ts_tv_opp_plane_gt_two true n false (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩) α2 s1).le
      · exact (dist_ts_tv_opp_plane_gt_two true n true (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩) α2 s1).le
      · apply dist_ts_tv_same_leg0_ge_two true n hα2.1 hα2.2 hs1.2
        have hnn : 0 ≤ (tvLen true (-1) - s1) + (capNormUp true / 2) * α2 :=
          add_nonneg (sub_nonneg.mpr hs1.2) (mul_nonneg (by linarith [capNormUp_pos true]) hα2.1)
        rwa [show (RawPt.ts true α2 hα2).param hn - (RawPt.tv true (-1) (Or.inr rfl) s1 hs1).param hn =
          -((tvLen true (-1) - s1) + (capNormUp true / 2) * α2) by
            simp [RawPt.param]; ring,
          abs_neg, abs_of_nonneg hnn] at hpi_le_abs
  | ts sec1 α1 hα1 =>
    cases p2 with
    | strand o2 cs2 h2 u2 hu2 => exact (dist_ts_strand_gt_two sec1 n o2 cs2 hα1.1 hα1.2 hu2.2).le
    | bf o2 cs2 h2 φ2 hφ2 =>
      rw [norm_sub_rev]
      exact (dist_bot_top_gt_two hn (bfPos_z_le_one o2 cs2 hφ2.1 hφ2.2)
        (rawPt_top_z_ge (Or.inr (Or.inr ⟨sec1, α1, hα1, rfl⟩)))).le
    | br o2 s2 hs2 =>
      rw [norm_sub_rev]
      exact (dist_bot_top_gt_two hn (rawPt_bot_z_le_one (Or.inr (Or.inl ⟨o2, s2, hs2, rfl⟩)))
        (rawPt_top_z_ge (Or.inr (Or.inr ⟨sec1, α1, hα1, rfl⟩)))).le
    | bs o2 α2 hα2 =>
      rw [norm_sub_rev]
      exact (dist_bot_top_gt_two hn (rawPt_bot_z_le_one (Or.inr (Or.inr ⟨o2, α2, hα2, rfl⟩)))
        (rawPt_top_z_ge (Or.inr (Or.inr ⟨sec1, α1, hα1, rfl⟩)))).le
    | tf o2 cs2 h2 φ2 hφ2 => exact (dist_ts_tf_gt_two sec1 n o2 cs2 hα1.1 hα1.2 hφ2.1 hφ2.2).le
    | tv o2 cs2 h2 s2 hs2 =>
      cases sec1 <;> cases o2 <;> rcases h2 with rfl | rfl
      · exact (dist_ts_tv_opp_plane_gt_two false n false (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩) α1 s2).le
      · apply dist_ts_tv_same_legPi_ge_two false n hα1.1 hα1.2 hs2.2
        have hnn : 0 ≤ (tvLen false (-1) - s2) + (capNormUp false / 2) * (Real.pi - α1) :=
          add_nonneg (sub_nonneg.mpr hs2.2) (mul_nonneg (by linarith [capNormUp_pos false]) (sub_nonneg.mpr hα1.2))
        rwa [show (RawPt.tv false (-1) (Or.inr rfl) s2 hs2).param hn - (RawPt.ts false α1 hα1).param hn =
          (tvLen false (-1) - s2) + (capNormUp false / 2) * (Real.pi - α1) by
            simp [RawPt.param]; ring,
          abs_of_nonneg hnn] at hpi_le_abs
      · apply dist_ts_tv_same_leg0_ge_two false n hα1.1 hα1.2 hs2.2
        have hnn : 0 ≤ (tvLen true 1 - s2) + (capNormUp false / 2) * α1 :=
          add_nonneg (sub_nonneg.mpr hs2.2) (mul_nonneg (by linarith [capNormUp_pos false]) hα1.1)
        rwa [show (RawPt.tv true 1 (Or.inl rfl) s2 hs2).param hn - (RawPt.ts false α1 hα1).param hn =
          -((tvLen true 1 - s2) + (capNormUp false / 2) * α1) by simp [RawPt.param]; ring,
          abs_neg, abs_of_nonneg hnn] at hpi_le_abs
      · exact (dist_ts_tv_opp_plane_gt_two false n true (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩) α1 s2).le
      · apply dist_ts_tv_same_legPi_ge_two true n hα1.1 hα1.2 hs2.2
        have hnn : 0 ≤ (tvLen false 1 - s2) + (capNormUp true / 2) * (Real.pi - α1) :=
          add_nonneg (sub_nonneg.mpr hs2.2) (mul_nonneg (by linarith [capNormUp_pos true]) (sub_nonneg.mpr hα1.2))
        rwa [show (RawPt.tv false 1 (Or.inl rfl) s2 hs2).param hn - (RawPt.ts true α1 hα1).param hn =
          -((tvLen false 1 - s2) + (capNormUp true / 2) * (Real.pi - α1)) by simp [RawPt.param]; ring,
          abs_neg, abs_of_nonneg hnn] at hpi_le_abs
      · exact (dist_ts_tv_opp_plane_gt_two true n false (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩) α1 s2).le
      · exact (dist_ts_tv_opp_plane_gt_two true n true (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩) α1 s2).le
      · apply dist_ts_tv_same_leg0_ge_two true n hα1.1 hα1.2 hs2.2
        have hnn : 0 ≤ (tvLen true (-1) - s2) + (capNormUp true / 2) * α1 :=
          add_nonneg (sub_nonneg.mpr hs2.2) (mul_nonneg (by linarith [capNormUp_pos true]) hα1.1)
        rwa [show (RawPt.tv true (-1) (Or.inr rfl) s2 hs2).param hn - (RawPt.ts true α1 hα1).param hn =
          (tvLen true (-1) - s2) + (capNormUp true / 2) * α1 by
            simp [RawPt.param]; ring,
          abs_of_nonneg hnn] at hpi_le_abs
    | ts sec2 α2 hα2 =>
      cases sec1 <;> cases sec2
      · apply dist_ts_same_ge_two false n hα1.1 hα1.2 hα2.1 hα2.2
        have : |(RawPt.ts false α2 hα2).param hn - (RawPt.ts false α1 hα1).param hn| =
            (capNormUp false / 2) * |α1 - α2| := by
          rw [show (RawPt.ts false α2 hα2).param hn - (RawPt.ts false α1 hα1).param hn =
            (capNormUp false / 2) * (α2 - α1) by simp [RawPt.param]; ring,
            abs_mul, abs_of_pos (by linarith [capNormUp_pos false]), abs_sub_comm]
        linarith
      · exact (dist_ts_ts_gt_two n α1 α2).le
      · rw [norm_sub_rev]; exact (dist_ts_ts_gt_two n α2 α1).le
      · apply dist_ts_same_ge_two true n hα1.1 hα1.2 hα2.1 hα2.2
        have : |(RawPt.ts true α2 hα2).param hn - (RawPt.ts true α1 hα1).param hn| =
            (capNormUp true / 2) * |α1 - α2| := by
          rw [show (RawPt.ts true α2 hα2).param hn - (RawPt.ts true α1 hα1).param hn =
            (capNormUp true / 2) * (α1 - α2) by simp [RawPt.param]; ring,
            abs_mul, abs_of_pos (by linarith [capNormUp_pos true])]
        linarith


noncomputable def rawThickCurve (n : ℕ) (hn : 1 ≤ n) : ThickClosedCurve (rawLoop n hn).len 1 :=
  (rawLoop n hn).closeLoop
    (rawLoop_len_gt_three_pi n hn)
    (rawLoop_closed n hn).1
    (rawLoop_closed n hn).2
    (fun s t hs ht hcd => by
      rcases decodeRaw hn ⟨hs.1, hs.2.le⟩ with ⟨p1, hp1_pos, hp1_par⟩
      rcases decodeRaw hn ⟨ht.1, ht.2.le⟩ with ⟨p2, hp2_pos, hp2_par⟩
      rw [← hp1_pos, ← hp2_pos]
      exact rawPt_far_chord hn p1 p2 (hp1_par ▸ ⟨hs.1, hs.2.le⟩) (hp2_par ▸ ⟨ht.1, ht.2.le⟩)
        (by rwa [hp1_par, hp2_par]))

noncomputable def thickKnotCurve (n : ℕ) (hn : 1 ≤ n) : ThickClosedCurve (rawLoop n hn).len 1 :=
  (rawThickCurve n hn).mapReflectY

end TightKnotC22b
