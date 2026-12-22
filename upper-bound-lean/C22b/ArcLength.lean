module

public import C22b.CurveLoop


@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b


lemma circDist_symm {L : ℝ} (hL : 0 < L) (a b : ℝ) : circDist L a b = circDist L b a := by
  unfold circDist
  set d : ℝ := b - a
  set q : ℤ := ⌊d / L⌋
  set r : ℝ := d - L * (q : ℝ)
  have hr0 : 0 ≤ r := by
    have := (le_div_iff₀ hL).mp (Int.floor_le (d / L)); dsimp only [r, q]; linarith
  have hrL : r < L := by
    have := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (d / L)); dsimp only [r, q]; linarith
  by_cases h0 : r = 0
  · have hd : a - b = L * ((-q : ℤ) : ℝ) := by dsimp only [r, d] at h0 ⊢; push_cast; linarith
    have hfl : ⌊(a - b) / L⌋ = -q := by
      rw [hd, mul_div_cancel_left₀ _ hL.ne', Int.floor_intCast]
    have hrem : (a - b) - L * (⌊(a - b) / L⌋ : ℝ) = 0 := by rw [hfl, hd]; ring
    change min r (L - r) = min ((a - b) - L * (⌊(a - b) / L⌋ : ℝ)) (L - ((a - b) - L * (⌊(a - b) / L⌋ : ℝ)))
    rw [h0, hrem]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm h0)
    have hfl : ⌊(a - b) / L⌋ = -(q + 1) := by
      rw [Int.floor_eq_iff]
      have hab : a - b = -r - L * (q : ℝ) := by dsimp only [r, d]; ring
      rw [hab]
      constructor
      · rw [le_div_iff₀ hL]; push_cast; linarith
      · rw [div_lt_iff₀ hL]; push_cast; linarith
    have hrem : (a - b) - L * (⌊(a - b) / L⌋ : ℝ) = L - r := by
      rw [hfl]; dsimp only [r, d]; push_cast; ring
    change min r (L - r) = min ((a - b) - L * (⌊(a - b) / L⌋ : ℝ)) (L - ((a - b) - L * (⌊(a - b) / L⌋ : ℝ)))
    rw [hrem, sub_sub_cancel, min_comm]

lemma circDist_le_bounds {L a b : ℝ} (hL : 0 < L)
    (ha : a ∈ Set.Icc 0 L) (hb : b ∈ Set.Icc 0 L) :
    circDist L a b ≤ |b - a| ∧ circDist L a b ≤ L - |b - a| := by
  have hordered : ∀ x y : ℝ, x ∈ Set.Icc 0 L → y ∈ Set.Icc 0 L → x ≤ y →
      circDist L x y ≤ y - x ∧ circDist L x y ≤ L - (y - x) := by
    intro x y hx hy hxy
    unfold circDist
    by_cases heq : y - x = L
    · have hfl : ⌊(y - x) / L⌋ = 1 := by rw [heq, div_self hL.ne', Int.floor_one]
      rw [hfl, heq]; simp [hL.le]
    · have hlt : y - x < L := lt_of_le_of_ne (by linarith [hx.1, hy.2]) heq
      have hfl : ⌊(y - x) / L⌋ = 0 := by
        rw [Int.floor_eq_zero_iff]
        exact ⟨div_nonneg (sub_nonneg.mpr hxy) hL.le, (div_lt_one hL).mpr hlt⟩
      rw [hfl]; simp only [Int.cast_zero, mul_zero, sub_zero]
      exact ⟨min_le_left _ _, min_le_right _ _⟩
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hordered a b ha hb hab
  · rw [circDist_symm hL a b, abs_of_nonpos (sub_nonpos.mpr hba), neg_sub]
    exact hordered b a hb ha hba

lemma arcLen_sub_le_vMax (o : Bool) {u1 u2 : ℝ} (h12 : u1 ≤ u2) :
    arcLenFn (strandVel o 1) u2 - arcLenFn (strandVel o 1) u1 ≤ vMaxReal o * (u2 - u1) := by
  have hcont := continuous_norm_strandVel o 1
  have hsub : arcLenFn (strandVel o 1) u2 - arcLenFn (strandVel o 1) u1 =
      ∫ u in u1..u2, ‖strandVel o 1 u‖ := by
    unfold arcLenFn
    have := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable 0 u1) (hcont.intervalIntegrable u1 u2)
    linarith
  rw [hsub]
  have hle := intervalIntegral.integral_mono_on (μ := volume) h12 (hcont.intervalIntegrable u1 u2)
    intervalIntegrable_const (fun u _ => by
      have hs := (strand_curv_speed_rad o (Or.inl rfl) u).2.1
      simpa [vMaxReal] using hs)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  cases o <;> simp only [vMaxReal, Bool.false_eq_true, ↓reduceIte] at hle ⊢ <;> linarith

lemma arcLen_strand_neg_cs (o : Bool) (u : ℝ) :
    arcLenFn (strandVel o (-1)) u = arcLenFn (strandVel o 1) u := by
  unfold arcLenFn
  exact intervalIntegral.integral_congr fun t _ => norm_strandVel_neg_cs o t


inductive RawPt (n : ℕ) where
  | strand (o : Bool) (cs : Int) (hcs : cs = 1 ∨ cs = -1) (u : ℝ) (hu : u ∈ Set.Icc 0 (paramU n))
  | bf (o : Bool) (cs : Int) (hcs : cs = 1 ∨ cs = -1) (φ : ℝ) (hφ : φ ∈ Set.Icc 0 (capΘ o))
  | br (o : Bool) (s : ℝ) (hs : s ∈ Set.Icc 0 z2Off)
  | bs (o : Bool) (α : ℝ) (hα : α ∈ Set.Icc 0 Real.pi)
  | tf (o : Bool) (cs : Int) (hcs : cs = 1 ∨ cs = -1) (φ : ℝ) (hφ : φ ∈ Set.Icc 0 (capΘ o))
  | tv (o : Bool) (cs : Int) (hcs : cs = 1 ∨ cs = -1) (s : ℝ) (hs : s ∈ Set.Icc 0 (tvLen o cs))
  | ts (second : Bool) (α : ℝ) (hα : α ∈ Set.Icc 0 Real.pi)

noncomputable def RawPt.pos {n : ℕ} : RawPt n → R3
  | .strand o cs _ u _ => strandPos o cs u
  | .bf o cs _ φ _ => bfPos o cs φ
  | .br o s _ => brPos o s
  | .bs o α _ => bsPos o α
  | .tf o cs _ φ _ => tfPos n o cs φ
  | .tv o cs _ s _ => tvPos n o cs s
  | .ts second α _ => tsPos second n α

noncomputable def RawPt.param {n : ℕ} (_hn : 1 ≤ n) : RawPt n → ℝ
  | .strand o cs _ u _ =>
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
    match o, decide (cs = 1) with
    | true, true   => arcLenFn (strandVel true 1) u
    | false, false => Lo + Fo + Vo1 + Ts0 + Vi2 + Fi + (Li - arcLenFn (strandVel false 1) u)
    | false, true  => Lo + Fo + Vo1 + Ts0 + Vi2 + Fi + Li + Fi + z2Off + Bi + Fi + arcLenFn (strandVel false 1) u
    | true, false  => Lo + Fo + Vo1 + Ts0 + Vi2 + Fi + Li + Fi + z2Off + Bi + Fi + Li + Fi + Vi1 + Ts1 + Vo2 + Fo +
                        (Lo - arcLenFn (strandVel true 1) u)
  | .tf o cs _ φ _ =>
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
    match o, decide (cs = 1) with
    | true, true   => Lo + (Fo - capQ true * φ)
    | false, false => Lo + Fo + Vo1 + Ts0 + Vi2 + capQ false * φ
    | false, true  => Lo + Fo + Vo1 + Ts0 + Vi2 + Fi + Li + Fi + z2Off + Bi + Fi + Li + (Fi - capQ false * φ)
    | true, false  => Lo + Fo + Vo1 + Ts0 + Vi2 + Fi + Li + Fi + z2Off + Bi + Fi + Li + Fi + Vi1 + Ts1 + Vo2 + capQ true * φ
  | .tv o cs _ s _ =>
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
    match o, decide (cs = 1) with
    | true, true   => Lo + Fo + s
    | false, false => Lo + Fo + Vo1 + Ts0 + (Vi2 - s)
    | false, true  => Lo + Fo + Vo1 + Ts0 + Vi2 + Fi + Li + Fi + z2Off + Bi + Fi + Li + Fi + s
    | true, false  => Lo + Fo + Vo1 + Ts0 + Vi2 + Fi + Li + Fi + z2Off + Bi + Fi + Li + Fi + Vi1 + Ts1 + (Vo2 - s)
  | .ts second α _ =>
    let Lo := arcLenFn (strandVel true 1) (paramU n)
    let Li := arcLenFn (strandVel false 1) (paramU n)
    let Fo := capQ true * capΘ true
    let Fi := capQ false * capΘ false
    let Vo1 := tvLen true 1
    let Vi1 := tvLen false 1
    let Vi2 := tvLen false (-1)
    let Ts0 := (capNormUp false / 2) * Real.pi
    let Ts1 := (capNormUp true / 2) * Real.pi
    let Bi := capD false * Real.pi
    if second then
      Lo + Fo + Vo1 + Ts0 + Vi2 + Fi + Li + Fi + z2Off + Bi + Fi + Li + Fi + Vi1 + (Ts1 - (capNormUp true / 2) * α)
    else
      Lo + Fo + Vo1 + (capNormUp false / 2) * α
  | .bf o cs _ φ _ =>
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
    match o, decide (cs = 1) with
    | false, false => Lo + Fo + Vo1 + Ts0 + Vi2 + Fi + Li + (Fi - capQ false * φ)
    | false, true  => Lo + Fo + Vo1 + Ts0 + Vi2 + Fi + Li + Fi + z2Off + Bi + capQ false * φ
    | true, false  => Lo + Fo + Vo1 + Ts0 + Vi2 + Fi + Li + Fi + z2Off + Bi + Fi + Li + Fi + Vi1 + Ts1 + Vo2 + Fo + Lo + (Fo - capQ true * φ)
    | true, true   => Lo + Fo + Vo1 + Ts0 + Vi2 + Fi + Li + Fi + z2Off + Bi + Fi + Li + Fi + Vi1 + Ts1 + Vo2 + Fo + Lo + Fo + z2Off + Bo + capQ true * φ
  | .br o s _ =>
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
    if o then
      Lo + Fo + Vo1 + Ts0 + Vi2 + Fi + Li + Fi + z2Off + Bi + Fi + Li + Fi + Vi1 + Ts1 + Vo2 + Fo + Lo + Fo + s
    else
      Lo + Fo + Vo1 + Ts0 + Vi2 + Fi + Li + Fi + s
  | .bs o α _ =>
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
    if o then
      Lo + Fo + Vo1 + Ts0 + Vi2 + Fi + Li + Fi + z2Off + Bi + Fi + Li + Fi + Vi1 + Ts1 + Vo2 + Fo + Lo + Fo + z2Off + capD true * α
    else
      Lo + Fo + Vo1 + Ts0 + Vi2 + Fi + Li + Fi + z2Off + capD false * α

private lemma append_split (P Q : ArcPiece) (hp hv) {s : ℝ}
    (hs : s ∈ Set.Icc 0 (P.append Q hp hv).len) :
    (s ∈ Set.Icc 0 P.len ∧ (P.append Q hp hv).pos s = P.pos s) ∨
    (∃ t ∈ Set.Icc 0 Q.len, s = P.len + t ∧ (P.append Q hp hv).pos s = Q.pos t) := by
  have hs2 : s ≤ P.len + Q.len := hs.2
  by_cases hle : s ≤ P.len
  · exact Or.inl ⟨⟨hs.1, hle⟩, ite_eq_left_iff.mpr fun h => absurd hle h⟩
  · push Not at hle
    exact Or.inr ⟨s - P.len, ⟨by linarith, by linarith⟩, by ring,
      ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hle)⟩

lemma decodeRaw {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ Set.Icc 0 (rawLoop n hn).len) :
    ∃ p : RawPt n, p.pos = (rawLoop n hn).pos s ∧ p.param hn = s := by
  have hstrand_dec : ∀ (o : Bool) (cs : Int) (hcs : cs = 1 ∨ cs = -1) (t : ℝ),
      t ∈ Set.Icc 0 (pieceStrand n hn o cs hcs).len →
      ∃ u ∈ Set.Icc 0 (paramU n), (pieceStrand n hn o cs hcs).pos t = strandPos o cs u ∧
        arcLenFn (strandVel o 1) u = t := by
    intro o cs hcs t ht
    have hv_c : Continuous (strandVel o cs) :=
      continuous_iff_continuousAt.mpr fun u => (hasDerivAt_strandVel o cs u).continuousAt
    have hsp := arcLenInv_spec (paramU_pos hn) hv_c (fun u => (strand_curv_speed_rad o hcs u).1) ht
    refine ⟨_, hsp.1, rfl, ?_⟩
    rcases hcs with rfl | rfl
    · exact hsp.2
    · rw [← arcLen_strand_neg_cs]; exact hsp.2
  have hQ_pos := capQ_pos
  have hD_pos := capD_pos
  have hN0_pos : 0 < capNormUp false / 2 := by linarith [capNormUp_pos false]
  have hN1_pos : 0 < capNormUp true / 2 := by linarith [capNormUp_pos true]
  unfold rawLoop at hs ⊢
  rcases append_split _ _ _ _ hs with ⟨hAB, hposAB⟩ | ⟨sCD, hsCD, rfl, hposCD⟩
  · rw [hposAB]
    rcases append_split _ _ _ _ hAB with ⟨hA, hposA⟩ | ⟨sB, hsB, rfl, hposB⟩
    · rw [hposA]; unfold quadA at hA ⊢
      rcases append_split _ _ _ _ hA with ⟨h03, hp03⟩ | ⟨t4, ht4, rfl, hp4⟩
      · rw [hp03]
        rcases append_split _ _ _ _ h03 with ⟨h02, hp02⟩ | ⟨t3, ht3, rfl, hp3⟩
        · rw [hp02]
          rcases append_split _ _ _ _ h02 with ⟨h01, hp01⟩ | ⟨t2, ht2, rfl, hp2⟩
          · rw [hp01]
            rcases append_split _ _ _ _ h01 with ⟨h0, hp0⟩ | ⟨t1, ht1, rfl, hp1⟩
            · rcases hstrand_dec true 1 (Or.inl rfl) s h0 with ⟨u, hu, hpu, htu⟩
              exact ⟨.strand true 1 (Or.inl rfl) u hu, by rw [hp0, hpu]; rfl, by simp [RawPt.param, htu]⟩
            · refine ⟨.tf true 1 (Or.inl rfl) (capΘ true - t1 / capQ true)
                ⟨by rw [sub_nonneg, div_le_iff₀ (hQ_pos true)]; simp only [ArcPiece.reverse, pieceTF, ArcPiece.ofConstSpeed] at ht1; linarith [ht1.2],
                 by linarith [div_nonneg ht1.1 (hQ_pos true).le]⟩, ?_, ?_⟩
              · rw [hp1]; simp only [RawPt.pos, ArcPiece.reverse, pieceTF, ArcPiece.ofConstSpeed, sub_div,
                  mul_div_cancel_left₀ _ (hQ_pos true).ne']
              · simp only [RawPt.param, decide_true, pieceStrand, ArcPiece.ofSmooth]
                field_simp [(hQ_pos true).ne']; ring
          · refine ⟨.tv true 1 (Or.inl rfl) t2 (by simpa [pieceTV, ArcPiece.ofConstSpeed] using ht2),
              by rw [hp2]; simp only [RawPt.pos, pieceTV, ArcPiece.ofConstSpeed, div_one], ?_⟩
            simp [RawPt.param, ArcPiece.append, ArcPiece.reverse, pieceStrand, ArcPiece.ofSmooth,
              pieceTF, ArcPiece.ofConstSpeed]
        · refine ⟨.ts false (t3 / (capNormUp false / 2))
            ⟨div_nonneg ht3.1 hN0_pos.le, (div_le_iff₀ hN0_pos).mpr (by simpa [pieceTS, ArcPiece.ofConstSpeed, mul_comm] using ht3.2)⟩,
            by rw [hp3]; rfl, ?_⟩
          simp only [RawPt.param, Bool.false_eq_true, ↓reduceIte, ArcPiece.append, ArcPiece.reverse,
            pieceStrand, ArcPiece.ofSmooth, pieceTF, pieceTV, ArcPiece.ofConstSpeed, one_mul]
          field_simp [(capNormUp_pos false).ne']
      · refine ⟨.tv false (-1) (Or.inr rfl) (tvLen false (-1) - t4)
          ⟨by simp [ArcPiece.reverse, pieceTV, ArcPiece.ofConstSpeed] at ht4; linarith [ht4.2],
           by linarith [ht4.1]⟩,
          by rw [hp4]; simp only [RawPt.pos, ArcPiece.reverse, pieceTV, ArcPiece.ofConstSpeed, one_mul, div_one], ?_⟩
        simp [RawPt.param, ArcPiece.append, ArcPiece.reverse, pieceStrand, ArcPiece.ofSmooth,
          pieceTF, pieceTV, pieceTS, ArcPiece.ofConstSpeed]
    · rw [hposB]; unfold quadB at hsB ⊢
      rcases append_split _ _ _ _ hsB with ⟨h58, hp58⟩ | ⟨t9, ht9, rfl, hp9⟩
      · rw [hp58]
        rcases append_split _ _ _ _ h58 with ⟨h57b, hp57b⟩ | ⟨t8, ht8, rfl, hp8⟩
        · rw [hp57b]
          rcases append_split _ _ _ _ h57b with ⟨h57, hp57⟩ | ⟨t7b, ht7b, rfl, hp7b⟩
          · rw [hp57]
            rcases append_split _ _ _ _ h57 with ⟨h56, hp56⟩ | ⟨t7, ht7, rfl, hp7⟩
            · rw [hp56]
              rcases append_split _ _ _ _ h56 with ⟨h5, hp5⟩ | ⟨t6, ht6, rfl, hp6⟩
              · refine ⟨.tf false (-1) (Or.inr rfl) (sB / capQ false)
                  ⟨div_nonneg h5.1 (hQ_pos false).le, (div_le_iff₀ (hQ_pos false)).mpr (by simpa [pieceTF, ArcPiece.ofConstSpeed, mul_comm] using h5.2)⟩,
                  by rw [hp5]; rfl, ?_⟩
                simp only [RawPt.param, quadA, ArcPiece.append, ArcPiece.reverse, pieceStrand,
                  ArcPiece.ofSmooth, pieceTF, pieceTV, pieceTS, ArcPiece.ofConstSpeed,
                  show decide ((-1 : Int) = 1) = false by decide, one_mul]
                field_simp [(hQ_pos false).ne']
              · have ht6' : (pieceStrand n hn false (-1) (Or.inr rfl)).len - t6 ∈
                    Set.Icc 0 (pieceStrand n hn false (-1) (Or.inr rfl)).len := by
                  simp only [ArcPiece.reverse] at ht6
                  exact ⟨by linarith [ht6.2], by linarith [ht6.1]⟩
                rcases hstrand_dec false (-1) (Or.inr rfl) _ ht6' with ⟨u, hu, hpu, htu⟩
                refine ⟨.strand false (-1) (Or.inr rfl) u hu, by rw [hp6]; exact hpu.symm, ?_⟩
                simp only [RawPt.param, quadA, ArcPiece.append, ArcPiece.reverse, pieceStrand,
                  ArcPiece.ofSmooth, pieceTF, pieceTV, pieceTS, ArcPiece.ofConstSpeed,
                  show decide ((-1 : Int) = 1) = false by decide, one_mul]
                rw [htu]
                simp only [pieceStrand, ArcPiece.ofSmooth, arcLen_strand_neg_cs]; ring
            · refine ⟨.bf false (-1) (Or.inr rfl) (capΘ false - t7 / capQ false)
                ⟨by rw [sub_nonneg, div_le_iff₀ (hQ_pos false)]; simp only [ArcPiece.reverse, pieceBF, ArcPiece.ofConstSpeed] at ht7; linarith [ht7.2],
                 by linarith [div_nonneg ht7.1 (hQ_pos false).le]⟩,
                by rw [hp7]; simp only [RawPt.pos, ArcPiece.reverse, pieceBF, ArcPiece.ofConstSpeed, sub_div,
                  mul_div_cancel_left₀ _ (hQ_pos false).ne'], ?_⟩
              simp only [RawPt.param, quadA, ArcPiece.append, ArcPiece.reverse, pieceStrand,
                ArcPiece.ofSmooth, pieceTF, pieceTV, pieceTS, ArcPiece.ofConstSpeed,
                show decide ((-1 : Int) = 1) = false by decide, one_mul, arcLen_strand_neg_cs]
              field_simp [(hQ_pos false).ne']; ring
          · refine ⟨.br false t7b (by simpa [pieceBR, ArcPiece.ofConstSpeed] using ht7b),
              by rw [hp7b]; simp only [RawPt.pos, pieceBR, ArcPiece.ofConstSpeed, div_one], ?_⟩
            simp only [RawPt.param, quadA, ArcPiece.append, ArcPiece.reverse, pieceStrand,
              ArcPiece.ofSmooth, pieceTF, pieceTV, pieceTS, pieceBF, ArcPiece.ofConstSpeed,
              Bool.false_eq_true, ↓reduceIte, one_mul, arcLen_strand_neg_cs]; ring
        · refine ⟨.bs false (t8 / capD false)
            ⟨div_nonneg ht8.1 (hD_pos false).le, (div_le_iff₀ (hD_pos false)).mpr (by simpa [pieceBS, ArcPiece.ofConstSpeed, mul_comm] using ht8.2)⟩,
            by rw [hp8]; rfl, ?_⟩
          simp only [RawPt.param, quadA, ArcPiece.append, ArcPiece.reverse, pieceStrand,
            ArcPiece.ofSmooth, pieceTF, pieceTV, pieceTS, pieceBF, pieceBR, ArcPiece.ofConstSpeed,
            Bool.false_eq_true, ↓reduceIte, one_mul, arcLen_strand_neg_cs]
          field_simp [(hD_pos false).ne']; ring
      · refine ⟨.bf false 1 (Or.inl rfl) (t9 / capQ false)
          ⟨div_nonneg ht9.1 (hQ_pos false).le, (div_le_iff₀ (hQ_pos false)).mpr (by simpa [pieceBF, ArcPiece.ofConstSpeed, mul_comm] using ht9.2)⟩,
          by rw [hp9]; rfl, ?_⟩
        simp only [RawPt.param, quadA, ArcPiece.append, ArcPiece.reverse, pieceStrand,
          ArcPiece.ofSmooth, pieceTF, pieceTV, pieceTS, pieceBF, pieceBR, pieceBS, ArcPiece.ofConstSpeed,
          decide_true, one_mul, arcLen_strand_neg_cs]
        field_simp [(hQ_pos false).ne']; ring
  · rw [hposCD]
    rcases append_split _ _ _ _ hsCD with ⟨hC, hposC⟩ | ⟨sD, hsD, rfl, hposD⟩
    · rw [hposC]; unfold quadC at hC ⊢
      rcases append_split _ _ _ _ hC with ⟨h03, hp03⟩ | ⟨t14, ht14, rfl, hp14⟩
      · rw [hp03]
        rcases append_split _ _ _ _ h03 with ⟨h02, hp02⟩ | ⟨t13, ht13, rfl, hp13⟩
        · rw [hp02]
          rcases append_split _ _ _ _ h02 with ⟨h01, hp01⟩ | ⟨t12, ht12, rfl, hp12⟩
          · rw [hp01]
            rcases append_split _ _ _ _ h01 with ⟨h10, hp10⟩ | ⟨t11, ht11, rfl, hp11⟩
            · rcases hstrand_dec false 1 (Or.inl rfl) sCD h10 with ⟨u, hu, hpu, htu⟩
              refine ⟨.strand false 1 (Or.inl rfl) u hu, by rw [hp10, hpu]; rfl, ?_⟩
              simp only [RawPt.param, quadA, quadB, ArcPiece.append, ArcPiece.reverse, pieceStrand,
                ArcPiece.ofSmooth, pieceTF, pieceTV, pieceTS, pieceBF, pieceBR, pieceBS, ArcPiece.ofConstSpeed,
                decide_true, one_mul, arcLen_strand_neg_cs, htu]; ring
            · refine ⟨.tf false 1 (Or.inl rfl) (capΘ false - t11 / capQ false)
                ⟨by rw [sub_nonneg, div_le_iff₀ (hQ_pos false)]; simp only [ArcPiece.reverse, pieceTF, ArcPiece.ofConstSpeed] at ht11; linarith [ht11.2],
                 by linarith [div_nonneg ht11.1 (hQ_pos false).le]⟩,
                by rw [hp11]; simp only [RawPt.pos, ArcPiece.reverse, pieceTF, ArcPiece.ofConstSpeed, sub_div,
                  mul_div_cancel_left₀ _ (hQ_pos false).ne'], ?_⟩
              simp only [RawPt.param, quadA, quadB, ArcPiece.append, ArcPiece.reverse, pieceStrand,
                ArcPiece.ofSmooth, pieceTF, pieceTV, pieceTS, pieceBF, pieceBR, pieceBS, ArcPiece.ofConstSpeed,
                decide_true, one_mul, arcLen_strand_neg_cs]
              field_simp [(hQ_pos false).ne']; ring
          · refine ⟨.tv false 1 (Or.inl rfl) t12 (by simpa [pieceTV, ArcPiece.ofConstSpeed] using ht12),
              by rw [hp12]; simp only [RawPt.pos, pieceTV, ArcPiece.ofConstSpeed, div_one], ?_⟩
            simp only [RawPt.param, quadA, quadB, ArcPiece.append, ArcPiece.reverse, pieceStrand,
              ArcPiece.ofSmooth, pieceTF, pieceTV, pieceTS, pieceBF, pieceBR, pieceBS, ArcPiece.ofConstSpeed,
              decide_true, one_mul, arcLen_strand_neg_cs]; ring
        · refine ⟨.ts true (Real.pi - t13 / (capNormUp true / 2))
            ⟨by rw [sub_nonneg, div_le_iff₀ hN1_pos]; simpa [ArcPiece.reverse, pieceTS, ArcPiece.ofConstSpeed, mul_comm] using ht13.2,
             by linarith [div_nonneg ht13.1 hN1_pos.le]⟩,
            by rw [hp13]; simp only [RawPt.pos, ArcPiece.reverse, pieceTS, ArcPiece.ofConstSpeed, sub_div,
              mul_div_cancel_left₀ _ hN1_pos.ne'], ?_⟩
          simp only [RawPt.param, quadA, quadB, ArcPiece.append, ArcPiece.reverse, pieceStrand,
            ArcPiece.ofSmooth, pieceTF, pieceTV, pieceTS, pieceBF, pieceBR, pieceBS, ArcPiece.ofConstSpeed,
            ↓reduceIte, one_mul, arcLen_strand_neg_cs]
          field_simp [(capNormUp_pos true).ne']; ring
      · refine ⟨.tv true (-1) (Or.inr rfl) (tvLen true (-1) - t14)
          ⟨by simp [ArcPiece.reverse, pieceTV, ArcPiece.ofConstSpeed] at ht14; linarith [ht14.2],
           by linarith [ht14.1]⟩,
          by rw [hp14]; simp only [RawPt.pos, ArcPiece.reverse, pieceTV, ArcPiece.ofConstSpeed, one_mul, div_one], ?_⟩
        simp only [RawPt.param, quadA, quadB, ArcPiece.append, ArcPiece.reverse, pieceStrand,
          ArcPiece.ofSmooth, pieceTF, pieceTV, pieceTS, pieceBF, pieceBR, pieceBS, ArcPiece.ofConstSpeed,
          show decide ((-1 : Int) = 1) = false by decide, one_mul, arcLen_strand_neg_cs]; ring
    · rw [hposD]; unfold quadD at hsD ⊢
      rcases append_split _ _ _ _ hsD with ⟨h58, hp58⟩ | ⟨t19, ht19, rfl, hp19⟩
      · rw [hp58]
        rcases append_split _ _ _ _ h58 with ⟨h57b, hp57b⟩ | ⟨t18, ht18, rfl, hp18⟩
        · rw [hp57b]
          rcases append_split _ _ _ _ h57b with ⟨h57, hp57⟩ | ⟨t17b, ht17b, rfl, hp17b⟩
          · rw [hp57]
            rcases append_split _ _ _ _ h57 with ⟨h56, hp56⟩ | ⟨t17, ht17, rfl, hp17⟩
            · rw [hp56]
              rcases append_split _ _ _ _ h56 with ⟨h15, hp15⟩ | ⟨t16, ht16, rfl, hp16⟩
              · refine ⟨.tf true (-1) (Or.inr rfl) (sD / capQ true)
                  ⟨div_nonneg h15.1 (hQ_pos true).le, (div_le_iff₀ (hQ_pos true)).mpr (by simpa [pieceTF, ArcPiece.ofConstSpeed, mul_comm] using h15.2)⟩,
                  by rw [hp15]; rfl, ?_⟩
                simp only [RawPt.param, quadA, quadB, quadC, ArcPiece.append, ArcPiece.reverse,
                  pieceStrand, ArcPiece.ofSmooth, pieceTF, pieceTV, pieceTS, pieceBF, pieceBR, pieceBS,
                  ArcPiece.ofConstSpeed, show decide ((-1 : Int) = 1) = false by decide, one_mul, arcLen_strand_neg_cs]
                field_simp [(hQ_pos true).ne']; ring
              · have ht16' : (pieceStrand n hn true (-1) (Or.inr rfl)).len - t16 ∈
                    Set.Icc 0 (pieceStrand n hn true (-1) (Or.inr rfl)).len := by
                  simp only [ArcPiece.reverse] at ht16
                  exact ⟨by linarith [ht16.2], by linarith [ht16.1]⟩
                rcases hstrand_dec true (-1) (Or.inr rfl) _ ht16' with ⟨u, hu, hpu, htu⟩
                refine ⟨.strand true (-1) (Or.inr rfl) u hu, by rw [hp16]; exact hpu.symm, ?_⟩
                simp only [RawPt.param, quadA, quadB, quadC, ArcPiece.append, ArcPiece.reverse,
                  pieceStrand, ArcPiece.ofSmooth, pieceTF, pieceTV, pieceTS, pieceBF, pieceBR, pieceBS,
                  ArcPiece.ofConstSpeed, show decide ((-1 : Int) = 1) = false by decide, one_mul, arcLen_strand_neg_cs]
                rw [htu]
                simp only [pieceStrand, ArcPiece.ofSmooth, arcLen_strand_neg_cs]; ring
            · refine ⟨.bf true (-1) (Or.inr rfl) (capΘ true - t17 / capQ true)
                ⟨by rw [sub_nonneg, div_le_iff₀ (hQ_pos true)]; simp only [ArcPiece.reverse, pieceBF, ArcPiece.ofConstSpeed] at ht17; linarith [ht17.2],
                 by linarith [div_nonneg ht17.1 (hQ_pos true).le]⟩,
                by rw [hp17]; simp only [RawPt.pos, ArcPiece.reverse, pieceBF, ArcPiece.ofConstSpeed, sub_div,
                  mul_div_cancel_left₀ _ (hQ_pos true).ne'], ?_⟩
              simp only [RawPt.param, quadA, quadB, quadC, ArcPiece.append, ArcPiece.reverse,
                pieceStrand, ArcPiece.ofSmooth, pieceTF, pieceTV, pieceTS, pieceBF, pieceBR, pieceBS,
                ArcPiece.ofConstSpeed, show decide ((-1 : Int) = 1) = false by decide, one_mul, arcLen_strand_neg_cs]
              field_simp [(hQ_pos true).ne']; ring
          · refine ⟨.br true t17b (by simpa [pieceBR, ArcPiece.ofConstSpeed] using ht17b),
              by rw [hp17b]; simp only [RawPt.pos, pieceBR, ArcPiece.ofConstSpeed, div_one], ?_⟩
            simp only [RawPt.param, quadA, quadB, quadC, ArcPiece.append, ArcPiece.reverse,
              pieceStrand, ArcPiece.ofSmooth, pieceTF, pieceTV, pieceTS, pieceBF, pieceBR, pieceBS,
              ArcPiece.ofConstSpeed, ↓reduceIte, one_mul, arcLen_strand_neg_cs]; ring
        · refine ⟨.bs true (t18 / capD true)
            ⟨div_nonneg ht18.1 (hD_pos true).le, (div_le_iff₀ (hD_pos true)).mpr (by simpa [pieceBS, ArcPiece.ofConstSpeed, mul_comm] using ht18.2)⟩,
            by rw [hp18]; rfl, ?_⟩
          simp only [RawPt.param, quadA, quadB, quadC, ArcPiece.append, ArcPiece.reverse,
            pieceStrand, ArcPiece.ofSmooth, pieceTF, pieceTV, pieceTS, pieceBF, pieceBR, pieceBS,
            ArcPiece.ofConstSpeed, ↓reduceIte, one_mul, arcLen_strand_neg_cs]
          field_simp [(hD_pos true).ne']; ring
      · refine ⟨.bf true 1 (Or.inl rfl) (t19 / capQ true)
          ⟨div_nonneg ht19.1 (hQ_pos true).le, (div_le_iff₀ (hQ_pos true)).mpr (by simpa [pieceBF, ArcPiece.ofConstSpeed, mul_comm] using ht19.2)⟩,
          by rw [hp19]; rfl, ?_⟩
        simp only [RawPt.param, quadA, quadB, quadC, ArcPiece.append, ArcPiece.reverse,
          pieceStrand, ArcPiece.ofSmooth, pieceTF, pieceTV, pieceTS, pieceBF, pieceBR, pieceBS,
          ArcPiece.ofConstSpeed, decide_true, one_mul, arcLen_strand_neg_cs]
        field_simp [(hQ_pos true).ne']; ring

end TightKnotC22b
