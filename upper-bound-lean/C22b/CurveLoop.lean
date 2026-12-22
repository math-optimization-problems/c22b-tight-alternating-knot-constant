module

public import C22b.CurveDef


@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b


lemma pieceStrand_pos_zero (n : ℕ) (hn : 1 ≤ n) (o : Bool) {cs : Int} (hcs : cs = 1 ∨ cs = -1) :
    (pieceStrand n hn o cs hcs).pos 0 = strandPos o cs 0 := by
  unfold pieceStrand ArcPiece.ofSmooth
  dsimp only
  have hv_c : Continuous (strandVel o cs) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_strandVel o cs u).continuousAt
  have h0 : arcLenFn (strandVel o cs) 0 = 0 := by simp [arcLenFn]
  have hinv := arcLenInv_left (paramU_pos hn) hv_c (fun u => (strand_curv_speed_rad o hcs u).1)
    ⟨le_rfl, (paramU_pos hn).le⟩
  rw [h0] at hinv; rw [hinv]

lemma pieceStrand_pos_len (n : ℕ) (hn : 1 ≤ n) (o : Bool) {cs : Int} (hcs : cs = 1 ∨ cs = -1) :
    (pieceStrand n hn o cs hcs).pos (pieceStrand n hn o cs hcs).len = strandPos o cs (paramU n) := by
  unfold pieceStrand ArcPiece.ofSmooth
  dsimp only
  have hv_c : Continuous (strandVel o cs) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_strandVel o cs u).continuousAt
  have hinv := arcLenInv_left (paramU_pos hn) hv_c (fun u => (strand_curv_speed_rad o hcs u).1)
    ⟨(paramU_pos hn).le, le_rfl⟩
  rw [hinv]

lemma pieceStrand_vel_zero (n : ℕ) (hn : 1 ≤ n) (o : Bool) {cs : Int} (hcs : cs = 1 ∨ cs = -1) :
    (pieceStrand n hn o cs hcs).vel 0 = bfUnitVel o cs (capΘ o) := by
  unfold pieceStrand ArcPiece.ofSmooth
  dsimp only
  have hv_c : Continuous (strandVel o cs) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_strandVel o cs u).continuousAt
  have h0 : arcLenFn (strandVel o cs) 0 = 0 := by simp [arcLenFn]
  have hinv := arcLenInv_left (paramU_pos hn) hv_c (fun u => (strand_curv_speed_rad o hcs u).1)
    ⟨le_rfl, (paramU_pos hn).le⟩
  rw [h0] at hinv; rw [hinv]; exact strandUnitVel_zero o hcs

lemma pieceStrand_vel_len (n : ℕ) (hn : 1 ≤ n) (o : Bool) {cs : Int} (hcs : cs = 1 ∨ cs = -1) :
    (pieceStrand n hn o cs hcs).vel (pieceStrand n hn o cs hcs).len = bfUnitVel o cs (capΘ o) := by
  unfold pieceStrand ArcPiece.ofSmooth
  dsimp only
  have hv_c : Continuous (strandVel o cs) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_strandVel o cs u).continuousAt
  have hinv := arcLenInv_left (paramU_pos hn) hv_c (fun u => (strand_curv_speed_rad o hcs u).1)
    ⟨(paramU_pos hn).le, le_rfl⟩
  rw [hinv, strandVel_paramU]; exact strandUnitVel_zero o hcs

private lemma pieceBF_ends (o : Bool) {cs : Int} (hcs : cs = 1 ∨ cs = -1) :
    (pieceBF o cs hcs).pos 0 = bfPos o cs 0 ∧
    (pieceBF o cs hcs).pos (pieceBF o cs hcs).len = strandPos o cs 0 ∧
    (pieceBF o cs hcs).vel 0 = bfUnitVel true 1 0 ∧
    (pieceBF o cs hcs).vel (pieceBF o cs hcs).len = bfUnitVel o cs (capΘ o) := by
  have hq : capQ o ≠ 0 := (capQ_pos o).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [pieceBF, ArcPiece.ofConstSpeed]
  · simp [pieceBF, ArcPiece.ofConstSpeed, mul_div_cancel_left₀ _ hq, bfPos_theta o cs hcs]
  · simp [pieceBF, ArcPiece.ofConstSpeed, bfUnitVel_zero_eq]
  · simp [pieceBF, ArcPiece.ofConstSpeed, mul_div_cancel_left₀ _ hq]

private lemma pieceBR_ends (o : Bool) :
    (pieceBR o).pos 0 = bfPos o (-1) 0 ∧
    (pieceBR o).pos (pieceBR o).len = brPos o z2Off ∧
    (pieceBR o).vel 0 = -bfUnitVel true 1 0 ∧
    (pieceBR o).vel (pieceBR o).len = -bfUnitVel true 1 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [pieceBR, ArcPiece.ofConstSpeed, brPos_zero]
  · simp [pieceBR, ArcPiece.ofConstSpeed]
  · simp [pieceBR, ArcPiece.ofConstSpeed]
  · simp [pieceBR, ArcPiece.ofConstSpeed]

private lemma pieceTF_ends (n : ℕ) (o : Bool) {cs : Int} (hcs : cs = 1 ∨ cs = -1) :
    (pieceTF n o cs hcs).pos 0 = tfPos n o cs 0 ∧
    (pieceTF n o cs hcs).pos (pieceTF n o cs hcs).len = strandPos o cs (paramU n) ∧
    (pieceTF n o cs hcs).vel 0 = -bfUnitVel true 1 0 ∧
    (pieceTF n o cs hcs).vel (pieceTF n o cs hcs).len = -bfUnitVel o cs (capΘ o) := by
  have hq : capQ o ≠ 0 := (capQ_pos o).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [pieceTF, ArcPiece.ofConstSpeed]
  · simp [pieceTF, ArcPiece.ofConstSpeed, mul_div_cancel_left₀ _ hq, tfPos_theta n o cs hcs]
  · simp [pieceTF, ArcPiece.ofConstSpeed, bfUnitVel_zero_eq]
  · simp [pieceTF, ArcPiece.ofConstSpeed, mul_div_cancel_left₀ _ hq]

private lemma pieceTV_ends (n : ℕ) (o : Bool) {cs : Int} (hcs : cs = 1 ∨ cs = -1) :
    (pieceTV n o cs).pos 0 = tfPos n o cs 0 ∧
    (pieceTV n o cs).pos (pieceTV n o cs).len = tvPos n o cs (tvLen o cs) ∧
    (pieceTV n o cs).vel 0 = bfUnitVel true 1 0 ∧
    (pieceTV n o cs).vel (pieceTV n o cs).len = bfUnitVel true 1 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [pieceTV, ArcPiece.ofConstSpeed, tvPos_zero n o cs hcs]
  · simp [pieceTV, ArcPiece.ofConstSpeed]
  · simp [pieceTV, ArcPiece.ofConstSpeed]
  · simp [pieceTV, ArcPiece.ofConstSpeed]

private lemma pieceBS_ends (o : Bool) :
    (pieceBS o).pos 0 = brPos o z2Off ∧
    (pieceBS o).pos (pieceBS o).len = bfPos o 1 0 ∧
    (pieceBS o).vel 0 = -bfUnitVel true 1 0 ∧
    (pieceBS o).vel (pieceBS o).len = bfUnitVel true 1 0 := by
  have hd : capD o ≠ 0 := (capD_pos o).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [pieceBS, ArcPiece.ofConstSpeed, bsPos_zero]
  · simp [pieceBS, ArcPiece.ofConstSpeed, mul_div_cancel_left₀ _ hd, bsPos_pi]
  · simp [pieceBS, ArcPiece.ofConstSpeed, bsUnitVel_zero]
  · simp [pieceBS, ArcPiece.ofConstSpeed, mul_div_cancel_left₀ _ hd, bsUnitVel_pi]

private lemma pieceTS_ends (second : Bool) (n : ℕ) :
    (pieceTS second n).pos 0 =
      tvPos n true (if second then -1 else 1) (tvLen true (if second then -1 else 1)) ∧
    (pieceTS second n).pos (pieceTS second n).len =
      tvPos n false (if second then 1 else -1) (tvLen false (if second then 1 else -1)) ∧
    (pieceTS second n).vel 0 = bfUnitVel true 1 0 ∧
    (pieceTS second n).vel (pieceTS second n).len = -bfUnitVel true 1 0 := by
  have hn : capNormUp second / 2 ≠ 0 := by linarith [capNormUp_pos second]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [pieceTS, ArcPiece.ofConstSpeed, tsPos_zero]
  · simp [pieceTS, ArcPiece.ofConstSpeed, mul_div_cancel_left₀ _ hn, tsPos_pi]
  · simp [pieceTS, ArcPiece.ofConstSpeed, tsUnitVel_zero]
  · simp [pieceTS, ArcPiece.ofConstSpeed, mul_div_cancel_left₀ _ hn, tsUnitVel_pi]

private lemma append_ends (P Q : ArcPiece) (hp : P.pos P.len = Q.pos 0) (hv : P.vel P.len = Q.vel 0) :
    (P.append Q hp hv).pos 0 = P.pos 0 ∧
    (P.append Q hp hv).pos (P.append Q hp hv).len = Q.pos Q.len ∧
    (P.append Q hp hv).vel 0 = P.vel 0 ∧
    (P.append Q hp hv).vel (P.append Q hp hv).len = Q.vel Q.len := by
  have hq : 0 < Q.len := Q.hlen
  refine ⟨by simp [ArcPiece.append, P.hlen.le], ?_, by simp [ArcPiece.append, P.hlen.le], ?_⟩
  · simp [ArcPiece.append, show ¬(P.len + Q.len ≤ P.len) by linarith]
  · simp [ArcPiece.append, show ¬(P.len + Q.len ≤ P.len) by linarith]

private lemma reverse_ends (P : ArcPiece) :
    P.reverse.pos 0 = P.pos P.len ∧
    P.reverse.pos P.reverse.len = P.pos 0 ∧
    P.reverse.vel 0 = -P.vel P.len ∧
    P.reverse.vel P.reverse.len = -P.vel 0 := by
  simp [ArcPiece.reverse]


noncomputable def quadA (n : ℕ) (hn : 1 ≤ n) : ArcPiece :=
  let p0 := pieceStrand n hn true 1 (Or.inl rfl)
  let p1 := (pieceTF n true 1 (Or.inl rfl)).reverse
  let p2 := pieceTV n true 1
  let p3 := pieceTS false n
  let p4 := (pieceTV n false (-1)).reverse
  let q01 := p0.append p1
    (by rw [pieceStrand_pos_len, (reverse_ends _).1, (pieceTF_ends n true (Or.inl rfl)).2.1])
    (by rw [pieceStrand_vel_len, (reverse_ends _).2.2.1, (pieceTF_ends n true (Or.inl rfl)).2.2.2, neg_neg])
  let q02 := q01.append p2
    (by rw [(append_ends _ _ _ _).2.1, (reverse_ends _).2.1, (pieceTF_ends n true (Or.inl rfl)).1, (pieceTV_ends n true (Or.inl rfl)).1])
    (by rw [(append_ends _ _ _ _).2.2.2, (reverse_ends _).2.2.2, (pieceTF_ends n true (Or.inl rfl)).2.2.1, neg_neg, (pieceTV_ends n true (Or.inl rfl)).2.2.1])
  let q03 := q02.append p3
    (by rw [(append_ends _ _ _ _).2.1, (pieceTV_ends n true (Or.inl rfl)).2.1, (pieceTS_ends false n).1]; rfl)
    (by rw [(append_ends _ _ _ _).2.2.2, (pieceTV_ends n true (Or.inl rfl)).2.2.2, (pieceTS_ends false n).2.2.1])
  q03.append p4
    (by rw [(append_ends _ _ _ _).2.1, (pieceTS_ends false n).2.1, (reverse_ends _).1, (pieceTV_ends n false (Or.inr rfl)).2.1]; rfl)
    (by rw [(append_ends _ _ _ _).2.2.2, (pieceTS_ends false n).2.2.2, (reverse_ends _).2.2.1, (pieceTV_ends n false (Or.inr rfl)).2.2.2])

noncomputable def quadB (n : ℕ) (hn : 1 ≤ n) : ArcPiece :=
  let p5 := pieceTF n false (-1) (Or.inr rfl)
  let p6 := (pieceStrand n hn false (-1) (Or.inr rfl)).reverse
  let p7 := (pieceBF false (-1) (Or.inr rfl)).reverse
  let p7b := pieceBR false
  let p8 := pieceBS false
  let p9 := pieceBF false 1 (Or.inl rfl)
  let q56 := p5.append p6
    (by rw [(pieceTF_ends n false (Or.inr rfl)).2.1, (reverse_ends _).1, pieceStrand_pos_len])
    (by rw [(pieceTF_ends n false (Or.inr rfl)).2.2.2, (reverse_ends _).2.2.1, pieceStrand_vel_len])
  let q57 := q56.append p7
    (by rw [(append_ends _ _ _ _).2.1, (reverse_ends _).2.1, pieceStrand_pos_zero, (reverse_ends _).1, (pieceBF_ends false (Or.inr rfl)).2.1])
    (by rw [(append_ends _ _ _ _).2.2.2, (reverse_ends _).2.2.2, pieceStrand_vel_zero, (reverse_ends _).2.2.1, (pieceBF_ends false (Or.inr rfl)).2.2.2])
  let q57b := q57.append p7b
    (by rw [(append_ends _ _ _ _).2.1, (reverse_ends _).2.1, (pieceBF_ends false (Or.inr rfl)).1, (pieceBR_ends false).1])
    (by rw [(append_ends _ _ _ _).2.2.2, (reverse_ends _).2.2.2, (pieceBF_ends false (Or.inr rfl)).2.2.1, (pieceBR_ends false).2.2.1])
  let q58 := q57b.append p8
    (by rw [(append_ends _ _ _ _).2.1, (pieceBR_ends false).2.1, (pieceBS_ends false).1])
    (by rw [(append_ends _ _ _ _).2.2.2, (pieceBR_ends false).2.2.2, (pieceBS_ends false).2.2.1])
  q58.append p9
    (by rw [(append_ends _ _ _ _).2.1, (pieceBS_ends false).2.1, (pieceBF_ends false (Or.inl rfl)).1])
    (by rw [(append_ends _ _ _ _).2.2.2, (pieceBS_ends false).2.2.2, (pieceBF_ends false (Or.inl rfl)).2.2.1])

noncomputable def quadC (n : ℕ) (hn : 1 ≤ n) : ArcPiece :=
  let p10 := pieceStrand n hn false 1 (Or.inl rfl)
  let p11 := (pieceTF n false 1 (Or.inl rfl)).reverse
  let p12 := pieceTV n false 1
  let p13 := (pieceTS true n).reverse
  let p14 := (pieceTV n true (-1)).reverse
  let q01 := p10.append p11
    (by rw [pieceStrand_pos_len, (reverse_ends _).1, (pieceTF_ends n false (Or.inl rfl)).2.1])
    (by rw [pieceStrand_vel_len, (reverse_ends _).2.2.1, (pieceTF_ends n false (Or.inl rfl)).2.2.2, neg_neg])
  let q02 := q01.append p12
    (by rw [(append_ends _ _ _ _).2.1, (reverse_ends _).2.1, (pieceTF_ends n false (Or.inl rfl)).1, (pieceTV_ends n false (Or.inl rfl)).1])
    (by rw [(append_ends _ _ _ _).2.2.2, (reverse_ends _).2.2.2, (pieceTF_ends n false (Or.inl rfl)).2.2.1, neg_neg, (pieceTV_ends n false (Or.inl rfl)).2.2.1])
  let q03 := q02.append p13
    (by rw [(append_ends _ _ _ _).2.1, (pieceTV_ends n false (Or.inl rfl)).2.1, (reverse_ends _).1, (pieceTS_ends true n).2.1]; rfl)
    (by rw [(append_ends _ _ _ _).2.2.2, (pieceTV_ends n false (Or.inl rfl)).2.2.2, (reverse_ends _).2.2.1, (pieceTS_ends true n).2.2.2, neg_neg])
  q03.append p14
    (by rw [(append_ends _ _ _ _).2.1, (reverse_ends _).2.1, (pieceTS_ends true n).1, (reverse_ends _).1, (pieceTV_ends n true (Or.inr rfl)).2.1]; rfl)
    (by rw [(append_ends _ _ _ _).2.2.2, (reverse_ends _).2.2.2, (pieceTS_ends true n).2.2.1, (reverse_ends _).2.2.1, (pieceTV_ends n true (Or.inr rfl)).2.2.2])

noncomputable def quadD (n : ℕ) (hn : 1 ≤ n) : ArcPiece :=
  let p15 := pieceTF n true (-1) (Or.inr rfl)
  let p16 := (pieceStrand n hn true (-1) (Or.inr rfl)).reverse
  let p17 := (pieceBF true (-1) (Or.inr rfl)).reverse
  let p17b := pieceBR true
  let p18 := pieceBS true
  let p19 := pieceBF true 1 (Or.inl rfl)
  let q56 := p15.append p16
    (by rw [(pieceTF_ends n true (Or.inr rfl)).2.1, (reverse_ends _).1, pieceStrand_pos_len])
    (by rw [(pieceTF_ends n true (Or.inr rfl)).2.2.2, (reverse_ends _).2.2.1, pieceStrand_vel_len])
  let q57 := q56.append p17
    (by rw [(append_ends _ _ _ _).2.1, (reverse_ends _).2.1, pieceStrand_pos_zero, (reverse_ends _).1, (pieceBF_ends true (Or.inr rfl)).2.1])
    (by rw [(append_ends _ _ _ _).2.2.2, (reverse_ends _).2.2.2, pieceStrand_vel_zero, (reverse_ends _).2.2.1, (pieceBF_ends true (Or.inr rfl)).2.2.2])
  let q57b := q57.append p17b
    (by rw [(append_ends _ _ _ _).2.1, (reverse_ends _).2.1, (pieceBF_ends true (Or.inr rfl)).1, (pieceBR_ends true).1])
    (by rw [(append_ends _ _ _ _).2.2.2, (reverse_ends _).2.2.2, (pieceBF_ends true (Or.inr rfl)).2.2.1, (pieceBR_ends true).2.2.1])
  let q58 := q57b.append p18
    (by rw [(append_ends _ _ _ _).2.1, (pieceBR_ends true).2.1, (pieceBS_ends true).1])
    (by rw [(append_ends _ _ _ _).2.2.2, (pieceBR_ends true).2.2.2, (pieceBS_ends true).2.2.1])
  q58.append p19
    (by rw [(append_ends _ _ _ _).2.1, (pieceBS_ends true).2.1, (pieceBF_ends true (Or.inl rfl)).1])
    (by rw [(append_ends _ _ _ _).2.2.2, (pieceBS_ends true).2.2.2, (pieceBF_ends true (Or.inl rfl)).2.2.1])

noncomputable def rawLoop (n : ℕ) (hn : 1 ≤ n) : ArcPiece :=
  let hAB := (quadA n hn).append (quadB n hn)
    (by simp only [quadA, quadB]; rw [(append_ends _ _ _ _).2.1, (reverse_ends _).2.1, (pieceTV_ends n false (Or.inr rfl)).1,
      (append_ends _ _ _ _).1, (append_ends _ _ _ _).1, (append_ends _ _ _ _).1, (append_ends _ _ _ _).1,
      (append_ends _ _ _ _).1, (pieceTF_ends n false (Or.inr rfl)).1])
    (by simp only [quadA, quadB]; rw [(append_ends _ _ _ _).2.2.2, (reverse_ends _).2.2.2, (pieceTV_ends n false (Or.inr rfl)).2.2.1,
      (append_ends _ _ _ _).2.2.1, (append_ends _ _ _ _).2.2.1, (append_ends _ _ _ _).2.2.1, (append_ends _ _ _ _).2.2.1,
      (append_ends _ _ _ _).2.2.1, (pieceTF_ends n false (Or.inr rfl)).2.2.1])
  let hCD := (quadC n hn).append (quadD n hn)
    (by simp only [quadC, quadD]; rw [(append_ends _ _ _ _).2.1, (reverse_ends _).2.1, (pieceTV_ends n true (Or.inr rfl)).1,
      (append_ends _ _ _ _).1, (append_ends _ _ _ _).1, (append_ends _ _ _ _).1, (append_ends _ _ _ _).1,
      (append_ends _ _ _ _).1, (pieceTF_ends n true (Or.inr rfl)).1])
    (by simp only [quadC, quadD]; rw [(append_ends _ _ _ _).2.2.2, (reverse_ends _).2.2.2, (pieceTV_ends n true (Or.inr rfl)).2.2.1,
      (append_ends _ _ _ _).2.2.1, (append_ends _ _ _ _).2.2.1, (append_ends _ _ _ _).2.2.1, (append_ends _ _ _ _).2.2.1,
      (append_ends _ _ _ _).2.2.1, (pieceTF_ends n true (Or.inr rfl)).2.2.1])
  hAB.append hCD
    (by simp only [hAB, hCD, quadB, quadC]; rw [(append_ends _ _ _ _).2.1, (append_ends _ _ _ _).2.1, (pieceBF_ends false (Or.inl rfl)).2.1,
      (append_ends _ _ _ _).1, (append_ends _ _ _ _).1, (append_ends _ _ _ _).1, (append_ends _ _ _ _).1, (append_ends _ _ _ _).1,
      pieceStrand_pos_zero])
    (by simp only [hAB, hCD, quadB, quadC]; rw [(append_ends _ _ _ _).2.2.2, (append_ends _ _ _ _).2.2.2, (pieceBF_ends false (Or.inl rfl)).2.2.2,
      (append_ends _ _ _ _).2.2.1, (append_ends _ _ _ _).2.2.1, (append_ends _ _ _ _).2.2.1, (append_ends _ _ _ _).2.2.1,
      (append_ends _ _ _ _).2.2.1, pieceStrand_vel_zero])

lemma rawLoop_closed (n : ℕ) (hn : 1 ≤ n) :
    (rawLoop n hn).pos (rawLoop n hn).len = (rawLoop n hn).pos 0 ∧
    (rawLoop n hn).vel (rawLoop n hn).len = (rawLoop n hn).vel 0 := by
  constructor
  · simp only [rawLoop, quadA, quadD]
    rw [(append_ends _ _ _ _).2.1, (append_ends _ _ _ _).2.1, (append_ends _ _ _ _).2.1,
      (pieceBF_ends true (Or.inl rfl)).2.1,
      (append_ends _ _ _ _).1, (append_ends _ _ _ _).1, (append_ends _ _ _ _).1,
      (append_ends _ _ _ _).1, (append_ends _ _ _ _).1, (append_ends _ _ _ _).1,
      pieceStrand_pos_zero]
  · simp only [rawLoop, quadA, quadD]
    rw [(append_ends _ _ _ _).2.2.2, (append_ends _ _ _ _).2.2.2, (append_ends _ _ _ _).2.2.2,
      (pieceBF_ends true (Or.inl rfl)).2.2.2,
      (append_ends _ _ _ _).2.2.1, (append_ends _ _ _ _).2.2.1, (append_ends _ _ _ _).2.2.1,
      (append_ends _ _ _ _).2.2.1, (append_ends _ _ _ _).2.2.1, (append_ends _ _ _ _).2.2.1,
      pieceStrand_vel_zero]


lemma rawLoop_len_eq (n : ℕ) (hn : 1 ≤ n) :
    (rawLoop n hn).len =
      2 * (((n * paramP : ℕ) : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), ‖strandVel true 1 u‖) +
      2 * (((n * paramP : ℕ) : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), ‖strandVel false 1 u‖) +
      capTotalLen := by
  have hlo : (pieceStrand n hn true 1 (Or.inl rfl)).len =
      ((n * paramP : ℕ) : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), ‖strandVel true 1 u‖ :=
    arcLen_strand_eq true (Or.inl rfl) n
  have hlo' : (pieceStrand n hn true (-1) (Or.inr rfl)).len =
      ((n * paramP : ℕ) : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), ‖strandVel true 1 u‖ :=
    arcLen_strand_eq true (Or.inr rfl) n
  have hli : (pieceStrand n hn false 1 (Or.inl rfl)).len =
      ((n * paramP : ℕ) : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), ‖strandVel false 1 u‖ :=
    arcLen_strand_eq false (Or.inl rfl) n
  have hli' : (pieceStrand n hn false (-1) (Or.inr rfl)).len =
      ((n * paramP : ℕ) : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), ‖strandVel false 1 u‖ :=
    arcLen_strand_eq false (Or.inr rfl) n
  simp only [rawLoop, quadA, quadB, quadC, quadD, ArcPiece.append, ArcPiece.reverse,
    hlo, hlo', hli, hli', pieceBF, pieceBR, pieceTF, pieceTV, pieceBS, pieceTS, ArcPiece.ofConstSpeed,
    tvLen, capTotalLen, capQ, Bool.false_eq_true, show ¬((-1 : Int) = 1) by decide, ↓reduceIte]
  ring

lemma rawLoop_len_gt_three_pi (n : ℕ) (hn : 1 ≤ n) : 3 * Real.pi < (rawLoop n hn).len := by
  rw [rawLoop_len_eq]
  have h1 : 0 ≤ ∫ u in (0 : ℝ)..(2 * Real.pi), ‖strandVel true 1 u‖ :=
    intervalIntegral.integral_nonneg (by positivity) (fun _ _ => norm_nonneg _)
  have h2 : 0 ≤ ∫ u in (0 : ℝ)..(2 * Real.pi), ‖strandVel false 1 u‖ :=
    intervalIntegral.integral_nonneg (by positivity) (fun _ _ => norm_nonneg _)
  have hcap : 3 * Real.pi < capTotalLen := by
    unfold capTotalLen
    have hq1 : 0 < cQout := by unfold cQout Qout_num Qout_den; norm_num
    have hq2 : 0 < cQin := by unfold cQin Qin_num; norm_num
    have hth1 := capΘ_pos true
    have hth2 := capΘ_pos false
    have hzs := capZstar_gt_thirteen
    have hzo : capZ true < capZstar := by
      unfold capZstar cClear clear_num clear_den; linarith [z2Off_pos]
    have hzi : capZ false < capZstar := by linarith [capZ_in_lt_three]
    have hN0 := capNormUp_pos false
    have hN1 := capNormUp_pos true
    have hD1 := capD_out_gt_six
    have hD2 := capD_pos false
    nlinarith [Real.pi_pos]
  nlinarith

lemma rawLoop_len_le (n : ℕ) (hn : 1 ≤ n) :
    (rawLoop n hn).len ≤ c22bLimBound * ((64 * n + 1 : ℕ) : ℝ) + c22bCapOverhead := by
  rw [rawLoop_len_eq]
  have hstr := strandLen_sum_le
  have hcap := capTotalLen_le
  have hlim : (0 : ℝ) < c22bLimBound := by unfold c22bLimBound; norm_num
  have hcomb : 2 * (((n * paramP : ℕ) : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), ‖strandVel true 1 u‖) +
      2 * (((n * paramP : ℕ) : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), ‖strandVel false 1 u‖) =
      2 * ((n * paramP : ℕ) : ℝ) *
        ((∫ u in (0 : ℝ)..(2 * Real.pi), ‖strandVel true 1 u‖) +
         (∫ u in (0 : ℝ)..(2 * Real.pi), ‖strandVel false 1 u‖)) := by ring
  rw [hcomb]
  have hmul : 2 * ((n * paramP : ℕ) : ℝ) *
      ((∫ u in (0 : ℝ)..(2 * Real.pi), ‖strandVel true 1 u‖) +
       (∫ u in (0 : ℝ)..(2 * Real.pi), ‖strandVel false 1 u‖)) ≤
      2 * ((n * paramP : ℕ) : ℝ) * (2 * c22bLimBound) := by
    apply mul_le_mul_of_nonneg_left
    · simpa [c22bLimBound] using hstr
    · positivity
  have hlin : 2 * ((n * paramP : ℕ) : ℝ) * (2 * c22bLimBound) ≤
      c22bLimBound * ((64 * n + 1 : ℕ) : ℝ) := by
    unfold paramP; push_cast; nlinarith
  linarith

end TightKnotC22b
