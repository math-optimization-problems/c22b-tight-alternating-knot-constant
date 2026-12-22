module

public import C22b.KnotThick


@[expose] public section

open Real

namespace TightKnotC22b


lemma append_image_Icc (P Q : ArcPiece) (hp : P.pos P.len = Q.pos 0) (hv : P.vel P.len = Q.vel 0) :
    (P.append Q hp hv).pos '' Set.Icc 0 (P.append Q hp hv).len =
      P.pos '' Set.Icc 0 P.len ∪ Q.pos '' Set.Icc 0 Q.len := by
  ext x; constructor
  · rintro ⟨s, hs, rfl⟩
    by_cases hle : s ≤ P.len
    · left; refine ⟨s, ⟨hs.1, hle⟩, ?_⟩
      simp [ArcPiece.append, hle]
    · right
      have hs2 : s ≤ P.len + Q.len := hs.2
      refine ⟨s - P.len, ⟨by linarith, by linarith⟩, ?_⟩
      simp [ArcPiece.append, hle]
  · rintro (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨s, ⟨hs.1, hs.2.trans (by dsimp [ArcPiece.append]; linarith [Q.hlen])⟩, ?_⟩
      simp [ArcPiece.append, hs.2]
    · refine ⟨P.len + t, ⟨by linarith [P.hlen, ht.1], by dsimp [ArcPiece.append]; linarith [ht.2]⟩, ?_⟩
      by_cases ht0 : t = 0
      · subst ht0; simp [ArcPiece.append, hp]
      · have hgt : ¬ P.len + t ≤ P.len := by linarith [lt_of_le_of_ne ht.1 (Ne.symm ht0)]
        simp [ArcPiece.append, hgt]

lemma reverse_image_Icc (P : ArcPiece) :
    P.reverse.pos '' Set.Icc 0 P.reverse.len = P.pos '' Set.Icc 0 P.len := by
  ext x; constructor
  · rintro ⟨s, hs, rfl⟩
    have hs2 : s ≤ P.len := hs.2
    exact ⟨P.len - s, ⟨by linarith, by linarith [hs.1]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨P.len - t, ⟨by linarith [ht.2], by change P.len - t ≤ P.len; linarith [ht.1]⟩, ?_⟩
    simp [ArcPiece.reverse]

lemma ofConstSpeed_image_Icc {R Tmax : ℝ} (hR : 1 ≤ R) (hT : 0 < Tmax)
    (p v v' : ℝ → R3) (hp hv hv'_cont hv_unit hv'_le hv_orth) :
    (ArcPiece.ofConstSpeed hR hT p v v' hp hv hv'_cont hv_unit hv'_le hv_orth).pos ''
        Set.Icc 0 (ArcPiece.ofConstSpeed hR hT p v v' hp hv hv'_cont hv_unit hv'_le hv_orth).len =
      p '' Set.Icc 0 Tmax := by
  have hRpos : 0 < R := by linarith
  ext x; constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s / R, ⟨div_nonneg hs.1 hRpos.le, (div_le_iff₀ hRpos).mpr ?_⟩, rfl⟩
    simpa [ArcPiece.ofConstSpeed, mul_comm] using hs.2
  · rintro ⟨t, ht, rfl⟩
    refine ⟨R * t, ⟨mul_nonneg hRpos.le ht.1, ?_⟩, ?_⟩
    · dsimp [ArcPiece.ofConstSpeed]; nlinarith [ht.2]
    · simp [ArcPiece.ofConstSpeed, mul_div_cancel_left₀ _ hRpos.ne']

lemma pieceStrand_image_Icc (n : ℕ) (hn : 1 ≤ n) (o : Bool) {cs : Int} (hcs : cs = 1 ∨ cs = -1) :
    (pieceStrand n hn o cs hcs).pos '' Set.Icc 0 (pieceStrand n hn o cs hcs).len =
      strandPos o cs '' Set.Icc 0 (paramU n) := by
  have hv_c : Continuous (strandVel o cs) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_strandVel o cs u).continuousAt
  have hv_p : ∀ u, 0 < ‖strandVel o cs u‖ := fun u => (strand_curv_speed_rad o hcs u).1
  ext x; constructor
  · rintro ⟨s, hs, rfl⟩
    have hsp := arcLenInv_spec (paramU_pos hn) hv_c hv_p hs
    exact ⟨_, hsp.1, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    have hmono := strictMono_arcLenFn hv_c hv_p
    have h0 : arcLenFn (strandVel o cs) 0 = 0 := by simp [arcLenFn]
    refine ⟨arcLenFn (strandVel o cs) u, ⟨h0 ▸ hmono.monotone hu.1, hmono.monotone hu.2⟩, ?_⟩
    dsimp [pieceStrand, ArcPiece.ofSmooth]
    rw [arcLenInv_left (paramU_pos hn) hv_c hv_p hu]


noncomputable def rawBodySet (n : ℕ) : Set R3 :=
  (strandPos true 1 '' Set.Icc 0 (paramU n)) ∪
  (strandPos false 1 '' Set.Icc 0 (paramU n)) ∪
  (strandPos true (-1) '' Set.Icc 0 (paramU n)) ∪
  (strandPos false (-1) '' Set.Icc 0 (paramU n))

noncomputable def rawTop1Set (n : ℕ) : Set R3 :=
  (tfPos n true 1 '' Set.Icc 0 (capΘ true)) ∪
  (tvPos n true 1 '' Set.Icc 0 (tvLen true 1)) ∪
  (tsPos false n '' Set.Icc 0 Real.pi) ∪
  (tvPos n false (-1) '' Set.Icc 0 (tvLen false (-1))) ∪
  (tfPos n false (-1) '' Set.Icc 0 (capΘ false))

noncomputable def rawTop2Set (n : ℕ) : Set R3 :=
  (tfPos n false 1 '' Set.Icc 0 (capΘ false)) ∪
  (tvPos n false 1 '' Set.Icc 0 (tvLen false 1)) ∪
  (tsPos true n '' Set.Icc 0 Real.pi) ∪
  (tvPos n true (-1) '' Set.Icc 0 (tvLen true (-1))) ∪
  (tfPos n true (-1) '' Set.Icc 0 (capΘ true))

noncomputable def rawBotInSet : Set R3 :=
  (bfPos false (-1) '' Set.Icc 0 (capΘ false)) ∪
  (brPos false '' Set.Icc 0 z2Off) ∪
  (bsPos false '' Set.Icc 0 Real.pi) ∪
  (bfPos false 1 '' Set.Icc 0 (capΘ false))

noncomputable def rawBotOutSet : Set R3 :=
  (bfPos true (-1) '' Set.Icc 0 (capΘ true)) ∪
  (brPos true '' Set.Icc 0 z2Off) ∪
  (bsPos true '' Set.Icc 0 Real.pi) ∪
  (bfPos true 1 '' Set.Icc 0 (capΘ true))

lemma rawLoop_image_Icc (n : ℕ) (hn : 1 ≤ n) :
    (rawLoop n hn).pos '' Set.Icc 0 (rawLoop n hn).len =
      rawBodySet n ∪ rawTop1Set n ∪ rawTop2Set n ∪ rawBotInSet ∪ rawBotOutSet := by
  have hL : (rawLoop n hn).pos '' Set.Icc 0 (rawLoop n hn).len =
      ((((strandPos true 1 '' Set.Icc 0 (paramU n) ∪
          tfPos n true 1 '' Set.Icc 0 (capΘ true)) ∪
         tvPos n true 1 '' Set.Icc 0 (tvLen true 1)) ∪
        tsPos false n '' Set.Icc 0 Real.pi) ∪
       tvPos n false (-1) '' Set.Icc 0 (tvLen false (-1))) ∪
      (((((tfPos n false (-1) '' Set.Icc 0 (capΘ false) ∪
           strandPos false (-1) '' Set.Icc 0 (paramU n)) ∪
          bfPos false (-1) '' Set.Icc 0 (capΘ false)) ∪
         brPos false '' Set.Icc 0 z2Off) ∪
        bsPos false '' Set.Icc 0 Real.pi) ∪
       bfPos false 1 '' Set.Icc 0 (capΘ false)) ∪
      (((((strandPos false 1 '' Set.Icc 0 (paramU n) ∪
           tfPos n false 1 '' Set.Icc 0 (capΘ false)) ∪
          tvPos n false 1 '' Set.Icc 0 (tvLen false 1)) ∪
         tsPos true n '' Set.Icc 0 Real.pi) ∪
        tvPos n true (-1) '' Set.Icc 0 (tvLen true (-1))) ∪
       (((((tfPos n true (-1) '' Set.Icc 0 (capΘ true) ∪
            strandPos true (-1) '' Set.Icc 0 (paramU n)) ∪
           bfPos true (-1) '' Set.Icc 0 (capΘ true)) ∪
          brPos true '' Set.Icc 0 z2Off) ∪
         bsPos true '' Set.Icc 0 Real.pi) ∪
        bfPos true 1 '' Set.Icc 0 (capΘ true))) := by
    simp only [rawLoop, quadA, quadB, quadC, quadD, append_image_Icc, reverse_image_Icc,
      pieceStrand_image_Icc, pieceBF, pieceBR, pieceTF, pieceTV, pieceBS, pieceTS, ofConstSpeed_image_Icc]
  rw [hL]
  unfold rawBodySet rawTop1Set rawTop2Set rawBotInSet rawBotOutSet
  ext x; simp only [Set.mem_union]; tauto

lemma thickKnotCurve_image_Ico (n : ℕ) (hn : 1 ≤ n) :
    (thickKnotCurve n hn).γ '' Set.Ico 0 (rawLoop n hn).len =
      reflectY '' (rawBodySet n ∪ rawTop1Set n ∪ rawTop2Set n ∪ rawBotInSet ∪ rawBotOutSet) := by
  have hIco : (rawThickCurve n hn).γ '' Set.Ico 0 (rawLoop n hn).len =
      (rawLoop n hn).pos '' Set.Icc 0 (rawLoop n hn).len := by
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t, ⟨ht.1, ht.2.le⟩, ?_⟩
      change (rawLoop n hn).pos t = (rawLoop n hn).pos (wrapMod (rawLoop n hn).len t)
      rw [wrapMod_eq_sub (k := 0) (rawLoop n hn).hlen (by simpa using ht.1) (by simpa using ht.2)]
      simp
    · rintro ⟨t, ht, rfl⟩
      by_cases hlt : t < (rawLoop n hn).len
      · refine ⟨t, ⟨ht.1, hlt⟩, ?_⟩
        change (rawLoop n hn).pos (wrapMod (rawLoop n hn).len t) = (rawLoop n hn).pos t
        rw [wrapMod_eq_sub (k := 0) (rawLoop n hn).hlen (by simpa using ht.1) (by simpa using hlt)]
        simp
      · have heq : t = (rawLoop n hn).len := le_antisymm ht.2 (not_lt.mp hlt)
        subst heq
        refine ⟨0, ⟨le_rfl, (rawLoop n hn).hlen⟩, ?_⟩
        change (rawLoop n hn).pos (wrapMod (rawLoop n hn).len 0) = (rawLoop n hn).pos (rawLoop n hn).len
        rw [wrapMod_eq_sub (k := 0) (rawLoop n hn).hlen (by simp) (by simpa using (rawLoop n hn).hlen)]
        simp [(rawLoop_closed n hn).1]
  have hcomp : (thickKnotCurve n hn).γ = reflectY ∘ (rawThickCurve n hn).γ := rfl
  rw [hcomp, Set.image_comp, hIco, rawLoop_image_Icc n hn]

end TightKnotC22b
