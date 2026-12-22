module

public import C22b.SuperhelixDistMain
public import C22b.SuperhelixDistOI1
public import C22b.SuperhelixDistOI2
public import C22b.SuperhelixLenCurv


@[expose] public section

open Real

namespace TightKnotC22b


lemma fourierCos_neg (a0 : Int) (as : List Int) (u : ℝ) :
    fourierCos a0 as (-u) = fourierCos a0 as u := by
  unfold fourierCos; congr 1
  apply Finset.sum_congr rfl; intro j _
  rw [mul_neg, Real.cos_neg]

lemma fourierSin_neg (bs : List Int) (u : ℝ) :
    fourierSin bs (-u) = -fourierSin bs u := by
  unfold fourierSin
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro j _
  rw [mul_neg, Real.sin_neg]; ring

noncomputable def screwPi (p : R3) : R3 :=
  let δ : ℝ := Real.pi * cinvN
  WithLp.toLp 2
    ![ -(p 0 * Real.cos δ + p 1 * Real.sin δ),
        p 0 * Real.sin δ - p 1 * Real.cos δ,
        p 2 + z2Off ]

lemma norm_screwPi_sub (p q : R3) : ‖screwPi p - screwPi q‖ = ‖p - q‖ := by
  have hsq : ‖screwPi p - screwPi q‖ ^ 2 = ‖p - q‖ ^ 2 := by
    rw [norm_sq_R3, norm_sq_R3]
    simp only [screwPi, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have htrig := Real.cos_sq_add_sin_sq (Real.pi * cinvN)
    linear_combination ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) * htrig
  nlinarith [norm_nonneg (screwPi p - screwPi q), norm_nonneg (p - q)]

lemma screwPi_strandPos_one (o : Bool) (u : ℝ) :
    screwPi (strandPos o 1 u) = strandPos o (-1) u := by
  have hph : strandPhase (-1) u = u * cinvN + Real.pi * cinvN := by
    unfold strandPhase; simp; ring
  have hph1 : strandPhase 1 u = u * cinvN := by
    unfold strandPhase; simp
  ext i; fin_cases i
  · change -(strandX o 1 u * Real.cos (Real.pi * cinvN) + strandY o 1 u * Real.sin (Real.pi * cinvN)) =
      strandX o (-1) u
    unfold strandX strandY; dsimp only; rw [hph1, hph, Real.cos_add, Real.sin_add]; push_cast; ring
  · change strandX o 1 u * Real.sin (Real.pi * cinvN) - strandY o 1 u * Real.cos (Real.pi * cinvN) =
      strandY o (-1) u
    unfold strandX strandY; dsimp only; rw [hph1, hph, Real.cos_add, Real.sin_add]; push_cast; ring
  · change strandZOf o 1 u + z2Off = strandZOf o (-1) u
    unfold strandZOf; simp

lemma screwPi_strandPos_neg (o : Bool) (u : ℝ) :
    screwPi (strandPos o (-1) u) = strandPos o 1 (u + 2 * Real.pi) := by
  have hR : strandRad o (u + 2 * Real.pi) = strandRad o u := by
    simpa using strandRad_add_int_two_pi o u 1
  have hT : strandTan o (u + 2 * Real.pi) = strandTan o u := by
    unfold strandTan
    have h1 := fourierSin_add_int_two_pi (strandBs o) u 1
    have h2 := fourierSin_add_int_two_pi (strandTs o) u 1
    simp only [Int.cast_one, one_mul] at h1 h2
    rw [h1, h2]
  have hph : strandPhase 1 (u + 2 * Real.pi) = strandPhase (-1) u + Real.pi * cinvN := by
    unfold strandPhase; simp; ring
  ext i; fin_cases i
  · change -(strandX o (-1) u * Real.cos (Real.pi * cinvN) + strandY o (-1) u * Real.sin (Real.pi * cinvN)) =
      strandX o 1 (u + 2 * Real.pi)
    unfold strandX strandY; dsimp only; rw [hR, hT, hph, Real.cos_add, Real.sin_add]; push_cast; ring
  · change strandX o (-1) u * Real.sin (Real.pi * cinvN) - strandY o (-1) u * Real.cos (Real.pi * cinvN) =
      strandY o 1 (u + 2 * Real.pi)
    unfold strandX strandY; dsimp only; rw [hR, hT, hph, Real.cos_add, Real.sin_add]; push_cast; ring
  · change strandZOf o (-1) u + z2Off = strandZOf o 1 (u + 2 * Real.pi)
    unfold strandZOf strandZ z2Off
    have h1 := fourierSin_add_int_two_pi (strandBs o) u 1
    have h2 := fourierSin_add_int_two_pi (strandTs o) u 1
    simp only [Int.cast_one, one_mul] at h1 h2
    simp only [show ¬((-1 : Int) = 1) by decide, ↓reduceIte, h1, h2]; ring

lemma dist_sq_strand_neg_one (o1 o2 : Bool) (u1 u2 : ℝ) :
    ‖strandPos o1 1 (-u1) - strandPos o2 1 (-u2)‖ ^ 2 =
      ‖strandPos o1 1 u1 - strandPos o2 1 u2‖ ^ 2 := by
  have hx : ∀ o u, strandX o 1 (-u) = strandX o 1 u := by
    intro o u; unfold strandX strandRad strandTan strandPhase; simp only [↓reduceIte]
    rw [fourierCos_neg, fourierSin_neg, fourierSin_neg, show (-u) * cinvN = -(u * cinvN) by ring,
      Real.cos_neg, Real.sin_neg]; ring
  have hy : ∀ o u, strandY o 1 (-u) = -strandY o 1 u := by
    intro o u; unfold strandY strandRad strandTan strandPhase; simp only [↓reduceIte]
    rw [fourierCos_neg, fourierSin_neg, fourierSin_neg, show (-u) * cinvN = -(u * cinvN) by ring,
      Real.cos_neg, Real.sin_neg]; ring
  have hz : ∀ o u, strandZOf o 1 (-u) = -strandZOf o 1 u := by
    intro o u; unfold strandZOf strandZ; simp only [↓reduceIte]
    rw [fourierSin_neg, fourierSin_neg]; ring
  rw [norm_sq_R3, norm_sq_R3]
  simp only [PiLp.sub_apply, strandPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hx, hy, hz]
  ring

lemma dist_sq_strand_neg_both (o1 o2 : Bool) (u1 u2 : ℝ) :
    ‖strandPos o1 (-1) u1 - strandPos o2 (-1) u2‖ ^ 2 =
      ‖strandPos o1 1 u1 - strandPos o2 1 u2‖ ^ 2 := by
  rw [← screwPi_strandPos_one o1 u1, ← screwPi_strandPos_one o2 u2, norm_screwPi_sub]

lemma dist_sq_strand_swap_screw (o1 o2 : Bool) (u1 u2 : ℝ) :
    ‖strandPos o1 (-1) u1 - strandPos o2 1 u2‖ ^ 2 =
      ‖strandPos o1 1 (u1 + 2 * Real.pi) - strandPos o2 (-1) u2‖ ^ 2 := by
  rw [← norm_screwPi_sub (strandPos o1 (-1) u1) (strandPos o2 1 u2),
    screwPi_strandPos_neg, screwPi_strandPos_one]

private lemma reduce_u_to_box (u : ℝ) :
    ∃ k : Int, (⟨0, 1768559438007112⟩ : Iv).Mem (u + (k : ℝ) * (2 * Real.pi)) := by
  have h2p : 0 < 2 * Real.pi := by positivity
  let m : Int := Int.floor (u / (2 * Real.pi))
  refine ⟨-m, ?_, ?_⟩
  · have hle : (m : ℝ) ≤ u / (2 * Real.pi) := Int.floor_le _
    have hmul : (m : ℝ) * (2 * Real.pi) ≤ u := (le_div_iff₀ h2p).mp hle
    simp only [Int.cast_zero, zero_div, Int.cast_neg]; linarith
  · have hlt : u / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul : u < ((m : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2p).mp hlt
    have hpi := mem_piIv.2
    have hhi : 2 * Real.pi ≤ ((1768559438007112 : Int) : ℝ) / scaleR := by
      have heq : ((1768559438007112 : Int) : ℝ) / scaleR = 2 * ((piIv.hi : ℝ) / scaleR) := by
        unfold piIv; push_cast; ring
      rw [heq]; linarith
    simp only [Int.cast_neg]; linarith

private lemma lift_same_nonneg_L {o1 o2 : Bool} {Lmax : Int}
    (hcert : ∀ u L : ℝ, (⟨0, 1768559438007112⟩ : Iv).Mem u → (⟨0, Lmax * SCALE⟩ : Iv).Mem L →
      4 < ‖strandPos o1 1 u - strandPos o2 1 (u + L)‖ ^ 2)
    (hLmax : Lmax = zTailL o1 o2) (u L : ℝ) (hL0 : 0 ≤ L) :
    4 < ‖strandPos o1 1 u - strandPos o2 1 (u + L)‖ ^ 2 := by
  by_cases hbig : (zTailL o1 o2 : ℝ) ≤ L
  · apply dist_sq_gt_four_of_z_tail o1 o2 1 1 u L
    simpa [abs_of_nonneg hL0] using hbig
  · push Not at hbig
    obtain ⟨k, hu'⟩ := reduce_u_to_box u
    have hshift := dist_sq_strand_shift o1 o2 1 1 u (u + L) k
    have harg : u + L + (k : ℝ) * (2 * Real.pi) = (u + (k : ℝ) * (2 * Real.pi)) + L := by ring
    rw [harg] at hshift
    rw [← hshift]
    have hLmem : (⟨0, Lmax * SCALE⟩ : Iv).Mem L := by
      unfold Iv.Mem; dsimp only
      refine ⟨by simp [hL0], ?_⟩
      have heq : ((Lmax * SCALE : Int) : ℝ) / scaleR = (zTailL o1 o2 : ℝ) := by
        rw [hLmax]; unfold scaleR; push_cast; rw [mul_div_cancel_right₀ _ (by unfold SCALE; norm_num)]
      rw [heq]; exact hbig.le
    exact hcert (u + (k : ℝ) * (2 * Real.pi)) L hu' hLmem

private lemma lift_same_all_L {o1 o2 : Bool} {Lmax : Int}
    (hcert : ∀ u L : ℝ, (⟨0, 1768559438007112⟩ : Iv).Mem u → (⟨0, Lmax * SCALE⟩ : Iv).Mem L →
      4 < ‖strandPos o1 1 u - strandPos o2 1 (u + L)‖ ^ 2)
    (hLmax : Lmax = zTailL o1 o2) (u v : ℝ) :
    4 < ‖strandPos o1 1 u - strandPos o2 1 v‖ ^ 2 := by
  rcases le_total u v with h | h
  · have := lift_same_nonneg_L hcert hLmax u (v - u) (sub_nonneg.mpr h)
    rwa [add_sub_cancel] at this
  · rw [← dist_sq_strand_neg_one o1 o2 u v]
    have := lift_same_nonneg_L hcert hLmax (-u) (u - v) (sub_nonneg.mpr h)
    rwa [show -u + (u - v) = -v by ring] at this

private lemma lift_opp_same_ge_neg_pi {o : Bool} {Lhi : Int}
    (hcert : ∀ u L : ℝ, (⟨0, 1768559438007112⟩ : Iv).Mem u → (⟨-884279719003556, Lhi * SCALE⟩ : Iv).Mem L →
      4 < ‖strandPos o 1 u - strandPos o (-1) (u + L)‖ ^ 2)
    (hTail : (zTailL o o : ℝ) ≤ (Lhi : ℝ) + Real.pi)
    (u L : ℝ) (hLlo : -Real.pi ≤ L) :
    4 < ‖strandPos o 1 u - strandPos o (-1) (u + L)‖ ^ 2 := by
  by_cases hbig : (Lhi : ℝ) ≤ L
  · apply dist_sq_gt_four_of_z_tail o o 1 (-1) u L
    simp only [show ¬((-1 : Int) = 1) by decide, ↓reduceIte, sub_zero]
    rw [abs_of_nonneg (by linarith [Real.pi_pos])]
    linarith
  · push Not at hbig
    obtain ⟨k, hu'⟩ := reduce_u_to_box u
    have hshift := dist_sq_strand_shift o o 1 (-1) u (u + L) k
    have harg : u + L + (k : ℝ) * (2 * Real.pi) = (u + (k : ℝ) * (2 * Real.pi)) + L := by ring
    rw [harg] at hshift; rw [← hshift]
    have hLmem : (⟨-884279719003556, Lhi * SCALE⟩ : Iv).Mem L := by
      unfold Iv.Mem; dsimp only
      constructor
      · have hpi := mem_piIv.2
        have heq : ((-884279719003556 : Int) : ℝ) / scaleR = -((piIv.hi : ℝ) / scaleR) := by
          unfold piIv; push_cast; ring
        rw [heq]; linarith
      · have heq : ((Lhi * SCALE : Int) : ℝ) / scaleR = (Lhi : ℝ) := by
          unfold scaleR; push_cast; rw [mul_div_cancel_right₀ _ (by unfold SCALE; norm_num)]
        rw [heq]; exact hbig.le
    exact hcert (u + (k : ℝ) * (2 * Real.pi)) L hu' hLmem

private lemma lift_opp_same_all {o : Bool} {Lhi : Int}
    (hcert : ∀ u L : ℝ, (⟨0, 1768559438007112⟩ : Iv).Mem u → (⟨-884279719003556, Lhi * SCALE⟩ : Iv).Mem L →
      4 < ‖strandPos o 1 u - strandPos o (-1) (u + L)‖ ^ 2)
    (hTail : (zTailL o o : ℝ) ≤ (Lhi : ℝ) + Real.pi) (u v : ℝ) :
    4 < ‖strandPos o 1 u - strandPos o (-1) v‖ ^ 2 := by
  by_cases hge : -Real.pi ≤ v - u
  · have := lift_opp_same_ge_neg_pi hcert hTail u (v - u) hge
    rwa [add_sub_cancel] at this
  · push Not at hge
    rw [norm_sub_rev, dist_sq_strand_swap_screw o o v u]
    have hge' : -Real.pi ≤ u - (v + 2 * Real.pi) := by linarith
    have := lift_opp_same_ge_neg_pi hcert hTail (v + 2 * Real.pi) (u - (v + 2 * Real.pi)) hge'
    rwa [add_sub_cancel] at this

private lemma lift_opp_oi_all (u v : ℝ) :
    4 < ‖strandPos true 1 u - strandPos false (-1) v‖ ^ 2 := by
  set L : ℝ := v - u
  by_cases hhi : (7 : ℝ) ≤ L
  · have h := dist_sq_gt_four_of_z_tail true false 1 (-1) u L (by
      simp only [zTailL, show ¬((-1 : Int) = 1) by decide, ↓reduceIte, sub_zero]
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      push_cast; linarith [Real.pi_gt_three])
    rwa [show u + L = v by dsimp only [L]; ring] at h
  · by_cases hlo : L ≤ (-14 : ℝ)
    · have h := dist_sq_gt_four_of_z_tail true false 1 (-1) u L (by
        simp only [zTailL, show ¬((-1 : Int) = 1) by decide, ↓reduceIte, sub_zero]
        rw [abs_of_nonpos (by linarith [Real.pi_lt_four])]
        push_cast; linarith [Real.pi_lt_four])
      rwa [show u + L = v by dsimp only [L]; ring] at h
    · push Not at hhi hlo
      obtain ⟨k, hu'⟩ := reduce_u_to_box u
      have hshift := dist_sq_strand_shift true false 1 (-1) u v k
      have harg : v + (k : ℝ) * (2 * Real.pi) = (u + (k : ℝ) * (2 * Real.pi)) + L := by dsimp only [L]; ring
      rw [harg] at hshift; rw [← hshift]
      have hLmem : (⟨-3940649673949184, 1970324836974592⟩ : Iv).Mem L := by
        unfold Iv.Mem; dsimp only
        constructor
        · have heq : ((-3940649673949184 : Int) : ℝ) / scaleR = -14 := by unfold scaleR SCALE; norm_num
          rw [heq]; exact hlo.le
        · have heq : ((1970324836974592 : Int) : ℝ) / scaleR = 7 := by unfold scaleR SCALE; norm_num
          rw [heq]; exact hhi.le
      exact cert_opp_oi (u + (k : ℝ) * (2 * Real.pi)) L hu' hLmem

private lemma cert_body_oi : ∀ u L : ℝ, (⟨0, 1768559438007112⟩ : Iv).Mem u → (⟨0, 2814749767106560⟩ : Iv).Mem L →
    4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX cert_body_oi_1 cert_body_oi_2

private lemma gt_two_of_sq_gt_four {x : R3} (h : 4 < ‖x‖ ^ 2) : 2 < ‖x‖ := by
  nlinarith [norm_nonneg x]

theorem dist_same_outer {cs : Int} (hcs : cs = 1 ∨ cs = -1) (u v : ℝ)
    (hsep : (165 / 100 : ℝ) ≤ |v - u|) :
    2 < ‖strandPos true cs u - strandPos true cs v‖ := by
  apply gt_two_of_sq_gt_four
  have h1 : ∀ a b : ℝ, (165 / 100 : ℝ) ≤ b - a →
      4 < ‖strandPos true 1 a - strandPos true 1 b‖ ^ 2 := by
    intro a b hab
    set L : ℝ := b - a
    have hL0 : 0 ≤ L := by linarith
    by_cases hbig : (13 : ℝ) ≤ L
    · have := dist_sq_gt_four_of_z_tail true true 1 1 a L (by unfold zTailL; simp [abs_of_nonneg hL0]; exact hbig)
      rwa [show a + L = b by dsimp only [L]; ring] at this
    · push Not at hbig
      obtain ⟨k, ha'⟩ := reduce_u_to_box a
      have hshift := dist_sq_strand_shift true true 1 1 a b k
      have harg : b + (k : ℝ) * (2 * Real.pi) = (a + (k : ℝ) * (2 * Real.pi)) + L := by dsimp only [L]; ring
      rw [harg] at hshift; rw [← hshift]
      have hLmem : (⟨464433711572582, 3659174697238528⟩ : Iv).Mem L := by
        unfold Iv.Mem; dsimp only
        constructor
        · have hlo : ((464433711572582 : Int) : ℝ) / scaleR ≤ (165 / 100 : ℝ) := by
            unfold scaleR SCALE; norm_num
          exact hlo.trans hab
        · have hhi : (13 : ℝ) = ((3659174697238528 : Int) : ℝ) / scaleR := by
            unfold scaleR SCALE; norm_num
          linarith
      exact cert_body_oo (a + (k : ℝ) * (2 * Real.pi)) L ha' hLmem
  have hcs1 : ‖strandPos true cs u - strandPos true cs v‖ ^ 2 =
      ‖strandPos true 1 u - strandPos true 1 v‖ ^ 2 := by
    rcases hcs with rfl | rfl
    · rfl
    · exact dist_sq_strand_neg_both true true u v
  rw [hcs1]
  rcases le_total u v with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hsep
    exact h1 u v hsep
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hsep
    rw [norm_sub_rev]
    exact h1 v u (by linarith)

theorem dist_same_inner {cs : Int} (hcs : cs = 1 ∨ cs = -1) (u v : ℝ)
    (hsep : (682 / 100 : ℝ) ≤ |v - u|) :
    2 < ‖strandPos false cs u - strandPos false cs v‖ := by
  apply gt_two_of_sq_gt_four
  have h1 : ∀ a b : ℝ, (682 / 100 : ℝ) ≤ b - a →
      4 < ‖strandPos false 1 a - strandPos false 1 b‖ ^ 2 := by
    intro a b hab
    set L : ℝ := b - a
    have hL0 : 0 ≤ L := by linarith
    by_cases hbig : (7 : ℝ) ≤ L
    · have := dist_sq_gt_four_of_z_tail false false 1 1 a L (by unfold zTailL; simp [abs_of_nonneg hL0]; exact hbig)
      rwa [show a + L = b by dsimp only [L]; ring] at this
    · push Not at hbig
      obtain ⟨k, ha'⟩ := reduce_u_to_box a
      have hshift := dist_sq_strand_shift false false 1 1 a b k
      have harg : b + (k : ℝ) * (2 * Real.pi) = (a + (k : ℝ) * (2 * Real.pi)) + L := by dsimp only [L]; ring
      rw [harg] at hshift; rw [← hshift]
      have hLmem : (⟨1919659341166673, 1970324836974592⟩ : Iv).Mem L := by
        unfold Iv.Mem; dsimp only
        constructor
        · have hlo : ((1919659341166673 : Int) : ℝ) / scaleR ≤ (682 / 100 : ℝ) := by
            unfold scaleR SCALE; norm_num
          exact hlo.trans hab
        · have hhi : (7 : ℝ) = ((1970324836974592 : Int) : ℝ) / scaleR := by
            unfold scaleR SCALE; norm_num
          linarith
      exact cert_body_ii (a + (k : ℝ) * (2 * Real.pi)) L ha' hLmem
  have hcs1 : ‖strandPos false cs u - strandPos false cs v‖ ^ 2 =
      ‖strandPos false 1 u - strandPos false 1 v‖ ^ 2 := by
    rcases hcs with rfl | rfl
    · rfl
    · exact dist_sq_strand_neg_both false false u v
  rw [hcs1]
  rcases le_total u v with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hsep
    exact h1 u v hsep
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hsep
    rw [norm_sub_rev]
    exact h1 v u (by linarith)

theorem dist_distinct_strands {o1 o2 : Bool} {c1 c2 : Int}
    (hc1 : c1 = 1 ∨ c1 = -1) (hc2 : c2 = 1 ∨ c2 = -1)
    (hne : o1 ≠ o2 ∨ c1 ≠ c2) (u v : ℝ) :
    2 < ‖strandPos o1 c1 u - strandPos o2 c2 v‖ := by
  apply gt_two_of_sq_gt_four
  have hoo_tail : (zTailL true true : ℝ) ≤ (10 : Int) + Real.pi := by unfold zTailL; push_cast; linarith [Real.pi_gt_three]
  have hii_tail : (zTailL false false : ℝ) ≤ (4 : Int) + Real.pi := by unfold zTailL; push_cast; linarith [Real.pi_gt_three]
  rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> cases o1 <;> cases o2
  · exact absurd rfl (hne.elim (fun h => absurd rfl h) (fun h => h))
  · rw [norm_sub_rev]; exact lift_same_all_L cert_body_oi rfl v u
  · exact lift_same_all_L cert_body_oi rfl u v
  · exact absurd rfl (hne.elim (fun h => absurd rfl h) (fun h => h))
  · exact lift_opp_same_all cert_opp_ii hii_tail u v
  · rw [norm_sub_rev, dist_sq_strand_swap_screw true false v u]
    exact lift_opp_oi_all (v + 2 * Real.pi) u
  · exact lift_opp_oi_all u v
  · exact lift_opp_same_all cert_opp_oo hoo_tail u v
  · rw [norm_sub_rev]; exact lift_opp_same_all cert_opp_ii hii_tail v u
  · rw [norm_sub_rev]; exact lift_opp_oi_all v u
  · rw [dist_sq_strand_swap_screw true false u v]
    exact lift_opp_oi_all (u + 2 * Real.pi) v
  · rw [norm_sub_rev]; exact lift_opp_same_all cert_opp_oo hoo_tail v u
  · exact absurd rfl (hne.elim (fun h => absurd rfl h) (fun h => h))
  · rw [norm_sub_rev, dist_sq_strand_neg_both true false v u]
    exact lift_same_all_L cert_body_oi rfl v u
  · rw [dist_sq_strand_neg_both true false u v]
    exact lift_same_all_L cert_body_oi rfl u v
  · exact absurd rfl (hne.elim (fun h => absurd rfl h) (fun h => h))

end TightKnotC22b
