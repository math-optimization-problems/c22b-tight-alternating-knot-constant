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

lemma dist_sq_strand_neg (o1 o2 : Bool) (c1 c2 : Int) (u1 u2 : ℝ) :
    ‖strandPos o1 c1 (-u1) - strandPos o2 c2 (-u2)‖ ^ 2 =
      ‖strandPos o1 c1 u1 - strandPos o2 c2 u2‖ ^ 2 := by
  have hx : ∀ o c u, strandX o c (-u) = strandX o c u := by
    intro o c u; unfold strandX strandRad strandTan; dsimp only
    rw [fourierCos_neg, fourierSin_neg, fourierSin_neg, show (-u) * cinvN = -(u * cinvN) by ring,
      Real.cos_neg, Real.sin_neg]; ring
  have hy : ∀ o c u, strandY o c (-u) = -strandY o c u := by
    intro o c u; unfold strandY strandRad strandTan; dsimp only
    rw [fourierCos_neg, fourierSin_neg, fourierSin_neg, show (-u) * cinvN = -(u * cinvN) by ring,
      Real.cos_neg, Real.sin_neg]; ring
  have hz : ∀ o u, strandZ o (-u) = -strandZ o u := by
    intro o u; unfold strandZ
    rw [fourierSin_neg, fourierSin_neg]; ring
  rw [norm_sq_R3, norm_sq_R3]
  simp only [PiLp.sub_apply, strandPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hx, hy, hz]
  ring

lemma dist_sq_strand_neg_cs (o1 o2 : Bool) (c1 c2 : Int) (u1 u2 : ℝ) :
    ‖strandPos o1 (-c1) u1 - strandPos o2 (-c2) u2‖ ^ 2 =
      ‖strandPos o1 c1 u1 - strandPos o2 c2 u2‖ ^ 2 := by
  have hx : ∀ o c u, strandX o (-c) u = -strandX o c u := by
    intro o c u; unfold strandX; push_cast; ring
  have hy : ∀ o c u, strandY o (-c) u = -strandY o c u := by
    intro o c u; unfold strandY; push_cast; ring
  rw [norm_sq_R3, norm_sq_R3]
  simp only [PiLp.sub_apply, strandPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hx, hy]
  ring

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

private lemma lift_nonneg_L {o1 o2 : Bool} {c1 c2 : Int} {Lmax : Int}
    (hcert : ∀ u L : ℝ, (⟨0, 1768559438007112⟩ : Iv).Mem u → (⟨0, Lmax * SCALE⟩ : Iv).Mem L →
      4 < ‖strandPos o1 c1 u - strandPos o2 c2 (u + L)‖ ^ 2)
    (hLmax : Lmax = zTailL o1 o2) (u L : ℝ) (hL0 : 0 ≤ L) :
    4 < ‖strandPos o1 c1 u - strandPos o2 c2 (u + L)‖ ^ 2 := by
  by_cases hbig : (zTailL o1 o2 : ℝ) ≤ L
  · exact dist_sq_gt_four_of_z_tail o1 o2 c1 c2 u L (by rwa [abs_of_nonneg hL0])
  · push Not at hbig
    obtain ⟨k, hu'⟩ := reduce_u_to_box u
    have hshift := dist_sq_strand_shift o1 o2 c1 c2 u (u + L) k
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

private lemma lift_all_L {o1 o2 : Bool} {c1 c2 : Int} {Lmax : Int}
    (hcert : ∀ u L : ℝ, (⟨0, 1768559438007112⟩ : Iv).Mem u → (⟨0, Lmax * SCALE⟩ : Iv).Mem L →
      4 < ‖strandPos o1 c1 u - strandPos o2 c2 (u + L)‖ ^ 2)
    (hLmax : Lmax = zTailL o1 o2) (u v : ℝ) :
    4 < ‖strandPos o1 c1 u - strandPos o2 c2 v‖ ^ 2 := by
  rcases le_total u v with h | h
  · have := lift_nonneg_L hcert hLmax u (v - u) (sub_nonneg.mpr h)
    rwa [add_sub_cancel] at this
  · rw [← dist_sq_strand_neg o1 o2 c1 c2 u v]
    have := lift_nonneg_L hcert hLmax (-u) (u - v) (sub_nonneg.mpr h)
    rwa [show -u + (u - v) = -v by ring] at this

private lemma cert_body_oi : ∀ u L : ℝ, (⟨0, 1768559438007112⟩ : Iv).Mem u → (⟨0, 2533274790395904⟩ : Iv).Mem L →
    4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX cert_body_oi_1 cert_body_oi_2

private lemma gt_two_of_sq_gt_four {x : R3} (h : 4 < ‖x‖ ^ 2) : 2 < ‖x‖ := by
  nlinarith [norm_nonneg x]

theorem dist_same_outer {cs : Int} (hcs : cs = 1 ∨ cs = -1) (u v : ℝ)
    (hsep : (14605 / 10000 : ℝ) ≤ |v - u|) :
    2 < ‖strandPos true cs u - strandPos true cs v‖ := by
  apply gt_two_of_sq_gt_four
  have h1 : ∀ a b : ℝ, (14605 / 10000 : ℝ) ≤ b - a →
      4 < ‖strandPos true 1 a - strandPos true 1 b‖ ^ 2 := by
    intro a b hab
    set L : ℝ := b - a
    have hL0 : 0 ≤ L := by linarith
    by_cases hbig : (10 : ℝ) ≤ L
    · have := dist_sq_gt_four_of_z_tail true true 1 1 a L (by unfold zTailL; push_cast; rwa [abs_of_nonneg hL0])
      rwa [show a + L = b by dsimp only [L]; ring] at this
    · push Not at hbig
      obtain ⟨k, ha'⟩ := reduce_u_to_box a
      have hshift := dist_sq_strand_shift true true 1 1 a b k
      have harg : b + (k : ℝ) * (2 * Real.pi) = (a + (k : ℝ) * (2 * Real.pi)) + L := by dsimp only [L]; ring
      rw [harg] at hshift; rw [← hshift]
      have hLmem : (⟨411094203485913, 2814749767106560⟩ : Iv).Mem L := by
        unfold Iv.Mem; dsimp only
        constructor
        · have hlo : ((411094203485913 : Int) : ℝ) / scaleR ≤ (14605 / 10000 : ℝ) := by
            unfold scaleR SCALE; norm_num
          exact hlo.trans hab
        · have hhi : (10 : ℝ) = ((2814749767106560 : Int) : ℝ) / scaleR := by
            unfold scaleR SCALE; norm_num
          linarith
      exact cert_body_oo (a + (k : ℝ) * (2 * Real.pi)) L ha' hLmem
  have hcs1 : ‖strandPos true cs u - strandPos true cs v‖ ^ 2 =
      ‖strandPos true 1 u - strandPos true 1 v‖ ^ 2 := by
    rcases hcs with rfl | rfl
    · rfl
    · simpa using dist_sq_strand_neg_cs true true 1 1 u v
  rw [hcs1]
  rcases le_total u v with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hsep
    exact h1 u v hsep
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hsep
    rw [norm_sub_rev]
    exact h1 v u (by linarith)

theorem dist_same_inner (cs : Int) (u v : ℝ) (hsep : (7 : ℝ) ≤ |v - u|) :
    2 < ‖strandPos false cs u - strandPos false cs v‖ := by
  apply gt_two_of_sq_gt_four
  have := dist_sq_gt_four_of_z_tail false false cs cs u (v - u) (by unfold zTailL; push_cast; exact hsep)
  rwa [add_sub_cancel] at this

theorem dist_distinct_strands {o1 o2 : Bool} {c1 c2 : Int}
    (hc1 : c1 = 1 ∨ c1 = -1) (hc2 : c2 = 1 ∨ c2 = -1)
    (hne : o1 ≠ o2 ∨ c1 ≠ c2) (u v : ℝ) :
    2 < ‖strandPos o1 c1 u - strandPos o2 c2 v‖ := by
  apply gt_two_of_sq_gt_four
  rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> cases o1 <;> cases o2
  · exact absurd rfl (hne.elim (fun h => absurd rfl h) (fun h => h))
  · rw [norm_sub_rev]; exact lift_all_L cert_body_oi rfl v u
  · exact lift_all_L cert_body_oi rfl u v
  · exact absurd rfl (hne.elim (fun h => absurd rfl h) (fun h => h))
  · exact lift_all_L cert_opp_ii rfl u v
  · rw [norm_sub_rev]
    have h := dist_sq_strand_neg_cs true false 1 (-1) v u; norm_num at h; rw [h]
    exact lift_all_L cert_opp_oi rfl v u
  · exact lift_all_L cert_opp_oi rfl u v
  · exact lift_all_L cert_opp_oo rfl u v
  · have h := dist_sq_strand_neg_cs false false 1 (-1) u v; norm_num at h; rw [h]
    exact lift_all_L cert_opp_ii rfl u v
  · rw [norm_sub_rev]; exact lift_all_L cert_opp_oi rfl v u
  · have h := dist_sq_strand_neg_cs true false 1 (-1) u v; norm_num at h; rw [h]
    exact lift_all_L cert_opp_oi rfl u v
  · have h := dist_sq_strand_neg_cs true true 1 (-1) u v; norm_num at h; rw [h]
    exact lift_all_L cert_opp_oo rfl u v
  · exact absurd rfl (hne.elim (fun h => absurd rfl h) (fun h => h))
  · rw [norm_sub_rev]
    have h := dist_sq_strand_neg_cs true false 1 1 v u; norm_num at h; rw [h]
    exact lift_all_L cert_body_oi rfl v u
  · have h := dist_sq_strand_neg_cs true false 1 1 u v; norm_num at h; rw [h]
    exact lift_all_L cert_body_oi rfl u v
  · exact absurd rfl (hne.elim (fun h => absurd rfl h) (fun h => h))

end TightKnotC22b
