module

public import C22b.IsotopyFan
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg


@[expose] public section

open Real

namespace TightKnotC22b


noncomputable def tubeRightIn (p : ℕ) : Set R3 :=
  {q | ∃ y ∈ Set.Icc (-1 : ℝ) 1,
    q = hFan (WithLp.toLp 2 ![2 + Real.cos (Real.pi * (p : ℝ) * y), y,
                              Real.sin (Real.pi * (p : ℝ) * y)])}

noncomputable def tubeRightOut (p : ℕ) : Set R3 :=
  {q | ∃ y ∈ Set.Icc (-1 : ℝ) 1,
    q = hFan (WithLp.toLp 2 ![2 - Real.cos (Real.pi * (p : ℝ) * y), y,
                              -Real.sin (Real.pi * (p : ℝ) * y)])}

noncomputable def tubeLeftIn (p : ℕ) : Set R3 :=
  {q | ∃ y ∈ Set.Icc (-1 : ℝ) 1,
    q = hFan (WithLp.toLp 2 ![-(2 + Real.cos (Real.pi * (p : ℝ) * y)), y,
                              -Real.sin (Real.pi * (p : ℝ) * y)])}

noncomputable def tubeLeftOut (p : ℕ) : Set R3 :=
  {q | ∃ y ∈ Set.Icc (-1 : ℝ) 1,
    q = hFan (WithLp.toLp 2 ![-(2 - Real.cos (Real.pi * (p : ℝ) * y)), y,
                              Real.sin (Real.pi * (p : ℝ) * y)])}

noncomputable def topArc2 : Set R3 :=
  {q | ∃ u ∈ Set.Icc (0 : ℝ) 1,
    let θ := thetaWall0 + u * (Real.pi - 2 * thetaWall0)
    let r := 2 + Real.cos (Real.pi * u)
    q = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ, Real.sin (Real.pi * u)]}

noncomputable def topArc1 : Set R3 :=
  {q | ∃ u ∈ Set.Icc (0 : ℝ) 1,
    let θ := thetaWall0 + u * (Real.pi - 2 * thetaWall0)
    let r := 2 - Real.cos (Real.pi * u)
    q = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ, -Real.sin (Real.pi * u)]}

noncomputable def botArcInFlat : Set R3 :=
  {q | ∃ u ∈ Set.Icc (0 : ℝ) 1,
    let θ := Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0)
    q = WithLp.toLp 2 ![3 * Real.cos θ, 3 * Real.sin θ, 0]}

noncomputable def botArcOutFlat : Set R3 :=
  {q | ∃ u ∈ Set.Icc (0 : ℝ) 1,
    let θ := Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0)
    q = WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0]}

noncomputable def TorusPreGFlat (p : ℕ) : Set R3 :=
  tubeRightIn p ∪ topArc2 ∪ tubeLeftOut p ∪ botArcOutFlat ∪
  tubeRightOut p ∪ topArc1 ∪ tubeLeftIn p ∪ botArcInFlat

lemma stdTorusKnot_add_two_pi (c : ℕ) (t : ℝ) :
    stdTorusKnot c (t + 2 * Real.pi) = stdTorusKnot c t := by
  unfold stdTorusKnot
  have h1 : (c : ℝ) * (t + 2 * Real.pi) = (c : ℝ) * t + ((c : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  have h2 : 2 * (t + 2 * Real.pi) = 2 * t + ((2 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [h1, h2, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma stdTorusKnot_image_Icc_shift (c : ℕ) (a : ℝ) :
    stdTorusKnot c '' Set.Icc a (a + 2 * Real.pi) =
      stdTorusKnot c '' Set.Ico 0 (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hperZ : ∀ (k : ℤ) (t : ℝ), stdTorusKnot c (t + (k : ℝ) * (2 * Real.pi)) = stdTorusKnot c t := by
    intro k; induction k using Int.induction_on with
    | zero => intro t; simp
    | succ n ih => intro t; rw [show t + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
        (t + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring,
        stdTorusKnot_add_two_pi, ih]
    | pred n ih => intro t; have h := stdTorusKnot_add_two_pi c (t + (((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)))
                   rw [show t + (((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
                     t + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, ih] at h; exact h.symm
  ext q; constructor
  · rintro ⟨t, _, rfl⟩
    set k : ℤ := ⌊t / (2 * Real.pi)⌋
    refine ⟨t - (k : ℝ) * (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
    · have := (le_div_iff₀ h2pi).mp (Int.floor_le (t / (2 * Real.pi))); linarith
    · have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (t / (2 * Real.pi))); linarith
    · simpa [sub_eq_add_neg, neg_mul] using hperZ (-k) t
  · rintro ⟨t, _, rfl⟩
    set k : ℤ := ⌊(t - a) / (2 * Real.pi)⌋
    refine ⟨t - (k : ℝ) * (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
    · have := (le_div_iff₀ h2pi).mp (Int.floor_le ((t - a) / (2 * Real.pi))); linarith
    · have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((t - a) / (2 * Real.pi))); linarith
    · simpa [sub_eq_add_neg, neg_mul] using hperZ (-k) t

noncomputable def phiFlat0 (p : ℕ) (θ : ℝ) : ℝ :=
  if θ ≤ thetaWall0 then Real.pi * (p : ℝ) * (2 * Real.tan θ)
  else if θ ≤ Real.pi - thetaWall0 then
    Real.pi * (p : ℝ) + Real.pi * ((θ - thetaWall0) / (Real.pi - 2 * thetaWall0))
  else if θ ≤ Real.pi + thetaWall0 then
    ((2 * p + 1 : ℕ) : ℝ) * Real.pi + 2 * Real.pi * (p : ℝ) * Real.tan (θ - Real.pi)
  else ((3 * p + 1 : ℕ) : ℝ) * Real.pi

noncomputable def phiFlat (p : ℕ) (θ : ℝ) : ℝ :=
  let k : ℤ := ⌊(θ + thetaWall0) / (2 * Real.pi)⌋
  phiFlat0 p (θ - (k : ℝ) * (2 * Real.pi)) + (k : ℝ) * (((4 * p + 1 : ℕ) : ℝ) * Real.pi)

noncomputable def psiFlat (p : ℕ) (θ : ℝ) : ℝ :=
  (((4 * p + 1 : ℕ) : ℝ) / 2) * θ - phiFlat p θ

private lemma tan_thetaWall0 : Real.tan thetaWall0 = (1 : ℝ) / 2 :=
  Real.tan_arctan _

private lemma phiFlat0_bdy (p : ℕ) :
    phiFlat0 p (-thetaWall0) = -(Real.pi * (p : ℝ)) ∧
    phiFlat0 p thetaWall0 = Real.pi * (p : ℝ) ∧
    phiFlat0 p (Real.pi - thetaWall0) = ((p + 1 : ℕ) : ℝ) * Real.pi ∧
    phiFlat0 p (Real.pi + thetaWall0) = ((3 * p + 1 : ℕ) : ℝ) * Real.pi ∧
    phiFlat0 p (2 * Real.pi - thetaWall0) = ((3 * p + 1 : ℕ) : ℝ) * Real.pi := by
  have hθ0 := thetaWall0_pos; have hθ1 := thetaWall0_lt_pi_fourth
  have hspan : Real.pi - 2 * thetaWall0 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold phiFlat0; simp only [show -thetaWall0 ≤ thetaWall0 by linarith, ↓reduceIte, Real.tan_neg, tan_thetaWall0]; ring
  · unfold phiFlat0; simp only [le_rfl, ↓reduceIte, tan_thetaWall0]; ring
  · unfold phiFlat0
    simp only [show ¬ Real.pi - thetaWall0 ≤ thetaWall0 by linarith, le_rfl, ↓reduceIte,
      show Real.pi - thetaWall0 - thetaWall0 = Real.pi - 2 * thetaWall0 by ring, div_self hspan]
    push_cast; ring
  · unfold phiFlat0
    simp only [show ¬ Real.pi + thetaWall0 ≤ thetaWall0 by linarith,
      show ¬ Real.pi + thetaWall0 ≤ Real.pi - thetaWall0 by linarith, le_rfl, ↓reduceIte,
      add_sub_cancel_left, tan_thetaWall0]
    push_cast; ring
  · unfold phiFlat0
    simp only [show ¬ 2 * Real.pi - thetaWall0 ≤ thetaWall0 by linarith,
      show ¬ 2 * Real.pi - thetaWall0 ≤ Real.pi - thetaWall0 by linarith,
      show ¬ 2 * Real.pi - thetaWall0 ≤ Real.pi + thetaWall0 by linarith, ↓reduceIte]

private lemma continuousOn_phiFlat0 (p : ℕ) :
    ContinuousOn (phiFlat0 p) (Set.Icc (-thetaWall0) (2 * Real.pi - thetaWall0)) := by
  have hθ0 := thetaWall0_pos; have hθ1 := thetaWall0_lt_pi_fourth
  have hspan : Real.pi - 2 * thetaWall0 ≠ 0 := by linarith
  have htanR : ContinuousOn (fun θ : ℝ => Real.pi * (p : ℝ) * (2 * Real.tan θ)) (Set.Icc (-thetaWall0) thetaWall0) := by
    refine continuousOn_const.mul (continuousOn_const.mul ?_)
    have htan : ContinuousOn (fun θ : ℝ => Real.sin θ / Real.cos θ) (Set.Icc (-thetaWall0) thetaWall0) :=
      Real.continuous_sin.continuousOn.div Real.continuous_cos.continuousOn fun θ hθ =>
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hθ1], by linarith [hθ.2, hθ1]⟩).ne'
    exact htan.congr fun θ _ => Real.tan_eq_sin_div_cos θ
  have htop : ContinuousOn (fun θ : ℝ => Real.pi * (p : ℝ) + Real.pi * ((θ - thetaWall0) / (Real.pi - 2 * thetaWall0)))
      (Set.Icc thetaWall0 (Real.pi - thetaWall0)) :=
    (continuous_const.add (continuous_const.mul ((continuous_id.sub continuous_const).div_const _))).continuousOn
  have htanL : ContinuousOn (fun θ : ℝ => ((2 * p + 1 : ℕ) : ℝ) * Real.pi + 2 * Real.pi * (p : ℝ) * Real.tan (θ - Real.pi))
      (Set.Icc (Real.pi - thetaWall0) (Real.pi + thetaWall0)) := by
    refine continuousOn_const.add (continuousOn_const.mul ?_)
    have htan : ContinuousOn (fun θ : ℝ => Real.sin (θ - Real.pi) / Real.cos (θ - Real.pi))
        (Set.Icc (Real.pi - thetaWall0) (Real.pi + thetaWall0)) :=
      (Real.continuous_sin.comp (continuous_id.sub continuous_const)).continuousOn.div
        (Real.continuous_cos.comp (continuous_id.sub continuous_const)).continuousOn fun θ hθ =>
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hθ1], by linarith [hθ.2, hθ1]⟩).ne'
    exact htan.congr fun θ _ => Real.tan_eq_sin_div_cos (θ - Real.pi)
  have hbot : ContinuousOn (fun _ : ℝ => ((3 * p + 1 : ℕ) : ℝ) * Real.pi)
      (Set.Icc (Real.pi + thetaWall0) (2 * Real.pi - thetaWall0)) := continuousOn_const
  have h12 : ContinuousOn (phiFlat0 p) (Set.Icc (-thetaWall0) (Real.pi - thetaWall0)) := by
    rw [show Set.Icc (-thetaWall0) (Real.pi - thetaWall0) = Set.Icc (-thetaWall0) thetaWall0 ∪ Set.Icc thetaWall0 (Real.pi - thetaWall0) from
      (Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)).symm]
    exact ContinuousOn.union_of_isClosed
      (htanR.congr fun θ hθ => by unfold phiFlat0; simp [hθ.2])
      (htop.congr fun θ hθ => by
        unfold phiFlat0
        rcases eq_or_lt_of_le hθ.1 with rfl | hlt
        · simp only [le_rfl, ↓reduceIte, tan_thetaWall0, sub_self, zero_div, mul_zero, add_zero]; ring
        · simp only [not_le.mpr hlt, hθ.2, ↓reduceIte])
      isClosed_Icc isClosed_Icc
  have h123 : ContinuousOn (phiFlat0 p) (Set.Icc (-thetaWall0) (Real.pi + thetaWall0)) := by
    rw [show Set.Icc (-thetaWall0) (Real.pi + thetaWall0) = Set.Icc (-thetaWall0) (Real.pi - thetaWall0) ∪ Set.Icc (Real.pi - thetaWall0) (Real.pi + thetaWall0) from
      (Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)).symm]
    exact ContinuousOn.union_of_isClosed h12
      (htanL.congr fun θ hθ => by
        unfold phiFlat0
        rcases eq_or_lt_of_le hθ.1 with rfl | hlt
        · simp only [show ¬ Real.pi - thetaWall0 ≤ thetaWall0 by linarith, le_rfl, ↓reduceIte,
            show Real.pi - thetaWall0 - thetaWall0 = Real.pi - 2 * thetaWall0 by ring, div_self hspan,
            show Real.pi - thetaWall0 - Real.pi = -thetaWall0 by ring, Real.tan_neg, tan_thetaWall0]
          push_cast; ring
        · simp only [show ¬ θ ≤ thetaWall0 by linarith, not_le.mpr hlt, hθ.2, ↓reduceIte])
      isClosed_Icc isClosed_Icc
  rw [show Set.Icc (-thetaWall0) (2 * Real.pi - thetaWall0) = Set.Icc (-thetaWall0) (Real.pi + thetaWall0) ∪ Set.Icc (Real.pi + thetaWall0) (2 * Real.pi - thetaWall0) from
    (Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)).symm]
  exact ContinuousOn.union_of_isClosed h123
    (hbot.congr fun θ hθ => by
      unfold phiFlat0
      rcases eq_or_lt_of_le hθ.1 with rfl | hlt
      · simp only [show ¬ Real.pi + thetaWall0 ≤ thetaWall0 by linarith,
          show ¬ Real.pi + thetaWall0 ≤ Real.pi - thetaWall0 by linarith, le_rfl, ↓reduceIte,
          add_sub_cancel_left, tan_thetaWall0]
        push_cast; ring
      · simp only [show ¬ θ ≤ thetaWall0 by linarith, show ¬ θ ≤ Real.pi - thetaWall0 by linarith, not_le.mpr hlt, ↓reduceIte])
    isClosed_Icc isClosed_Icc

lemma phiFlat_eq_on_Icc (p : ℕ) (k : ℤ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-thetaWall0 + (k : ℝ) * (2 * Real.pi)) (-thetaWall0 + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi))) :
    phiFlat p θ = phiFlat0 p (θ - (k : ℝ) * (2 * Real.pi)) + (k : ℝ) * (((4 * p + 1 : ℕ) : ℝ) * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  rcases eq_or_lt_of_le hθ.2 with heq | hlt
  · have hfl : ⌊(θ + thetaWall0) / (2 * Real.pi)⌋ = k + 1 := by
      rw [heq, show -thetaWall0 + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) + thetaWall0 = ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) by ring,
        mul_div_cancel_right₀ _ h2pi.ne', Int.floor_intCast]
    unfold phiFlat; dsimp only; rw [hfl, heq]
    rw [show -thetaWall0 + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) - ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) = -thetaWall0 by ring,
      show -thetaWall0 + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) - (k : ℝ) * (2 * Real.pi) = 2 * Real.pi - thetaWall0 by push_cast; ring,
      (phiFlat0_bdy p).1, (phiFlat0_bdy p).2.2.2.2]
    push_cast; ring
  · have hfl : ⌊(θ + thetaWall0) / (2 * Real.pi)⌋ = k := by
      rw [Int.floor_eq_iff]
      exact ⟨(le_div_iff₀ h2pi).mpr (by linarith [hθ.1]), (div_lt_iff₀ h2pi).mpr (by push_cast at hlt; linarith)⟩
    unfold phiFlat; dsimp only; rw [hfl]

lemma phiFlat_add_two_pi (p : ℕ) (θ : ℝ) :
    phiFlat p (θ + 2 * Real.pi) = phiFlat p θ + ((4 * p + 1 : ℕ) : ℝ) * Real.pi := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hfl : ⌊(θ + 2 * Real.pi + thetaWall0) / (2 * Real.pi)⌋ = ⌊(θ + thetaWall0) / (2 * Real.pi)⌋ + 1 := by
    rw [show (θ + 2 * Real.pi + thetaWall0) / (2 * Real.pi) = (θ + thetaWall0) / (2 * Real.pi) + 1 by field_simp [h2pi.ne']; ring,
      Int.floor_add_one]
  unfold phiFlat; dsimp only; rw [hfl]
  rw [show θ + 2 * Real.pi - ((⌊(θ + thetaWall0) / (2 * Real.pi)⌋ + 1 : ℤ) : ℝ) * (2 * Real.pi) =
      θ - (⌊(θ + thetaWall0) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) by push_cast; ring]
  push_cast; ring

lemma psiFlat_add_two_pi (p : ℕ) (θ : ℝ) : psiFlat p (θ + 2 * Real.pi) = psiFlat p θ := by
  unfold psiFlat; rw [phiFlat_add_two_pi]; ring

lemma psiFlat_add_int_two_pi (p : ℕ) (k : ℤ) (θ : ℝ) :
    psiFlat p (θ + (k : ℝ) * (2 * Real.pi)) = psiFlat p θ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show θ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) = (θ + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring,
      psiFlat_add_two_pi, ih]
  | pred n ih =>
    have h := psiFlat_add_two_pi p (θ + (((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)))
    rw [show θ + (((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
      θ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, ih] at h
    exact h.symm

lemma continuous_psiFlat (p : ℕ) : Continuous (psiFlat p) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hphi_c : Continuous (phiFlat p) := continuous_iff_continuousAt.mpr fun θ₀ => by
    set k : ℤ := ⌊(θ₀ + thetaWall0) / (2 * Real.pi)⌋
    have hlo : -thetaWall0 + (k : ℝ) * (2 * Real.pi) ≤ θ₀ := by
      have := (le_div_iff₀ h2pi).mp (Int.floor_le ((θ₀ + thetaWall0) / (2 * Real.pi))); linarith
    have hhi : θ₀ < -thetaWall0 + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
      have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((θ₀ + thetaWall0) / (2 * Real.pi))); push_cast; linarith
    have hseg : ∀ m : ℤ, ContinuousOn (phiFlat p)
        (Set.Icc (-thetaWall0 + (m : ℝ) * (2 * Real.pi)) (-thetaWall0 + ((m + 1 : ℤ) : ℝ) * (2 * Real.pi))) := fun m => by
      have hcomp : ContinuousOn (fun θ : ℝ => phiFlat0 p (θ - (m : ℝ) * (2 * Real.pi)) + (m : ℝ) * (((4 * p + 1 : ℕ) : ℝ) * Real.pi))
          (Set.Icc (-thetaWall0 + (m : ℝ) * (2 * Real.pi)) (-thetaWall0 + ((m + 1 : ℤ) : ℝ) * (2 * Real.pi))) :=
        ((continuousOn_phiFlat0 p).comp (continuous_id.sub continuous_const).continuousOn fun θ hθ => by
          dsimp only [Set.mem_Icc, Pi.sub_apply, id_eq]
          have h2 : θ ≤ -thetaWall0 + ((m : ℝ) + 1) * (2 * Real.pi) := by simpa using hθ.2
          exact ⟨by linarith [hθ.1], by linarith⟩).add continuousOn_const
      exact hcomp.congr fun θ hθ => phiFlat_eq_on_Icc p m hθ
    have h2seg : ContinuousOn (phiFlat p)
        (Set.Icc (-thetaWall0 + ((k - 1 : ℤ) : ℝ) * (2 * Real.pi)) (-thetaWall0 + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi))) := by
      rw [show Set.Icc (-thetaWall0 + ((k - 1 : ℤ) : ℝ) * (2 * Real.pi)) (-thetaWall0 + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi)) =
          Set.Icc (-thetaWall0 + ((k - 1 : ℤ) : ℝ) * (2 * Real.pi)) (-thetaWall0 + (((k - 1) + 1 : ℤ) : ℝ) * (2 * Real.pi)) ∪
          Set.Icc (-thetaWall0 + (k : ℝ) * (2 * Real.pi)) (-thetaWall0 + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi)) by
        rw [sub_add_cancel]; exact (Set.Icc_union_Icc_eq_Icc (by push_cast; linarith) (by push_cast; linarith)).symm]
      exact ContinuousOn.union_of_isClosed (hseg (k - 1)) (hseg k) isClosed_Icc isClosed_Icc
    exact h2seg.continuousAt (Icc_mem_nhds (by push_cast; linarith) hhi)
  exact (continuous_const.mul continuous_id).sub hphi_c

noncomputable def torusTwist (ψ : ℝ → ℝ) (s : ℝ) (q : R3) : R3 :=
  let r := Real.sqrt (q 0 ^ 2 + q 1 ^ 2)
  let d := Real.sqrt ((r - 2) ^ 2 + q 2 ^ 2)
  let b := min (1 : ℝ) (max 0 (3 - 2 * d))
  if b = 0 then q
  else
    let θ := Complex.arg ⟨q 0, q 1⟩
    let α := s * b * ψ θ
    let dr := (r - 2) * Real.cos α - q 2 * Real.sin α
    let z' := (r - 2) * Real.sin α + q 2 * Real.cos α
    mkPt ((2 + dr) * Real.cos θ) ((2 + dr) * Real.sin θ) z'

private lemma arg_polar_exists_int {r θ : ℝ} (hr : 0 < r) :
    ∃ k : ℤ, Complex.arg (⟨r * Real.cos θ, r * Real.sin θ⟩ : ℂ) = θ + (k : ℝ) * (2 * Real.pi) := by
  have hcmplx : (⟨r * Real.cos θ, r * Real.sin θ⟩ : ℂ) = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hcmplx, Complex.arg_real_mul _ hr]
  have h2 : Complex.exp ((Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    simpa [Complex.norm_exp_ofReal_mul_I θ] using Complex.norm_mul_exp_arg_mul_I (Complex.exp ((θ : ℂ) * Complex.I))
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h2
  have hIm := congrArg Complex.im hk; simp [Complex.mul_im, Complex.mul_re] at hIm
  exact ⟨k, by linarith⟩

lemma torusTwist_polar {ψ : ℝ → ℝ} (hper : ∀ k : ℤ, ∀ θ, ψ (θ + (k : ℝ) * (2 * Real.pi)) = ψ θ)
    (s : ℝ) {r θ z : ℝ} (hr : 0 < r) :
    let d := Real.sqrt ((r - 2) ^ 2 + z ^ 2)
    let b := min (1 : ℝ) (max 0 (3 - 2 * d))
    let α := s * b * ψ θ
    torusTwist ψ s (mkPt (r * Real.cos θ) (r * Real.sin θ) z) =
      mkPt ((2 + ((r - 2) * Real.cos α - z * Real.sin α)) * Real.cos θ)
           ((2 + ((r - 2) * Real.cos α - z * Real.sin α)) * Real.sin θ)
           ((r - 2) * Real.sin α + z * Real.cos α) := by
  have hrad : Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r := by
    rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) by ring,
      Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hr.le]
  obtain ⟨k, hk⟩ := arg_polar_exists_int (θ := θ) hr
  set q : R3 := mkPt (r * Real.cos θ) (r * Real.sin θ) z
  have h0 : q 0 = r * Real.cos θ := rfl
  have h1 : q 1 = r * Real.sin θ := rfl
  have h2 : q 2 = z := rfl
  dsimp only; unfold torusTwist; dsimp only
  rw [h0, h1, h2, hrad]
  by_cases hb : min (1 : ℝ) (max 0 (3 - 2 * Real.sqrt ((r - 2) ^ 2 + z ^ 2))) = 0
  · simp only [hb, ↓reduceIte, mul_zero, zero_mul, Real.cos_zero, Real.sin_zero,
      mul_one, sub_zero, zero_add, add_sub_cancel, q]
  · simp only [hb, ↓reduceIte, hk, hper k θ, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma torusTwist_inv {ψ : ℝ → ℝ} (hper : ∀ k : ℤ, ∀ θ, ψ (θ + (k : ℝ) * (2 * Real.pi)) = ψ θ)
    (s : ℝ) (q : R3) : torusTwist ψ (-s) (torusTwist ψ s q) = q := by
  set r := Real.sqrt (q 0 ^ 2 + q 1 ^ 2)
  set d := Real.sqrt ((r - 2) ^ 2 + q 2 ^ 2)
  set b := min (1 : ℝ) (max 0 (3 - 2 * d))
  by_cases hb : b = 0
  · have hq : torusTwist ψ s q = q := by unfold torusTwist; dsimp only; simp [r, d, b, hb]
    rw [hq]; unfold torusTwist; dsimp only; simp [r, d, b, hb]
  · have hd_lt : d < (3 : ℝ) / 2 := by
      by_contra hge; push Not at hge
      exact hb (by dsimp [b]; rw [max_eq_left (by linarith), min_eq_right zero_le_one])
    have hr_pos : 0 < r := by
      by_contra hle; push Not at hle
      have hr0 : r = 0 := le_antisymm hle (Real.sqrt_nonneg _)
      have h2d : 2 ≤ d := by
        dsimp [d]; rw [hr0]
        calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt ((0 - 2) ^ 2 + q 2 ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (q 2)])
      linarith
    have hzn : ‖(⟨q 0, q 1⟩ : ℂ)‖ = r := Complex.norm_eq_sqrt_sq_add_sq _
    have hne : (⟨q 0, q 1⟩ : ℂ) ≠ 0 := fun h => hr_pos.ne' (by rw [← hzn, h, norm_zero])
    set θ := Complex.arg ⟨q 0, q 1⟩
    have hq_eq : q = mkPt (r * Real.cos θ) (r * Real.sin θ) (q 2) := by
      ext i; fin_cases i
      · change q 0 = r * Real.cos θ; rw [Complex.cos_arg hne, hzn]; exact (mul_div_cancel₀ _ hr_pos.ne').symm
      · change q 1 = r * Real.sin θ; rw [Complex.sin_arg, hzn]; exact (mul_div_cancel₀ _ hr_pos.ne').symm
      · rfl
    set α := s * b * ψ θ
    set dr := (r - 2) * Real.cos α - q 2 * Real.sin α
    set z' := (r - 2) * Real.sin α + q 2 * Real.cos α
    have hd_sq : dr ^ 2 + z' ^ 2 = (r - 2) ^ 2 + q 2 ^ 2 := by
      dsimp [dr, z']; linear_combination ((r - 2) ^ 2 + q 2 ^ 2) * Real.cos_sq_add_sin_sq α
    have hd_eq : Real.sqrt (dr ^ 2 + z' ^ 2) = d := by rw [hd_sq]
    have hdr_lt : |dr| < (3 : ℝ) / 2 := by
      have h1 : |dr| ≤ d := by
        rw [← Real.sqrt_sq_eq_abs, ← hd_eq]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z'])
      linarith
    have hr'_pos : 0 < 2 + dr := by linarith [(abs_lt.mp hdr_lt).1]
    have hstep1 : torusTwist ψ s q = mkPt ((2 + dr) * Real.cos θ) ((2 + dr) * Real.sin θ) z' := by
      conv_lhs => rw [hq_eq]
      exact torusTwist_polar hper s hr_pos
    rw [hstep1, torusTwist_polar hper (-s) hr'_pos]
    have hd'_eq : Real.sqrt ((2 + dr - 2) ^ 2 + z' ^ 2) = d := by rw [show 2 + dr - 2 = dr by ring, hd_eq]
    rw [hd'_eq]
    have hαn : -s * b * ψ θ = -α := by dsimp [α]; ring
    rw [show min (1 : ℝ) (max 0 (3 - 2 * d)) = b from rfl, hαn, Real.cos_neg, Real.sin_neg]
    rw [hq_eq]
    have hr_rec : 2 + ((2 + dr - 2) * Real.cos α - z' * -Real.sin α) = r := by
      dsimp [dr, z']; linear_combination (r - 2) * Real.cos_sq_add_sin_sq α
    have hz_rec : (2 + dr - 2) * -Real.sin α + z' * Real.cos α = q 2 := by
      dsimp [dr, z']; linear_combination q 2 * Real.cos_sq_add_sin_sq α
    rw [hr_rec, hz_rec]

private lemma continuous_torusTwist {ψ : ℝ → ℝ} (hψc : Continuous ψ)
    (hper : ∀ k : ℤ, ∀ θ, ψ (θ + (k : ℝ) * (2 * Real.pi)) = ψ θ) :
    Continuous (Function.uncurry (torusTwist ψ)) := by
  refine continuous_iff_continuousAt.mpr fun ⟨s₀, q₀⟩ => ?_
  have hr_c : Continuous (fun p : ℝ × R3 => Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2)) :=
    ((((continuous_proj3 0).comp continuous_snd).pow 2).add (((continuous_proj3 1).comp continuous_snd).pow 2)).sqrt
  have hd_c : Continuous (fun p : ℝ × R3 => Real.sqrt ((Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) - 2) ^ 2 + p.2 2 ^ 2)) :=
    (((hr_c.sub continuous_const).pow 2).add (((continuous_proj3 2).comp continuous_snd).pow 2)).sqrt
  have hb_c : Continuous (fun p : ℝ × R3 => min (1 : ℝ) (max 0 (3 - 2 * Real.sqrt ((Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) - 2) ^ 2 + p.2 2 ^ 2)))) :=
    continuous_const.min (continuous_const.max (continuous_const.sub (continuous_const.mul hd_c)))
  by_cases hr0 : Real.sqrt (q₀ 0 ^ 2 + q₀ 1 ^ 2) < (1 : ℝ) / 2
  · refine continuousAt_snd.congr ?_
    filter_upwards [(isOpen_lt hr_c continuous_const).mem_nhds (x := (s₀, q₀)) hr0] with ⟨s, q⟩ hlt
    change Real.sqrt (q 0 ^ 2 + q 1 ^ 2) < (1 : ℝ) / 2 at hlt
    have hd_gt : (3 : ℝ) / 2 < Real.sqrt ((Real.sqrt (q 0 ^ 2 + q 1 ^ 2) - 2) ^ 2 + q 2 ^ 2) := by
      have h1 : (3 : ℝ) / 2 < 2 - Real.sqrt (q 0 ^ 2 + q 1 ^ 2) := by linarith
      have hsq : ((3 : ℝ) / 2) ^ 2 < (Real.sqrt (q 0 ^ 2 + q 1 ^ 2) - 2) ^ 2 + q 2 ^ 2 := by
        nlinarith [sq_nonneg (q 2)]
      rw [show (3 : ℝ) / 2 = Real.sqrt (((3 : ℝ) / 2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt (by norm_num) hsq
    have hb0 : min (1 : ℝ) (max 0 (3 - 2 * Real.sqrt ((Real.sqrt (q 0 ^ 2 + q 1 ^ 2) - 2) ^ 2 + q 2 ^ 2))) = 0 := by
      rw [max_eq_left (by linarith), min_eq_right zero_le_one]
    simp [Function.uncurry, torusTwist, hb0]
  · push Not at hr0
    have hr_pos : 0 < Real.sqrt (q₀ 0 ^ 2 + q₀ 1 ^ 2) := by linarith
    have hmk : ∀ (ang : ℝ × R3 → ℝ), ContinuousAt ang (s₀, q₀) →
        ContinuousAt (fun p : ℝ × R3 =>
          let r := Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2)
          let b := min (1 : ℝ) (max 0 (3 - 2 * Real.sqrt ((r - 2) ^ 2 + p.2 2 ^ 2)))
          let α := p.1 * b * ψ (ang p)
          let dr := (r - 2) * Real.cos α - p.2 2 * Real.sin α
          let z' := (r - 2) * Real.sin α + p.2 2 * Real.cos α
          mkPt ((2 + dr) * Real.cos (ang p)) ((2 + dr) * Real.sin (ang p)) z') (s₀, q₀) := fun ang hang => by
      have hα := (continuous_fst.continuousAt.mul hb_c.continuousAt).mul (hψc.continuousAt.comp hang)
      have hca := Real.continuous_cos.continuousAt.comp hα
      have hsa := Real.continuous_sin.continuousAt.comp hα
      have hz : ContinuousAt (fun p : ℝ × R3 => p.2 2) (s₀, q₀) :=
        ((continuous_proj3 2).comp continuous_snd).continuousAt
      have hdr := ((hr_c.continuousAt.sub (continuousAt_const (y := (2 : ℝ)))).mul hca).sub (hz.mul hsa)
      have hz' := ((hr_c.continuousAt.sub (continuousAt_const (y := (2 : ℝ)))).mul hsa).add (hz.mul hca)
      have hpi : ContinuousAt (fun p : ℝ × R3 =>
          ![(2 + ((Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) - 2) * Real.cos (p.1 * min (1 : ℝ) (max 0 (3 - 2 * Real.sqrt ((Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) - 2) ^ 2 + p.2 2 ^ 2))) * ψ (ang p)) -
              p.2 2 * Real.sin (p.1 * min (1 : ℝ) (max 0 (3 - 2 * Real.sqrt ((Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) - 2) ^ 2 + p.2 2 ^ 2))) * ψ (ang p)))) * Real.cos (ang p),
            (2 + ((Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) - 2) * Real.cos (p.1 * min (1 : ℝ) (max 0 (3 - 2 * Real.sqrt ((Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) - 2) ^ 2 + p.2 2 ^ 2))) * ψ (ang p)) -
              p.2 2 * Real.sin (p.1 * min (1 : ℝ) (max 0 (3 - 2 * Real.sqrt ((Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) - 2) ^ 2 + p.2 2 ^ 2))) * ψ (ang p)))) * Real.sin (ang p),
            (Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) - 2) * Real.sin (p.1 * min (1 : ℝ) (max 0 (3 - 2 * Real.sqrt ((Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) - 2) ^ 2 + p.2 2 ^ 2))) * ψ (ang p)) +
              p.2 2 * Real.cos (p.1 * min (1 : ℝ) (max 0 (3 - 2 * Real.sqrt ((Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) - 2) ^ 2 + p.2 2 ^ 2))) * ψ (ang p))]) (s₀, q₀) := by
        rw [continuousAt_pi]; intro i; fin_cases i
        · exact ((continuousAt_const (y := (2 : ℝ))).add hdr).mul (Real.continuous_cos.continuousAt.comp hang)
        · exact ((continuousAt_const (y := (2 : ℝ))).add hdr).mul (Real.continuous_sin.continuousAt.comp hang)
        · exact hz'
      unfold mkPt
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.continuousAt.comp hpi
    have hformula : ∀ (p : ℝ × R3) (θ : ℝ), 0 < Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) →
        (∃ k : ℤ, Complex.arg (⟨p.2 0, p.2 1⟩ : ℂ) = θ + (k : ℝ) * (2 * Real.pi)) →
        let r := Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2)
        let b := min (1 : ℝ) (max 0 (3 - 2 * Real.sqrt ((r - 2) ^ 2 + p.2 2 ^ 2)))
        let α := p.1 * b * ψ θ
        let dr := (r - 2) * Real.cos α - p.2 2 * Real.sin α
        let z' := (r - 2) * Real.sin α + p.2 2 * Real.cos α
        mkPt ((2 + dr) * Real.cos θ) ((2 + dr) * Real.sin θ) z' = torusTwist ψ p.1 p.2 := fun p θ hrp ⟨k, hk⟩ => by
      dsimp only; unfold torusTwist; dsimp only
      by_cases hb : min (1 : ℝ) (max 0 (3 - 2 * Real.sqrt ((Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) - 2) ^ 2 + p.2 2 ^ 2))) = 0
      · simp only [hb, ↓reduceIte, mul_zero, zero_mul, Real.cos_zero, Real.sin_zero,
          mul_one, sub_zero, zero_add, add_sub_cancel]
        have hzn : ‖(⟨p.2 0, p.2 1⟩ : ℂ)‖ = Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) := Complex.norm_eq_sqrt_sq_add_sq _
        have hne : (⟨p.2 0, p.2 1⟩ : ℂ) ≠ 0 := fun h => hrp.ne' (by rw [← hzn, h, norm_zero])
        have h0 : Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) * Real.cos θ = p.2 0 := by
          have hc : Real.cos θ = Real.cos (Complex.arg ⟨p.2 0, p.2 1⟩) := by rw [hk, Real.cos_add_int_mul_two_pi]
          rw [hc, Complex.cos_arg hne, hzn]; exact mul_div_cancel₀ _ hrp.ne'
        have h1 : Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) * Real.sin θ = p.2 1 := by
          have hs : Real.sin θ = Real.sin (Complex.arg ⟨p.2 0, p.2 1⟩) := by rw [hk, Real.sin_add_int_mul_two_pi]
          rw [hs, Complex.sin_arg, hzn]; exact mul_div_cancel₀ _ hrp.ne'
        rw [h0, h1]
        ext i; fin_cases i <;> rfl
      · simp only [hb, ↓reduceIte, hk, hper k θ, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    by_cases hbr : 0 < q₀ 0 ∨ q₀ 1 ≠ 0
    · have hcm : Continuous (fun p : ℝ × R3 => (⟨p.2 0, p.2 1⟩ : ℂ)) :=
        Complex.equivRealProdCLM.symm.continuous.comp (((continuous_proj3 0).comp continuous_snd).prodMk ((continuous_proj3 1).comp continuous_snd))
      have hang : ContinuousAt (fun p : ℝ × R3 => Complex.arg ⟨p.2 0, p.2 1⟩) (s₀, q₀) :=
        (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr hbr)).comp (f := fun p : ℝ × R3 => (⟨p.2 0, p.2 1⟩ : ℂ)) hcm.continuousAt
      refine (hmk _ hang).congr ?_
      filter_upwards [(isOpen_lt continuous_const hr_c).mem_nhds (x := (s₀, q₀)) hr_pos] with p hp
      exact hformula p (Complex.arg ⟨p.2 0, p.2 1⟩) hp ⟨0, by simp⟩
    · push Not at hbr
      have hx_neg : q₀ 0 < 0 := lt_of_le_of_ne hbr.1 fun h => by
        have : Real.sqrt (q₀ 0 ^ 2 + q₀ 1 ^ 2) = 0 := by rw [h, hbr.2]; simp
        linarith
      have hcm : Continuous (fun p : ℝ × R3 => (⟨-p.2 0, -p.2 1⟩ : ℂ)) :=
        Complex.equivRealProdCLM.symm.continuous.comp ((((continuous_proj3 0).comp continuous_snd).neg).prodMk (((continuous_proj3 1).comp continuous_snd).neg))
      have hang : ContinuousAt (fun p : ℝ × R3 => Complex.arg ⟨-p.2 0, -p.2 1⟩ + Real.pi) (s₀, q₀) :=
        ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl (by dsimp; linarith)))).comp
          (f := fun p : ℝ × R3 => (⟨-p.2 0, -p.2 1⟩ : ℂ)) hcm.continuousAt).add continuousAt_const
      refine (hmk _ hang).congr ?_
      filter_upwards [(isOpen_lt ((continuous_proj3 0).comp continuous_snd) continuous_const).mem_nhds hx_neg] with p hp
      change p.2 0 < 0 at hp
      have hrp : 0 < Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (p.2 1)])
      refine hformula p (Complex.arg ⟨-p.2 0, -p.2 1⟩ + Real.pi) hrp ?_
      set z : ℂ := ⟨p.2 0, p.2 1⟩; set w : ℂ := ⟨-p.2 0, -p.2 1⟩
      have hzw : z = -w := by apply Complex.ext <;> simp [z, w]
      have hzn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by rw [Complex.norm_eq_sqrt_sq_add_sq]; exact hrp.ne')
      have hexp : Complex.exp ((Complex.arg z : ℂ) * Complex.I) = Complex.exp (((Complex.arg w + Real.pi : ℝ) : ℂ) * Complex.I) :=
        mul_left_cancel₀ hzn (by
          calc (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := Complex.norm_mul_exp_arg_mul_I z
            _ = -w := hzw
            _ = -((‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I)) := by rw [Complex.norm_mul_exp_arg_mul_I w]
            _ = (‖z‖ : ℂ) * Complex.exp (((Complex.arg w + Real.pi : ℝ) : ℂ) * Complex.I) := by
                rw [show ‖w‖ = ‖z‖ by rw [hzw, norm_neg], Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring)
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      have hIm := congrArg Complex.im hk; simp [Complex.mul_im, Complex.mul_re] at hIm
      exact ⟨k, by linarith⟩

private lemma torusTwist_zero {ψ : ℝ → ℝ}
    (hper : ∀ k : ℤ, ∀ θ, ψ (θ + (k : ℝ) * (2 * Real.pi)) = ψ θ) (q : R3) :
    torusTwist ψ 0 q = q := by
  by_cases hr0 : q 0 = 0 ∧ q 1 = 0
  · have hd : 2 ≤ Real.sqrt ((Real.sqrt (q 0 ^ 2 + q 1 ^ 2) - 2) ^ 2 + q 2 ^ 2) := by
      rw [hr0.1, hr0.2]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_zero, zero_sub]
      calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt ((-2) ^ 2 + q 2 ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (q 2)])
    have hb0 : min (1 : ℝ) (max 0 (3 - 2 * Real.sqrt ((Real.sqrt (q 0 ^ 2 + q 1 ^ 2) - 2) ^ 2 + q 2 ^ 2))) = 0 := by
      rw [max_eq_left (by linarith), min_eq_right zero_le_one]
    unfold torusTwist; dsimp only; simp [hb0]
  · have hrp : 0 < Real.sqrt (q 0 ^ 2 + q 1 ^ 2) := Real.sqrt_pos.mpr (by
      by_contra hle; push Not at hle
      exact hr0 ⟨by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)], by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]⟩)
    have hzn : ‖(⟨q 0, q 1⟩ : ℂ)‖ = Real.sqrt (q 0 ^ 2 + q 1 ^ 2) := Complex.norm_eq_sqrt_sq_add_sq _
    have hne : (⟨q 0, q 1⟩ : ℂ) ≠ 0 := fun h => hrp.ne' (by rw [← hzn, h, norm_zero])
    have hq : q = mkPt (Real.sqrt (q 0 ^ 2 + q 1 ^ 2) * Real.cos (Complex.arg ⟨q 0, q 1⟩))
        (Real.sqrt (q 0 ^ 2 + q 1 ^ 2) * Real.sin (Complex.arg ⟨q 0, q 1⟩)) (q 2) := by
      ext i; fin_cases i
      · change q 0 = _; rw [Complex.cos_arg hne, hzn]; exact (mul_div_cancel₀ _ hrp.ne').symm
      · change q 1 = _; rw [Complex.sin_arg, hzn]; exact (mul_div_cancel₀ _ hrp.ne').symm
      · rfl
    conv_lhs => rw [hq]
    rw [torusTwist_polar hper 0 hrp]
    simp only [zero_mul, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero, zero_add, add_sub_cancel]
    exact hq.symm

lemma ambientIsotopic_torusTwist {ψ : ℝ → ℝ} (hψc : Continuous ψ)
    (hper : ∀ k : ℤ, ∀ θ, ψ (θ + (k : ℝ) * (2 * Real.pi)) = ψ θ) (S : Set R3) :
    AmbientIsotopic S (torusTwist ψ 1 '' S) := by
  have hcont : Continuous (Function.uncurry (torusTwist ψ)) := continuous_torusTwist hψc hper
  refine ambientIsotopic_of_family (torusTwist ψ) (fun s => torusTwist ψ (-s)) hcont ?_
    (torusTwist_zero hper) (fun s _ q => torusTwist_inv hper s q) ?_ S
  · intro s _
    have hc : Continuous (fun q : R3 => Function.uncurry (torusTwist ψ) (-s, q)) :=
      hcont.comp ((continuous_const (y := -s)).prodMk continuous_id)
    exact hc
  · intro s _ q
    have h := torusTwist_inv hper (-s) q
    rwa [neg_neg] at h

private lemma torusTwist_on_torus (p : ℕ) (θ φ : ℝ) :
    torusTwist (psiFlat p) 1 (mkPt ((2 + Real.cos φ) * Real.cos θ) ((2 + Real.cos φ) * Real.sin θ) (Real.sin φ)) =
      mkPt ((2 + Real.cos (φ + psiFlat p θ)) * Real.cos θ) ((2 + Real.cos (φ + psiFlat p θ)) * Real.sin θ)
        (Real.sin (φ + psiFlat p θ)) := by
  have hr : 0 < 2 + Real.cos φ := by linarith [Real.neg_one_le_cos φ]
  rw [torusTwist_polar (psiFlat_add_int_two_pi p) 1 hr]
  have hd : Real.sqrt ((2 + Real.cos φ - 2) ^ 2 + Real.sin φ ^ 2) = 1 := by
    rw [show 2 + Real.cos φ - 2 = Real.cos φ by ring, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  rw [hd, show min (1 : ℝ) (max 0 (3 - 2 * 1)) = 1 by norm_num, one_mul, one_mul,
    show 2 + Real.cos φ - 2 = Real.cos φ by ring,
    show Real.cos φ * Real.cos (psiFlat p θ) - Real.sin φ * Real.sin (psiFlat p θ) = Real.cos (φ + psiFlat p θ) by rw [Real.cos_add],
    show Real.cos φ * Real.sin (psiFlat p θ) + Real.sin φ * Real.cos (psiFlat p θ) = Real.sin (φ + psiFlat p θ) by rw [Real.sin_add]; ring]

private lemma toLp2_vec3_eq {a b c a' b' c' : ℝ} (ha : a = a') (hb : b = b') (hc : c = c') :
    WithLp.toLp 2 ![a, b, c] = WithLp.toLp 2 ![a', b', c'] := by
  subst ha hb hc; rfl

private lemma stdTorusKnot_odd_shift (p : ℕ) (t : ℝ) :
    stdTorusKnot (4 * p + 1) (t + Real.pi) =
      WithLp.toLp 2 ![(2 - Real.cos (((4 * p + 1 : ℕ) : ℝ) * t)) * Real.cos (2 * t),
                      (2 - Real.cos (((4 * p + 1 : ℕ) : ℝ) * t)) * Real.sin (2 * t),
                      -Real.sin (((4 * p + 1 : ℕ) : ℝ) * t)] := by
  unfold stdTorusKnot
  have hct : ((4 * p + 1 : ℕ) : ℝ) * (t + Real.pi) =
      (((4 * p + 1 : ℕ) : ℝ) * t + Real.pi) + ((2 * p : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  have h2t : 2 * (t + Real.pi) = 2 * t + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [hct, h2t, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_add_pi, Real.sin_add_pi]
  exact toLp2_vec3_eq (by ring) (by ring) (by ring)

private lemma phiFlat_R_eval (p : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    phiFlat p (Real.arctan (y / 2)) = Real.pi * (p : ℝ) * y := by
  have hθ0 := thetaWall0_pos; have hθ1 := thetaWall0_lt_pi_fourth
  have hlo : -thetaWall0 ≤ Real.arctan (y / 2) := by
    rw [thetaWall0, ← Real.arctan_neg]; exact Real.arctan_mono (by linarith [hy.1])
  have hhi : Real.arctan (y / 2) ≤ thetaWall0 := Real.arctan_mono (by linarith [hy.2])
  rw [phiFlat_eq_on_Icc p 0 ⟨by push_cast; linarith, by push_cast; linarith⟩]
  simp only [Int.cast_zero, zero_mul, sub_zero, add_zero, phiFlat0, hhi, ↓reduceIte, Real.tan_arctan]; ring

private lemma phiFlat_T_eval (p : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    phiFlat p (thetaWall0 + u * (Real.pi - 2 * thetaWall0)) = Real.pi * (p : ℝ) + Real.pi * u := by
  have hθ0 := thetaWall0_pos; have hθ1 := thetaWall0_lt_pi_fourth
  have hspan : 0 < Real.pi - 2 * thetaWall0 := by linarith
  set θ := thetaWall0 + u * (Real.pi - 2 * thetaWall0)
  have hge : thetaWall0 ≤ θ := by dsimp [θ]; nlinarith [hu.1]
  have hle : θ ≤ Real.pi - thetaWall0 := by dsimp [θ]; nlinarith [hu.2]
  rw [phiFlat_eq_on_Icc p 0 ⟨by push_cast; linarith, by push_cast; linarith⟩]
  simp only [Int.cast_zero, zero_mul, sub_zero, add_zero, phiFlat0]
  by_cases h1 : θ ≤ thetaWall0
  · have hu0 : u = 0 := by dsimp [θ] at h1; nlinarith [hu.1]
    subst hu0; simp [θ, tan_thetaWall0]
  · simp only [h1, hle, ↓reduceIte, θ, add_sub_cancel_left, mul_div_cancel_right₀ _ hspan.ne']

private lemma phiFlat_L_eval (p : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    phiFlat p (Real.pi + Real.arctan (-y / 2)) = ((2 * p + 1 : ℕ) : ℝ) * Real.pi - Real.pi * (p : ℝ) * y := by
  have hθ0 := thetaWall0_pos; have hθ1 := thetaWall0_lt_pi_fourth
  have hspan : 0 < Real.pi - 2 * thetaWall0 := by linarith
  have hlo : -thetaWall0 ≤ Real.arctan (-y / 2) := by
    rw [thetaWall0, ← Real.arctan_neg]; exact Real.arctan_mono (by linarith [hy.2])
  have hhi : Real.arctan (-y / 2) ≤ thetaWall0 := Real.arctan_mono (by linarith [hy.1])
  set θ := Real.pi + Real.arctan (-y / 2)
  rw [phiFlat_eq_on_Icc p 0 ⟨by push_cast; linarith, by push_cast; linarith⟩]
  simp only [Int.cast_zero, zero_mul, sub_zero, add_zero, phiFlat0,
    show ¬ θ ≤ thetaWall0 by dsimp [θ]; linarith, show θ ≤ Real.pi + thetaWall0 by dsimp [θ]; linarith, ↓reduceIte]
  by_cases h2 : θ ≤ Real.pi - thetaWall0
  · have hy1 : y = 1 := by
      have heq : Real.arctan (-y / 2) = -thetaWall0 := by dsimp [θ] at h2; linarith
      have ht := congrArg Real.tan heq
      rw [Real.tan_arctan, Real.tan_neg, tan_thetaWall0] at ht; linarith
    subst hy1
    simp only [h2, ↓reduceIte, show θ - thetaWall0 = Real.pi - 2 * thetaWall0 by dsimp [θ] at h2 ⊢; linarith,
      div_self hspan.ne']; push_cast; ring
  · simp only [h2, ↓reduceIte, θ, add_sub_cancel_left, Real.tan_arctan]; push_cast; ring

private lemma phiFlat_B_eval (p : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    phiFlat p (Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0)) = ((3 * p + 1 : ℕ) : ℝ) * Real.pi := by
  have hθ0 := thetaWall0_pos; have hθ1 := thetaWall0_lt_pi_fourth
  have hspan : 0 < Real.pi - 2 * thetaWall0 := by linarith
  set θ := Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0)
  have hge : Real.pi + thetaWall0 ≤ θ := by dsimp [θ]; nlinarith [hu.1]
  have hle : θ ≤ 2 * Real.pi - thetaWall0 := by dsimp [θ]; nlinarith [hu.2]
  rw [phiFlat_eq_on_Icc p 0 ⟨by push_cast; linarith, by push_cast; linarith⟩]
  simp only [Int.cast_zero, zero_mul, sub_zero, add_zero, phiFlat0,
    show ¬ θ ≤ thetaWall0 by linarith, show ¬ θ ≤ Real.pi - thetaWall0 by linarith, ↓reduceIte]
  by_cases h3 : θ ≤ Real.pi + thetaWall0
  · have heq : θ = Real.pi + thetaWall0 := le_antisymm h3 hge
    rw [heq]; simp only [le_rfl, ↓reduceIte, add_sub_cancel_left, tan_thetaWall0]; push_cast; ring
  · simp only [h3, ↓reduceIte]

private lemma torusTwist_part14 (m : ℕ) :
    let p' := m + m
    let c := 4 * p' + 1
    torusTwist (psiFlat p') 1 '' tubeRightIn p' = stdTorusKnot c '' Set.Icc (-(thetaWall0 / 2)) (thetaWall0 / 2) ∧
    torusTwist (psiFlat p') 1 '' topArc2 = stdTorusKnot c '' Set.Icc (thetaWall0 / 2) ((Real.pi - thetaWall0) / 2) ∧
    torusTwist (psiFlat p') 1 '' tubeLeftOut p' = stdTorusKnot c '' Set.Icc ((Real.pi - thetaWall0) / 2) ((Real.pi + thetaWall0) / 2) ∧
    torusTwist (psiFlat p') 1 '' botArcOutFlat = stdTorusKnot c '' Set.Icc ((Real.pi + thetaWall0) / 2) (Real.pi - thetaWall0 / 2) := by
  dsimp only
  set p' : ℕ := m + m
  set c : ℕ := 4 * p' + 1
  have hθ0 := thetaWall0_pos; have hθ1 := thetaWall0_lt_pi_fourth
  have hspan : 0 < Real.pi - 2 * thetaWall0 := by linarith
  have hphi_R : ∀ y ∈ Set.Icc (-1 : ℝ) 1, phiFlat p' (Real.arctan (y / 2)) = Real.pi * (p' : ℝ) * y := fun _ hy => phiFlat_R_eval p' hy
  have hphi_T : ∀ u ∈ Set.Icc (0 : ℝ) 1, phiFlat p' (thetaWall0 + u * (Real.pi - 2 * thetaWall0)) = Real.pi * (p' : ℝ) + Real.pi * u := fun _ hu => phiFlat_T_eval p' hu
  have hphi_L : ∀ y ∈ Set.Icc (-1 : ℝ) 1, phiFlat p' (Real.pi + Real.arctan (-y / 2)) = ((2 * p' + 1 : ℕ) : ℝ) * Real.pi - Real.pi * (p' : ℝ) * y := fun _ hy => phiFlat_L_eval p' hy
  have hphi_B : ∀ u ∈ Set.Icc (0 : ℝ) 1, phiFlat p' (Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0)) = ((3 * p' + 1 : ℕ) : ℝ) * Real.pi := fun _ hu => phiFlat_B_eval p' hu
  -- Helper: evaluate twist on (r = 2 + eps * cos φ, θ, z = eps * sin φ) when φ matches phiFlat(θ) mod 2π!
  have h1_img : torusTwist (psiFlat p') 1 '' tubeRightIn p' =
      stdTorusKnot c '' Set.Icc (-(thetaWall0 / 2)) (thetaWall0 / 2) := by
    ext q; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hr1 : 1 ≤ 2 + Real.cos (Real.pi * (p' : ℝ) * y) := by linarith [Real.neg_one_le_cos (Real.pi * (p' : ℝ) * y)]
      have hr3 : 2 + Real.cos (Real.pi * (p' : ℝ) * y) ≤ 3 := by linarith [Real.cos_le_one (Real.pi * (p' : ℝ) * y)]
      rw [hFan_right_tube hr1 hr3 hy.1 hy.2, torusTwist_on_torus]
      set θ := Real.arctan (y / 2)
      refine ⟨θ / 2, ⟨by have hlo : -thetaWall0 ≤ θ := by rw [thetaWall0, ← Real.arctan_neg]; exact Real.arctan_mono (by linarith [hy.1])
                         linarith,
                       by have hhi : θ ≤ thetaWall0 := Real.arctan_mono (by linarith [hy.2])
                          linarith⟩, ?_⟩
      unfold stdTorusKnot psiFlat
      rw [hphi_R y hy, show Real.pi * (p' : ℝ) * y + ((c : ℝ) / 2 * θ - Real.pi * (p' : ℝ) * y) = (c : ℝ) * (θ / 2) by ring,
        show 2 * (θ / 2) = θ by ring]
    · rintro ⟨t, ht, rfl⟩
      set y := 2 * Real.tan (2 * t)
      have h2t : 2 * t ∈ Set.Icc (-thetaWall0) thetaWall0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hy : y ∈ Set.Icc (-1 : ℝ) 1 := by
        have hlo : Real.tan (-thetaWall0) ≤ Real.tan (2 * t) :=
          Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith [h2t.1], by linarith [h2t.2]⟩ h2t.1
        have hhi : Real.tan (2 * t) ≤ Real.tan thetaWall0 :=
          Real.strictMonoOn_tan.monotoneOn ⟨by linarith [h2t.1], by linarith [h2t.2]⟩ ⟨by linarith, by linarith⟩ h2t.2
        rw [Real.tan_neg, tan_thetaWall0] at hlo; rw [tan_thetaWall0] at hhi
        exact ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
      have hat : Real.arctan (y / 2) = 2 * t := by
        dsimp [y]; rw [mul_div_cancel_left₀ _ two_ne_zero]; exact Real.arctan_tan (by linarith [h2t.1]) (by linarith [h2t.2])
      have hr1 : 1 ≤ 2 + Real.cos (Real.pi * (p' : ℝ) * y) := by linarith [Real.neg_one_le_cos (Real.pi * (p' : ℝ) * y)]
      have hr3 : 2 + Real.cos (Real.pi * (p' : ℝ) * y) ≤ 3 := by linarith [Real.cos_le_one (Real.pi * (p' : ℝ) * y)]
      refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
      rw [hFan_right_tube hr1 hr3 hy.1 hy.2, torusTwist_on_torus, hat]
      unfold stdTorusKnot psiFlat
      rw [← hat, hphi_R y hy, hat, show Real.pi * (p' : ℝ) * y + ((c : ℝ) / 2 * (2 * t) - Real.pi * (p' : ℝ) * y) = (c : ℝ) * t by ring]
  have h2_img : torusTwist (psiFlat p') 1 '' topArc2 =
      stdTorusKnot c '' Set.Icc (thetaWall0 / 2) ((Real.pi - thetaWall0) / 2) := by
    ext q; constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rw [torusTwist_on_torus]
      set θ := thetaWall0 + u * (Real.pi - 2 * thetaWall0)
      refine ⟨θ / 2, ⟨by dsimp [θ]; nlinarith [hu.1], by dsimp [θ]; nlinarith [hu.2]⟩, ?_⟩
      unfold stdTorusKnot psiFlat
      let kZ : ℤ := -(m : ℤ)
      rw [hphi_T u hu, show Real.pi * u + ((c : ℝ) / 2 * θ - (Real.pi * (p' : ℝ) + Real.pi * u)) =
            (c : ℝ) * (θ / 2) + (kZ : ℝ) * (2 * Real.pi) by dsimp [p', kZ]; push_cast; ring,
          Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, show 2 * (θ / 2) = θ by ring]
    · rintro ⟨t, ht, rfl⟩
      set u := (2 * t - thetaWall0) / (Real.pi - 2 * thetaWall0)
      have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [ht.1]) hspan.le, (div_le_one hspan).mpr (by linarith [ht.2])⟩
      have hθ : thetaWall0 + u * (Real.pi - 2 * thetaWall0) = 2 * t := by dsimp [u]; rw [div_mul_cancel₀ _ hspan.ne']; ring
      refine ⟨_, ⟨u, hu, rfl⟩, ?_⟩
      rw [torusTwist_on_torus, hθ]
      unfold stdTorusKnot psiFlat
      let kZ : ℤ := -(m : ℤ)
      rw [← hθ, hphi_T u hu, hθ,
          show Real.pi * u + ((c : ℝ) / 2 * (2 * t) - (Real.pi * (p' : ℝ) + Real.pi * u)) =
            (c : ℝ) * t + (kZ : ℝ) * (2 * Real.pi) by dsimp [p', kZ]; push_cast; ring,
          Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have h3_img : torusTwist (psiFlat p') 1 '' tubeLeftOut p' =
      stdTorusKnot c '' Set.Icc ((Real.pi - thetaWall0) / 2) ((Real.pi + thetaWall0) / 2) := by
    ext q; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hr1 : 1 ≤ 2 - Real.cos (Real.pi * (p' : ℝ) * y) := by linarith [Real.cos_le_one (Real.pi * (p' : ℝ) * y)]
      have hr3 : 2 - Real.cos (Real.pi * (p' : ℝ) * y) ≤ 3 := by linarith [Real.neg_one_le_cos (Real.pi * (p' : ℝ) * y)]
      rw [hFan_left_tube hr1 hr3 hy.1 hy.2]
      have hrep : mkPt ((2 - Real.cos (Real.pi * (p' : ℝ) * y)) * Real.cos (Real.pi + Real.arctan (-y / 2)))
          ((2 - Real.cos (Real.pi * (p' : ℝ) * y)) * Real.sin (Real.pi + Real.arctan (-y / 2))) (Real.sin (Real.pi * (p' : ℝ) * y)) =
          mkPt ((2 + Real.cos (Real.pi - Real.pi * (p' : ℝ) * y)) * Real.cos (Real.pi + Real.arctan (-y / 2)))
               ((2 + Real.cos (Real.pi - Real.pi * (p' : ℝ) * y)) * Real.sin (Real.pi + Real.arctan (-y / 2)))
               (Real.sin (Real.pi - Real.pi * (p' : ℝ) * y)) := by
        rw [Real.cos_pi_sub, Real.sin_pi_sub]; unfold mkPt; exact toLp2_vec3_eq (by ring) (by ring) rfl
      rw [hrep, torusTwist_on_torus]
      set θ := Real.pi + Real.arctan (-y / 2)
      refine ⟨θ / 2, ⟨by have hlo : -thetaWall0 ≤ Real.arctan (-y / 2) := by rw [thetaWall0, ← Real.arctan_neg]; exact Real.arctan_mono (by linarith [hy.2])
                         dsimp [θ]; linarith,
                       by have hhi : Real.arctan (-y / 2) ≤ thetaWall0 := Real.arctan_mono (by linarith [hy.1])
                          dsimp [θ]; linarith⟩, ?_⟩
      unfold stdTorusKnot psiFlat
      let kZ : ℤ := -(p' : ℤ)
      rw [hphi_L y hy, show Real.pi - Real.pi * (p' : ℝ) * y + ((c : ℝ) / 2 * θ - (((2 * p' + 1 : ℕ) : ℝ) * Real.pi - Real.pi * (p' : ℝ) * y)) =
            (c : ℝ) * (θ / 2) + (kZ : ℝ) * (2 * Real.pi) by dsimp [kZ]; push_cast; ring,
          Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, show 2 * (θ / 2) = θ by ring]
    · rintro ⟨t, ht, rfl⟩
      set y := -2 * Real.tan (2 * t - Real.pi)
      have h2t : 2 * t - Real.pi ∈ Set.Icc (-thetaWall0) thetaWall0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hy : y ∈ Set.Icc (-1 : ℝ) 1 := by
        have hlo : Real.tan (-thetaWall0) ≤ Real.tan (2 * t - Real.pi) :=
          Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith [h2t.1], by linarith [h2t.2]⟩ h2t.1
        have hhi : Real.tan (2 * t - Real.pi) ≤ Real.tan thetaWall0 :=
          Real.strictMonoOn_tan.monotoneOn ⟨by linarith [h2t.1], by linarith [h2t.2]⟩ ⟨by linarith, by linarith⟩ h2t.2
        rw [Real.tan_neg, tan_thetaWall0] at hlo; rw [tan_thetaWall0] at hhi
        exact ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
      have hat : Real.pi + Real.arctan (-y / 2) = 2 * t := by
        have : -y / 2 = Real.tan (2 * t - Real.pi) := by dsimp [y]; ring
        rw [this, Real.arctan_tan (by linarith [h2t.1]) (by linarith [h2t.2])]; ring
      have hr1 : 1 ≤ 2 - Real.cos (Real.pi * (p' : ℝ) * y) := by linarith [Real.cos_le_one (Real.pi * (p' : ℝ) * y)]
      have hr3 : 2 - Real.cos (Real.pi * (p' : ℝ) * y) ≤ 3 := by linarith [Real.neg_one_le_cos (Real.pi * (p' : ℝ) * y)]
      refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
      rw [hFan_left_tube hr1 hr3 hy.1 hy.2]
      have hrep : mkPt ((2 - Real.cos (Real.pi * (p' : ℝ) * y)) * Real.cos (Real.pi + Real.arctan (-y / 2)))
          ((2 - Real.cos (Real.pi * (p' : ℝ) * y)) * Real.sin (Real.pi + Real.arctan (-y / 2))) (Real.sin (Real.pi * (p' : ℝ) * y)) =
          mkPt ((2 + Real.cos (Real.pi - Real.pi * (p' : ℝ) * y)) * Real.cos (Real.pi + Real.arctan (-y / 2)))
               ((2 + Real.cos (Real.pi - Real.pi * (p' : ℝ) * y)) * Real.sin (Real.pi + Real.arctan (-y / 2)))
               (Real.sin (Real.pi - Real.pi * (p' : ℝ) * y)) := by
        rw [Real.cos_pi_sub, Real.sin_pi_sub]; unfold mkPt; exact toLp2_vec3_eq (by ring) (by ring) rfl
      rw [hrep, torusTwist_on_torus, hat]
      unfold stdTorusKnot psiFlat
      let kZ : ℤ := -(p' : ℤ)
      rw [← hat, hphi_L y hy, hat,
          show Real.pi - Real.pi * (p' : ℝ) * y + ((c : ℝ) / 2 * (2 * t) - (((2 * p' + 1 : ℕ) : ℝ) * Real.pi - Real.pi * (p' : ℝ) * y)) =
            (c : ℝ) * t + (kZ : ℝ) * (2 * Real.pi) by dsimp [kZ]; push_cast; ring,
          Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have h4_img : torusTwist (psiFlat p') 1 '' botArcOutFlat =
      stdTorusKnot c '' Set.Icc ((Real.pi + thetaWall0) / 2) (Real.pi - thetaWall0 / 2) := by
    ext q; constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      set θ := Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0)
      have hrep : WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0] =
          mkPt ((2 + Real.cos Real.pi) * Real.cos θ) ((2 + Real.cos Real.pi) * Real.sin θ) (Real.sin Real.pi) := by
        rw [Real.cos_pi, Real.sin_pi]; exact toLp2_vec3_eq (by ring) (by ring) rfl
      rw [hrep, torusTwist_on_torus]
      refine ⟨θ / 2, ⟨by dsimp [θ]; nlinarith [hu.1], by dsimp [θ]; nlinarith [hu.2]⟩, ?_⟩
      unfold stdTorusKnot psiFlat
      let kZ : ℤ := -(3 * (m : ℤ))
      rw [hphi_B u hu, show Real.pi + ((c : ℝ) / 2 * θ - ((3 * p' + 1 : ℕ) : ℝ) * Real.pi) =
            (c : ℝ) * (θ / 2) + (kZ : ℝ) * (2 * Real.pi) by dsimp [p', kZ]; push_cast; ring,
          Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, show 2 * (θ / 2) = θ by ring]
    · rintro ⟨t, ht, rfl⟩
      set u := (2 * t - (Real.pi + thetaWall0)) / (Real.pi - 2 * thetaWall0)
      have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [ht.1]) hspan.le, (div_le_one hspan).mpr (by linarith [ht.2])⟩
      have hθ : Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0) = 2 * t := by dsimp [u]; rw [div_mul_cancel₀ _ hspan.ne']; ring
      refine ⟨_, ⟨u, hu, rfl⟩, ?_⟩
      have hrep : WithLp.toLp 2 ![Real.cos (Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0)),
          Real.sin (Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0)), 0] =
          mkPt ((2 + Real.cos Real.pi) * Real.cos (2 * t)) ((2 + Real.cos Real.pi) * Real.sin (2 * t)) (Real.sin Real.pi) := by
        rw [hθ, Real.cos_pi, Real.sin_pi]; exact toLp2_vec3_eq (by ring) (by ring) rfl
      rw [hrep, torusTwist_on_torus]
      unfold stdTorusKnot psiFlat
      let kZ : ℤ := -(3 * (m : ℤ))
      rw [← hθ, hphi_B u hu, hθ,
          show Real.pi + ((c : ℝ) / 2 * (2 * t) - ((3 * p' + 1 : ℕ) : ℝ) * Real.pi) =
            (c : ℝ) * t + (kZ : ℝ) * (2 * Real.pi) by dsimp [p', kZ]; push_cast; ring,
          Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  exact ⟨h1_img, h2_img, h3_img, h4_img⟩

private lemma torusTwist_part58 (m : ℕ) :
    let p' := m + m
    let c := 4 * p' + 1
    torusTwist (psiFlat p') 1 '' tubeRightOut p' = stdTorusKnot c '' Set.Icc (Real.pi - thetaWall0 / 2) (Real.pi + thetaWall0 / 2) ∧
    torusTwist (psiFlat p') 1 '' topArc1 = stdTorusKnot c '' Set.Icc (Real.pi + thetaWall0 / 2) (Real.pi + (Real.pi - thetaWall0) / 2) ∧
    torusTwist (psiFlat p') 1 '' tubeLeftIn p' = stdTorusKnot c '' Set.Icc (Real.pi + (Real.pi - thetaWall0) / 2) (Real.pi + (Real.pi + thetaWall0) / 2) ∧
    torusTwist (psiFlat p') 1 '' botArcInFlat = stdTorusKnot c '' Set.Icc (Real.pi + (Real.pi + thetaWall0) / 2) (-(thetaWall0 / 2) + 2 * Real.pi) := by
  dsimp only
  set p' : ℕ := m + m
  set c : ℕ := 4 * p' + 1
  have hθ0 := thetaWall0_pos; have hθ1 := thetaWall0_lt_pi_fourth
  have hspan : 0 < Real.pi - 2 * thetaWall0 := by linarith
  have hodd_shift : ∀ t : ℝ, stdTorusKnot c (t + Real.pi) =
      WithLp.toLp 2 ![(2 - Real.cos ((c : ℝ) * t)) * Real.cos (2 * t),
                      (2 - Real.cos ((c : ℝ) * t)) * Real.sin (2 * t),
                      -Real.sin ((c : ℝ) * t)] := stdTorusKnot_odd_shift p'
  have hphi_R : ∀ y ∈ Set.Icc (-1 : ℝ) 1, phiFlat p' (Real.arctan (y / 2)) = Real.pi * (p' : ℝ) * y := fun _ hy => phiFlat_R_eval p' hy
  have hphi_T : ∀ u ∈ Set.Icc (0 : ℝ) 1, phiFlat p' (thetaWall0 + u * (Real.pi - 2 * thetaWall0)) = Real.pi * (p' : ℝ) + Real.pi * u := fun _ hu => phiFlat_T_eval p' hu
  have hphi_L : ∀ y ∈ Set.Icc (-1 : ℝ) 1, phiFlat p' (Real.pi + Real.arctan (-y / 2)) = ((2 * p' + 1 : ℕ) : ℝ) * Real.pi - Real.pi * (p' : ℝ) * y := fun _ hy => phiFlat_L_eval p' hy
  have hphi_B : ∀ u ∈ Set.Icc (0 : ℝ) 1, phiFlat p' (Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0)) = ((3 * p' + 1 : ℕ) : ℝ) * Real.pi := fun _ hu => phiFlat_B_eval p' hu
  have h5_img : torusTwist (psiFlat p') 1 '' tubeRightOut p' =
      stdTorusKnot c '' Set.Icc (Real.pi - thetaWall0 / 2) (Real.pi + thetaWall0 / 2) := by
    ext q; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hr1 : 1 ≤ 2 - Real.cos (Real.pi * (p' : ℝ) * y) := by linarith [Real.cos_le_one (Real.pi * (p' : ℝ) * y)]
      have hr3 : 2 - Real.cos (Real.pi * (p' : ℝ) * y) ≤ 3 := by linarith [Real.neg_one_le_cos (Real.pi * (p' : ℝ) * y)]
      rw [hFan_right_tube hr1 hr3 hy.1 hy.2]
      set θ := Real.arctan (y / 2)
      have hrep : mkPt ((2 - Real.cos (Real.pi * (p' : ℝ) * y)) * Real.cos θ)
          ((2 - Real.cos (Real.pi * (p' : ℝ) * y)) * Real.sin θ) (-Real.sin (Real.pi * (p' : ℝ) * y)) =
          mkPt ((2 + Real.cos (Real.pi * (p' : ℝ) * y + Real.pi)) * Real.cos θ)
               ((2 + Real.cos (Real.pi * (p' : ℝ) * y + Real.pi)) * Real.sin θ)
               (Real.sin (Real.pi * (p' : ℝ) * y + Real.pi)) := by
        rw [Real.cos_add_pi, Real.sin_add_pi]; unfold mkPt; exact toLp2_vec3_eq (by ring) (by ring) rfl
      rw [hrep, torusTwist_on_torus]
      refine ⟨θ / 2 + Real.pi, ⟨by have hlo : -thetaWall0 ≤ θ := by rw [thetaWall0, ← Real.arctan_neg]; exact Real.arctan_mono (by linarith [hy.1])
                                   linarith,
                                by have hhi : θ ≤ thetaWall0 := Real.arctan_mono (by linarith [hy.2])
                                   linarith⟩, ?_⟩
      rw [hodd_shift]; unfold psiFlat
      rw [hphi_R y hy, show Real.pi * (p' : ℝ) * y + Real.pi + ((c : ℝ) / 2 * θ - Real.pi * (p' : ℝ) * y) = (c : ℝ) * (θ / 2) + Real.pi by ring,
          Real.cos_add_pi, Real.sin_add_pi, show 2 * (θ / 2) = θ by ring]
      exact toLp2_vec3_eq (by ring) (by ring) rfl
    · rintro ⟨t, ht, rfl⟩
      set s := t - Real.pi; set y := 2 * Real.tan (2 * s)
      have h2s : 2 * s ∈ Set.Icc (-thetaWall0) thetaWall0 := ⟨by dsimp [s]; linarith [ht.1], by dsimp [s]; linarith [ht.2]⟩
      have hy : y ∈ Set.Icc (-1 : ℝ) 1 := by
        have hlo : Real.tan (-thetaWall0) ≤ Real.tan (2 * s) :=
          Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith [h2s.1], by linarith [h2s.2]⟩ h2s.1
        have hhi : Real.tan (2 * s) ≤ Real.tan thetaWall0 :=
          Real.strictMonoOn_tan.monotoneOn ⟨by linarith [h2s.1], by linarith [h2s.2]⟩ ⟨by linarith, by linarith⟩ h2s.2
        rw [Real.tan_neg, tan_thetaWall0] at hlo; rw [tan_thetaWall0] at hhi
        exact ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
      have hat : Real.arctan (y / 2) = 2 * s := by
        dsimp [y]; rw [mul_div_cancel_left₀ _ two_ne_zero]; exact Real.arctan_tan (by linarith [h2s.1]) (by linarith [h2s.2])
      have hr1 : 1 ≤ 2 - Real.cos (Real.pi * (p' : ℝ) * y) := by linarith [Real.cos_le_one (Real.pi * (p' : ℝ) * y)]
      have hr3 : 2 - Real.cos (Real.pi * (p' : ℝ) * y) ≤ 3 := by linarith [Real.neg_one_le_cos (Real.pi * (p' : ℝ) * y)]
      refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
      rw [hFan_right_tube hr1 hr3 hy.1 hy.2]
      have hrep : mkPt ((2 - Real.cos (Real.pi * (p' : ℝ) * y)) * Real.cos (Real.arctan (y / 2)))
          ((2 - Real.cos (Real.pi * (p' : ℝ) * y)) * Real.sin (Real.arctan (y / 2))) (-Real.sin (Real.pi * (p' : ℝ) * y)) =
          mkPt ((2 + Real.cos (Real.pi * (p' : ℝ) * y + Real.pi)) * Real.cos (Real.arctan (y / 2)))
               ((2 + Real.cos (Real.pi * (p' : ℝ) * y + Real.pi)) * Real.sin (Real.arctan (y / 2)))
               (Real.sin (Real.pi * (p' : ℝ) * y + Real.pi)) := by
        rw [Real.cos_add_pi, Real.sin_add_pi]; unfold mkPt; exact toLp2_vec3_eq (by ring) (by ring) rfl
      rw [hrep, torusTwist_on_torus, show t = s + Real.pi by dsimp [s]; ring, hodd_shift, hat]
      unfold psiFlat
      rw [← hat, hphi_R y hy, hat,
          show Real.pi * (p' : ℝ) * y + Real.pi + ((c : ℝ) / 2 * (2 * s) - Real.pi * (p' : ℝ) * y) = (c : ℝ) * s + Real.pi by ring,
          Real.cos_add_pi, Real.sin_add_pi]
      exact toLp2_vec3_eq (by ring) (by ring) rfl
  have h6_img : torusTwist (psiFlat p') 1 '' topArc1 =
      stdTorusKnot c '' Set.Icc (Real.pi + thetaWall0 / 2) (Real.pi + (Real.pi - thetaWall0) / 2) := by
    ext q; constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      set θ := thetaWall0 + u * (Real.pi - 2 * thetaWall0)
      have hrep : WithLp.toLp 2 ![(2 - Real.cos (Real.pi * u)) * Real.cos θ,
          (2 - Real.cos (Real.pi * u)) * Real.sin θ, -Real.sin (Real.pi * u)] =
          mkPt ((2 + Real.cos (Real.pi * u + Real.pi)) * Real.cos θ)
               ((2 + Real.cos (Real.pi * u + Real.pi)) * Real.sin θ)
               (Real.sin (Real.pi * u + Real.pi)) := by
        rw [Real.cos_add_pi, Real.sin_add_pi]; exact toLp2_vec3_eq (by ring) (by ring) rfl
      rw [hrep, torusTwist_on_torus]
      refine ⟨θ / 2 + Real.pi, ⟨by dsimp [θ]; nlinarith [hu.1], by dsimp [θ]; nlinarith [hu.2]⟩, ?_⟩
      rw [hodd_shift]; unfold psiFlat
      let kZ : ℤ := -(m : ℤ)
      rw [hphi_T u hu, show Real.pi * u + Real.pi + ((c : ℝ) / 2 * θ - (Real.pi * (p' : ℝ) + Real.pi * u)) =
            ((c : ℝ) * (θ / 2) + Real.pi) + (kZ : ℝ) * (2 * Real.pi) by dsimp [p', kZ]; push_cast; ring,
          Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_add_pi, Real.sin_add_pi, show 2 * (θ / 2) = θ by ring]
      exact toLp2_vec3_eq (by ring) (by ring) rfl
    · rintro ⟨t, ht, rfl⟩
      set s := t - Real.pi; set u := (2 * s - thetaWall0) / (Real.pi - 2 * thetaWall0)
      have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (by dsimp [s]; linarith [ht.1]) hspan.le, (div_le_one hspan).mpr (by dsimp [s]; linarith [ht.2])⟩
      have hθ : thetaWall0 + u * (Real.pi - 2 * thetaWall0) = 2 * s := by dsimp [u]; rw [div_mul_cancel₀ _ hspan.ne']; ring
      refine ⟨_, ⟨u, hu, rfl⟩, ?_⟩
      have hrep : WithLp.toLp 2 ![(2 - Real.cos (Real.pi * u)) * Real.cos (thetaWall0 + u * (Real.pi - 2 * thetaWall0)),
          (2 - Real.cos (Real.pi * u)) * Real.sin (thetaWall0 + u * (Real.pi - 2 * thetaWall0)), -Real.sin (Real.pi * u)] =
          mkPt ((2 + Real.cos (Real.pi * u + Real.pi)) * Real.cos (2 * s))
               ((2 + Real.cos (Real.pi * u + Real.pi)) * Real.sin (2 * s))
               (Real.sin (Real.pi * u + Real.pi)) := by
        rw [hθ, Real.cos_add_pi, Real.sin_add_pi]; exact toLp2_vec3_eq (by ring) (by ring) rfl
      rw [hrep, torusTwist_on_torus, show t = s + Real.pi by dsimp [s]; ring, hodd_shift]
      unfold psiFlat
      let kZ : ℤ := -(m : ℤ)
      rw [← hθ, hphi_T u hu, hθ,
          show Real.pi * u + Real.pi + ((c : ℝ) / 2 * (2 * s) - (Real.pi * (p' : ℝ) + Real.pi * u)) =
            ((c : ℝ) * s + Real.pi) + (kZ : ℝ) * (2 * Real.pi) by dsimp [p', kZ]; push_cast; ring,
          Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_add_pi, Real.sin_add_pi]
      exact toLp2_vec3_eq (by ring) (by ring) rfl
  have h7_img : torusTwist (psiFlat p') 1 '' tubeLeftIn p' =
      stdTorusKnot c '' Set.Icc (Real.pi + (Real.pi - thetaWall0) / 2) (Real.pi + (Real.pi + thetaWall0) / 2) := by
    ext q; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hr1 : 1 ≤ 2 + Real.cos (Real.pi * (p' : ℝ) * y) := by linarith [Real.neg_one_le_cos (Real.pi * (p' : ℝ) * y)]
      have hr3 : 2 + Real.cos (Real.pi * (p' : ℝ) * y) ≤ 3 := by linarith [Real.cos_le_one (Real.pi * (p' : ℝ) * y)]
      rw [hFan_left_tube hr1 hr3 hy.1 hy.2]
      set θ := Real.pi + Real.arctan (-y / 2)
      have hrep : mkPt ((2 + Real.cos (Real.pi * (p' : ℝ) * y)) * Real.cos θ)
          ((2 + Real.cos (Real.pi * (p' : ℝ) * y)) * Real.sin θ) (-Real.sin (Real.pi * (p' : ℝ) * y)) =
          mkPt ((2 + Real.cos (-Real.pi * (p' : ℝ) * y)) * Real.cos θ)
               ((2 + Real.cos (-Real.pi * (p' : ℝ) * y)) * Real.sin θ)
               (Real.sin (-Real.pi * (p' : ℝ) * y)) := by
        rw [show -Real.pi * (p' : ℝ) * y = -(Real.pi * (p' : ℝ) * y) by ring, Real.cos_neg, Real.sin_neg]
      rw [hrep, torusTwist_on_torus]
      refine ⟨θ / 2 + Real.pi, ⟨by have hlo : -thetaWall0 ≤ Real.arctan (-y / 2) := by rw [thetaWall0, ← Real.arctan_neg]; exact Real.arctan_mono (by linarith [hy.2])
                                   dsimp [θ]; linarith,
                                by have hhi : Real.arctan (-y / 2) ≤ thetaWall0 := Real.arctan_mono (by linarith [hy.1])
                                   dsimp [θ]; linarith⟩, ?_⟩
      rw [hodd_shift]; unfold psiFlat
      let kZ : ℤ := -((p' : ℤ) + 1)
      rw [hphi_L y hy, show -Real.pi * (p' : ℝ) * y + ((c : ℝ) / 2 * θ - (((2 * p' + 1 : ℕ) : ℝ) * Real.pi - Real.pi * (p' : ℝ) * y)) =
            ((c : ℝ) * (θ / 2) + Real.pi) + (kZ : ℝ) * (2 * Real.pi) by dsimp [kZ]; push_cast; ring,
          Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_add_pi, Real.sin_add_pi, show 2 * (θ / 2) = θ by ring]
      exact toLp2_vec3_eq (by ring) (by ring) rfl
    · rintro ⟨t, ht, rfl⟩
      set s := t - Real.pi; set y := -2 * Real.tan (2 * s - Real.pi)
      have h2s : 2 * s - Real.pi ∈ Set.Icc (-thetaWall0) thetaWall0 := ⟨by dsimp [s]; linarith [ht.1], by dsimp [s]; linarith [ht.2]⟩
      have hy : y ∈ Set.Icc (-1 : ℝ) 1 := by
        have hlo : Real.tan (-thetaWall0) ≤ Real.tan (2 * s - Real.pi) :=
          Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith [h2s.1], by linarith [h2s.2]⟩ h2s.1
        have hhi : Real.tan (2 * s - Real.pi) ≤ Real.tan thetaWall0 :=
          Real.strictMonoOn_tan.monotoneOn ⟨by linarith [h2s.1], by linarith [h2s.2]⟩ ⟨by linarith, by linarith⟩ h2s.2
        rw [Real.tan_neg, tan_thetaWall0] at hlo; rw [tan_thetaWall0] at hhi
        exact ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
      have hat : Real.pi + Real.arctan (-y / 2) = 2 * s := by
        have : -y / 2 = Real.tan (2 * s - Real.pi) := by dsimp [y]; ring
        rw [this, Real.arctan_tan (by linarith [h2s.1]) (by linarith [h2s.2])]; ring
      have hr1 : 1 ≤ 2 + Real.cos (Real.pi * (p' : ℝ) * y) := by linarith [Real.neg_one_le_cos (Real.pi * (p' : ℝ) * y)]
      have hr3 : 2 + Real.cos (Real.pi * (p' : ℝ) * y) ≤ 3 := by linarith [Real.cos_le_one (Real.pi * (p' : ℝ) * y)]
      refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
      rw [hFan_left_tube hr1 hr3 hy.1 hy.2]
      have hrep : mkPt ((2 + Real.cos (Real.pi * (p' : ℝ) * y)) * Real.cos (Real.pi + Real.arctan (-y / 2)))
          ((2 + Real.cos (Real.pi * (p' : ℝ) * y)) * Real.sin (Real.pi + Real.arctan (-y / 2))) (-Real.sin (Real.pi * (p' : ℝ) * y)) =
          mkPt ((2 + Real.cos (-Real.pi * (p' : ℝ) * y)) * Real.cos (2 * s))
               ((2 + Real.cos (-Real.pi * (p' : ℝ) * y)) * Real.sin (2 * s))
               (Real.sin (-Real.pi * (p' : ℝ) * y)) := by
        rw [hat, show -Real.pi * (p' : ℝ) * y = -(Real.pi * (p' : ℝ) * y) by ring, Real.cos_neg, Real.sin_neg]
      rw [hrep, torusTwist_on_torus, show t = s + Real.pi by dsimp [s]; ring, hodd_shift]
      unfold psiFlat
      let kZ : ℤ := -((p' : ℤ) + 1)
      rw [← hat, hphi_L y hy, hat,
          show -Real.pi * (p' : ℝ) * y + ((c : ℝ) / 2 * (2 * s) - (((2 * p' + 1 : ℕ) : ℝ) * Real.pi - Real.pi * (p' : ℝ) * y)) =
            ((c : ℝ) * s + Real.pi) + (kZ : ℝ) * (2 * Real.pi) by dsimp [kZ]; push_cast; ring,
          Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_add_pi, Real.sin_add_pi]
      exact toLp2_vec3_eq (by ring) (by ring) rfl
  have h8_img : torusTwist (psiFlat p') 1 '' botArcInFlat =
      stdTorusKnot c '' Set.Icc (Real.pi + (Real.pi + thetaWall0) / 2) (-(thetaWall0 / 2) + 2 * Real.pi) := by
    ext q; constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      set θ := Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0)
      have hrep : WithLp.toLp 2 ![3 * Real.cos θ, 3 * Real.sin θ, 0] =
          mkPt ((2 + Real.cos 0) * Real.cos θ) ((2 + Real.cos 0) * Real.sin θ) (Real.sin 0) := by
        rw [Real.cos_zero, Real.sin_zero]; exact toLp2_vec3_eq (by ring) (by ring) rfl
      rw [hrep, torusTwist_on_torus]
      refine ⟨θ / 2 + Real.pi, ⟨by dsimp [θ]; nlinarith [hu.1], by dsimp [θ]; nlinarith [hu.2]⟩, ?_⟩
      rw [hodd_shift]; unfold psiFlat
      let kZ : ℤ := -(3 * (m : ℤ) + 1)
      rw [hphi_B u hu, show 0 + ((c : ℝ) / 2 * θ - ((3 * p' + 1 : ℕ) : ℝ) * Real.pi) =
            ((c : ℝ) * (θ / 2) + Real.pi) + (kZ : ℝ) * (2 * Real.pi) by dsimp [p', kZ]; push_cast; ring,
          Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_add_pi, Real.sin_add_pi, show 2 * (θ / 2) = θ by ring]
      exact toLp2_vec3_eq (by ring) (by ring) rfl
    · rintro ⟨t, ht, rfl⟩
      set s := t - Real.pi; set u := (2 * s - (Real.pi + thetaWall0)) / (Real.pi - 2 * thetaWall0)
      have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (by dsimp [s]; linarith [ht.1]) hspan.le, (div_le_one hspan).mpr (by dsimp [s]; linarith [ht.2])⟩
      have hθ : Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0) = 2 * s := by dsimp [u]; rw [div_mul_cancel₀ _ hspan.ne']; ring
      refine ⟨_, ⟨u, hu, rfl⟩, ?_⟩
      have hrep : WithLp.toLp 2 ![3 * Real.cos (Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0)),
          3 * Real.sin (Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0)), 0] =
          mkPt ((2 + Real.cos 0) * Real.cos (2 * s)) ((2 + Real.cos 0) * Real.sin (2 * s)) (Real.sin 0) := by
        rw [hθ, Real.cos_zero, Real.sin_zero]; exact toLp2_vec3_eq (by ring) (by ring) rfl
      rw [hrep, torusTwist_on_torus, show t = s + Real.pi by dsimp [s]; ring, hodd_shift]
      unfold psiFlat
      let kZ : ℤ := -(3 * (m : ℤ) + 1)
      rw [← hθ, hphi_B u hu, hθ,
          show 0 + ((c : ℝ) / 2 * (2 * s) - ((3 * p' + 1 : ℕ) : ℝ) * Real.pi) =
            ((c : ℝ) * s + Real.pi) + (kZ : ℝ) * (2 * Real.pi) by dsimp [p', kZ]; push_cast; ring,
          Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_add_pi, Real.sin_add_pi]
      exact toLp2_vec3_eq (by ring) (by ring) rfl
  exact ⟨h5_img, h6_img, h7_img, h8_img⟩

lemma torusTwist_torusPreGFlat {p : ℕ} (_hp : 1 ≤ p) (heven : Even p) :
    torusTwist (psiFlat p) 1 '' TorusPreGFlat p =
      stdTorusKnot (4 * p + 1) '' Set.Ico 0 (2 * Real.pi) := by
  rcases heven with ⟨m, rfl⟩
  have hθ0 := thetaWall0_pos; have hθ1 := thetaWall0_lt_pi_fourth
  obtain ⟨h1_img, h2_img, h3_img, h4_img⟩ := torusTwist_part14 m
  obtain ⟨h5_img, h6_img, h7_img, h8_img⟩ := torusTwist_part58 m
  change torusTwist (psiFlat (m + m)) 1 '' TorusPreGFlat (m + m) = stdTorusKnot (4 * (m + m) + 1) '' Set.Ico 0 (2 * Real.pi)
  unfold TorusPreGFlat
  simp only [Set.image_union, h1_img, h2_img, h3_img, h4_img, h5_img, h6_img, h7_img, h8_img]
  simp only [← Set.image_union]
  rw [Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith),
    Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith),
    Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith),
    Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith),
    Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith),
    Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith),
    Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
  exact stdTorusKnot_image_Icc_shift (4 * (m + m) + 1) (-(thetaWall0 / 2))

lemma ambientIsotopic_torusPreGFlat {p : ℕ} (hp : 1 ≤ p) (heven : Even p) :
    AmbientIsotopic (TorusPreGFlat p) (stdTorusKnot (4 * p + 1) '' Set.Ico 0 (2 * Real.pi)) := by
  rw [← torusTwist_torusPreGFlat hp heven]
  exact ambientIsotopic_torusTwist (continuous_psiFlat p) (psiFlat_add_int_two_pi p) (TorusPreGFlat p)

end TightKnotC22b
