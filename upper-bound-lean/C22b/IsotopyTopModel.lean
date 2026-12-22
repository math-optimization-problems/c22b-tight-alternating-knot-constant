module

public import C22b.IsotopyTorusModel
public import C22b.IntervalArith
public import Mathlib.Analysis.Calculus.MeanValue
import C22b.HarmTableSegOut
import C22b.OctantTrigFast


@[expose] public section

open Real

namespace TightKnotC22b


noncomputable def topTheta (u : ℝ) : ℝ :=
  thetaWall0 + u * (Real.pi - 2 * thetaWall0)

noncomputable def topArc1Pt (u : ℝ) : R3 :=
  let θ := topTheta u; let r := 2 - Real.cos (Real.pi * u)
  mkPt (r * Real.cos θ) (r * Real.sin θ) (-Real.sin (Real.pi * u))

noncomputable def gFanTop1X (u : ℝ) : ℝ :=
  (Real.sqrt 5 / 2) * (2 - Real.cos (Real.pi * u)) * Real.cos (topTheta u)

private lemma pi_enclosure_top : (314 : ℝ) / 100 < Real.pi ∧ Real.pi < (315 : ℝ) / 100 := by
  have hp := mem_piIv
  have h1 : (314 : ℝ) * scaleR < (piIv.lo : ℝ) * 100 := by unfold scaleR piIv SCALE; norm_num
  have h2 : (piIv.hi : ℝ) * 100 < (315 : ℝ) * scaleR := by unfold scaleR piIv SCALE; norm_num
  exact ⟨((div_lt_div_iff₀ (by norm_num) scaleR_pos).mpr (by linarith)).trans_le hp.1,
    hp.2.trans_lt ((div_lt_div_iff₀ scaleR_pos (by norm_num)).mpr (by linarith))⟩

private lemma id_lt_tan_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.pi / 2) : x < Real.tan x := by
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt (fun s => Real.tan s - s) (Real.tan t ^ 2) t := fun t ht => by
    have hc : Real.cos t ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩).ne'
    have h1 := (Real.hasDerivAt_tan hc).sub (hasDerivAt_id t)
    have hval : 1 / Real.cos t ^ 2 - 1 = Real.tan t ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow]; field_simp [hc]; linear_combination -Real.cos_sq_add_sin_sq t
    rwa [hval] at h1
  rcases exists_deriv_eq_slope (fun s => Real.tan s - s) hx0
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hderiv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt) with ⟨c, hc, hslope⟩
  rw [(hderiv c ⟨hc.1.le, hc.2.le⟩).deriv, Real.tan_zero, sub_zero, sub_zero, sub_zero] at hslope
  have htc : 0 < Real.tan c := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hc.1 (by linarith [hc.2]))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hc.1, Real.pi_pos], by linarith [hc.2]⟩)
  have hq : 0 < (Real.tan x - x) / x := hslope ▸ sq_pos_of_pos htc
  linarith [(div_pos_iff_of_pos_right hx0).mp hq]

private lemma thetaWall0_enclosure : Real.pi / 8 < thetaWall0 ∧ thetaWall0 < (1 : ℝ) / 2 := by
  have hpi := pi_enclosure_top
  refine ⟨?_, ?_⟩
  · have ht_pos : 0 < Real.tan (Real.pi / 8) := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
        (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    have ht_lt1 : Real.tan (Real.pi / 8) < 1 :=
      Real.tan_pi_div_four ▸ Real.strictMonoOn_tan ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hcos8 : Real.cos (Real.pi / 8) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
    have hdbl : 2 * Real.tan (Real.pi / 8) = 1 - Real.tan (Real.pi / 8) ^ 2 := by
      have h1 : Real.tan (Real.pi / 8 + Real.pi / 8) = 1 := by
        rw [show Real.pi / 8 + Real.pi / 8 = Real.pi / 4 by ring, Real.tan_pi_div_four]
      rw [Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add] at h1
      have hc4 : Real.cos (Real.pi / 8) * Real.cos (Real.pi / 8) - Real.sin (Real.pi / 8) * Real.sin (Real.pi / 8) ≠ 0 := by
        rw [← Real.cos_add, show Real.pi / 8 + Real.pi / 8 = Real.pi / 4 by ring]
        exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
      have h1' : Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) + Real.cos (Real.pi / 8) * Real.sin (Real.pi / 8) =
          Real.cos (Real.pi / 8) * Real.cos (Real.pi / 8) - Real.sin (Real.pi / 8) * Real.sin (Real.pi / 8) :=
        (div_eq_one_iff_eq hc4).mp h1
      rw [Real.tan_eq_sin_div_cos]; field_simp [hcos8]; linarith
    have ht_half : Real.tan (Real.pi / 8) < (1 : ℝ) / 2 := by nlinarith
    rw [thetaWall0, ← Real.arctan_tan (by linarith : -(Real.pi / 2) < Real.pi / 8) (by linarith : Real.pi / 8 < Real.pi / 2)]
    exact Real.arctan_strictMono ht_half
  · have hlt := id_lt_tan_pos (x := (1 : ℝ) / 2) (by norm_num) (by linarith)
    rw [thetaWall0]
    calc Real.arctan ((1 : ℝ) / 2) < Real.arctan (Real.tan ((1 : ℝ) / 2)) := Real.arctan_strictMono hlt
      _ = (1 : ℝ) / 2 := Real.arctan_tan (by linarith) (by linarith)

lemma gFan_topArc1Pt {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    gFan (topArc1Pt u) = mkPt (gFanTop1X u)
      (((Real.sqrt 5 / 2) * (2 - Real.cos (Real.pi * u)) * Real.sin (topTheta u)) / cScale (gFanTop1X u))
      (-Real.sin (Real.pi * u)) := by
  have hθ0 := thetaWall0_pos; have hθ1 := thetaWall0_lt_pi_fourth
  set r := 2 - Real.cos (Real.pi * u); set θ := topTheta u
  have hr_pos : 0 < r := by dsimp [r]; linarith [Real.cos_le_one (Real.pi * u)]
  have hθ_lo : thetaWall0 ≤ θ := by dsimp [θ]; unfold topTheta; nlinarith [hu.1]
  have hθ_hi : θ ≤ Real.pi - thetaWall0 := by dsimp [θ]; unfold topTheta; nlinarith [hu.2]
  have hcos_le : |Real.cos θ| ≤ 2 / Real.sqrt 5 := by
    rw [← cos_thetaWall0, abs_le]
    exact ⟨Real.cos_pi_sub thetaWall0 ▸ Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hθ_hi,
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hθ_lo⟩
  have hrad : Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r := by
    rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 by linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ,
      Real.sqrt_sq hr_pos.le]
  have hrf : rFactorS 1 (r * Real.cos θ) (r * Real.sin θ) = 2 / Real.sqrt 5 := by
    unfold rFactorS rFactor; dsimp only; rw [sub_self, zero_add, one_mul, hrad]
    simp only [hr_pos.ne', ↓reduceIte, abs_mul, abs_of_pos hr_pos, mul_div_cancel_left₀ _ hr_pos.ne']
    rw [min_eq_right (Real.abs_cos_le_one _), max_eq_left hcos_le]
  have hdiv5 : ∀ a : ℝ, a / (2 / Real.sqrt 5) = (Real.sqrt 5 / 2) * a := fun a => by rw [div_div_eq_mul_div]; ring
  change gFanS 1 (topArc1Pt u) = _; unfold gFanS topArc1Pt gFanTop1X
  have hx0 : (r * Real.cos θ) / (2 / Real.sqrt 5) = (Real.sqrt 5 / 2) * r * Real.cos θ := by rw [hdiv5]; ring
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hrf]; exact hx0
  · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hrf, show cScaleS 1 _ = cScale _ by unfold cScaleS; ring, hx0, hdiv5]; ring
  · rfl


private lemma deriv_neg_first_half {u : ℝ} (hu0 : 0 < u) (hhalf : u < (1 : ℝ) / 2) :
    Real.pi * Real.sin (Real.pi * u) * Real.cos (topTheta u) -
    (2 - Real.cos (Real.pi * u)) * (Real.pi - 2 * thetaWall0) * Real.sin (topTheta u) < 0 := by
  have hpi := pi_enclosure_top; have hθb := thetaWall0_enclosure; have hθ0 := thetaWall0_pos; have hθ1 := thetaWall0_lt_pi_fourth
  have hspan : (214 : ℝ) / 100 < Real.pi - 2 * thetaWall0 := by linarith only [hpi.1, hθb.2]
  have hθ_lo : thetaWall0 < topTheta u := by unfold topTheta; nlinarith only [hu0, hspan]
  have hθ_lt : topTheta u < Real.pi / 2 := by unfold topTheta; nlinarith only [hhalf, hspan]
  have hsinθ : 0 < Real.sin (topTheta u) := Real.sin_pos_of_pos_of_lt_pi (by linarith only [hθ0, hθ_lo]) (by linarith only [hθ_lt, hpi.1])
  have hcosθ : 0 < Real.cos (topTheta u) := Real.cos_pos_of_mem_Ioo ⟨by linarith only [hθ0, hθ_lo, hpi.1], hθ_lt⟩
  have hr1 : 1 ≤ 2 - Real.cos (Real.pi * u) := by linarith [Real.cos_le_one (Real.pi * u)]
  have htan_imp : ∀ {c : ℝ}, c ≤ Real.tan (topTheta u) → c * Real.cos (topTheta u) ≤ Real.sin (topTheta u) := fun {c} ht => by
    rw [Real.tan_eq_sin_div_cos] at ht; exact (le_div_iff₀ hcosθ).mp ht
  by_cases h10 : u ≤ (1 : ℝ) / 10
  · have hsin_le : Real.sin (Real.pi * u) ≤ Real.pi / 10 :=
      (Real.sin_le (by nlinarith only [hu0, hpi.1])).trans (by nlinarith only [h10, hpi.1])
    have ht_ge : (1 : ℝ) / 2 ≤ Real.tan (topTheta u) :=
      (Real.tan_arctan ((1 : ℝ) / 2)).symm.le.trans (Real.strictMonoOn_tan
        ⟨by linarith only [hθ0, hpi.1], by linarith only [hθ1, hpi.1]⟩ ⟨by linarith only [hθ0, hθ_lo, hpi.1], hθ_lt⟩ hθ_lo).le
    have hcs := htan_imp ht_ge
    have h1 : Real.pi * Real.sin (Real.pi * u) * Real.cos (topTheta u) ≤ (Real.pi ^ 2 / 5) * Real.sin (topTheta u) := by
      calc Real.pi * Real.sin (Real.pi * u) * Real.cos (topTheta u)
          ≤ Real.pi * (Real.pi / 10) * (2 * Real.sin (topTheta u)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsin_le Real.pi_pos.le) (by linarith) hcosθ.le (by positivity)
        _ = (Real.pi ^ 2 / 5) * Real.sin (topTheta u) := by ring
    have hpi2 : Real.pi ^ 2 / 5 < 2 := by nlinarith only [hpi.1, hpi.2]
    have hlow : (2 : ℝ) < (2 - Real.cos (Real.pi * u)) * (Real.pi - 2 * thetaWall0) := by nlinarith only [hr1, hspan]
    nlinarith only [h1, hpi2, hsinθ, hlow]
  · push Not at h10
    by_cases h6 : u ≤ (1 : ℝ) / 6
    · have hsin_le : Real.sin (Real.pi * u) ≤ (1 : ℝ) / 2 :=
        Real.sin_pi_div_six ▸ Real.strictMonoOn_sin.monotoneOn
          ⟨by nlinarith only [h10, hpi.1], by nlinarith only [h6, hpi.1]⟩ ⟨by linarith only [hpi.1], by linarith only [hpi.1]⟩
          (by nlinarith only [h6, hpi.1])
      have hθ_ge : thetaWall0 + (1 : ℝ) / 5 < topTheta u := by unfold topTheta; nlinarith only [h10, hspan]
      have ht15 := id_lt_tan_pos (x := (1 : ℝ) / 5) (by norm_num) (by linarith only [hpi.1])
      have hcos15 : 0 < Real.cos ((1 : ℝ) / 5) := Real.cos_pos_of_mem_Ioo ⟨by linarith only [hpi.1], by linarith only [hpi.1]⟩
      have hcos0 : 0 < Real.cos thetaWall0 := cos_thetaWall0.symm ▸ by positivity
      have ht15_lt1 : Real.tan ((1 : ℝ) / 5) < 1 := by
        calc Real.tan ((1 : ℝ) / 5) < Real.tan (Real.pi / 4) :=
              Real.strictMonoOn_tan ⟨by linarith only [hpi.1], by linarith only [hpi.1]⟩
                ⟨by linarith only [hpi.1], by linarith only [hpi.1]⟩ (by linarith only [hpi.1])
          _ = 1 := Real.tan_pi_div_four
      have htan_sum : (3 : ℝ) / 4 < Real.tan (thetaWall0 + (1 : ℝ) / 5) := by
        rw [Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add]
        have hs0 : Real.sin thetaWall0 = (1 / 2) * Real.cos thetaWall0 := by rw [sin_thetaWall0, cos_thetaWall0]; ring
        have hs15 : Real.sin ((1 : ℝ) / 5) = Real.tan ((1 : ℝ) / 5) * Real.cos ((1 : ℝ) / 5) := by
          rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos15.ne']
        rw [hs0, hs15]
        have hden : 0 < 1 - (1 / 2) * Real.tan ((1 : ℝ) / 5) := by linarith only [ht15_lt1]
        have heq : (1 / 2 * Real.cos thetaWall0 * Real.cos (1 / 5) + Real.cos thetaWall0 * (Real.tan (1 / 5) * Real.cos (1 / 5))) /
            (Real.cos thetaWall0 * Real.cos (1 / 5) - 1 / 2 * Real.cos thetaWall0 * (Real.tan (1 / 5) * Real.cos (1 / 5))) =
            (1 / 2 + Real.tan (1 / 5)) / (1 - 1 / 2 * Real.tan (1 / 5)) := by
          have hp := mul_ne_zero hcos0.ne' hcos15.ne'; field_simp [hp, hden.ne']
        rw [heq, div_lt_div_iff₀ (by norm_num) hden]; linarith only [ht15]
      have hcs := htan_imp (htan_sum.trans (Real.strictMonoOn_tan
        ⟨by linarith only [hθ0, hpi.1], by linarith only [hθb.2, hpi.1]⟩ ⟨by linarith only [hθ0, hθ_lo, hpi.1], hθ_lt⟩ hθ_ge)).le
      have hA : Real.pi * Real.sin (Real.pi * u) * Real.cos (topTheta u) ≤ (Real.pi / 2) * Real.cos (topTheta u) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hsin_le, hpi.1]) hcosθ.le
      have hlow : (21 : ℝ) / 10 < (2 - Real.cos (Real.pi * u)) * (Real.pi - 2 * thetaWall0) := by nlinarith only [hr1, hspan]
      nlinarith only [hA, hcs, hpi.2, hcosθ, hsinθ, hlow]
    · push Not at h6
      have hsinu : 0 < Real.sin (Real.pi * u) := Real.sin_pos_of_pos_of_lt_pi (by nlinarith only [h6, hpi.1]) (by nlinarith only [hhalf, hpi.1])
      have hθ_ge4 : Real.pi / 4 < topTheta u := by unfold topTheta; nlinarith only [hθb.1, h6, hspan]
      have hcs := htan_imp (Real.tan_pi_div_four.symm.trans_lt (Real.strictMonoOn_tan
        ⟨by linarith only [hpi.1], by linarith only [hpi.1]⟩ ⟨by linarith only [hθ0, hθ_lo, hpi.1], hθ_lt⟩ hθ_ge4)).le
      have hsin_r : 3 * Real.sin (Real.pi * u) ^ 2 ≤ (2 - Real.cos (Real.pi * u)) ^ 2 := by
        have h1 : (2 - Real.cos (Real.pi * u)) ^ 2 - 3 * Real.sin (Real.pi * u) ^ 2 = (2 * Real.cos (Real.pi * u) - 1) ^ 2 := by
          linear_combination -3 * Real.cos_sq_add_sin_sq (Real.pi * u)
        nlinarith only [h1, sq_nonneg (2 * Real.cos (Real.pi * u) - 1)]
      have hpi_lt : Real.pi ^ 2 < 3 * (Real.pi - 2 * thetaWall0) ^ 2 := by nlinarith only [hpi.1, hpi.2, hspan]
      have hsq : (Real.pi * Real.sin (Real.pi * u)) ^ 2 < ((2 - Real.cos (Real.pi * u)) * (Real.pi - 2 * thetaWall0)) ^ 2 := by
        calc (Real.pi * Real.sin (Real.pi * u)) ^ 2 = Real.pi ^ 2 * Real.sin (Real.pi * u) ^ 2 := by ring
          _ < (3 * (Real.pi - 2 * thetaWall0) ^ 2) * Real.sin (Real.pi * u) ^ 2 := mul_lt_mul_of_pos_right hpi_lt (sq_pos_of_pos hsinu)
          _ = (Real.pi - 2 * thetaWall0) ^ 2 * (3 * Real.sin (Real.pi * u) ^ 2) := by ring
          _ ≤ (Real.pi - 2 * thetaWall0) ^ 2 * (2 - Real.cos (Real.pi * u)) ^ 2 := mul_le_mul_of_nonneg_left hsin_r (sq_nonneg _)
          _ = ((2 - Real.cos (Real.pi * u)) * (Real.pi - 2 * thetaWall0)) ^ 2 := by ring
      have hlin : Real.pi * Real.sin (Real.pi * u) < (2 - Real.cos (Real.pi * u)) * (Real.pi - 2 * thetaWall0) := by
        nlinarith only [hsq, mul_pos Real.pi_pos hsinu, mul_pos (show 0 < 2 - Real.cos (Real.pi * u) by linarith only [hr1]) (show 0 < Real.pi - 2 * thetaWall0 by linarith only [hspan])]
      nlinarith only [hcs, hlin, hsinθ, mul_pos Real.pi_pos hsinu]

lemma strictAntiOn_gFanTop1X : StrictAntiOn gFanTop1X (Set.Icc (0 : ℝ) 1) := by
  have hpi := pi_enclosure_top; have hθb := thetaWall0_enclosure; have hθ0 := thetaWall0_pos
  have hspan : (214 : ℝ) / 100 < Real.pi - 2 * thetaWall0 := by linarith only [hpi.1, hθb.2]
  let f : ℝ → ℝ := fun u => (2 - Real.cos (Real.pi * u)) * Real.cos (topTheta u)
  let f' : ℝ → ℝ := fun u =>
    Real.pi * Real.sin (Real.pi * u) * Real.cos (topTheta u) -
    (2 - Real.cos (Real.pi * u)) * (Real.pi - 2 * thetaWall0) * Real.sin (topTheta u)
  have hfd : ∀ u, HasDerivAt f (f' u) u := fun u => by
    have h1 : HasDerivAt (fun t => 2 - Real.cos (Real.pi * t)) (Real.pi * Real.sin (Real.pi * u)) u := by
      have ha : HasDerivAt (fun t => Real.pi * t) Real.pi u := by simpa using (hasDerivAt_id u).const_mul Real.pi
      have hs := (hasDerivAt_const u (2 : ℝ)).sub ((Real.hasDerivAt_cos (Real.pi * u)).comp u ha)
      exact (show 0 - -Real.sin (Real.pi * u) * Real.pi = Real.pi * Real.sin (Real.pi * u) by ring) ▸ hs
    have h2 : HasDerivAt (fun t => Real.cos (topTheta t)) (-(Real.pi - 2 * thetaWall0) * Real.sin (topTheta u)) u := by
      have ha : HasDerivAt topTheta (Real.pi - 2 * thetaWall0) u := by
        have h0 := (hasDerivAt_const u thetaWall0).add ((hasDerivAt_id u).mul_const (Real.pi - 2 * thetaWall0))
        rw [zero_add, one_mul] at h0
        exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by unfold topTheta; dsimp)
      have hc := (Real.hasDerivAt_cos (topTheta u)).comp u ha
      exact (show -Real.sin (topTheta u) * (Real.pi - 2 * thetaWall0) = -(Real.pi - 2 * thetaWall0) * Real.sin (topTheta u) by ring) ▸ hc
    exact (show Real.pi * Real.sin (Real.pi * u) * Real.cos (topTheta u) +
      (2 - Real.cos (Real.pi * u)) * (-(Real.pi - 2 * thetaWall0) * Real.sin (topTheta u)) = f' u by dsimp [f']; ring) ▸ h1.mul h2
  have hf_anti : StrictAntiOn f (Set.Icc (0 : ℝ) 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (continuous_iff_continuousAt.mpr fun u => (hfd u).continuousAt).continuousOn fun u hu => by
        rw [interior_Icc] at hu; rw [(hfd u).deriv]
        by_cases hh : (1 : ℝ) / 2 ≤ u
        · have hθ_hi : topTheta u < Real.pi - thetaWall0 := by unfold topTheta; nlinarith only [hu.2, hspan]
          have hθ_ge : Real.pi / 2 ≤ topTheta u := by unfold topTheta; nlinarith only [hh, hspan]
          have hsinθ : 0 < Real.sin (topTheta u) := Real.sin_pos_of_pos_of_lt_pi (by linarith only [hθ_ge, hpi.1]) (by linarith only [hθ0, hθ_hi])
          have hsinu : 0 < Real.sin (Real.pi * u) := Real.sin_pos_of_pos_of_lt_pi (by nlinarith only [hu.1, hpi.1]) (by nlinarith only [hu.2, hpi.1])
          have hr1 : 1 ≤ 2 - Real.cos (Real.pi * u) := by linarith [Real.cos_le_one (Real.pi * u)]
          have hcos0 : Real.cos (topTheta u) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hθ_ge (by linarith only [hθ0, hθ_hi, hpi.1])
          have h1 : Real.pi * Real.sin (Real.pi * u) * Real.cos (topTheta u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hcos0
          have h2 : 0 < (2 - Real.cos (Real.pi * u)) * (Real.pi - 2 * thetaWall0) * Real.sin (topTheta u) := by positivity
          dsimp only [f']; linarith only [h1, h2]
        · exact deriv_neg_first_half hu.1 (not_le.mp hh)
  intro a ha b hb hab; unfold gFanTop1X
  have h5 : 0 < Real.sqrt 5 / 2 := by positivity
  have := hf_anti ha hb hab; dsimp only [f] at this; nlinarith only [h5, this]

lemma gFanTop1X_zero : gFanTop1X 0 = 1 := by
  unfold gFanTop1X topTheta; rw [mul_zero, zero_mul, add_zero, Real.cos_zero, cos_thetaWall0]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne']; ring

lemma gFanTop1X_one : gFanTop1X 1 = -3 := by
  unfold gFanTop1X topTheta
  rw [mul_one, one_mul, show thetaWall0 + (Real.pi - 2 * thetaWall0) = Real.pi - thetaWall0 by ring,
    Real.cos_pi, Real.cos_pi_sub, cos_thetaWall0]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne']; ring


private lemma abs_cos_lt_two_sin_of_Ioo {θ : ℝ} (h1 : thetaWall0 < θ) (h2 : θ < Real.pi - thetaWall0) :
    |Real.cos θ| < 2 * Real.sin θ := by
  have hθ0 := thetaWall0_pos; have hθ1 := thetaWall0_lt_pi_fourth
  have hhalf : ∀ {φ : ℝ}, thetaWall0 < φ → φ < Real.pi / 2 → Real.cos φ < 2 * Real.sin φ := fun {φ} hlo hlt => by
    have hcp : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
    have ht : (1 : ℝ) / 2 < Real.tan φ := by
      calc (1 : ℝ) / 2 = Real.tan thetaWall0 := by rw [thetaWall0, Real.tan_arctan]
        _ < Real.tan φ := Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], hlt⟩ hlo
    rw [Real.tan_eq_sin_div_cos, div_lt_div_iff₀ zero_lt_two hcp] at ht; linarith
  by_cases heq : θ = Real.pi / 2
  · rw [heq, Real.cos_pi_div_two, Real.sin_pi_div_two]; norm_num
  · rcases lt_or_gt_of_ne heq with hlt | hgt
    · rw [abs_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩)]; exact hhalf h1 hlt
    · have hcp : 0 < Real.cos (Real.pi - θ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hcn : Real.cos θ < 0 := by rw [← neg_pos, ← Real.cos_pi_sub]; exact hcp
      rw [abs_of_neg hcn, ← Real.cos_pi_sub, ← Real.sin_pi_sub]; exact hhalf (by linarith) (by linarith)

lemma exists_topArc1_graph :
    ∃ yT zT : ℝ → ℝ,
      Continuous yT ∧ Continuous zT ∧
      yT (-3) = 1 ∧ yT 1 = 1 ∧ zT (-3) = 0 ∧ zT 1 = 0 ∧
      (∀ x ∈ Set.Ioo (-3 : ℝ) 1, 1 < yT x ∧ yT x < 200) ∧
      (∀ x ∈ Set.Ioo (-3 : ℝ) 1, -200 < zT x ∧ zT x < 0) ∧
      gFan '' topArc1 = {q | ∃ x ∈ Set.Icc (-3 : ℝ) 1, q = mkPt x (yT x) (zT x)} := by
  have hx_c : Continuous gFanTop1X := by
    unfold gFanTop1X topTheta
    exact (continuous_const.mul (continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).mul
      (Real.continuous_cos.comp (continuous_const.add (continuous_id.mul continuous_const)))
  let negX : ℝ → ℝ := fun u => if u ≤ 0 then -1 + u else if u ≤ 1 then -gFanTop1X u else 3 + (u - 1)
  have hnegXc : Continuous negX := by
    unfold negX
    have htail : Continuous (fun u : ℝ => if u ≤ 1 then -gFanTop1X u else 3 + (u - 1)) :=
      Continuous.if_le hx_c.neg (continuous_const.add (continuous_id.sub continuous_const))
        continuous_id continuous_const fun u hu => by rw [hu, gFanTop1X_one]; ring
    exact Continuous.if_le (continuous_const.add continuous_id) htail continuous_id continuous_const
      fun u hu => by rw [hu, gFanTop1X_zero]; simp
  have hnegXm : StrictMono negX := fun a b hab => by
    unfold negX; split_ifs with ha1 hb1 hb2 ha2 hb3 hb4 <;> try linarith
    · linarith [strictAntiOn_gFanTop1X ⟨le_rfl, zero_le_one⟩ ⟨by linarith, hb2⟩ (by linarith), gFanTop1X_zero]
    · linarith [strictAntiOn_gFanTop1X ⟨(not_le.mp ha1).le, ha2⟩ ⟨by linarith [not_le.mp ha1], hb4⟩ hab]
    · have hle : -gFanTop1X a ≤ 3 := by
        rcases eq_or_lt_of_le ha2 with rfl | hlt
        · rw [gFanTop1X_one]; norm_num
        · linarith [strictAntiOn_gFanTop1X ⟨by linarith, ha2⟩ ⟨zero_le_one, le_rfl⟩ hlt, gFanTop1X_one]
      linarith
  have hnegX0 : negX 0 = -1 := by unfold negX; simp
  have hnegX1 : negX 1 = 3 := by unfold negX; simp [gFanTop1X_one]
  have hnegXs : Function.Surjective negX := fun y => by
    by_cases h1 : y ≤ -1
    · exact ⟨y + 1, by unfold negX; simp [show y + 1 ≤ 0 by linarith]⟩
    · by_cases h2 : y ≤ 3
      · rcases intermediate_value_Icc zero_le_one hnegXc.continuousOn (by rw [hnegX0, hnegX1]; exact ⟨by linarith, h2⟩) with ⟨u, _, hu⟩
        exact ⟨u, hu⟩
      · exact ⟨y - 2, by unfold negX; simp [show ¬ y - 2 ≤ 0 by linarith, show ¬ y - 2 ≤ 1 by linarith]; ring⟩
  rcases continuous_param_inv (f := fun _ : Unit => negX) (hnegXc.comp continuous_snd)
    (fun _ => hnegXm) (fun _ => hnegXs) with ⟨gInv, hgIc, hgIl, hgIr⟩
  let uOfX : ℝ → ℝ := fun x => gInv () (-x)
  have huC : Continuous uOfX := (hgIc.comp (continuous_const.prodMk continuous_id)).comp continuous_neg
  have hnegX_eq : ∀ u ∈ Set.Icc (0 : ℝ) 1, negX u = -gFanTop1X u := fun u hu => by
    unfold negX; rcases eq_or_lt_of_le hu.1 with rfl | hp
    · simp [gFanTop1X_zero]
    · simp [not_le.mpr hp, hu.2]
  have hu_at : ∀ u ∈ Set.Icc (0 : ℝ) 1, uOfX (gFanTop1X u) = u := fun u hu => by
    dsimp [uOfX]; rw [← hnegX_eq u hu]; exact hgIl () u
  have hu_inv : ∀ x ∈ Set.Icc (-3 : ℝ) 1, uOfX x ∈ Set.Icc (0 : ℝ) 1 ∧ gFanTop1X (uOfX x) = x := fun x hx => by
    have hge : 0 ≤ uOfX x := hnegXm.le_iff_le.mp (by dsimp [uOfX]; rw [hgIr, hnegX0]; linarith [hx.2])
    have hle : uOfX x ≤ 1 := hnegXm.le_iff_le.mp (by dsimp [uOfX]; rw [hgIr, hnegX1]; linarith [hx.1])
    have hv := hgIr () (-x); dsimp [uOfX] at hv ⊢; rw [hnegX_eq _ ⟨hge, hle⟩] at hv; exact ⟨⟨hge, hle⟩, by linarith⟩
  have hu_ioo : ∀ x ∈ Set.Ioo (-3 : ℝ) 1, uOfX x ∈ Set.Ioo (0 : ℝ) 1 ∧ gFanTop1X (uOfX x) = x := fun x hx => by
    have hs := hu_inv x ⟨hx.1.le, hx.2.le⟩
    refine ⟨⟨lt_of_le_of_ne hs.1.1 fun h0 => by have := hs.2; rw [← h0, gFanTop1X_zero] at this; linarith [hx.2],
      lt_of_le_of_ne hs.1.2 fun h1 => by have := hs.2; rw [h1, gFanTop1X_one] at this; linarith [hx.1]⟩, hs.2⟩
  let yT : ℝ → ℝ := fun x =>
    ((Real.sqrt 5 / 2) * (2 - Real.cos (Real.pi * uOfX x)) * Real.sin (topTheta (uOfX x))) / cScale (gFanTop1X (uOfX x))
  let zT : ℝ → ℝ := fun x => -Real.sin (Real.pi * uOfX x)
  have hu_m3 : uOfX (-3) = 1 := by rw [← gFanTop1X_one, hu_at 1 ⟨zero_le_one, le_rfl⟩]
  have hu_p1 : uOfX 1 = 0 := by rw [← gFanTop1X_zero, hu_at 0 ⟨le_rfl, zero_le_one⟩]
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨yT, zT,
    (((continuous_const.mul (continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul huC)))).mul
      (Real.continuous_sin.comp (continuous_const.add (huC.mul continuous_const)))).div
      (continuous_cScale.comp (hx_c.comp huC)) fun x => (cScale_pos _).ne'),
    (Real.continuous_sin.comp (continuous_const.mul huC)).neg, ?_, ?_, by simp [zT, hu_m3], by simp [zT, hu_p1], ?_, ?_, ?_⟩
  · dsimp [yT]; rw [hu_m3, gFanTop1X_one, show topTheta 1 = Real.pi - thetaWall0 by unfold topTheta; ring,
      mul_one, Real.cos_pi, Real.sin_pi_sub, sin_thetaWall0, cScale_eq_half_abs (by norm_num) (by norm_num)]
    norm_num; field_simp [hsq5_pos.ne']
  · dsimp [yT]; rw [hu_p1, gFanTop1X_zero, show topTheta 0 = thetaWall0 by unfold topTheta; ring,
      mul_zero, Real.cos_zero, sin_thetaWall0, cScale_eq_half_abs (by norm_num) (by norm_num)]
    norm_num; field_simp [hsq5_pos.ne']
  · intro x hx; have hs := hu_ioo x hx; set u := uOfX x
    have hθ0 := thetaWall0_pos; have hθ1 := thetaWall0_lt_pi_fourth
    have hθ_lo : thetaWall0 < topTheta u := by unfold topTheta; nlinarith [hs.1.1]
    have hθ_hi : topTheta u < Real.pi - thetaWall0 := by unfold topTheta; nlinarith [hs.1.2]
    have hr_lo : 1 ≤ 2 - Real.cos (Real.pi * u) := by linarith [Real.cos_le_one (Real.pi * u)]
    have hr_hi : 2 - Real.cos (Real.pi * u) ≤ 3 := by linarith [Real.neg_one_le_cos (Real.pi * u)]
    have hsin_gt : 1 / Real.sqrt 5 < Real.sin (topTheta u) := by
      rw [← sin_thetaWall0]
      rcases le_total (topTheta u) (Real.pi / 2) with hle | hge
      · exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, hle⟩ hθ_lo
      · rw [← Real.sin_pi_sub (topTheta u)]; exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hcos_lt := abs_cos_lt_two_sin_of_Ioo hθ_lo hθ_hi
    dsimp [yT]; rw [hs.2]; have hcs_pos := cScale_pos x
    refine ⟨(one_lt_div hcs_pos).mpr ?_, (div_lt_iff₀ hcs_pos).mpr ?_⟩
    · unfold cScale; by_cases hax : |x| ≤ (2 : ℝ) / 5
      · rw [max_eq_left hax, min_eq_right (by norm_num)]
        have h12 : (Real.sqrt 5 / 2) * (1 / Real.sqrt 5) = 1 / 2 := by field_simp [hsq5_pos.ne']
        nlinarith [mul_lt_mul_of_pos_left hsin_gt (by positivity : 0 < (Real.sqrt 5 / 2) * (2 - Real.cos (Real.pi * u)))]
      · push Not at hax
        rw [max_eq_right hax.le, min_eq_right (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
        have hx_abs : |x| = (Real.sqrt 5 / 2) * (2 - Real.cos (Real.pi * u)) * |Real.cos (topTheta u)| := by
          rw [← hs.2]; unfold gFanTop1X; rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (by linarith)]
        rw [hx_abs]; nlinarith [mul_lt_mul_of_pos_left hcos_lt (by positivity : 0 < (Real.sqrt 5 / 2) * (2 - Real.cos (Real.pi * u)))]
    · have hcs_ge : (1 : ℝ) / 5 ≤ cScale x := by unfold cScale; linarith [le_min (show (2 : ℝ) / 5 ≤ 4 by norm_num) (le_max_left ((2 : ℝ) / 5) |x|)]
      have hsq5_lt : Real.sqrt 5 < 3 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), hsq5_pos]
      have hnum : (Real.sqrt 5 / 2) * (2 - Real.cos (Real.pi * u)) * Real.sin (topTheta u) ≤ (Real.sqrt 5 / 2) * 3 :=
        (mul_le_mul_of_nonneg_left (Real.sin_le_one _) (by positivity)).trans (by nlinarith [hsq5_pos])
      linarith
  · intro x hx; have hs := hu_ioo x hx; dsimp [zT]
    have hsp := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs.1.1) (by nlinarith [Real.pi_pos, hs.1.2])
    exact ⟨by linarith [Real.sin_le_one (Real.pi * uOfX x)], by linarith⟩
  · ext q; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hx_mem : gFanTop1X u ∈ Set.Icc (-3 : ℝ) 1 :=
        ⟨gFanTop1X_one ▸ strictAntiOn_gFanTop1X.antitoneOn hu ⟨zero_le_one, le_rfl⟩ hu.2,
         gFanTop1X_zero ▸ strictAntiOn_gFanTop1X.antitoneOn ⟨le_rfl, zero_le_one⟩ hu hu.1⟩
      refine ⟨gFanTop1X u, hx_mem, ?_⟩; change gFan (topArc1Pt u) = _
      rw [gFan_topArc1Pt hu]; dsimp [yT, zT]; rw [hu_at u hu]
    · rintro ⟨x, hx, rfl⟩; have hs := hu_inv x hx
      refine ⟨topArc1Pt (uOfX x), ⟨uOfX x, hs.1, rfl⟩, ?_⟩
      rw [gFan_topArc1Pt hs.1, hs.2]; dsimp [yT, zT]; rw [hs.2]

end TightKnotC22b
