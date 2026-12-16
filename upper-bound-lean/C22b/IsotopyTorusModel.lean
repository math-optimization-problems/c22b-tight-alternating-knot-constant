module

public import C22b.IsotopyTorus
import C22b.HarmTableData2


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

noncomputable def botArcIn : Set R3 :=
  {q | ∃ u ∈ Set.Icc (0 : ℝ) 1,
    let θ := Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0)
    let r := 2 + Real.cos (2 * Real.pi * u)
    q = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ, Real.sin (2 * Real.pi * u)]}

noncomputable def botArcOut : Set R3 :=
  {q | ∃ u ∈ Set.Icc (0 : ℝ) 1,
    let θ := Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0)
    let r := 2 - Real.cos (2 * Real.pi * u)
    q = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ, -Real.sin (2 * Real.pi * u)]}

noncomputable def TorusPreG (p : ℕ) : Set R3 :=
  tubeRightIn p ∪ topArc2 ∪ tubeLeftOut p ∪ botArcOut ∪
  tubeRightOut p ∪ topArc1 ∪ tubeLeftIn p ∪ botArcIn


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

private lemma gCirc_on_right (p : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    gCirc p (Real.arctan (y / 2)) =
      (2 * Real.pi * (p : ℝ) / ((4 * p + 3 : ℕ) : ℝ)) * y := by
  have hlo : -thetaWall0 ≤ Real.arctan (y / 2) := by
    rw [thetaWall0, ← Real.arctan_neg]; exact Real.arctan_mono (by linarith [hy.1])
  have hhi : Real.arctan (y / 2) ≤ thetaWall0 := Real.arctan_mono (by linarith [hy.2])
  have hmem : Real.arctan (y / 2) ∈ Set.Icc (-thetaWall0 + ((0 : ℤ) : ℝ) * (2 * Real.pi))
      (-thetaWall0 + (((0 : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi)) := by
    have := thetaWall0_lt_pi_fourth
    push_cast; exact ⟨by linarith, by linarith⟩
  rw [gCirc_eq_on_Icc p 0 hmem]; push_cast; simp only [zero_mul, sub_zero, add_zero]
  unfold gCirc0; dsimp only; simp only [hhi, ↓reduceIte, Real.tan_arctan]; push_cast; ring

private lemma gCirc_on_left (p : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    gCirc p (Real.pi + Real.arctan (-y / 2)) =
      Real.pi - Real.pi / ((4 * p + 3 : ℕ) : ℝ) -
        (2 * Real.pi * (p : ℝ) / ((4 * p + 3 : ℕ) : ℝ)) * y := by
  have hlo : -thetaWall0 ≤ Real.arctan (-y / 2) := by
    rw [thetaWall0, ← Real.arctan_neg]; exact Real.arctan_mono (by linarith [hy.2])
  have hhi : Real.arctan (-y / 2) ≤ thetaWall0 := Real.arctan_mono (by linarith [hy.1])
  have hθ0 := thetaWall0_pos; have hθ1 := thetaWall0_lt_pi_fourth
  have hmem : Real.pi + Real.arctan (-y / 2) ∈ Set.Icc (-thetaWall0 + ((0 : ℤ) : ℝ) * (2 * Real.pi))
      (-thetaWall0 + (((0 : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi)) := by
    push_cast; exact ⟨by linarith, by linarith⟩
  rw [gCirc_eq_on_Icc p 0 hmem]; push_cast; simp only [zero_mul, sub_zero, add_zero]
  unfold gCirc0; dsimp only
  have hnot1 : ¬ Real.pi + Real.arctan (-y / 2) ≤ thetaWall0 := by linarith
  have hle3 : Real.pi + Real.arctan (-y / 2) ≤ Real.pi + thetaWall0 := by linarith
  by_cases h2 : Real.pi + Real.arctan (-y / 2) ≤ Real.pi - thetaWall0
  · have heq : Real.arctan (-y / 2) = -thetaWall0 := by linarith
    have hy1 : y = 1 := by
      have htan := congrArg Real.tan heq
      rw [Real.tan_arctan, Real.tan_neg, thetaWall0, Real.tan_arctan] at htan; linarith
    subst hy1
    have hc : ((4 * p + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    have hden : Real.pi - 2 * thetaWall0 ≠ 0 := by linarith
    simp only [hnot1, h2, ↓reduceIte]
    rw [heq]
    have hnum : Real.pi + -thetaWall0 - thetaWall0 = Real.pi - 2 * thetaWall0 := by ring
    rw [hnum, div_self hden, one_mul]; push_cast; field_simp [hc]; ring
  · simp only [hnot1, h2, hle3, ↓reduceIte, add_sub_cancel_left, Real.tan_arctan]; push_cast; ring

private lemma gCirc_on_top (p : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    gCirc p (thetaWall0 + u * (Real.pi - 2 * thetaWall0)) =
      2 * Real.pi * (p : ℝ) / ((4 * p + 3 : ℕ) : ℝ) +
        u * (2 * Real.pi / ((4 * p + 3 : ℕ) : ℝ)) := by
  have hθ0 := thetaWall0_pos; have hθ1 := thetaWall0_lt_pi_fourth
  have hden : 0 < Real.pi - 2 * thetaWall0 := by linarith
  have hge : thetaWall0 ≤ thetaWall0 + u * (Real.pi - 2 * thetaWall0) := by nlinarith [hu.1]
  have hle : thetaWall0 + u * (Real.pi - 2 * thetaWall0) ≤ Real.pi - thetaWall0 := by nlinarith [hu.2]
  have hmem : thetaWall0 + u * (Real.pi - 2 * thetaWall0) ∈
      Set.Icc (-thetaWall0 + ((0 : ℤ) : ℝ) * (2 * Real.pi))
              (-thetaWall0 + (((0 : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi)) := by
    push_cast; exact ⟨by linarith, by linarith⟩
  rw [gCirc_eq_on_Icc p 0 hmem]; push_cast; simp only [zero_mul, sub_zero, add_zero]
  unfold gCirc0; dsimp only
  by_cases h1 : thetaWall0 + u * (Real.pi - 2 * thetaWall0) ≤ thetaWall0
  · have hu0 : u = 0 := by nlinarith [hu.1]
    subst hu0; simp only [zero_mul, add_zero, le_rfl, ↓reduceIte, thetaWall0, Real.tan_arctan]; push_cast; ring
  · simp only [h1, hle, ↓reduceIte, add_sub_cancel_left, mul_div_cancel_right₀ _ hden.ne']; push_cast; ring

private lemma gCirc_on_bot (p : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    gCirc p (Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0)) =
      (Real.pi - Real.pi / ((4 * p + 3 : ℕ) : ℝ) +
        2 * Real.pi * (p : ℝ) / ((4 * p + 3 : ℕ) : ℝ)) +
        u * (4 * Real.pi / ((4 * p + 3 : ℕ) : ℝ)) := by
  have hθ0 := thetaWall0_pos; have hθ1 := thetaWall0_lt_pi_fourth
  have hden : 0 < Real.pi - 2 * thetaWall0 := by linarith
  have hge : Real.pi + thetaWall0 ≤ Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0) := by nlinarith [hu.1]
  have hle : Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0) ≤ 2 * Real.pi - thetaWall0 := by nlinarith [hu.2]
  have hmem : Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0) ∈
      Set.Icc (-thetaWall0 + ((0 : ℤ) : ℝ) * (2 * Real.pi))
              (-thetaWall0 + (((0 : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi)) := by
    push_cast; exact ⟨by linarith, by linarith⟩
  rw [gCirc_eq_on_Icc p 0 hmem]; push_cast; simp only [zero_mul, sub_zero, add_zero]
  unfold gCirc0; dsimp only
  have hnot1 : ¬ Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0) ≤ thetaWall0 := by linarith
  have hnot2 : ¬ Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0) ≤ Real.pi - thetaWall0 := by linarith
  by_cases h3 : Real.pi + thetaWall0 + u * (Real.pi - 2 * thetaWall0) ≤ Real.pi + thetaWall0
  · have hu0 : u = 0 := by nlinarith [hu.1]
    subst hu0
    have h1' : ¬ Real.pi + thetaWall0 ≤ thetaWall0 := by linarith
    have h2' : ¬ Real.pi + thetaWall0 ≤ Real.pi - thetaWall0 := by linarith
    simp only [zero_mul, add_zero, h1', h2', le_rfl, ↓reduceIte, add_sub_cancel_left]
    rw [show Real.tan thetaWall0 = 1 / 2 from Real.tan_arctan _]; push_cast; ring
  · simp only [hnot1, hnot2, h3, ↓reduceIte, add_sub_cancel_left, mul_div_cancel_right₀ _ hden.ne']; push_cast; ring


private lemma toLp2_vec3_eq {a b c a' b' c' : ℝ} (ha : a = a') (hb : b = b') (hc : c = c') :
    WithLp.toLp 2 ![a, b, c] = WithLp.toLp 2 ![a', b', c'] := by
  subst ha hb hc; rfl

lemma polarWarp_gCirc_torusPreG {p : ℕ} (hp : 1 ≤ p) (heven : Even p) :
    polarWarp (gCirc p) '' TorusPreG p =
      stdTorusKnot (4 * p + 3) '' Set.Ico 0 (2 * Real.pi) := by
  rcases heven with ⟨m, rfl⟩
  set p' : ℕ := m + m
  set c : ℕ := 4 * p' + 3
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hp_pos : (0 : ℝ) < (p' : ℝ) := Nat.cast_pos.mpr (by omega)
  set t0 : ℝ := Real.pi * (p' : ℝ) / (c : ℝ)
  have ht0_pos : 0 < t0 := by dsimp only [t0]; positivity
  have hpi_c : 0 < Real.pi / (c : ℝ) := div_pos Real.pi_pos hc_pos
  have hper := gCirc_add_two_pi p'
  have h1_img : polarWarp (gCirc p') '' tubeRightIn p' = stdTorusKnot c '' Set.Icc (-t0) t0 := by
    ext q; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hr1 : 1 ≤ 2 + Real.cos (Real.pi * (p' : ℝ) * y) := by linarith [Real.neg_one_le_cos (Real.pi * (p' : ℝ) * y)]
      have hr3 : 2 + Real.cos (Real.pi * (p' : ℝ) * y) ≤ 3 := by linarith [Real.cos_le_one (Real.pi * (p' : ℝ) * y)]
      rw [hFan_right_tube hr1 hr3 hy.1 hy.2, polarWarp_polar hper (by linarith), gCirc_on_right p' hy]
      refine ⟨t0 * y, ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩, ?_⟩
      unfold stdTorusKnot
      have hct : (c : ℝ) * (t0 * y) = Real.pi * (p' : ℝ) * y := by dsimp only [t0]; field_simp [hc_pos.ne']
      have h2t : 2 * (t0 * y) = 2 * Real.pi * (p' : ℝ) / (c : ℝ) * y := by dsimp only [t0]; ring
      rw [hct, h2t]
    · rintro ⟨t, ht, rfl⟩
      set y : ℝ := t / t0
      have hy : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨(le_div_iff₀ ht0_pos).mpr (by linarith [ht.1]),
        (div_le_iff₀ ht0_pos).mpr (by linarith [ht.2])⟩
      have hr1 : 1 ≤ 2 + Real.cos (Real.pi * (p' : ℝ) * y) := by linarith [Real.neg_one_le_cos (Real.pi * (p' : ℝ) * y)]
      have hr3 : 2 + Real.cos (Real.pi * (p' : ℝ) * y) ≤ 3 := by linarith [Real.cos_le_one (Real.pi * (p' : ℝ) * y)]
      refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
      rw [hFan_right_tube hr1 hr3 hy.1 hy.2, polarWarp_polar hper (by linarith), gCirc_on_right p' hy]
      unfold stdTorusKnot
      have hct : Real.pi * (p' : ℝ) * y = (c : ℝ) * t := by dsimp only [y, t0]; field_simp [hc_pos.ne', hp_pos.ne', Real.pi_ne_zero]
      have h2t : 2 * Real.pi * (p' : ℝ) / (c : ℝ) * y = 2 * t := by dsimp only [y, t0]; field_simp [hc_pos.ne', hp_pos.ne', Real.pi_ne_zero]
      rw [hct, h2t]
  have h2_img : polarWarp (gCirc p') '' topArc2 = stdTorusKnot c '' Set.Icc t0 (t0 + Real.pi / (c : ℝ)) := by
    ext q; constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hr_pos : 0 < 2 + Real.cos (Real.pi * u) := by linarith [Real.neg_one_le_cos (Real.pi * u)]
      rw [polarWarp_polar hper hr_pos, gCirc_on_top p' hu]
      refine ⟨t0 + u * (Real.pi / (c : ℝ)), ⟨by nlinarith [hu.1, hpi_c], by nlinarith [hu.2, hpi_c]⟩, ?_⟩
      unfold stdTorusKnot
      have hct : (c : ℝ) * (t0 + u * (Real.pi / (c : ℝ))) = Real.pi * u + ((m : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp only [t0, p']; push_cast; field_simp [hc_pos.ne']; ring
      have h2t : 2 * (t0 + u * (Real.pi / (c : ℝ))) =
          2 * Real.pi * (p' : ℝ) / (c : ℝ) + u * (2 * Real.pi / (c : ℝ)) := by dsimp only [t0]; ring
      rw [hct, h2t, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    · rintro ⟨t, ht, rfl⟩
      set u : ℝ := (t - t0) * (c : ℝ) / Real.pi
      have hu : u ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [u]; constructor
        · exact div_nonneg (mul_nonneg (by linarith [ht.1]) hc_pos.le) Real.pi_pos.le
        · rw [div_le_one Real.pi_pos]; have := (le_div_iff₀ hc_pos).mp (show t - t0 ≤ Real.pi / (c : ℝ) by linarith [ht.2]); linarith
      have hr_pos : 0 < 2 + Real.cos (Real.pi * u) := by linarith [Real.neg_one_le_cos (Real.pi * u)]
      refine ⟨_, ⟨u, hu, rfl⟩, ?_⟩
      rw [polarWarp_polar hper hr_pos, gCirc_on_top p' hu]
      unfold stdTorusKnot
      have hct : (c : ℝ) * t = Real.pi * u + ((m : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp only [u, t0, p']; push_cast; field_simp [hc_pos.ne', Real.pi_ne_zero]; ring
      have h2t : 2 * Real.pi * (p' : ℝ) / (c : ℝ) + u * (2 * Real.pi / (c : ℝ)) = 2 * t := by
        dsimp only [u, t0]; field_simp [hc_pos.ne', Real.pi_ne_zero]; ring
      rw [hct, h2t, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have h3_img : polarWarp (gCirc p') '' tubeLeftOut p' =
      stdTorusKnot c '' Set.Icc (t0 + Real.pi / (c : ℝ)) (3 * t0 + Real.pi / (c : ℝ)) := by
    ext q; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hr1 : 1 ≤ 2 - Real.cos (Real.pi * (p' : ℝ) * y) := by linarith [Real.cos_le_one (Real.pi * (p' : ℝ) * y)]
      have hr3 : 2 - Real.cos (Real.pi * (p' : ℝ) * y) ≤ 3 := by linarith [Real.neg_one_le_cos (Real.pi * (p' : ℝ) * y)]
      rw [hFan_left_tube hr1 hr3 hy.1 hy.2, polarWarp_polar hper (by linarith), gCirc_on_left p' hy]
      refine ⟨Real.pi / 2 - Real.pi / (2 * (c : ℝ)) - t0 * y, ⟨?_, ?_⟩, ?_⟩
      · have hmid : Real.pi / 2 - Real.pi / (2 * (c : ℝ)) = 2 * t0 + Real.pi / (c : ℝ) := by
          dsimp only [t0, c]; push_cast; field_simp [hc_pos.ne']; ring
        nlinarith [hy.2]
      · have hmid : Real.pi / 2 - Real.pi / (2 * (c : ℝ)) = 2 * t0 + Real.pi / (c : ℝ) := by
          dsimp only [t0, c]; push_cast; field_simp [hc_pos.ne']; ring
        nlinarith [hy.1]
      · unfold stdTorusKnot
        have hct : (c : ℝ) * (Real.pi / 2 - Real.pi / (2 * (c : ℝ)) - t0 * y) =
            (Real.pi - Real.pi * (p' : ℝ) * y) + ((p' : ℤ) : ℝ) * (2 * Real.pi) := by
          dsimp only [t0, c]; push_cast; field_simp [hc_pos.ne']; ring
        have h2t : 2 * (Real.pi / 2 - Real.pi / (2 * (c : ℝ)) - t0 * y) =
            Real.pi - Real.pi / (c : ℝ) - 2 * Real.pi * (p' : ℝ) / (c : ℝ) * y := by dsimp only [t0]; ring
        rw [hct, h2t, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
          Real.cos_pi_sub, Real.sin_pi_sub]
        exact toLp2_vec3_eq (by ring) (by ring) (by ring)
    · rintro ⟨t, ht, rfl⟩
      set y : ℝ := (Real.pi / 2 - Real.pi / (2 * (c : ℝ)) - t) / t0
      have hmid : Real.pi / 2 - Real.pi / (2 * (c : ℝ)) = 2 * t0 + Real.pi / (c : ℝ) := by
        dsimp only [t0, c]; push_cast; field_simp [hc_pos.ne']; ring
      have hy : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨(le_div_iff₀ ht0_pos).mpr (by linarith [ht.2]),
        (div_le_iff₀ ht0_pos).mpr (by linarith [ht.1])⟩
      have hr1 : 1 ≤ 2 - Real.cos (Real.pi * (p' : ℝ) * y) := by linarith [Real.cos_le_one (Real.pi * (p' : ℝ) * y)]
      have hr3 : 2 - Real.cos (Real.pi * (p' : ℝ) * y) ≤ 3 := by linarith [Real.neg_one_le_cos (Real.pi * (p' : ℝ) * y)]
      refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
      rw [hFan_left_tube hr1 hr3 hy.1 hy.2, polarWarp_polar hper (by linarith), gCirc_on_left p' hy]
      unfold stdTorusKnot
      have hct : (c : ℝ) * t = (Real.pi - Real.pi * (p' : ℝ) * y) + ((p' : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp only [y, t0, c]; push_cast; field_simp [hc_pos.ne', hp_pos.ne', Real.pi_ne_zero]; ring
      have h2t : Real.pi - Real.pi / (c : ℝ) - 2 * Real.pi * (p' : ℝ) / (c : ℝ) * y = 2 * t := by
        dsimp only [y, t0]; field_simp [hc_pos.ne', hp_pos.ne', Real.pi_ne_zero]; ring
      rw [hct, h2t, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
        Real.cos_pi_sub, Real.sin_pi_sub]
      exact toLp2_vec3_eq (by ring) (by ring) (by ring)
  have h4_img : polarWarp (gCirc p') '' botArcOut =
      stdTorusKnot c '' Set.Icc (3 * t0 + Real.pi / (c : ℝ)) (Real.pi - t0) := by
    have hend : 3 * t0 + Real.pi / (c : ℝ) + 2 * Real.pi / (c : ℝ) = Real.pi - t0 := by
      dsimp only [t0, c]; push_cast; field_simp [hc_pos.ne']; ring
    have h2pi_c : 0 < 2 * Real.pi / (c : ℝ) := by positivity
    ext q; constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hr_pos : 0 < 2 - Real.cos (2 * Real.pi * u) := by linarith [Real.cos_le_one (2 * Real.pi * u)]
      rw [polarWarp_polar hper hr_pos, gCirc_on_bot p' hu]
      refine ⟨3 * t0 + Real.pi / (c : ℝ) + u * (2 * Real.pi / (c : ℝ)),
        ⟨by nlinarith [hu.1, h2pi_c], by nlinarith [hu.2, h2pi_c]⟩, ?_⟩
      unfold stdTorusKnot
      have hct : (c : ℝ) * (3 * t0 + Real.pi / (c : ℝ) + u * (2 * Real.pi / (c : ℝ))) =
          (Real.pi + 2 * Real.pi * u) + ((3 * m : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp only [t0, p']; push_cast; field_simp [hc_pos.ne']; ring
      have h2t : 2 * (3 * t0 + Real.pi / (c : ℝ) + u * (2 * Real.pi / (c : ℝ))) =
          Real.pi - Real.pi / (c : ℝ) + 2 * Real.pi * (p' : ℝ) / (c : ℝ) +
            u * (4 * Real.pi / (c : ℝ)) := by
        dsimp only [t0, c]; push_cast; field_simp [hc_pos.ne']; ring
      rw [hct, h2t, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
        add_comm Real.pi, Real.cos_add_pi, Real.sin_add_pi]
      exact toLp2_vec3_eq (by ring) (by ring) (by ring)
    · rintro ⟨t, ht, rfl⟩
      set u : ℝ := (t - (3 * t0 + Real.pi / (c : ℝ))) * (c : ℝ) / (2 * Real.pi)
      have hu : u ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [u]; constructor
        · exact div_nonneg (mul_nonneg (by linarith [ht.1]) hc_pos.le) (by positivity)
        · rw [div_le_one (by positivity)]
          have := (le_div_iff₀ hc_pos).mp (show t - (3 * t0 + Real.pi / (c : ℝ)) ≤ 2 * Real.pi / (c : ℝ) by linarith [ht.2])
          linarith
      have hr_pos : 0 < 2 - Real.cos (2 * Real.pi * u) := by linarith [Real.cos_le_one (2 * Real.pi * u)]
      refine ⟨_, ⟨u, hu, rfl⟩, ?_⟩
      rw [polarWarp_polar hper hr_pos, gCirc_on_bot p' hu]
      unfold stdTorusKnot
      have hct : (c : ℝ) * t = (Real.pi + 2 * Real.pi * u) + ((3 * m : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp only [u, t0, p']; push_cast; field_simp [hc_pos.ne', Real.pi_ne_zero]; ring
      have h2t : Real.pi - Real.pi / (c : ℝ) + 2 * Real.pi * (p' : ℝ) / (c : ℝ) +
          u * (4 * Real.pi / (c : ℝ)) = 2 * t := by
        dsimp only [u, t0, c]; push_cast; field_simp [hc_pos.ne', Real.pi_ne_zero]; ring
      rw [hct, h2t, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
        add_comm Real.pi, Real.cos_add_pi, Real.sin_add_pi]
      exact toLp2_vec3_eq (by ring) (by ring) (by ring)
  have hodd_shift : ∀ t : ℝ, stdTorusKnot c (t + Real.pi) =
      WithLp.toLp 2 ![(2 - Real.cos ((c : ℝ) * t)) * Real.cos (2 * t),
                      (2 - Real.cos ((c : ℝ) * t)) * Real.sin (2 * t),
                      -Real.sin ((c : ℝ) * t)] := by
    intro t; unfold stdTorusKnot
    have hct : (c : ℝ) * (t + Real.pi) = ((c : ℝ) * t + Real.pi) + ((2 * p' + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp only [c]; push_cast; ring
    have h2t : 2 * (t + Real.pi) = 2 * t + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [hct, h2t, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_add_pi, Real.sin_add_pi]
    exact toLp2_vec3_eq (by ring) (by ring) (by ring)
  have h5_img : polarWarp (gCirc p') '' tubeRightOut p' =
      stdTorusKnot c '' Set.Icc (Real.pi - t0) (Real.pi + t0) := by
    ext q; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hr1 : 1 ≤ 2 - Real.cos (Real.pi * (p' : ℝ) * y) := by linarith [Real.cos_le_one (Real.pi * (p' : ℝ) * y)]
      have hr3 : 2 - Real.cos (Real.pi * (p' : ℝ) * y) ≤ 3 := by linarith [Real.neg_one_le_cos (Real.pi * (p' : ℝ) * y)]
      rw [hFan_right_tube hr1 hr3 hy.1 hy.2, polarWarp_polar hper (by linarith), gCirc_on_right p' hy]
      refine ⟨t0 * y + Real.pi, ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩, ?_⟩
      rw [hodd_shift]
      have hct : (c : ℝ) * (t0 * y) = Real.pi * (p' : ℝ) * y := by dsimp only [t0]; field_simp [hc_pos.ne']
      have h2t : 2 * (t0 * y) = 2 * Real.pi * (p' : ℝ) / (c : ℝ) * y := by dsimp only [t0]; ring
      rw [hct, h2t]
    · rintro ⟨t, ht, rfl⟩
      set y : ℝ := (t - Real.pi) / t0
      have hy : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨(le_div_iff₀ ht0_pos).mpr (by linarith [ht.1]),
        (div_le_iff₀ ht0_pos).mpr (by linarith [ht.2])⟩
      have hr1 : 1 ≤ 2 - Real.cos (Real.pi * (p' : ℝ) * y) := by linarith [Real.cos_le_one (Real.pi * (p' : ℝ) * y)]
      have hr3 : 2 - Real.cos (Real.pi * (p' : ℝ) * y) ≤ 3 := by linarith [Real.neg_one_le_cos (Real.pi * (p' : ℝ) * y)]
      refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
      rw [hFan_right_tube hr1 hr3 hy.1 hy.2, polarWarp_polar hper (by linarith), gCirc_on_right p' hy]
      rw [show t = (t - Real.pi) + Real.pi by ring, hodd_shift]
      have hct : Real.pi * (p' : ℝ) * y = (c : ℝ) * (t - Real.pi) := by dsimp only [y, t0]; field_simp [hc_pos.ne', hp_pos.ne', Real.pi_ne_zero]
      have h2t : 2 * Real.pi * (p' : ℝ) / (c : ℝ) * y = 2 * (t - Real.pi) := by dsimp only [y, t0]; field_simp [hc_pos.ne', hp_pos.ne', Real.pi_ne_zero]
      rw [hct, h2t]
  have h6_img : polarWarp (gCirc p') '' topArc1 =
      stdTorusKnot c '' Set.Icc (Real.pi + t0) (Real.pi + t0 + Real.pi / (c : ℝ)) := by
    ext q; constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hr_pos : 0 < 2 - Real.cos (Real.pi * u) := by linarith [Real.cos_le_one (Real.pi * u)]
      rw [polarWarp_polar hper hr_pos, gCirc_on_top p' hu]
      refine ⟨(t0 + u * (Real.pi / (c : ℝ))) + Real.pi, ⟨by nlinarith [hu.1, hpi_c], by nlinarith [hu.2, hpi_c]⟩, ?_⟩
      rw [hodd_shift]
      have hct : (c : ℝ) * (t0 + u * (Real.pi / (c : ℝ))) = Real.pi * u + ((m : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp only [t0, p']; push_cast; field_simp [hc_pos.ne']; ring
      have h2t : 2 * (t0 + u * (Real.pi / (c : ℝ))) =
          2 * Real.pi * (p' : ℝ) / (c : ℝ) + u * (2 * Real.pi / (c : ℝ)) := by dsimp only [t0]; ring
      rw [hct, h2t, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    · rintro ⟨t, ht, rfl⟩
      set u : ℝ := (t - Real.pi - t0) * (c : ℝ) / Real.pi
      have hu : u ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [u]; constructor
        · exact div_nonneg (mul_nonneg (by linarith [ht.1]) hc_pos.le) Real.pi_pos.le
        · rw [div_le_one Real.pi_pos]; have := (le_div_iff₀ hc_pos).mp (show t - Real.pi - t0 ≤ Real.pi / (c : ℝ) by linarith [ht.2]); linarith
      have hr_pos : 0 < 2 - Real.cos (Real.pi * u) := by linarith [Real.cos_le_one (Real.pi * u)]
      refine ⟨_, ⟨u, hu, rfl⟩, ?_⟩
      rw [polarWarp_polar hper hr_pos, gCirc_on_top p' hu, show t = (t - Real.pi) + Real.pi by ring, hodd_shift]
      have hct : (c : ℝ) * (t - Real.pi) = Real.pi * u + ((m : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp only [u, t0, p']; push_cast; field_simp [hc_pos.ne', Real.pi_ne_zero]; ring
      have h2t : 2 * Real.pi * (p' : ℝ) / (c : ℝ) + u * (2 * Real.pi / (c : ℝ)) = 2 * (t - Real.pi) := by
        dsimp only [u, t0]; field_simp [hc_pos.ne', Real.pi_ne_zero]; ring
      rw [hct, h2t, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have h7_img : polarWarp (gCirc p') '' tubeLeftIn p' =
      stdTorusKnot c '' Set.Icc (Real.pi + t0 + Real.pi / (c : ℝ)) (Real.pi + 3 * t0 + Real.pi / (c : ℝ)) := by
    have hmid : Real.pi / 2 - Real.pi / (2 * (c : ℝ)) = 2 * t0 + Real.pi / (c : ℝ) := by
      dsimp only [t0, c]; push_cast; field_simp [hc_pos.ne']; ring
    ext q; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hr1 : 1 ≤ 2 + Real.cos (Real.pi * (p' : ℝ) * y) := by linarith [Real.neg_one_le_cos (Real.pi * (p' : ℝ) * y)]
      have hr3 : 2 + Real.cos (Real.pi * (p' : ℝ) * y) ≤ 3 := by linarith [Real.cos_le_one (Real.pi * (p' : ℝ) * y)]
      rw [hFan_left_tube hr1 hr3 hy.1 hy.2, polarWarp_polar hper (by linarith), gCirc_on_left p' hy]
      refine ⟨(Real.pi / 2 - Real.pi / (2 * (c : ℝ)) - t0 * y) + Real.pi, ⟨by nlinarith [hy.2], by nlinarith [hy.1]⟩, ?_⟩
      rw [hodd_shift]
      have hct : (c : ℝ) * (Real.pi / 2 - Real.pi / (2 * (c : ℝ)) - t0 * y) =
          (Real.pi - Real.pi * (p' : ℝ) * y) + ((p' : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp only [t0, c]; push_cast; field_simp [hc_pos.ne']; ring
      have h2t : 2 * (Real.pi / 2 - Real.pi / (2 * (c : ℝ)) - t0 * y) =
          Real.pi - Real.pi / (c : ℝ) - 2 * Real.pi * (p' : ℝ) / (c : ℝ) * y := by dsimp only [t0]; ring
      rw [hct, h2t, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
        Real.cos_pi_sub, Real.sin_pi_sub]
      exact toLp2_vec3_eq (by ring) (by ring) (by ring)
    · rintro ⟨t, ht, rfl⟩
      set y : ℝ := (Real.pi / 2 - Real.pi / (2 * (c : ℝ)) - (t - Real.pi)) / t0
      have hy : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨(le_div_iff₀ ht0_pos).mpr (by linarith [ht.2]),
        (div_le_iff₀ ht0_pos).mpr (by linarith [ht.1])⟩
      have hr1 : 1 ≤ 2 + Real.cos (Real.pi * (p' : ℝ) * y) := by linarith [Real.neg_one_le_cos (Real.pi * (p' : ℝ) * y)]
      have hr3 : 2 + Real.cos (Real.pi * (p' : ℝ) * y) ≤ 3 := by linarith [Real.cos_le_one (Real.pi * (p' : ℝ) * y)]
      refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
      rw [hFan_left_tube hr1 hr3 hy.1 hy.2, polarWarp_polar hper (by linarith), gCirc_on_left p' hy,
        show t = (t - Real.pi) + Real.pi by ring, hodd_shift]
      have hct : (c : ℝ) * (t - Real.pi) = (Real.pi - Real.pi * (p' : ℝ) * y) + ((p' : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp only [y, t0, c]; push_cast; field_simp [hc_pos.ne', hp_pos.ne', Real.pi_ne_zero]; ring
      have h2t : Real.pi - Real.pi / (c : ℝ) - 2 * Real.pi * (p' : ℝ) / (c : ℝ) * y = 2 * (t - Real.pi) := by
        dsimp only [y, t0]; field_simp [hc_pos.ne', hp_pos.ne', Real.pi_ne_zero]; ring
      rw [hct, h2t, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
        Real.cos_pi_sub, Real.sin_pi_sub]
      exact toLp2_vec3_eq (by ring) (by ring) (by ring)
  have h8_img : polarWarp (gCirc p') '' botArcIn =
      stdTorusKnot c '' Set.Icc (Real.pi + 3 * t0 + Real.pi / (c : ℝ)) (-t0 + 2 * Real.pi) := by
    have hend : 3 * t0 + Real.pi / (c : ℝ) + 2 * Real.pi / (c : ℝ) = Real.pi - t0 := by
      dsimp only [t0, c]; push_cast; field_simp [hc_pos.ne']; ring
    have h2pi_c : 0 < 2 * Real.pi / (c : ℝ) := by positivity
    ext q; constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hr_pos : 0 < 2 + Real.cos (2 * Real.pi * u) := by linarith [Real.neg_one_le_cos (2 * Real.pi * u)]
      rw [polarWarp_polar hper hr_pos, gCirc_on_bot p' hu]
      refine ⟨(3 * t0 + Real.pi / (c : ℝ) + u * (2 * Real.pi / (c : ℝ))) + Real.pi,
        ⟨by nlinarith [hu.1, h2pi_c], by nlinarith [hu.2, h2pi_c]⟩, ?_⟩
      rw [hodd_shift]
      have hct : (c : ℝ) * (3 * t0 + Real.pi / (c : ℝ) + u * (2 * Real.pi / (c : ℝ))) =
          (Real.pi + 2 * Real.pi * u) + ((3 * m : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp only [t0, p']; push_cast; field_simp [hc_pos.ne']; ring
      have h2t : 2 * (3 * t0 + Real.pi / (c : ℝ) + u * (2 * Real.pi / (c : ℝ))) =
          Real.pi - Real.pi / (c : ℝ) + 2 * Real.pi * (p' : ℝ) / (c : ℝ) +
            u * (4 * Real.pi / (c : ℝ)) := by
        dsimp only [t0, c]; push_cast; field_simp [hc_pos.ne']; ring
      rw [hct, h2t, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
        add_comm Real.pi, Real.cos_add_pi, Real.sin_add_pi]
      exact toLp2_vec3_eq (by ring) (by ring) (by ring)
    · rintro ⟨t, ht, rfl⟩
      set u : ℝ := (t - Real.pi - (3 * t0 + Real.pi / (c : ℝ))) * (c : ℝ) / (2 * Real.pi)
      have hu : u ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [u]; constructor
        · exact div_nonneg (mul_nonneg (by linarith [ht.1]) hc_pos.le) (by positivity)
        · rw [div_le_one (by positivity)]
          have := (le_div_iff₀ hc_pos).mp (show t - Real.pi - (3 * t0 + Real.pi / (c : ℝ)) ≤ 2 * Real.pi / (c : ℝ) by linarith [ht.2])
          linarith
      have hr_pos : 0 < 2 + Real.cos (2 * Real.pi * u) := by linarith [Real.neg_one_le_cos (2 * Real.pi * u)]
      refine ⟨_, ⟨u, hu, rfl⟩, ?_⟩
      rw [polarWarp_polar hper hr_pos, gCirc_on_bot p' hu, show t = (t - Real.pi) + Real.pi by ring, hodd_shift]
      have hct : (c : ℝ) * (t - Real.pi) = (Real.pi + 2 * Real.pi * u) + ((3 * m : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp only [u, t0, p']; push_cast; field_simp [hc_pos.ne', Real.pi_ne_zero]; ring
      have h2t : Real.pi - Real.pi / (c : ℝ) + 2 * Real.pi * (p' : ℝ) / (c : ℝ) +
          u * (4 * Real.pi / (c : ℝ)) = 2 * (t - Real.pi) := by
        dsimp only [u, t0, c]; push_cast; field_simp [hc_pos.ne', Real.pi_ne_zero]; ring
      rw [hct, h2t, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
        add_comm Real.pi, Real.cos_add_pi, Real.sin_add_pi]
      exact toLp2_vec3_eq (by ring) (by ring) (by ring)
  have hend : 3 * t0 + Real.pi / (c : ℝ) ≤ Real.pi - t0 := by
    have h2pi_c : 0 < 2 * Real.pi / (c : ℝ) := by positivity
    have : 3 * t0 + Real.pi / (c : ℝ) + 2 * Real.pi / (c : ℝ) = Real.pi - t0 := by
      dsimp only [t0, c]; push_cast; field_simp [hc_pos.ne']; ring
    linarith
  change polarWarp (gCirc p') '' TorusPreG p' = stdTorusKnot c '' Set.Ico 0 (2 * Real.pi)
  unfold TorusPreG
  simp only [Set.image_union, h1_img, h2_img, h3_img, h4_img, h5_img, h6_img, h7_img, h8_img]
  simp only [← Set.image_union]
  rw [Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith),
    Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith),
    Set.Icc_union_Icc_eq_Icc (by linarith) hend,
    Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith),
    Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith),
    Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith),
    Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
  exact stdTorusKnot_image_Icc_shift c (-t0)

lemma ambientIsotopic_torusPreG {p : ℕ} (hp : 1 ≤ p) (heven : Even p) :
    AmbientIsotopic (TorusPreG p) (stdTorusKnot (4 * p + 3) '' Set.Ico 0 (2 * Real.pi)) := by
  rw [← polarWarp_gCirc_torusPreG hp heven]
  exact ambientIsotopic_hCirc hp (TorusPreG p)

end TightKnotC22b
