module

public import C22b.IsotopyCapBodyA


@[expose] public section

open Real

namespace TightKnotC22b

noncomputable def cR0 : ℝ := cCenter - capX true

lemma cR0_bounds : (3 : ℝ) / 2 < cR0 ∧ cR0 < (235 : ℝ) / 100 := by
  have hb := unwound_bounds 0
  have hx : unwoundX true 0 = capX true := by
    unfold unwoundX capX; rw [(strand_zero_bdy true 1).2.1, zero_mul, Real.cos_zero, Real.sin_zero]; ring
  have hy : unwoundY true 0 = 0 := by
    unfold unwoundY; rw [(strand_zero_bdy true 1).2.1, (strand_zero_bdy true 1).1, zero_mul, Real.sin_zero, Real.cos_zero]; ring
  have hdot : 1 < cR0 := by
    have h4 := hb.2.2.2.1
    rw [hx, hy, Real.cos_zero, Real.sin_zero] at h4; unfold cR0; linarith
  have hlo : (5 : ℝ) / 2 < cR0 ^ 2 := by
    have h2 := hb.2.1; rw [hx, hy] at h2; unfold cR0; nlinarith
  have hhi : cR0 ^ 2 < (11 : ℝ) / 2 := by
    have h3 := hb.2.2.1; rw [hx, hy] at h3; unfold cR0; nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

noncomputable def outerAngErr (a : ℝ) : ℝ :=
  let dx := unwoundX true a - cCenter
  let dy := unwoundY true a
  let ux := dx * Real.cos a - dy * Real.sin a
  let uy := dx * Real.sin a + dy * Real.cos a
  Real.arctan (uy / (-ux))

noncomputable def outerRad (a : ℝ) : ℝ :=
  Real.sqrt ((unwoundX true a - cCenter) ^ 2 + unwoundY true a ^ 2)

lemma outerRad_bounds (a : ℝ) : (3 : ℝ) / 2 < outerRad a ∧ outerRad a < (235 : ℝ) / 100 := by
  have hb := unwound_bounds a
  have hsq : outerRad a ^ 2 = (unwoundX true a - cCenter) ^ 2 + unwoundY true a ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hnn : 0 ≤ outerRad a := Real.sqrt_nonneg _
  exact ⟨by nlinarith [hb.2.1], by nlinarith [hb.2.2.1]⟩

lemma continuous_unwoundX_true : Continuous (unwoundX true) := by
  unfold unwoundX
  have hx : Continuous (strandX true 1) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_strandX true 1 u).continuousAt
  have hy : Continuous (strandY true 1) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_strandY true 1 u).continuousAt
  have hz : Continuous (strandZ true) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_strandZ true u).continuousAt
  exact (hx.mul (Real.continuous_cos.comp (hz.mul continuous_const))).sub
    (hy.mul (Real.continuous_sin.comp (hz.mul continuous_const)))

lemma continuous_unwoundY_true : Continuous (unwoundY true) := by
  unfold unwoundY
  have hx : Continuous (strandX true 1) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_strandX true 1 u).continuousAt
  have hy : Continuous (strandY true 1) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_strandY true 1 u).continuousAt
  have hz : Continuous (strandZ true) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_strandZ true u).continuousAt
  exact ((hx.neg).mul (Real.continuous_sin.comp (hz.mul continuous_const))).sub
    (hy.mul (Real.continuous_cos.comp (hz.mul continuous_const)))

lemma continuous_outerAngErr : Continuous outerAngErr := by
  unfold outerAngErr
  have hdx : Continuous (fun a => unwoundX true a - cCenter) := continuous_unwoundX_true.sub continuous_const
  have hdy : Continuous (fun a => unwoundY true a) := continuous_unwoundY_true
  have hux : Continuous (fun a => (unwoundX true a - cCenter) * Real.cos a - unwoundY true a * Real.sin a) :=
    (hdx.mul Real.continuous_cos).sub (hdy.mul Real.continuous_sin)
  have huy : Continuous (fun a => (unwoundX true a - cCenter) * Real.sin a + unwoundY true a * Real.cos a) :=
    (hdx.mul Real.continuous_sin).add (hdy.mul Real.continuous_cos)
  have hne : ∀ a, -((unwoundX true a - cCenter) * Real.cos a - unwoundY true a * Real.sin a) ≠ 0 := by
    intro a; have h := (unwound_bounds a).2.2.2.1; linarith
  exact Real.continuous_arctan.comp (huy.div hux.neg hne)

lemma continuous_outerRad : Continuous outerRad :=
  (((continuous_unwoundX_true.sub continuous_const).pow 2).add (continuous_unwoundY_true.pow 2)).sqrt

lemma outer_at_zero_and_paramU (n : ℕ) :
    outerAngErr 0 = 0 ∧ outerAngErr (paramU n) = 0 ∧
    outerRad 0 = cR0 ∧ outerRad (paramU n) = cR0 := by
  have hx0 : unwoundX true 0 = capX true := by
    unfold unwoundX capX; rw [(strand_zero_bdy true 1).2.1, zero_mul, Real.cos_zero, Real.sin_zero]; ring
  have hy0 : unwoundY true 0 = 0 := by
    unfold unwoundY; rw [(strand_zero_bdy true 1).2.1, (strand_zero_bdy true 1).1, zero_mul, Real.sin_zero, Real.cos_zero]; ring
  have hsh : unwoundX true (paramU n) = capX true ∧ unwoundY true (paramU n) = 0 := by
    have hp := strandPos_add_paramU true 1 n 0
    have hxU : strandX true 1 (paramU n) = strandX true 1 0 := by
      have := congrArg (fun p : R3 => p 0) hp; simpa [strandPos] using this
    have hyU : strandY true 1 (paramU n) = strandY true 1 0 := by
      have := congrArg (fun p : R3 => p 1) hp; simpa [strandPos] using this
    unfold unwoundX unwoundY
    rw [hxU, hyU, strandZ_paramU, paramZ_mul_cAlpha,
      show ((31 * n : ℤ) : ℝ) * (2 * Real.pi) = 0 + ((31 * n : ℤ) : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_zero, Real.sin_zero,
      (strand_zero_bdy true 1).1]
    exact ⟨by unfold capX; ring, by ring⟩
  have hcosU : Real.cos (paramU n) = 1 := by
    unfold paramU
    rw [show ((n * paramP : ℕ) : ℝ) * (2 * Real.pi) = 0 + (((n * paramP : ℕ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_zero]
  have hsinU : Real.sin (paramU n) = 0 := by
    unfold paramU
    rw [show ((n * paramP : ℕ) : ℝ) * (2 * Real.pi) = 0 + (((n * paramP : ℕ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_zero]
  have hR0_pos : 0 < cR0 := by linarith [cR0_bounds.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold outerAngErr; simp [hx0, hy0]
  · unfold outerAngErr; simp [hsh.1, hsh.2, hcosU, hsinU]
  · unfold outerRad; rw [hx0, hy0, zero_pow two_ne_zero, add_zero,
      show (capX true - cCenter) ^ 2 = cR0 ^ 2 by unfold cR0; ring, Real.sqrt_sq hR0_pos.le]
  · unfold outerRad; rw [hsh.1, hsh.2, zero_pow two_ne_zero, add_zero,
      show (capX true - cCenter) ^ 2 = cR0 ^ 2 by unfold cR0; ring, Real.sqrt_sq hR0_pos.le]

lemma rot_outer_exact (a : ℝ) :
    Real.cos (outerAngErr a) * (unwoundX true a - cCenter) -
      Real.sin (outerAngErr a) * unwoundY true a = -outerRad a * Real.cos a ∧
    Real.sin (outerAngErr a) * (unwoundX true a - cCenter) +
      Real.cos (outerAngErr a) * unwoundY true a = outerRad a * Real.sin a := by
  set dx := unwoundX true a - cCenter
  set dy := unwoundY true a
  set ux := dx * Real.cos a - dy * Real.sin a
  set uy := dx * Real.sin a + dy * Real.cos a
  set r := outerRad a
  have hr_pos : 0 < r := by linarith [(outerRad_bounds a).1]
  have hux_neg : 0 < -ux := by have := (unwound_bounds a).2.2.2.1; dsimp only [ux, dx, dy]; linarith
  have hsq : ux ^ 2 + uy ^ 2 = r ^ 2 := by
    have hr2 : r ^ 2 = dx ^ 2 + dy ^ 2 := Real.sq_sqrt (by positivity)
    rw [hr2]; dsimp only [ux, uy]; linear_combination (dx ^ 2 + dy ^ 2) * Real.cos_sq_add_sin_sq a
  have hden : Real.sqrt (1 + (uy / (-ux)) ^ 2) = r / (-ux) := by
    have hux_ne : ux ≠ 0 := by linarith
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (div_nonneg hr_pos.le hux_neg.le)]
    rw [div_pow, div_pow, ← hsq]; field_simp [hux_ne]
  have hcos_d : Real.cos (outerAngErr a) = (-ux) / r := by
    change Real.cos (Real.arctan (uy / (-ux))) = (-ux) / r
    rw [Real.cos_arctan, hden, one_div_div]
  have hsin_d : Real.sin (outerAngErr a) = uy / r := by
    change Real.sin (Real.arctan (uy / (-ux))) = uy / r
    rw [Real.sin_arctan, hden, div_div_div_cancel_right₀ hux_neg.ne']
  rw [hcos_d, hsin_d]
  have h1 : (-ux) / r * dx - uy / r * dy = -r * Real.cos a := by
    have hnum : (-ux) * dx - uy * dy = -(dx ^ 2 + dy ^ 2) * Real.cos a := by dsimp only [ux, uy]; ring
    have hr2 : dx ^ 2 + dy ^ 2 = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
    field_simp [hr_pos.ne']; linear_combination hnum - hr2 * Real.cos a
  have h2 : uy / r * dx + (-ux) / r * dy = r * Real.sin a := by
    have hnum : uy * dx + (-ux) * dy = (dx ^ 2 + dy ^ 2) * Real.sin a := by dsimp only [ux, uy]; ring
    have hr2 : dx ^ 2 + dy ^ 2 = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
    field_simp [hr_pos.ne']; linear_combination hnum + hr2 * Real.sin a
  exact ⟨h1, h2⟩

private noncomputable def ringWeight (r : ℝ) : ℝ :=
  min (min 1 (max 0 ((r - 1) / ((2 : ℝ) / 5))))
      (min 1 (max 0 (((11 : ℝ) / 4 - r) / ((7 : ℝ) / 20))))

private lemma continuous_ringWeight : Continuous ringWeight :=
  (continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const _))).min
    (continuous_const.min (continuous_const.max ((continuous_const.sub continuous_id).div_const _)))

private lemma ringWeight_le_one {r : ℝ} (hr : r ≤ 1) : ringWeight r = 0 := by
  unfold ringWeight
  have h1 : max 0 ((r - 1) / ((2 : ℝ) / 5)) = 0 := max_eq_left (by linarith)
  rw [h1, min_eq_right zero_le_one]
  exact min_eq_left (le_min zero_le_one (le_max_left _ _))

private lemma ringWeight_ge_hi {r : ℝ} (hr : (11 : ℝ) / 4 ≤ r) : ringWeight r = 0 := by
  unfold ringWeight
  have h2 : max 0 (((11 : ℝ) / 4 - r) / ((7 : ℝ) / 20)) = 0 := max_eq_left (by linarith)
  rw [h2, min_eq_right zero_le_one]
  exact min_eq_right (le_min zero_le_one (le_max_left _ _))

private lemma ringWeight_mid {r : ℝ} (h1 : (7 : ℝ) / 5 ≤ r) (h2 : r ≤ (12 : ℝ) / 5) :
    ringWeight r = 1 := by
  unfold ringWeight
  have ha : min 1 (max 0 ((r - 1) / ((2 : ℝ) / 5))) = 1 := by
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  have hb : min 1 (max 0 (((11 : ℝ) / 4 - r) / ((7 : ℝ) / 20))) = 1 := by
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  rw [ha, hb, min_self]

noncomputable def bodyStep4Set (n : ℕ) : Set R3 :=
  {q | ∃ z ∈ Set.Icc 0 (paramZ n),
    let a := paramU n / paramZ n * z
    q = WithLp.toLp 2 ![cCenter - cR0 * Real.cos a, cR0 * Real.sin a, z]} ∪
  {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = WithLp.toLp 2 ![capX false, 0, z]} ∪
  {q | ∃ z ∈ Set.Icc 0 (paramZ n),
    let a := paramU n / paramZ n * z
    q = WithLp.toLp 2 ![-(cCenter - cR0 * Real.cos a), -(cR0 * Real.sin a), z]} ∪
  {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = WithLp.toLp 2 ![-capX false, 0, z]}

noncomputable def bodyStep4aSet (n : ℕ) : Set R3 :=
  {q | ∃ z ∈ Set.Icc 0 (paramZ n),
    let a := paramU n / paramZ n * z
    q = WithLp.toLp 2 ![cCenter - outerRad a * Real.cos a, outerRad a * Real.sin a, z]} ∪
  {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = WithLp.toLp 2 ![capX false, 0, z]} ∪
  {q | ∃ z ∈ Set.Icc 0 (paramZ n),
    let a := paramU n / paramZ n * z
    q = WithLp.toLp 2 ![-(cCenter - outerRad a * Real.cos a), -(outerRad a * Real.sin a), z]} ∪
  {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = WithLp.toLp 2 ![-capX false, 0, z]}

lemma body_step4a_ang_align (n : ℕ) (hn : 1 ≤ n) :
    AmbientIsotopic (bodyStep3Set n ∪ capsReflected n) (bodyStep4aSet n ∪ capsReflected n) := by
  have hZpos : 0 < paramZ n := by linarith [paramZ_gt_twenty hn]
  have hcc : (14 : ℝ) / 5 < cCenter := cCenter_gt_28
  let aOfZ : ℝ → ℝ := fun z => paramU n / paramZ n * min (paramZ n) (max 0 z)
  have haOfZ_c : Continuous aOfZ :=
    continuous_const.mul (continuous_const.min (continuous_const.max continuous_id))
  let θ : ℝ → ℝ → ℝ := fun r z => ringWeight r * outerAngErr (aOfZ z)
  have hθc : Continuous (Function.uncurry θ) :=
    (continuous_ringWeight.comp continuous_fst).mul
      ((continuous_outerAngErr.comp haOfZ_c).comp continuous_snd)
  let Fp : R3 → R3 := fun p =>
    let dx := p 0 - cCenter; let dy := p 1; let r := Real.sqrt (dx ^ 2 + dy ^ 2)
    let ang := θ r (p 2)
    WithLp.toLp 2 ![cCenter + Real.cos ang * dx - Real.sin ang * dy,
                    Real.sin ang * dx + Real.cos ang * dy, p 2]
  let Fm : R3 → R3 := fun p =>
    let dx := p 0 - (-cCenter); let dy := p 1; let r := Real.sqrt (dx ^ 2 + dy ^ 2)
    let ang := θ r (p 2)
    WithLp.toLp 2 ![-cCenter + Real.cos ang * dx - Real.sin ang * dy,
                    Real.sin ang * dx + Real.cos ang * dy, p 2]
  have hcap_bd : |capX false - cCenter| < (1 : ℝ) / 5 := by
    have hb := (unwound_bounds 0).1
    have hx : unwoundX false 0 = capX false := by
      unfold unwoundX capX; rw [(strand_zero_bdy false 1).2.1, zero_mul, Real.cos_zero, Real.sin_zero]; ring
    have hy : unwoundY false 0 = 0 := by
      unfold unwoundY; rw [(strand_zero_bdy false 1).2.1, (strand_zero_bdy false 1).1, zero_mul, Real.sin_zero, Real.cos_zero]; ring
    rw [hx, hy, zero_pow two_ne_zero, add_zero] at hb
    exact (sq_lt_sq.mp (by linarith : (capX false - cCenter) ^ 2 < ((1 : ℝ) / 5) ^ 2)).trans_eq (abs_of_pos (by norm_num))
  have hfix_caps : ∀ (p : R3), p ∈ capsReflected n → Fp p = p ∧ Fm p = p := by
    intro p hp
    have hang0 : outerAngErr (aOfZ (p 2)) = 0 := by
      rcases capsReflected_z_out hp with hle | hge
      · have : aOfZ (p 2) = 0 := by dsimp only [aOfZ]; rw [max_eq_left hle, min_eq_right hZpos.le, mul_zero]
        rw [this]; exact (outer_at_zero_and_paramU n).1
      · have : aOfZ (p 2) = paramU n := by
          dsimp only [aOfZ]; rw [max_eq_right (hZpos.le.trans hge), min_eq_left hge, div_mul_cancel₀ _ hZpos.ne']
        rw [this]; exact (outer_at_zero_and_paramU n).2.1
    exact ⟨by ext i; fin_cases i <;> simp [Fp, θ, hang0], by ext i; fin_cases i <;> simp [Fm, θ, hang0]⟩
  have hfix_ge : ∀ (cx : ℝ) (p : R3), (11 : ℝ) / 4 ≤ Real.sqrt ((p 0 - cx) ^ 2 + p 1 ^ 2) →
      WithLp.toLp 2 ![cx + Real.cos (θ (Real.sqrt ((p 0 - cx) ^ 2 + p 1 ^ 2)) (p 2)) * (p 0 - cx) -
                        Real.sin (θ (Real.sqrt ((p 0 - cx) ^ 2 + p 1 ^ 2)) (p 2)) * p 1,
                      Real.sin (θ (Real.sqrt ((p 0 - cx) ^ 2 + p 1 ^ 2)) (p 2)) * (p 0 - cx) +
                        Real.cos (θ (Real.sqrt ((p 0 - cx) ^ 2 + p 1 ^ 2)) (p 2)) * p 1, p 2] = p := by
    intro cx p hr; have hw := ringWeight_ge_hi hr
    ext i; fin_cases i <;> simp [θ, hw]
  have hfix_le : ∀ (cx : ℝ) (p : R3), Real.sqrt ((p 0 - cx) ^ 2 + p 1 ^ 2) ≤ 1 →
      WithLp.toLp 2 ![cx + Real.cos (θ (Real.sqrt ((p 0 - cx) ^ 2 + p 1 ^ 2)) (p 2)) * (p 0 - cx) -
                        Real.sin (θ (Real.sqrt ((p 0 - cx) ^ 2 + p 1 ^ 2)) (p 2)) * p 1,
                      Real.sin (θ (Real.sqrt ((p 0 - cx) ^ 2 + p 1 ^ 2)) (p 2)) * (p 0 - cx) +
                        Real.cos (θ (Real.sqrt ((p 0 - cx) ^ 2 + p 1 ^ 2)) (p 2)) * p 1, p 2] = p := by
    intro cx p hr; have hw := ringWeight_le_one hr
    ext i; fin_cases i <;> simp [θ, hw]
  have h1 := ambientIsotopic_rotZ_around (cx := cCenter) hθc (bodyStep3Set n ∪ capsReflected n)
  have h2 := ambientIsotopic_rotZ_around (cx := -cCenter) hθc (Fp '' (bodyStep3Set n ∪ capsReflected n))
  have himg : Fm '' (Fp '' (bodyStep3Set n ∪ capsReflected n)) = bodyStep4aSet n ∪ capsReflected n := by
    rw [← Set.image_comp]; unfold bodyStep3Set bodyStep4aSet; simp only [Set.image_union]
    have hcaps : (Fm ∘ Fp) '' capsReflected n = capsReflected n := by
      ext q; constructor
      · rintro ⟨p, hp, rfl⟩; simp [(hfix_caps p hp).1, (hfix_caps p hp).2, hp]
      · intro hq; exact ⟨q, hq, by simp [(hfix_caps q hq).1, (hfix_caps q hq).2]⟩
    have hiP : (Fm ∘ Fp) '' {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = WithLp.toLp 2 ![capX false, 0, z]} =
        {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = WithLp.toLp 2 ![capX false, 0, z]} := by
      have hfix : ∀ z, Fm (Fp (WithLp.toLp 2 ![capX false, 0, z])) = WithLp.toLp 2 ![capX false, 0, z] := by
        intro z
        have hrp : Real.sqrt ((capX false - cCenter) ^ 2 + 0 ^ 2) ≤ 1 := by
          rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]; linarith
        have hrm : (11 : ℝ) / 4 ≤ Real.sqrt ((capX false - (-cCenter)) ^ 2 + 0 ^ 2) := by
          rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_pos (by linarith [(abs_lt.mp hcap_bd).1])]
          linarith [(abs_lt.mp hcap_bd).1]
        have hfp : Fp (WithLp.toLp 2 ![capX false, 0, z]) = WithLp.toLp 2 ![capX false, 0, z] := hfix_le cCenter _ hrp
        rw [hfp]; exact hfix_ge (-cCenter) _ hrm
      ext q; constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, hfix z⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, hfix z⟩
    have hiM : (Fm ∘ Fp) '' {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = WithLp.toLp 2 ![-capX false, 0, z]} =
        {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = WithLp.toLp 2 ![-capX false, 0, z]} := by
      have hfix : ∀ z, Fm (Fp (WithLp.toLp 2 ![-capX false, 0, z])) = WithLp.toLp 2 ![-capX false, 0, z] := by
        intro z
        have hrp : (11 : ℝ) / 4 ≤ Real.sqrt ((-capX false - cCenter) ^ 2 + 0 ^ 2) := by
          rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_neg (by linarith [(abs_lt.mp hcap_bd).1])]
          linarith [(abs_lt.mp hcap_bd).1]
        have hrm : Real.sqrt ((-capX false - (-cCenter)) ^ 2 + 0 ^ 2) ≤ 1 := by
          rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs,
            show -capX false - (-cCenter) = -(capX false - cCenter) by ring, abs_neg]; linarith
        have hfp : Fp (WithLp.toLp 2 ![-capX false, 0, z]) = WithLp.toLp 2 ![-capX false, 0, z] := hfix_ge cCenter _ hrp
        rw [hfp]; exact hfix_le (-cCenter) _ hrm
      ext q; constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, hfix z⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, hfix z⟩
    have hoP : (Fm ∘ Fp) '' {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z;
          q = WithLp.toLp 2 ![unwoundX true a, unwoundY true a, z]} =
        {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z;
          q = WithLp.toLp 2 ![cCenter - outerRad a * Real.cos a, outerRad a * Real.sin a, z]} := by
      have hmap : ∀ z ∈ Set.Icc 0 (paramZ n),
          Fm (Fp (WithLp.toLp 2 ![unwoundX true (paramU n / paramZ n * z), unwoundY true (paramU n / paramZ n * z), z])) =
            WithLp.toLp 2 ![cCenter - outerRad (paramU n / paramZ n * z) * Real.cos (paramU n / paramZ n * z),
                            outerRad (paramU n / paramZ n * z) * Real.sin (paramU n / paramZ n * z), z] := by
        intro z hz
        set a := paramU n / paramZ n * z
        have ha_eq : aOfZ z = a := by dsimp only [aOfZ, a]; rw [max_eq_right hz.1, min_eq_right hz.2]
        have hrb := outerRad_bounds a
        have hw : ringWeight (outerRad a) = 1 := ringWeight_mid (by linarith) (by linarith)
        have hrot := rot_outer_exact a
        have hfp : Fp (WithLp.toLp 2 ![unwoundX true a, unwoundY true a, z]) =
            WithLp.toLp 2 ![cCenter - outerRad a * Real.cos a, outerRad a * Real.sin a, z] := by
          ext i; fin_cases i
          · change cCenter + Real.cos (θ (outerRad a) z) * (unwoundX true a - cCenter) -
                Real.sin (θ (outerRad a) z) * unwoundY true a = cCenter - outerRad a * Real.cos a
            have hθe : θ (outerRad a) z = outerAngErr a := by simp [θ, hw, ha_eq]
            rw [hθe]; linarith [hrot.1]
          · change Real.sin (θ (outerRad a) z) * (unwoundX true a - cCenter) +
                Real.cos (θ (outerRad a) z) * unwoundY true a = outerRad a * Real.sin a
            have hθe : θ (outerRad a) z = outerAngErr a := by simp [θ, hw, ha_eq]
            rw [hθe]; exact hrot.2
          · rfl
        rw [hfp]
        have hrm : (11 : ℝ) / 4 ≤ Real.sqrt ((cCenter - outerRad a * Real.cos a - (-cCenter)) ^ 2 +
            (outerRad a * Real.sin a) ^ 2) := by
          have hpos : (11 : ℝ) / 4 ≤ 2 * cCenter - outerRad a * Real.cos a := by
            have := mul_le_of_le_one_right (by linarith : 0 ≤ outerRad a) (Real.cos_le_one a); linarith
          have hsq : ((11 : ℝ) / 4) ^ 2 ≤ (cCenter - outerRad a * Real.cos a - (-cCenter)) ^ 2 + (outerRad a * Real.sin a) ^ 2 := by
            nlinarith [sq_nonneg (outerRad a * Real.sin a)]
          exact (Real.sqrt_sq (by norm_num)).symm.trans_le (Real.sqrt_le_sqrt hsq)
        exact hfix_ge (-cCenter) _ hrm
      ext q; constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, hmap z hz⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, hmap z hz⟩
    have hoM : (Fm ∘ Fp) '' {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z;
          q = WithLp.toLp 2 ![-unwoundX true a, -unwoundY true a, z]} =
        {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z;
          q = WithLp.toLp 2 ![-(cCenter - outerRad a * Real.cos a), -(outerRad a * Real.sin a), z]} := by
      have hmap : ∀ z ∈ Set.Icc 0 (paramZ n),
          Fm (Fp (WithLp.toLp 2 ![-unwoundX true (paramU n / paramZ n * z), -unwoundY true (paramU n / paramZ n * z), z])) =
            WithLp.toLp 2 ![-(cCenter - outerRad (paramU n / paramZ n * z) * Real.cos (paramU n / paramZ n * z)),
                            -(outerRad (paramU n / paramZ n * z) * Real.sin (paramU n / paramZ n * z)), z] := by
        intro z hz
        set a := paramU n / paramZ n * z
        have ha_eq : aOfZ z = a := by dsimp only [aOfZ, a]; rw [max_eq_right hz.1, min_eq_right hz.2]
        have hrp : (11 : ℝ) / 4 ≤ Real.sqrt ((-unwoundX true a - cCenter) ^ 2 + (-unwoundY true a) ^ 2) := by
          have hx_gt := (unwound_bounds a).2.2.2.2
          have hsq : ((11 : ℝ) / 4) ^ 2 ≤ (-unwoundX true a - cCenter) ^ 2 + (-unwoundY true a) ^ 2 := by
            nlinarith [sq_nonneg (-unwoundY true a)]
          exact (Real.sqrt_sq (by norm_num)).symm.trans_le (Real.sqrt_le_sqrt hsq)
        have hfp : Fp (WithLp.toLp 2 ![-unwoundX true a, -unwoundY true a, z]) =
            WithLp.toLp 2 ![-unwoundX true a, -unwoundY true a, z] := hfix_ge cCenter _ hrp
        rw [hfp]
        have hrad_eq : Real.sqrt ((-unwoundX true a - (-cCenter)) ^ 2 + (-unwoundY true a) ^ 2) = outerRad a := by
          unfold outerRad; congr 1; ring
        have hrb := outerRad_bounds a
        have hw : ringWeight (outerRad a) = 1 := ringWeight_mid (by linarith) (by linarith)
        have hrot := rot_outer_exact a
        ext i; fin_cases i
        · change -cCenter + Real.cos (θ (Real.sqrt ((-unwoundX true a - (-cCenter)) ^ 2 + (-unwoundY true a) ^ 2)) z) *
              (-unwoundX true a - (-cCenter)) -
              Real.sin (θ (Real.sqrt ((-unwoundX true a - (-cCenter)) ^ 2 + (-unwoundY true a) ^ 2)) z) *
              (-unwoundY true a) = -(cCenter - outerRad a * Real.cos a)
          rw [hrad_eq]
          have hθe : θ (outerRad a) z = outerAngErr a := by simp [θ, hw, ha_eq]
          rw [hθe]; linarith [hrot.1]
        · change Real.sin (θ (Real.sqrt ((-unwoundX true a - (-cCenter)) ^ 2 + (-unwoundY true a) ^ 2)) z) *
              (-unwoundX true a - (-cCenter)) +
              Real.cos (θ (Real.sqrt ((-unwoundX true a - (-cCenter)) ^ 2 + (-unwoundY true a) ^ 2)) z) *
              (-unwoundY true a) = -(outerRad a * Real.sin a)
          rw [hrad_eq]
          have hθe : θ (outerRad a) z = outerAngErr a := by simp [θ, hw, ha_eq]
          rw [hθe]; linarith [hrot.2]
        · rfl
      ext q; constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, hmap z hz⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, hmap z hz⟩
    rw [hcaps, hiP, hiM, hoP, hoM]
  exact ambientIsotopic_trans h1 (himg ▸ h2)

end TightKnotC22b
