module

public import C22b.IsotopyCapBodyBase


@[expose] public section

open Real

namespace TightKnotC22b

private noncomputable def boxWeight (d : ℝ) : ℝ := min 1 (max 0 ((1 - d) / ((4 : ℝ) / 5)))

private lemma continuous_boxWeight : Continuous boxWeight :=
  continuous_const.min (continuous_const.max ((continuous_const.sub continuous_id).div_const _))

private lemma boxWeight_le_fifth {d : ℝ} (hd : d ≤ (1 : ℝ) / 5) : boxWeight d = 1 := by
  unfold boxWeight; rw [max_eq_right (by linarith), min_eq_left (by linarith)]

private lemma boxWeight_ge_one {d : ℝ} (hd : 1 ≤ d) : boxWeight d = 0 := by
  unfold boxWeight; rw [max_eq_left (by linarith), min_eq_right (by norm_num)]

private lemma boxWeight_mem {d : ℝ} : boxWeight d ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private lemma pwl1_inv_ioo {lo hi a b x : ℝ} (hlh : lo < hi) (ha : a ∈ Set.Ioo lo hi) (hb : b ∈ Set.Ioo lo hi) :
    pwl1 lo hi b a (pwl1 lo hi a b x) = x :=
  pwl1_inv hlh ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩
    ⟨fun h => absurd h ha.1.ne', fun h => absurd h hb.1.ne'⟩
    ⟨fun h => absurd h ha.2.ne, fun h => absurd h hb.2.ne⟩

private noncomputable def step2_Hy (dyI : ℝ → ℝ) (s : ℝ) (p : R3) : R3 :=
  let a := if 0 ≤ p 0 then dyI (p 2) else -dyI (p 2)
  let w := if 0 ≤ p 0 then boxWeight |p 0 - cCenter| else boxWeight |p 0 + cCenter|
  mkPt (p 0) (pwl1 (-1) 1 a ((1 - s * w) * a) (p 1)) (p 2)

private noncomputable def step2_Hx (dxI : ℝ → ℝ) (s : ℝ) (p : R3) : R3 :=
  let w := boxWeight |p 1|
  let sgn : ℝ := if 0 ≤ p 0 then 1 else -1
  let lo := sgn * cCenter - 1; let hi := sgn * cCenter + 1
  let a := sgn * (cCenter + dxI (p 2))
  let b := (1 - s * w) * a + (s * w) * (sgn * capX false)
  mkPt (pwl1 lo hi a b (p 0)) (p 1) (p 2)

private lemma step2_Hy_at {dyI : ℝ → ℝ} {s : ℝ} (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) {x y z : ℝ}
    (hx : (0 ≤ x ↔ sgn = 1)) :
    step2_Hy dyI s (mkPt x y z) =
      mkPt x (pwl1 (-1) 1 (sgn * dyI z) ((1 - s * boxWeight |x - sgn * cCenter|) * (sgn * dyI z)) y) z := by
  ext i; fin_cases i
  · rfl
  · change pwl1 (-1) 1 (if 0 ≤ x then dyI z else -dyI z)
      ((1 - s * (if 0 ≤ x then boxWeight |x - cCenter| else boxWeight |x + cCenter|)) *
        (if 0 ≤ x then dyI z else -dyI z)) y =
      pwl1 (-1) 1 (sgn * dyI z) ((1 - s * boxWeight |x - sgn * cCenter|) * (sgn * dyI z)) y
    rcases hsgn with rfl | rfl
    · simp only [hx.mpr rfl, ↓reduceIte, one_mul]
    · have hnx : ¬ 0 ≤ x := fun h => by have := hx.mp h; norm_num at this
      simp only [hnx, ↓reduceIte]; congr 1 <;> ring
  · rfl

private lemma step2_Hx_at {dxI : ℝ → ℝ} {s : ℝ} (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) {x y z : ℝ}
    (hx : (0 ≤ x ↔ sgn = 1)) :
    step2_Hx dxI s (mkPt x y z) =
      mkPt (pwl1 (sgn * cCenter - 1) (sgn * cCenter + 1) (sgn * (cCenter + dxI z))
        ((1 - s * boxWeight |y|) * (sgn * (cCenter + dxI z)) + (s * boxWeight |y|) * (sgn * capX false)) x) y z := by
  ext i; fin_cases i
  · change pwl1 ((if 0 ≤ x then (1 : ℝ) else -1) * cCenter - 1) ((if 0 ≤ x then (1 : ℝ) else -1) * cCenter + 1)
      ((if 0 ≤ x then (1 : ℝ) else -1) * (cCenter + dxI z))
      ((1 - s * boxWeight |y|) * ((if 0 ≤ x then (1 : ℝ) else -1) * (cCenter + dxI z)) +
        (s * boxWeight |y|) * ((if 0 ≤ x then (1 : ℝ) else -1) * capX false)) x =
      pwl1 (sgn * cCenter - 1) (sgn * cCenter + 1) (sgn * (cCenter + dxI z))
        ((1 - s * boxWeight |y|) * (sgn * (cCenter + dxI z)) + (s * boxWeight |y|) * (sgn * capX false)) x
    rcases hsgn with rfl | rfl
    · simp only [hx.mpr rfl, ↓reduceIte]
    · have hnx : ¬ 0 ≤ x := fun h => by have := hx.mp h; norm_num at this
      simp only [hnx, ↓reduceIte]
  · rfl
  · rfl

private lemma body_step2a_y_isotopy (dyI : ℝ → ℝ) (hdyI_c : Continuous dyI)
    (hbdY : ∀ z, |dyI z| < (1 : ℝ) / 5) (S : Set R3) :
    AmbientIsotopic S (step2_Hy dyI 1 '' S) := by
  have hcc : (14 : ℝ) / 5 < cCenter := cCenter_gt_28
  let Gy : ℝ → R3 → R3 := fun s p =>
    let a := if 0 ≤ p 0 then dyI (p 2) else -dyI (p 2)
    let w := if 0 ≤ p 0 then boxWeight |p 0 - cCenter| else boxWeight |p 0 + cCenter|
    mkPt (p 0) (pwl1 (-1) 1 ((1 - s * w) * a) a (p 1)) (p 2)
  have hpwl_c : ∀ {α : Type} [TopologicalSpace α] {fa fb fx : α → ℝ},
      Continuous fa → Continuous fb → Continuous fx → (∀ q, -1 < fa q ∧ fa q < 1) →
      Continuous (fun q : α => pwl1 (-1) 1 (fa q) (fb q) (fx q)) := by
    intro α _ fa fb fx hfa hfb hfx hin
    rw [continuous_iff_continuousAt]; intro q₀
    exact (continuousAt_pwl1_of_interior (lo := -1) (hi := 1) hfa.continuousAt hfb.continuousAt (hin q₀).1 (hin q₀).2).comp
      (f := fun q => (q, fx q)) (x := q₀) (continuous_id.prodMk hfx).continuousAt
  have hHy_c : Continuous (Function.uncurry (step2_Hy dyI)) := by
    have haP : Continuous (fun q : ℝ × R3 => dyI (q.2 2)) := hdyI_c.comp ((continuous_proj3 2).comp continuous_snd)
    have haM : Continuous (fun q : ℝ × R3 => -dyI (q.2 2)) := haP.neg
    have hx_c : Continuous (fun q : ℝ × R3 => q.2 0) := (continuous_proj3 0).comp continuous_snd
    have hy_c : Continuous (fun q : ℝ × R3 => q.2 1) := (continuous_proj3 1).comp continuous_snd
    have hwP : Continuous (fun q : ℝ × R3 => boxWeight |q.2 0 - cCenter|) :=
      continuous_boxWeight.comp (hx_c.sub continuous_const).abs
    have hwM : Continuous (fun q : ℝ × R3 => boxWeight |q.2 0 + cCenter|) :=
      continuous_boxWeight.comp (hx_c.add continuous_const).abs
    have hbP : Continuous (fun q : ℝ × R3 => (1 - q.1 * boxWeight |q.2 0 - cCenter|) * dyI (q.2 2)) :=
      (continuous_const.sub (continuous_fst.mul hwP)).mul haP
    have hbM : Continuous (fun q : ℝ × R3 => (1 - q.1 * boxWeight |q.2 0 + cCenter|) * -dyI (q.2 2)) :=
      (continuous_const.sub (continuous_fst.mul hwM)).mul haM
    have hP := hpwl_c haP hbP hy_c (fun q => by have := abs_lt.mp (hbdY (q.2 2)); exact ⟨by linarith, by linarith⟩)
    have hM := hpwl_c haM hbM hy_c (fun q => by have := abs_lt.mp (hbdY (q.2 2)); exact ⟨by linarith, by linarith⟩)
    have hif := Continuous.if_le hP hM continuous_const hx_c fun q hq => by
      change (0 : ℝ) = q.2 0 at hq
      have h0p : boxWeight |q.2 0 - cCenter| = 0 := boxWeight_ge_one (by rw [← hq, zero_sub, abs_neg, abs_of_pos (by linarith : 0 < cCenter)]; linarith)
      have h0m : boxWeight |q.2 0 + cCenter| = 0 := boxWeight_ge_one (by rw [← hq, zero_add, abs_of_pos (by linarith : 0 < cCenter)]; linarith)
      simp only [h0p, h0m, mul_zero, sub_zero, one_mul, pwl1_self]
    exact (continuous_toLp3 hx_c hif ((continuous_proj3 2).comp continuous_snd)).congr
      fun ⟨s, p⟩ => by ext i; fin_cases i <;> [rfl; (dsimp only [Function.uncurry, step2_Hy]; split_ifs <;> rfl); rfl]
  have hGy_c : ∀ s ∈ Set.Icc (0 : ℝ) 1, Continuous (Gy s) := fun s hs => by
    have haP : Continuous (fun p : R3 => dyI (p 2)) := hdyI_c.comp (continuous_proj3 2)
    have haM : Continuous (fun p : R3 => -dyI (p 2)) := haP.neg
    have hwP : Continuous (fun p : R3 => boxWeight |p 0 - cCenter|) := continuous_boxWeight.comp ((continuous_proj3 0).sub continuous_const).abs
    have hwM : Continuous (fun p : R3 => boxWeight |p 0 + cCenter|) := continuous_boxWeight.comp ((continuous_proj3 0).add continuous_const).abs
    have hbP : Continuous (fun p : R3 => (1 - s * boxWeight |p 0 - cCenter|) * dyI (p 2)) :=
      (continuous_const.sub (continuous_const.mul hwP)).mul haP
    have hbM : Continuous (fun p : R3 => (1 - s * boxWeight |p 0 + cCenter|) * -dyI (p 2)) :=
      (continuous_const.sub (continuous_const.mul hwM)).mul haM
    have hbd_sw : ∀ (d : ℝ), 0 ≤ 1 - s * boxWeight d ∧ 1 - s * boxWeight d ≤ 1 := fun d => by
      have hw := boxWeight_mem (d := d); exact ⟨by nlinarith [hs.1, hs.2, hw.1, hw.2], by nlinarith [hs.1, hw.1]⟩
    have hP := hpwl_c hbP haP (continuous_proj3 1)
      (fun p => by have h1 := abs_lt.mp (hbdY (p 2)); have hsw := hbd_sw |p 0 - cCenter|; exact ⟨by nlinarith, by nlinarith⟩)
    have hM := hpwl_c hbM haM (continuous_proj3 1)
      (fun p => by have h1 := abs_lt.mp (hbdY (p 2)); have hsw := hbd_sw |p 0 + cCenter|; exact ⟨by nlinarith, by nlinarith⟩)
    have hif := Continuous.if_le hP hM continuous_const (continuous_proj3 0) fun p hp => by
      change (0 : ℝ) = p 0 at hp
      have h0p : boxWeight |p 0 - cCenter| = 0 := boxWeight_ge_one (by rw [← hp, zero_sub, abs_neg, abs_of_pos (by linarith : 0 < cCenter)]; linarith)
      have h0m : boxWeight |p 0 + cCenter| = 0 := boxWeight_ge_one (by rw [← hp, zero_add, abs_of_pos (by linarith : 0 < cCenter)]; linarith)
      simp only [h0p, h0m, mul_zero, sub_zero, one_mul, pwl1_self]
    exact (continuous_toLp3 (continuous_proj3 0) hif (continuous_proj3 2)).congr
      fun p => by ext i; fin_cases i <;> [rfl; (dsimp only [Gy]; split_ifs <;> rfl); rfl]
  have hioo : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ p : R3,
      let a := if 0 ≤ p 0 then dyI (p 2) else -dyI (p 2)
      let w := if 0 ≤ p 0 then boxWeight |p 0 - cCenter| else boxWeight |p 0 + cCenter|
      a ∈ Set.Ioo (-1 : ℝ) 1 ∧ (1 - s * w) * a ∈ Set.Ioo (-1 : ℝ) 1 := fun s hs p => by
    have h1 := abs_lt.mp (hbdY (p 2))
    have ha : (if 0 ≤ p 0 then dyI (p 2) else -dyI (p 2)) ∈ Set.Ioo (-1 : ℝ) 1 := by split_ifs <;> exact ⟨by linarith, by linarith⟩
    have hw : (if 0 ≤ p 0 then boxWeight |p 0 - cCenter| else boxWeight |p 0 + cCenter|) ∈ Set.Icc (0 : ℝ) 1 := by split_ifs <;> exact boxWeight_mem
    have hsw0 : 0 ≤ 1 - s * (if 0 ≤ p 0 then boxWeight |p 0 - cCenter| else boxWeight |p 0 + cCenter|) := by
      nlinarith [hs.1, hs.2, hw.1, hw.2]
    have hsw1 : 1 - s * (if 0 ≤ p 0 then boxWeight |p 0 - cCenter| else boxWeight |p 0 + cCenter|) ≤ 1 := by
      nlinarith [hs.1, hw.1]
    exact ⟨ha, ⟨by nlinarith [ha.1, ha.2], by nlinarith [ha.1, ha.2]⟩⟩
  exact ambientIsotopic_of_family (step2_Hy dyI) Gy hHy_c hGy_c
    (fun p => by ext i; fin_cases i <;> simp [step2_Hy, pwl1_self])
    (fun s hs p => by ext i; fin_cases i <;> [rfl; exact pwl1_inv_ioo (by norm_num) (hioo s hs p).1 (hioo s hs p).2; rfl])
    (fun s hs p => by ext i; fin_cases i <;> [rfl; exact pwl1_inv_ioo (by norm_num) (hioo s hs p).2 (hioo s hs p).1; rfl]) S

private lemma body_step2b_x_isotopy (dxI : ℝ → ℝ) (hdxI_c : Continuous dxI)
    (hbdX : ∀ z, |dxI z| < (1 : ℝ) / 5) (hcap_bd : |capX false - cCenter| < (1 : ℝ) / 5) (S : Set R3) :
    AmbientIsotopic S (step2_Hx dxI 1 '' S) := by
  have hcc : (14 : ℝ) / 5 < cCenter := cCenter_gt_28
  let Gx : ℝ → R3 → R3 := fun s p =>
    let w := boxWeight |p 1|; let sgn : ℝ := if 0 ≤ p 0 then 1 else -1
    let a := sgn * (cCenter + dxI (p 2)); let b := (1 - s * w) * a + (s * w) * (sgn * capX false)
    mkPt (pwl1 (sgn * cCenter - 1) (sgn * cCenter + 1) b a (p 0)) (p 1) (p 2)
  have hpwl_c : ∀ {α : Type} [TopologicalSpace α] (lo hi : ℝ) {fa fb fx : α → ℝ},
      Continuous fa → Continuous fb → Continuous fx → (∀ q, lo < fa q ∧ fa q < hi) →
      Continuous (fun q : α => pwl1 lo hi (fa q) (fb q) (fx q)) := by
    intro α _ lo hi fa fb fx hfa hfb hfx hin
    rw [continuous_iff_continuousAt]; intro q₀
    exact (continuousAt_pwl1_of_interior hfa.continuousAt hfb.continuousAt (hin q₀).1 (hin q₀).2).comp
      (f := fun q => (q, fx q)) (x := q₀) (continuous_id.prodMk hfx).continuousAt
  have hHx_c : Continuous (Function.uncurry (step2_Hx dxI)) := by
    have hx_c : Continuous (fun q : ℝ × R3 => q.2 0) := (continuous_proj3 0).comp continuous_snd
    have hw_c : Continuous (fun q : ℝ × R3 => boxWeight |q.2 1|) := continuous_boxWeight.comp ((continuous_proj3 1).comp continuous_snd).abs
    have haP : Continuous (fun q : ℝ × R3 => (1 : ℝ) * (cCenter + dxI (q.2 2))) :=
      continuous_const.mul (continuous_const.add (hdxI_c.comp ((continuous_proj3 2).comp continuous_snd)))
    have haM : Continuous (fun q : ℝ × R3 => (-1 : ℝ) * (cCenter + dxI (q.2 2))) :=
      continuous_const.mul (continuous_const.add (hdxI_c.comp ((continuous_proj3 2).comp continuous_snd)))
    have hbP : Continuous (fun q : ℝ × R3 => (1 - q.1 * boxWeight |q.2 1|) * ((1 : ℝ) * (cCenter + dxI (q.2 2))) +
        (q.1 * boxWeight |q.2 1|) * ((1 : ℝ) * capX false)) :=
      ((continuous_const.sub (continuous_fst.mul hw_c)).mul haP).add ((continuous_fst.mul hw_c).mul continuous_const)
    have hbM : Continuous (fun q : ℝ × R3 => (1 - q.1 * boxWeight |q.2 1|) * ((-1 : ℝ) * (cCenter + dxI (q.2 2))) +
        (q.1 * boxWeight |q.2 1|) * ((-1 : ℝ) * capX false)) :=
      ((continuous_const.sub (continuous_fst.mul hw_c)).mul haM).add ((continuous_fst.mul hw_c).mul continuous_const)
    have hP := hpwl_c ((1 : ℝ) * cCenter - 1) ((1 : ℝ) * cCenter + 1) haP hbP hx_c
      (fun q => by have h1 := abs_lt.mp (hbdX (q.2 2)); exact ⟨by linarith, by linarith⟩)
    have hM := hpwl_c ((-1 : ℝ) * cCenter - 1) ((-1 : ℝ) * cCenter + 1) haM hbM hx_c
      (fun q => by have h1 := abs_lt.mp (hbdX (q.2 2)); exact ⟨by linarith, by linarith⟩)
    have hif := Continuous.if_le hP hM continuous_const hx_c fun q hq => by
      change (0 : ℝ) = q.2 0 at hq; have h1 := abs_lt.mp (hbdX (q.2 2))
      rw [pwl1_le_lo (by linarith), pwl1_of_hi_le (by linarith) (by linarith) (fun h => by linarith) (by linarith)]
    exact (continuous_toLp3 hif ((continuous_proj3 1).comp continuous_snd) ((continuous_proj3 2).comp continuous_snd)).congr
      fun ⟨s, p⟩ => by
        ext i; fin_cases i
        · dsimp only [Function.uncurry, step2_Hx]; split_ifs <;> rfl
        · rfl
        · rfl
  have hGx_c : ∀ s ∈ Set.Icc (0 : ℝ) 1, Continuous (Gx s) := fun s hs => by
    have hw_c : Continuous (fun p : R3 => boxWeight |p 1|) := continuous_boxWeight.comp (continuous_proj3 1).abs
    have haP : Continuous (fun p : R3 => (1 : ℝ) * (cCenter + dxI (p 2))) :=
      continuous_const.mul (continuous_const.add (hdxI_c.comp (continuous_proj3 2)))
    have haM : Continuous (fun p : R3 => (-1 : ℝ) * (cCenter + dxI (p 2))) :=
      continuous_const.mul (continuous_const.add (hdxI_c.comp (continuous_proj3 2)))
    have hbP : Continuous (fun p : R3 => (1 - s * boxWeight |p 1|) * ((1 : ℝ) * (cCenter + dxI (p 2))) +
        (s * boxWeight |p 1|) * ((1 : ℝ) * capX false)) :=
      ((continuous_const.sub (continuous_const.mul hw_c)).mul haP).add ((continuous_const.mul hw_c).mul continuous_const)
    have hbM : Continuous (fun p : R3 => (1 - s * boxWeight |p 1|) * ((-1 : ℝ) * (cCenter + dxI (p 2))) +
        (s * boxWeight |p 1|) * ((-1 : ℝ) * capX false)) :=
      ((continuous_const.sub (continuous_const.mul hw_c)).mul haM).add ((continuous_const.mul hw_c).mul continuous_const)
    have hsw_bd : ∀ p : R3, 0 ≤ s * boxWeight |p 1| ∧ s * boxWeight |p 1| ≤ 1 := fun p => by
      have hw := boxWeight_mem (d := |p 1|); exact ⟨mul_nonneg hs.1 hw.1, by nlinarith [hs.1, hs.2, hw.1, hw.2]⟩
    have hP := hpwl_c ((1 : ℝ) * cCenter - 1) ((1 : ℝ) * cCenter + 1) hbP haP (continuous_proj3 0)
      (fun p => by have h1 := abs_lt.mp (hbdX (p 2)); have h2 := abs_lt.mp hcap_bd; have hsw := hsw_bd p; exact ⟨by nlinarith, by nlinarith⟩)
    have hM := hpwl_c ((-1 : ℝ) * cCenter - 1) ((-1 : ℝ) * cCenter + 1) hbM haM (continuous_proj3 0)
      (fun p => by have h1 := abs_lt.mp (hbdX (p 2)); have h2 := abs_lt.mp hcap_bd; have hsw := hsw_bd p; exact ⟨by nlinarith, by nlinarith⟩)
    have hif := Continuous.if_le hP hM continuous_const (continuous_proj3 0) fun p hp => by
      change (0 : ℝ) = p 0 at hp; have h1 := abs_lt.mp (hbdX (p 2)); have h2 := abs_lt.mp hcap_bd; have hsw := hsw_bd p
      rw [pwl1_le_lo (by linarith), pwl1_of_hi_le (by linarith) (by nlinarith) (fun h => by nlinarith) (by linarith)]
    exact (continuous_toLp3 hif (continuous_proj3 1) (continuous_proj3 2)).congr
      fun p => by
        ext i; fin_cases i
        · dsimp only [Gx]; split_ifs <;> rfl
        · rfl
        · rfl
  have hsign : ∀ (sgn a b x : ℝ), (sgn = 1 ∨ sgn = -1) →
      a ∈ Set.Ioo (sgn * cCenter - 1) (sgn * cCenter + 1) → b ∈ Set.Ioo (sgn * cCenter - 1) (sgn * cCenter + 1) →
      (0 ≤ x ↔ sgn = 1) → (0 ≤ pwl1 (sgn * cCenter - 1) (sgn * cCenter + 1) a b x ↔ sgn = 1) := by
    intro sgn a b x hsgn ha hb hx
    have hlo_gt : sgn = 1 → 0 < sgn * cCenter - 1 := fun h => by subst h; linarith
    have hhi_lt : sgn = -1 → sgn * cCenter + 1 < 0 := fun h => by subst h; linarith
    rcases hsgn with rfl | rfl
    · simp only [iff_true]; unfold pwl1; split_ifs with h1 h2 h3
      · exact hx.mpr rfl
      · have := mul_pos (div_pos (sub_pos.mpr hb.1) (sub_pos.mpr ha.1)) (sub_pos.mpr (not_le.mp h1)); linarith [hlo_gt rfl]
      · have := mul_pos (div_pos (sub_pos.mpr hb.2) (sub_pos.mpr ha.2)) (sub_pos.mpr (not_le.mp h2)); linarith [hlo_gt rfl, hb.1]
      · exact hx.mpr rfl
    · have hxn : x < 0 := not_le.mp (fun h => by have := hx.mp h; norm_num at this)
      simp only [show (-1 : ℝ) ≠ 1 by norm_num, iff_false, not_le]; unfold pwl1; split_ifs with h1 h2 h3
      · exact hxn
      · have := mul_le_mul_of_nonneg_left (sub_le_sub_right h2 ((-1 : ℝ) * cCenter - 1)) (div_nonneg (sub_nonneg.mpr hb.1.le) (sub_nonneg.mpr ha.1.le))
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ha.1.ne')] at this; linarith [hb.2, hhi_lt rfl]
      · have := mul_le_mul_of_nonneg_left (sub_le_sub_right h3 a) (div_nonneg (sub_nonneg.mpr hb.2.le) (sub_nonneg.mpr ha.2.le))
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ha.2.ne')] at this; linarith [hhi_lt rfl]
      · exact hxn
  have hinv_pair : ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → ∀ (p : R3),
      Gx s (step2_Hx dxI s p) = p ∧ step2_Hx dxI s (Gx s p) = p := fun s hs p => by
    have h1 := abs_lt.mp (hbdX (p 2)); have h2 := abs_lt.mp hcap_bd
    have hw := boxWeight_mem (d := |p 1|); have hsw0 : 0 ≤ s * boxWeight |p 1| := mul_nonneg hs.1 hw.1
    have hsw1 : s * boxWeight |p 1| ≤ 1 := by nlinarith [hs.1, hs.2, hw.1, hw.2]
    set sgn : ℝ := if 0 ≤ p 0 then 1 else -1
    have hsgn : sgn = 1 ∨ sgn = -1 := by dsimp only [sgn]; split_ifs <;> simp
    have hxp : 0 ≤ p 0 ↔ sgn = 1 := by
      dsimp only [sgn]; split_ifs with h
      · simp [h]
      · simp [h, show (-1 : ℝ) ≠ 1 by norm_num]
    set a := sgn * (cCenter + dxI (p 2)); set b := (1 - s * boxWeight |p 1|) * a + (s * boxWeight |p 1|) * (sgn * capX false)
    have ha : a ∈ Set.Ioo (sgn * cCenter - 1) (sgn * cCenter + 1) := by rcases hsgn with h | h <;> simp [a, h] <;> constructor <;> linarith
    have hb : b ∈ Set.Ioo (sgn * cCenter - 1) (sgn * cCenter + 1) := by
      rcases hsgn with h | h <;> simp [b, a, h] <;> constructor <;> nlinarith
    have hsp1 := hsign sgn a b (p 0) hsgn ha hb hxp
    have hsp2 := hsign sgn b a (p 0) hsgn hb ha hxp
    have hH : step2_Hx dxI s p = mkPt (pwl1 (sgn * cCenter - 1) (sgn * cCenter + 1) a b (p 0)) (p 1) (p 2) := rfl
    have hG : Gx s p = mkPt (pwl1 (sgn * cCenter - 1) (sgn * cCenter + 1) b a (p 0)) (p 1) (p 2) := rfl
    constructor
    · rw [hH]; ext i; fin_cases i
      · change pwl1 ((if 0 ≤ pwl1 (sgn * cCenter - 1) (sgn * cCenter + 1) a b (p 0) then (1 : ℝ) else -1) * cCenter - 1)
            ((if 0 ≤ pwl1 (sgn * cCenter - 1) (sgn * cCenter + 1) a b (p 0) then (1 : ℝ) else -1) * cCenter + 1)
            ((1 - s * boxWeight |p 1|) * ((if 0 ≤ pwl1 (sgn * cCenter - 1) (sgn * cCenter + 1) a b (p 0) then (1 : ℝ) else -1) * (cCenter + dxI (p 2))) +
              (s * boxWeight |p 1|) * ((if 0 ≤ pwl1 (sgn * cCenter - 1) (sgn * cCenter + 1) a b (p 0) then (1 : ℝ) else -1) * capX false))
            ((if 0 ≤ pwl1 (sgn * cCenter - 1) (sgn * cCenter + 1) a b (p 0) then (1 : ℝ) else -1) * (cCenter + dxI (p 2)))
            (pwl1 (sgn * cCenter - 1) (sgn * cCenter + 1) a b (p 0)) = p 0
        have he : (if 0 ≤ pwl1 (sgn * cCenter - 1) (sgn * cCenter + 1) a b (p 0) then (1 : ℝ) else -1) = sgn := by
          split_ifs with hp
          · exact (hsp1.mp hp).symm
          · rcases hsgn with h | h
            · exact absurd (hsp1.mpr h) hp
            · exact h.symm
        rw [he]; exact pwl1_inv_ioo (by linarith) ha hb
      · rfl
      · rfl
    · rw [hG]; ext i; fin_cases i
      · change pwl1 ((if 0 ≤ pwl1 (sgn * cCenter - 1) (sgn * cCenter + 1) b a (p 0) then (1 : ℝ) else -1) * cCenter - 1)
            ((if 0 ≤ pwl1 (sgn * cCenter - 1) (sgn * cCenter + 1) b a (p 0) then (1 : ℝ) else -1) * cCenter + 1)
            ((if 0 ≤ pwl1 (sgn * cCenter - 1) (sgn * cCenter + 1) b a (p 0) then (1 : ℝ) else -1) * (cCenter + dxI (p 2)))
            ((1 - s * boxWeight |p 1|) * ((if 0 ≤ pwl1 (sgn * cCenter - 1) (sgn * cCenter + 1) b a (p 0) then (1 : ℝ) else -1) * (cCenter + dxI (p 2))) +
              (s * boxWeight |p 1|) * ((if 0 ≤ pwl1 (sgn * cCenter - 1) (sgn * cCenter + 1) b a (p 0) then (1 : ℝ) else -1) * capX false))
            (pwl1 (sgn * cCenter - 1) (sgn * cCenter + 1) b a (p 0)) = p 0
        have he : (if 0 ≤ pwl1 (sgn * cCenter - 1) (sgn * cCenter + 1) b a (p 0) then (1 : ℝ) else -1) = sgn := by
          split_ifs with hp
          · exact (hsp2.mp hp).symm
          · rcases hsgn with h | h
            · exact absurd (hsp2.mpr h) hp
            · exact h.symm
        rw [he]; exact pwl1_inv_ioo (by linarith) hb ha
      · rfl
      · rfl
  exact ambientIsotopic_of_family (step2_Hx dxI) Gx hHx_c hGx_c
    (fun p => by ext i; fin_cases i <;> [simp [step2_Hx, pwl1_self]; rfl; rfl])
    (fun s hs p => (hinv_pair s hs p).1) (fun s hs p => (hinv_pair s hs p).2) S

lemma body_step2_straighten_inner (n : ℕ) (hn : 1 ≤ n) :
    AmbientIsotopic (bodyStep1Set n ∪ capsReflected n) (bodyStep2Set n ∪ capsReflected n) := by
  rcases exists_inv_strandZ false n hn with ⟨uIn, huIn_c, huIn_m, _, huIn_l, huIn_r, huIn_0, huIn_Z⟩
  have hZpos : 0 < paramZ n := by linarith [paramZ_gt_twenty hn]
  have hcc : (14 : ℝ) / 5 < cCenter := cCenter_gt_28
  let zCl : ℝ → ℝ := fun z => min (paramZ n) (max 0 z)
  have hzCl_c : Continuous zCl := continuous_const.min (continuous_const.max continuous_id)
  let dxI : ℝ → ℝ := fun z => unwoundX false (uIn (zCl z)) - cCenter
  let dyI : ℝ → ℝ := fun z => unwoundY false (uIn (zCl z))
  have hsx : Continuous (strandX false 1) := continuous_iff_continuousAt.mpr fun u => (hasDerivAt_strandX false 1 u).continuousAt
  have hsy : Continuous (strandY false 1) := continuous_iff_continuousAt.mpr fun u => (hasDerivAt_strandY false 1 u).continuousAt
  have hsz : Continuous (strandZ false) := continuous_iff_continuousAt.mpr fun u => (hasDerivAt_strandZ false u).continuousAt
  have hdxI_c : Continuous dxI := (((hsx.mul (Real.continuous_cos.comp (hsz.mul continuous_const))).sub
    (hsy.mul (Real.continuous_sin.comp (hsz.mul continuous_const)))).comp (huIn_c.comp hzCl_c)).sub continuous_const
  have hdyI_c : Continuous dyI := ((hsx.neg.mul (Real.continuous_sin.comp (hsz.mul continuous_const))).sub
    (hsy.mul (Real.continuous_cos.comp (hsz.mul continuous_const)))).comp (huIn_c.comp hzCl_c)
  have hbdI : ∀ z, |dxI z| < (1 : ℝ) / 5 ∧ |dyI z| < (1 : ℝ) / 5 := fun z => by
    have hb := (unwound_bounds (uIn (zCl z))).1
    exact ⟨(sq_lt_sq.mp (by nlinarith [sq_nonneg (dyI z)] : dxI z ^ 2 < ((1 : ℝ) / 5) ^ 2)).trans_eq (abs_of_pos (by norm_num)),
           (sq_lt_sq.mp (by nlinarith [sq_nonneg (dxI z)] : dyI z ^ 2 < ((1 : ℝ) / 5) ^ 2)).trans_eq (abs_of_pos (by norm_num))⟩
  have hx0 : unwoundX false 0 = capX false := by
    unfold unwoundX capX; rw [(strand_zero_bdy false 1).2.1, zero_mul, Real.cos_zero, Real.sin_zero]; ring
  have hy0 : unwoundY false 0 = 0 := by
    unfold unwoundY; rw [(strand_zero_bdy false 1).2.1, (strand_zero_bdy false 1).1, zero_mul, Real.sin_zero, Real.cos_zero]; ring
  have hcap_bd : |capX false - cCenter| < (1 : ℝ) / 5 := by
    have hz0 : zCl 0 = 0 := by dsimp only [zCl]; rw [max_eq_left le_rfl, min_eq_right hZpos.le]
    simpa [dxI, hz0, huIn_0, hx0] using (hbdI 0).1
  have hbd_out : ∀ u, 1 < |unwoundX true u - cCenter| ∨ 1 < |unwoundY true u| := fun u => by
    by_contra h; push Not at h; have hb := (unwound_bounds u).2.1
    nlinarith [abs_le.mp h.1, abs_le.mp h.2]
  have hdx_ends : ∀ z, z ≤ 0 ∨ paramZ n ≤ z → dxI z = capX false - cCenter ∧ dyI z = 0 := fun z hz => by
    rcases hz with h | h
    · have h0 : zCl z = 0 := by dsimp only [zCl]; rw [max_eq_left h, min_eq_right hZpos.le]
      simp [dxI, dyI, h0, huIn_0, hx0, hy0]
    · have hZ : zCl z = paramZ n := by dsimp only [zCl]; rw [max_eq_right (hZpos.le.trans h), min_eq_left h]
      have hp := strandPos_add_paramU false 1 n 0
      have hxU : strandX false 1 (paramU n) = strandX false 1 0 := by simpa [strandPos] using congrArg (fun p : R3 => p 0) hp
      have hyU : strandY false 1 (paramU n) = strandY false 1 0 := by simpa [strandPos] using congrArg (fun p : R3 => p 1) hp
      have hper : unwoundX false (paramU n) = capX false ∧ unwoundY false (paramU n) = 0 := by
        have hcos1 : Real.cos (paramZ n * cAlpha) = 1 := by
          rw [paramZ_mul_cAlpha, ← zero_add (((31 * n : ℤ) : ℝ) * (2 * Real.pi)), Real.cos_add_int_mul_two_pi, Real.cos_zero]
        have hsin0 : Real.sin (paramZ n * cAlpha) = 0 := by
          rw [paramZ_mul_cAlpha, ← zero_add (((31 * n : ℤ) : ℝ) * (2 * Real.pi)), Real.sin_add_int_mul_two_pi, Real.sin_zero]
        unfold unwoundX unwoundY capX
        rw [hxU, hyU, strandZ_paramU, hcos1, hsin0, (strand_zero_bdy false 1).1]
        exact ⟨by ring, by ring⟩
      simp [dxI, dyI, hZ, huIn_Z, hper.1, hper.2]
  let Hy := step2_Hy dyI; let Hx := step2_Hx dxI
  have hStep2a := body_step2a_y_isotopy dyI hdyI_c (fun z => (hbdI z).2) (bodyStep1Set n ∪ capsReflected n)
  have hStep2b := body_step2b_x_isotopy dxI hdxI_c (fun z => (hbdI z).1) hcap_bd (Hy 1 '' (bodyStep1Set n ∪ capsReflected n))
  have hfix_caps : ∀ p ∈ capsReflected n, Hx 1 (Hy 1 p) = p := fun p hp => by
    have hend := hdx_ends (p 2) (capsReflected_z_out hp)
    have hHy : Hy 1 p = p := by ext i; fin_cases i <;> [rfl; (dsimp only [Hy, step2_Hy]; split_ifs <;> simp [hend.2, pwl1_self]); rfl]
    rw [hHy]; ext i; fin_cases i
    · change pwl1 _ _ ((if 0 ≤ p 0 then (1 : ℝ) else -1) * (cCenter + dxI (p 2)))
          ((1 - 1 * boxWeight |p 1|) * ((if 0 ≤ p 0 then (1 : ℝ) else -1) * (cCenter + dxI (p 2))) +
            (1 * boxWeight |p 1|) * ((if 0 ≤ p 0 then (1 : ℝ) else -1) * capX false)) (p 0) = p 0
      rw [hend.1]
      have harg : (1 - 1 * boxWeight |p 1|) * ((if 0 ≤ p 0 then (1 : ℝ) else -1) * (cCenter + (capX false - cCenter))) +
          (1 * boxWeight |p 1|) * ((if 0 ≤ p 0 then (1 : ℝ) else -1) * capX false) =
          (if 0 ≤ p 0 then (1 : ℝ) else -1) * (cCenter + (capX false - cCenter)) := by ring
      rw [harg]; exact pwl1_self
    · rfl
    · rfl
  have hfix_out : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) → ∀ u,
      Hx 1 (Hy 1 (mkPt (sgn * unwoundX true u) (sgn * unwoundY true u) (strandZ true u))) =
        mkPt (sgn * unwoundX true u) (sgn * unwoundY true u) (strandZ true u) := fun sgn hsgn u => by
    have hx_sgn : 0 ≤ sgn * unwoundX true u ↔ sgn = 1 := by
      have hxp := (unwound_bounds u).2.2.2.2; rcases hsgn with rfl | rfl <;> constructor <;> intro h <;> linarith
    have h1 := abs_lt.mp (hbdI (strandZ true u)).1; have h2 := abs_lt.mp (hbdI (strandZ true u)).2
    have hsub : |sgn * unwoundX true u - sgn * cCenter| = |unwoundX true u - cCenter| := by
      rw [← mul_sub, abs_mul]; rcases hsgn with rfl | rfl <;> simp
    have hyabs : |sgn * unwoundY true u| = |unwoundY true u| := by rw [abs_mul]; rcases hsgn with rfl | rfl <;> simp
    dsimp only [Hx, Hy]
    rcases hbd_out u with hdx | hdy
    · rw [step2_Hy_at sgn hsgn hx_sgn, hsub, boxWeight_ge_one hdx.le, mul_zero, sub_zero, one_mul, pwl1_self, step2_Hx_at sgn hsgn hx_sgn]
      ext i; fin_cases i
      · change pwl1 (sgn * cCenter - 1) (sgn * cCenter + 1) _ _ (sgn * unwoundX true u) = _
        rcases lt_or_ge (sgn * unwoundX true u) (sgn * cCenter) with hlt | hge
        · exact pwl1_le_lo (by linarith [abs_of_neg (sub_neg.mpr hlt), hsub])
        · exact pwl1_of_hi_le (by linarith) (by rcases hsgn with rfl | rfl <;> linarith)
            (fun h => by rcases hsgn with rfl | rfl <;> linarith) (by linarith [abs_of_nonneg (sub_nonneg.mpr hge), hsub])
      · rfl
      · rfl
    · have hHy : step2_Hy dyI 1 (mkPt (sgn * unwoundX true u) (sgn * unwoundY true u) (strandZ true u)) =
          mkPt (sgn * unwoundX true u) (sgn * unwoundY true u) (strandZ true u) := by
        rw [step2_Hy_at sgn hsgn hx_sgn]; ext i; fin_cases i
        · rfl
        · change pwl1 (-1) 1 _ _ (sgn * unwoundY true u) = _
          rcases lt_or_ge (sgn * unwoundY true u) 0 with hlt | hge
          · exact pwl1_le_lo (by linarith [abs_of_neg hlt, hyabs])
          · exact pwl1_of_hi_le (by norm_num) (by rcases hsgn with rfl | rfl <;> linarith)
              (fun h => by rcases hsgn with rfl | rfl <;> linarith) (by linarith [abs_of_nonneg hge, hyabs])
        · rfl
      rw [hHy, step2_Hx_at sgn hsgn hx_sgn, hyabs, boxWeight_ge_one hdy.le, mul_zero, sub_zero, one_mul, zero_mul, add_zero, pwl1_self]
  have hmap_in : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) → ∀ u ∈ Set.Icc 0 (paramU n),
      Hx 1 (Hy 1 (mkPt (sgn * unwoundX false u) (sgn * unwoundY false u) (strandZ false u))) =
        mkPt (sgn * capX false) 0 (strandZ false u) := fun sgn hsgn u hu => by
    have hzcl : zCl (strandZ false u) = strandZ false u := by
      dsimp only [zCl]; rw [max_eq_right (strandZ_zero false ▸ (strictMono_strandZ false).monotone hu.1),
        min_eq_right (strandZ_paramU false n ▸ (strictMono_strandZ false).monotone hu.2)]
    have hdx_eq : dxI (strandZ false u) = unwoundX false u - cCenter := by simp [dxI, hzcl, huIn_l]
    have hdy_eq : dyI (strandZ false u) = unwoundY false u := by simp [dyI, hzcl, huIn_l]
    have hbd := hbdI (strandZ false u)
    have hx_sgn : 0 ≤ sgn * unwoundX false u ↔ sgn = 1 := by
      have h1 := (abs_lt.mp (hdx_eq ▸ hbd.1)).1; rcases hsgn with rfl | rfl <;> constructor <;> intro h <;> linarith
    have hsub : |sgn * unwoundX false u - sgn * cCenter| = |unwoundX false u - cCenter| := by
      rw [← mul_sub, abs_mul]; rcases hsgn with rfl | rfl <;> simp
    have h1 := abs_lt.mp (hdx_eq ▸ hbd.1); have h2 := abs_lt.mp (hdy_eq ▸ hbd.2)
    dsimp only [Hx, Hy]
    rw [step2_Hy_at sgn hsgn hx_sgn, hsub, boxWeight_le_fifth (hdx_eq ▸ hbd.1).le, hdy_eq, mul_one, sub_self, zero_mul,
      pwl1_at_a (by rcases hsgn with rfl | rfl <;> linarith) (fun h => by rcases hsgn with rfl | rfl <;> linarith)]
    rw [step2_Hx_at sgn hsgn hx_sgn, show |(0 : ℝ)| = 0 from abs_zero, boxWeight_le_fifth (by norm_num),
      hdx_eq, mul_one, sub_self, zero_mul, zero_add, one_mul, add_sub_cancel,
      pwl1_at_a (by rcases hsgn with rfl | rfl <;> linarith) (fun h => by rcases hsgn with rfl | rfl <;> linarith)]
  have himg : Hx 1 '' (Hy 1 '' (bodyStep1Set n ∪ capsReflected n)) = bodyStep2Set n ∪ capsReflected n := by
    rw [← Set.image_comp]; unfold bodyStep1Set bodyStep2Set; simp only [Set.image_union]
    have hcaps : (Hx 1 ∘ Hy 1) '' capsReflected n = capsReflected n := by
      ext q; exact ⟨by rintro ⟨p, hp, rfl⟩; simpa [Function.comp, hfix_caps p hp] using hp,
        fun hq => ⟨q, hq, hfix_caps q hq⟩⟩
    have ho : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
        (Hx 1 ∘ Hy 1) '' {q | ∃ u ∈ Set.Icc 0 (paramU n), q = mkPt (sgn * unwoundX true u) (sgn * unwoundY true u) (strandZ true u)} =
          {q | ∃ u ∈ Set.Icc 0 (paramU n), q = mkPt (sgn * unwoundX true u) (sgn * unwoundY true u) (strandZ true u)} :=
      fun sgn hsgn => by
        ext q; exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, hfix_out sgn hsgn u⟩,
          by rintro ⟨u, hu, rfl⟩; exact ⟨_, ⟨u, hu, rfl⟩, hfix_out sgn hsgn u⟩⟩
    have hi : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
        (Hx 1 ∘ Hy 1) '' {q | ∃ u ∈ Set.Icc 0 (paramU n), q = mkPt (sgn * unwoundX false u) (sgn * unwoundY false u) (strandZ false u)} =
          {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = mkPt (sgn * capX false) 0 z} :=
      fun sgn hsgn => by
        ext q; constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          exact ⟨strandZ false u,
            ⟨strandZ_zero false ▸ (strictMono_strandZ false).monotone hu.1, strandZ_paramU false n ▸ (strictMono_strandZ false).monotone hu.2⟩,
            hmap_in sgn hsgn u hu⟩
        · rintro ⟨z, hz, rfl⟩
          have hu : uIn z ∈ Set.Icc 0 (paramU n) := ⟨huIn_0 ▸ huIn_m.monotone hz.1, huIn_Z ▸ huIn_m.monotone hz.2⟩
          exact ⟨_, ⟨uIn z, hu, rfl⟩, by simpa [Function.comp, huIn_r z] using hmap_in sgn hsgn (uIn z) hu⟩
    rw [hcaps]
    have h1P := ho 1 (Or.inl rfl); have h1M := ho (-1) (Or.inr rfl)
    have h2P := hi 1 (Or.inl rfl); have h2M := hi (-1) (Or.inr rfl)
    simp only [one_mul, neg_one_mul] at h1P h1M h2P h2M
    rw [h1P, h1M, h2P, h2M]
  exact ambientIsotopic_trans hStep2a (himg ▸ hStep2b)

lemma body_step3_sync_z (n : ℕ) (hn : 1 ≤ n) :
    AmbientIsotopic (bodyStep2Set n ∪ capsReflected n) (bodyStep3Set n ∪ capsReflected n) := by
  rcases exists_inv_strandZ true n hn with ⟨uOut, huOut_c, huOut_m, _, huOut_l, _, huOut_0, huOut_Z⟩
  have hZpos : 0 < paramZ n := by linarith [paramZ_gt_twenty hn]
  have hUpos : 0 < paramU n := paramU_pos hn
  let ψ : ℝ → ℝ := fun z => if z ≤ 0 then z else if z ≤ paramZ n then paramZ n / paramU n * uOut z else z
  have hψ_cont : Continuous ψ := Continuous.if_le continuous_id
    (Continuous.if_le (continuous_const.mul huOut_c) continuous_id continuous_id continuous_const
      fun z hz => by rw [hz, huOut_Z, div_mul_cancel₀ _ hUpos.ne'])
    continuous_id continuous_const fun z hz => by simp [hz, hZpos.le, huOut_0]
  have hψ_mono : StrictMono ψ := fun a b hab => by
    have h1 : ∀ z, 0 < z → 0 < paramZ n / paramU n * uOut z := fun z h0 => mul_pos (div_pos hZpos hUpos) (huOut_0 ▸ huOut_m h0)
    have h2 : ∀ z, z < paramZ n → paramZ n / paramU n * uOut z < paramZ n := fun z hZ =>
      (mul_lt_mul_of_pos_left (huOut_Z ▸ huOut_m hZ) (div_pos hZpos hUpos)).trans_eq (div_mul_cancel₀ _ hUpos.ne')
    unfold ψ; by_cases ha0 : a ≤ 0 <;> by_cases hb0 : b ≤ 0
    · simp [ha0, hb0, hab]
    · simp only [ha0, hb0, ↓reduceIte]; split_ifs with hbZ <;> linarith [h1 b (not_le.mp hb0)]
    · linarith
    · simp only [ha0, hb0, ↓reduceIte]; by_cases haZ : a ≤ paramZ n <;> by_cases hbZ : b ≤ paramZ n
      · simp only [haZ, hbZ, ↓reduceIte]; exact mul_lt_mul_of_pos_left (huOut_m hab) (div_pos hZpos hUpos)
      · simp only [haZ, hbZ, ↓reduceIte]
        rcases eq_or_lt_of_le haZ with rfl | hlt
        · rw [huOut_Z, div_mul_cancel₀ _ hUpos.ne']; exact not_le.mp hbZ
        · exact (h2 a hlt).trans (not_le.mp hbZ)
      · linarith
      · simp [haZ, hbZ, hab]
  have hψ_surj : Function.Surjective ψ := fun y => by
    rcases le_or_gt y 0 with hy0 | hy0
    · exact ⟨y, by unfold ψ; simp [hy0]⟩
    · rcases le_or_gt y (paramZ n) with hyZ | hyZ
      · refine ⟨strandZ true (paramU n / paramZ n * y), ?_⟩
        have hz0 : 0 < strandZ true (paramU n / paramZ n * y) := strandZ_zero true ▸ strictMono_strandZ true (mul_pos (div_pos hUpos hZpos) hy0)
        have hzZ : strandZ true (paramU n / paramZ n * y) ≤ paramZ n :=
          ((strictMono_strandZ true).monotone ((mul_le_mul_of_nonneg_left hyZ (div_nonneg hUpos.le hZpos.le)).trans_eq
            (div_mul_cancel₀ _ hZpos.ne'))).trans_eq (strandZ_paramU true n)
        unfold ψ; simp only [not_le.mpr hz0, hzZ, ↓reduceIte, huOut_l]; field_simp [hUpos.ne', hZpos.ne']
      · exact ⟨y, by unfold ψ; simp [not_le.mpr (hZpos.trans hyZ), not_le.mpr hyZ]⟩
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψZ : ψ (paramZ n) = paramZ n := by unfold ψ; simp [not_le.mpr hZpos, huOut_Z, div_mul_cancel₀ _ hUpos.ne']
  have hψ_Icc : ψ '' Set.Icc 0 (paramZ n) = Set.Icc 0 (paramZ n) := Set.ext fun y =>
    ⟨fun ⟨z, hz, he⟩ => he ▸ ⟨hψ0 ▸ hψ_mono.monotone hz.1, hψZ ▸ hψ_mono.monotone hz.2⟩,
     fun hy => let ⟨z, hz⟩ := hψ_surj y
       ⟨z, ⟨hψ_mono.le_iff_le.mp (hψ0.symm ▸ hz ▸ hy.1), hψ_mono.le_iff_le.mp (hψZ.symm ▸ hz ▸ hy.2)⟩, hz⟩⟩
  have hψ_strand : ∀ u ∈ Set.Icc 0 (paramU n), ψ (strandZ true u) = paramZ n / paramU n * u := fun u hu => by
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · simp [strandZ_zero, hψ0]
    · unfold ψ; simp only [not_le.mpr (strandZ_zero true ▸ strictMono_strandZ true hu0),
        strandZ_paramU true n ▸ (strictMono_strandZ true).monotone hu.2, ↓reduceIte, huOut_l]
  have hψ_caps : ∀ p ∈ capsReflected n, mkPt (p 0) (p 1) (ψ (p 2)) = p := fun p hp => by
    have hfix : ψ (p 2) = p 2 := by
      rcases capsReflected_z_out hp with h | h
      · unfold ψ; simp [h]
      · rcases eq_or_lt_of_le h with h | h
        · rw [← h, hψZ]
        · unfold ψ; simp [not_le.mpr (hZpos.trans h), not_le.mpr h]
    ext i; fin_cases i <;> simp [hfix]
  have himg : (fun p : R3 => mkPt (p 0) (p 1) (ψ (p 2))) '' (bodyStep2Set n ∪ capsReflected n) = bodyStep3Set n ∪ capsReflected n := by
    unfold bodyStep2Set bodyStep3Set; simp only [Set.image_union]
    have hcaps : (fun p : R3 => mkPt (p 0) (p 1) (ψ (p 2))) '' capsReflected n = capsReflected n := by
      ext q; exact ⟨by rintro ⟨p, hp, rfl⟩; dsimp only; rw [hψ_caps p hp]; exact hp, fun hq => ⟨q, hq, hψ_caps q hq⟩⟩
    have hv : ∀ c : ℝ, (fun p : R3 => mkPt (p 0) (p 1) (ψ (p 2))) '' {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = mkPt c 0 z} =
        {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = mkPt c 0 z} := fun c => by
      ext q; exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨ψ z, hψ_Icc ▸ ⟨z, hz, rfl⟩, by ext i; fin_cases i <;> simp⟩,
        by rintro ⟨y, hy, rfl⟩; rcases hψ_Icc.symm.subset hy with ⟨z, hz, hzy⟩; exact ⟨_, ⟨z, hz, rfl⟩, by ext i; fin_cases i <;> simp [hzy]⟩⟩
    have ho : ∀ sgn : ℝ, (fun p : R3 => mkPt (p 0) (p 1) (ψ (p 2))) ''
          {q | ∃ u ∈ Set.Icc 0 (paramU n), q = mkPt (sgn * unwoundX true u) (sgn * unwoundY true u) (strandZ true u)} =
        {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z; q = mkPt (sgn * unwoundX true a) (sgn * unwoundY true a) z} :=
      fun sgn => by
        ext q; constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          exact ⟨paramZ n / paramU n * u,
            ⟨mul_nonneg (div_nonneg hZpos.le hUpos.le) hu.1, (mul_le_mul_of_nonneg_left hu.2 (div_nonneg hZpos.le hUpos.le)).trans_eq (div_mul_cancel₀ _ hUpos.ne')⟩,
            by have ha : paramU n / paramZ n * (paramZ n / paramU n * u) = u := by field_simp [hUpos.ne', hZpos.ne']
               ext i; fin_cases i <;> simp [ha, hψ_strand u hu]⟩
        · rintro ⟨z, hz, rfl⟩
          set u := paramU n / paramZ n * z
          have hu : u ∈ Set.Icc 0 (paramU n) := ⟨mul_nonneg (div_nonneg hUpos.le hZpos.le) hz.1,
            (mul_le_mul_of_nonneg_left hz.2 (div_nonneg hUpos.le hZpos.le)).trans_eq (div_mul_cancel₀ _ hZpos.ne')⟩
          exact ⟨_, ⟨u, hu, rfl⟩, by have hz' : paramZ n / paramU n * u = z := by dsimp only [u]; field_simp [hUpos.ne', hZpos.ne']
                                     ext i; fin_cases i <;> simp [hψ_strand u hu, hz']⟩
    have hoP := ho 1; have hoM := ho (-1); simp only [one_mul, neg_one_mul] at hoP hoM
    rw [hcaps, hv (capX false), hv (-capX false), hoP, hoM]
  rw [← himg]; exact ambientIsotopic_monotoneZ hψ_cont hψ_mono hψ_surj _

end TightKnotC22b
