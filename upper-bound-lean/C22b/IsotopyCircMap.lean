module

public import C22b.IsotopyFan
import C22b.VzGridData


@[expose] public section

open Real

namespace TightKnotC22b

noncomputable def gCirc0 (p : ℕ) (θ : ℝ) : ℝ :=
  let c : ℝ := ((4 * p + 3 : ℕ) : ℝ)
  let θw : ℝ := 2 * Real.pi * (p : ℝ) / c
  let dTop : ℝ := 2 * Real.pi / c
  let dBot : ℝ := 4 * Real.pi / c
  let θ0 : ℝ := thetaWall0
  if θ ≤ θ0 then θw * (2 * Real.tan θ)
  else if θ ≤ Real.pi - θ0 then θw + ((θ - θ0) / (Real.pi - 2 * θ0)) * dTop
  else if θ ≤ Real.pi + θ0 then Real.pi - Real.pi / c + θw * (2 * Real.tan (θ - Real.pi))
  else (Real.pi - Real.pi / c + θw) + ((θ - (Real.pi + θ0)) / (Real.pi - 2 * θ0)) * dBot

private lemma gCirc0_seg_eq (p : ℕ) :
    let c : ℝ := ((4 * p + 3 : ℕ) : ℝ)
    let θw : ℝ := 2 * Real.pi * (p : ℝ) / c
    let θ0 : ℝ := thetaWall0
    (∀ θ ∈ Set.Icc (-θ0) θ0, gCirc0 p θ = θw * (2 * Real.tan θ)) ∧
    (∀ θ ∈ Set.Icc θ0 (Real.pi - θ0), gCirc0 p θ = θw + ((θ - θ0) / (Real.pi - 2 * θ0)) * (2 * Real.pi / c)) ∧
    (∀ θ ∈ Set.Icc (Real.pi - θ0) (Real.pi + θ0), gCirc0 p θ = Real.pi - Real.pi / c + θw * (2 * Real.tan (θ - Real.pi))) ∧
    (∀ θ ∈ Set.Icc (Real.pi + θ0) (2 * Real.pi - θ0),
      gCirc0 p θ = (Real.pi - Real.pi / c + θw) + ((θ - (Real.pi + θ0)) / (Real.pi - 2 * θ0)) * (4 * Real.pi / c)) := by
  have hθ0 := thetaWall0_pos; have hθ1 := thetaWall0_lt_pi_fourth
  have htan : Real.tan thetaWall0 = (1 : ℝ) / 2 := Real.tan_arctan _
  have hden : Real.pi - 2 * thetaWall0 ≠ 0 := by linarith
  have hc : ((4 * p + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  refine ⟨fun θ hθ => by simp [gCirc0, hθ.2], fun θ hθ => ?_, fun θ hθ => ?_, fun θ hθ => ?_⟩
  · unfold gCirc0; dsimp only
    by_cases h : θ ≤ thetaWall0
    · have heq := le_antisymm h hθ.1; subst heq; simp [htan]
    · simp only [h, hθ.2, ↓reduceIte]
  · unfold gCirc0; dsimp only; simp only [show ¬ θ ≤ thetaWall0 by linarith [hθ.1], ↓reduceIte]
    by_cases h : θ ≤ Real.pi - thetaWall0
    · have heq := le_antisymm h hθ.1; subst heq
      simp only [le_rfl, ↓reduceIte, show Real.pi - thetaWall0 - thetaWall0 = Real.pi - 2 * thetaWall0 by ring,
        div_self hden, one_mul, show Real.pi - thetaWall0 - Real.pi = -thetaWall0 by ring, Real.tan_neg, htan]
      push_cast; field_simp [hc]; ring
    · simp only [h, hθ.2, ↓reduceIte]
  · unfold gCirc0; dsimp only
    simp only [show ¬ θ ≤ thetaWall0 by linarith [hθ.1], show ¬ θ ≤ Real.pi - thetaWall0 by linarith [hθ.1], ↓reduceIte]
    by_cases h : θ ≤ Real.pi + thetaWall0
    · have heq := le_antisymm h hθ.1; subst heq; simp only [le_rfl, ↓reduceIte, add_sub_cancel_left, htan]; ring
    · simp only [h, ↓reduceIte]

lemma gCirc0_bdy (p : ℕ) :
    gCirc0 p (-thetaWall0) = -(2 * Real.pi * (p : ℝ) / ((4 * p + 3 : ℕ) : ℝ)) ∧
    gCirc0 p (2 * Real.pi - thetaWall0) = 2 * Real.pi - 2 * Real.pi * (p : ℝ) / ((4 * p + 3 : ℕ) : ℝ) := by
  have hθ0 := thetaWall0_pos; have hθ1 := thetaWall0_lt_pi_fourth
  have htan : Real.tan thetaWall0 = (1 : ℝ) / 2 := Real.tan_arctan _
  have hden : Real.pi - 2 * thetaWall0 ≠ 0 := by linarith
  have hc : ((4 * p + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  obtain ⟨h1, _, _, h4⟩ := gCirc0_seg_eq p
  refine ⟨?_, ?_⟩
  · rw [h1 _ ⟨le_rfl, by linarith⟩, Real.tan_neg, htan]; ring
  · rw [h4 _ ⟨by linarith, le_rfl⟩, show (2 * Real.pi - thetaWall0) - (Real.pi + thetaWall0) = Real.pi - 2 * thetaWall0 by ring,
      div_self hden, one_mul]; push_cast; field_simp [hc]; ring

lemma continuousOn_gCirc0 (p : ℕ) :
    ContinuousOn (gCirc0 p) (Set.Icc (-thetaWall0) (2 * Real.pi - thetaWall0)) := by
  have hθ0 := thetaWall0_pos; have hθ1 := thetaWall0_lt_pi_fourth
  obtain ⟨e1, e2, e3, e4⟩ := gCirc0_seg_eq p
  let I1 := Set.Icc (-thetaWall0) thetaWall0
  let I2 := Set.Icc thetaWall0 (Real.pi - thetaWall0)
  let I3 := Set.Icc (Real.pi - thetaWall0) (Real.pi + thetaWall0)
  let I4 := Set.Icc (Real.pi + thetaWall0) (2 * Real.pi - thetaWall0)
  have hunion : Set.Icc (-thetaWall0) (2 * Real.pi - thetaWall0) = ((I1 ∪ I2) ∪ I3) ∪ I4 := by
    rw [Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith), Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith),
      Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
  have htan1 : ContinuousOn Real.tan I1 :=
    (Real.continuous_sin.continuousOn.div Real.continuous_cos.continuousOn fun θ hθ =>
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩).ne').congr fun θ _ => Real.tan_eq_sin_div_cos θ
  have htan3 : ContinuousOn (fun θ => Real.tan (θ - Real.pi)) I3 :=
    ((Real.continuous_sin.comp (continuous_id.sub continuous_const)).continuousOn.div
      (Real.continuous_cos.comp (continuous_id.sub continuous_const)).continuousOn fun θ hθ =>
        (Real.cos_pos_of_mem_Ioo (x := θ - Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩).ne').congr
      fun θ _ => Real.tan_eq_sin_div_cos _
  have h1 : ContinuousOn (gCirc0 p) I1 := (continuousOn_const.mul (continuousOn_const.mul htan1)).congr e1
  have h2 : ContinuousOn (gCirc0 p) I2 :=
    (continuousOn_const.add (((continuousOn_id.sub continuousOn_const).div_const _).mul continuousOn_const)).congr e2
  have h3 : ContinuousOn (gCirc0 p) I3 := (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.mul htan3))).congr e3
  have h4 : ContinuousOn (gCirc0 p) I4 :=
    (continuousOn_const.add (((continuousOn_id.sub continuousOn_const).div_const _).mul continuousOn_const)).congr e4
  rw [hunion]
  exact ((h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc).union_of_isClosed h3
    (isClosed_Icc.union isClosed_Icc) isClosed_Icc).union_of_isClosed h4
    ((isClosed_Icc.union isClosed_Icc).union isClosed_Icc) isClosed_Icc

lemma strictMonoOn_gCirc0 {p : ℕ} (hp : 1 ≤ p) :
    StrictMonoOn (gCirc0 p) (Set.Icc (-thetaWall0) (2 * Real.pi - thetaWall0)) := by
  have hθ0 := thetaWall0_pos; have hθ1 := thetaWall0_lt_pi_fourth
  have hden : 0 < Real.pi - 2 * thetaWall0 := by linarith
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθw : 0 < 2 * Real.pi * (p : ℝ) / ((4 * p + 3 : ℕ) : ℝ) := by positivity
  have hdT : 0 < 2 * Real.pi / ((4 * p + 3 : ℕ) : ℝ) := by positivity
  have hdB : 0 < 4 * Real.pi / ((4 * p + 3 : ℕ) : ℝ) := by positivity
  obtain ⟨e1, e2, e3, e4⟩ := gCirc0_seg_eq p
  have hglue : ∀ {u v w : ℝ} {f : ℝ → ℝ}, StrictMonoOn f (Set.Icc u v) → StrictMonoOn f (Set.Icc v w) →
      StrictMonoOn f (Set.Icc u w) := by
    intro u v w f hf1 hf2 a ha b hb hab
    by_cases hbv : b ≤ v
    · exact hf1 ⟨ha.1, hab.le.trans hbv⟩ ⟨ha.1.trans hab.le, hbv⟩ hab
    · by_cases hav : v ≤ a
      · exact hf2 ⟨hav, hab.le.trans hb.2⟩ ⟨(not_le.mp hbv).le, hb.2⟩ hab
      · exact (hf1 ⟨ha.1, (not_le.mp hav).le⟩ ⟨ha.1.trans (not_le.mp hav).le, le_rfl⟩ (not_le.mp hav)).trans
          (hf2 ⟨le_rfl, (not_le.mp hbv).le.trans hb.2⟩ ⟨(not_le.mp hbv).le, hb.2⟩ (not_le.mp hbv))
  have s1 : StrictMonoOn (gCirc0 p) (Set.Icc (-thetaWall0) thetaWall0) := fun a ha b hb hab => by
    rw [e1 a ha, e1 b hb]
    have := Real.strictMonoOn_tan ⟨by linarith [ha.1], by linarith [ha.2]⟩ ⟨by linarith [hb.1], by linarith [hb.2]⟩ hab
    nlinarith
  have s2 : StrictMonoOn (gCirc0 p) (Set.Icc thetaWall0 (Real.pi - thetaWall0)) := fun a ha b hb hab => by
    rw [e2 a ha, e2 b hb]; nlinarith [div_lt_div_of_pos_right (sub_lt_sub_right hab thetaWall0) hden]
  have s3 : StrictMonoOn (gCirc0 p) (Set.Icc (Real.pi - thetaWall0) (Real.pi + thetaWall0)) := fun a ha b hb hab => by
    rw [e3 a ha, e3 b hb]
    have := Real.strictMonoOn_tan ⟨by linarith [ha.1], by linarith [ha.2]⟩ ⟨by linarith [hb.1], by linarith [hb.2]⟩ (sub_lt_sub_right hab Real.pi)
    nlinarith
  have s4 : StrictMonoOn (gCirc0 p) (Set.Icc (Real.pi + thetaWall0) (2 * Real.pi - thetaWall0)) := fun a ha b hb hab => by
    rw [e4 a ha, e4 b hb]; nlinarith [div_lt_div_of_pos_right (sub_lt_sub_right hab (Real.pi + thetaWall0)) hden]
  exact hglue (hglue (hglue s1 s2) s3) s4

noncomputable def gCirc (p : ℕ) (θ : ℝ) : ℝ :=
  let k : ℤ := ⌊(θ + thetaWall0) / (2 * Real.pi)⌋
  gCirc0 p (θ - (k : ℝ) * (2 * Real.pi)) + (k : ℝ) * (2 * Real.pi)

lemma gCirc_add_two_pi (p : ℕ) (θ : ℝ) : gCirc p (θ + 2 * Real.pi) = gCirc p θ + 2 * Real.pi := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  unfold gCirc
  rw [show (θ + 2 * Real.pi + thetaWall0) / (2 * Real.pi) = (θ + thetaWall0) / (2 * Real.pi) + 1 by field_simp [h2pi]; ring,
    Int.floor_add_one]; push_cast
  rw [show θ + 2 * Real.pi - ((⌊(θ + thetaWall0) / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) =
    θ - (⌊(θ + thetaWall0) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) by ring]; ring

lemma gCirc_eq_on_Icc (p : ℕ) (k : ℤ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-thetaWall0 + (k : ℝ) * (2 * Real.pi)) (-thetaWall0 + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi))) :
    gCirc p θ = gCirc0 p (θ - (k : ℝ) * (2 * Real.pi)) + (k : ℝ) * (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  by_cases hlt : θ < -thetaWall0 + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi)
  · have hfl : ⌊(θ + thetaWall0) / (2 * Real.pi)⌋ = k :=
      Int.floor_eq_iff.mpr ⟨(le_div_iff₀ h2pi).mpr (by linarith [hθ.1]), (div_lt_iff₀ h2pi).mpr (by push_cast at hlt; linarith)⟩
    simp [gCirc, hfl]
  · rw [le_antisymm hθ.2 (not_lt.mp hlt)]
    have hfl : ⌊(-thetaWall0 + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) + thetaWall0) / (2 * Real.pi)⌋ = k + 1 := by
      rw [show -thetaWall0 + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) + thetaWall0 = ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) by ring,
        mul_div_cancel_right₀ _ h2pi.ne', Int.floor_intCast]
    unfold gCirc; dsimp only; rw [hfl]
    rw [show -thetaWall0 + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) - ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) = -thetaWall0 by ring,
      show -thetaWall0 + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) - (k : ℝ) * (2 * Real.pi) = 2 * Real.pi - thetaWall0 by push_cast; ring,
      (gCirc0_bdy p).1, (gCirc0_bdy p).2]; push_cast; ring

lemma continuous_gCirc (p : ℕ) : Continuous (gCirc p) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hIcc : ∀ k : ℤ, ContinuousOn (gCirc p)
      (Set.Icc (-thetaWall0 + (k : ℝ) * (2 * Real.pi)) (-thetaWall0 + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi))) := fun k =>
    (((continuousOn_gCirc0 p).comp (continuous_id.sub continuous_const).continuousOn
      fun θ hθ => ⟨by change -thetaWall0 ≤ θ - (k : ℝ) * (2 * Real.pi); linarith [hθ.1],
        by change θ - (k : ℝ) * (2 * Real.pi) ≤ 2 * Real.pi - thetaWall0; push_cast at hθ; linarith [hθ.2]⟩).add continuousOn_const).congr
      fun θ hθ => gCirc_eq_on_Icc p k hθ
  refine continuous_iff_continuousAt.mpr fun θ₀ => ?_
  set k : ℤ := ⌊(θ₀ + thetaWall0) / (2 * Real.pi)⌋
  have hlo : -thetaWall0 + ((k - 1 : ℤ) : ℝ) * (2 * Real.pi) < θ₀ := by
    have := (le_div_iff₀ h2pi).mp (Int.floor_le ((θ₀ + thetaWall0) / (2 * Real.pi))); push_cast; linarith
  have hhi : θ₀ < -thetaWall0 + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
    have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((θ₀ + thetaWall0) / (2 * Real.pi))); push_cast; linarith
  have hprev : ContinuousOn (gCirc p) (Set.Icc (-thetaWall0 + ((k - 1 : ℤ) : ℝ) * (2 * Real.pi)) (-thetaWall0 + (k : ℝ) * (2 * Real.pi))) := by
    simpa [show ((k - 1 + 1 : ℤ) : ℝ) = (k : ℝ) by push_cast; ring] using hIcc (k - 1)
  have hun : Set.Icc (-thetaWall0 + ((k - 1 : ℤ) : ℝ) * (2 * Real.pi)) (-thetaWall0 + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi)) =
      Set.Icc (-thetaWall0 + ((k - 1 : ℤ) : ℝ) * (2 * Real.pi)) (-thetaWall0 + (k : ℝ) * (2 * Real.pi)) ∪
      Set.Icc (-thetaWall0 + (k : ℝ) * (2 * Real.pi)) (-thetaWall0 + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi)) :=
    (Set.Icc_union_Icc_eq_Icc (by push_cast; linarith) (by push_cast; linarith)).symm
  exact (hun ▸ hprev.union_of_isClosed (hIcc k) isClosed_Icc isClosed_Icc).continuousAt (Icc_mem_nhds hlo hhi)

lemma strictMono_gCirc {p : ℕ} (hp : 1 ≤ p) : StrictMono (gCirc p) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hsingle : ∀ k : ℤ, StrictMonoOn (gCirc p)
      (Set.Icc (-thetaWall0 + (k : ℝ) * (2 * Real.pi)) (-thetaWall0 + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi))) :=
    fun k a ha b hb hab => by
      rw [gCirc_eq_on_Icc p k ha, gCirc_eq_on_Icc p k hb]
      linarith [strictMonoOn_gCirc0 hp ⟨by linarith [ha.1], by push_cast at ha; linarith [ha.2]⟩
        ⟨by linarith [hb.1], by push_cast at hb; linarith [hb.2]⟩ (sub_lt_sub_right hab ((k : ℝ) * (2 * Real.pi)))]
  have hstep : ∀ d : ℕ, ∀ x y : ℝ, x < y →
      ⌊(y + thetaWall0) / (2 * Real.pi)⌋ - ⌊(x + thetaWall0) / (2 * Real.pi)⌋ = (d : ℤ) → gCirc p x < gCirc p y := fun d => by
    induction d with
    | zero =>
      intro x y hxy hd
      set k : ℤ := ⌊(x + thetaWall0) / (2 * Real.pi)⌋
      have hx1 : -thetaWall0 + (k : ℝ) * (2 * Real.pi) ≤ x := by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le ((x + thetaWall0) / (2 * Real.pi)))]
      have hy2 : y ≤ -thetaWall0 + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
        have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((y + thetaWall0) / (2 * Real.pi)))
        rw [show ⌊(y + thetaWall0) / (2 * Real.pi)⌋ = k by omega] at this; push_cast; linarith
      exact hsingle k ⟨hx1, hxy.le.trans hy2⟩ ⟨hx1.trans hxy.le, hy2⟩ hxy
    | succ m ih =>
      intro x y hxy hd
      set k : ℤ := ⌊(x + thetaWall0) / (2 * Real.pi)⌋
      set mid : ℝ := -thetaWall0 + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi)
      have hx1 : -thetaWall0 + (k : ℝ) * (2 * Real.pi) ≤ x := by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le ((x + thetaWall0) / (2 * Real.pi)))]
      have hxmid : x < mid := by have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((x + thetaWall0) / (2 * Real.pi))); dsimp [mid]; push_cast; linarith
      have hmidy : mid ≤ y := by
        have h2 : ((k + 1 : ℤ) : ℝ) ≤ (⌊(y + thetaWall0) / (2 * Real.pi)⌋ : ℝ) := by exact_mod_cast (by omega : (k + 1 : ℤ) ≤ ⌊(y + thetaWall0) / (2 * Real.pi)⌋)
        have := (le_div_iff₀ h2pi).mp (h2.trans (Int.floor_le _)); dsimp [mid]; linarith
      have h1 := hsingle k ⟨hx1, hxmid.le⟩ ⟨by change -thetaWall0 + (k : ℝ) * (2 * Real.pi) ≤ -thetaWall0 + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi); push_cast; linarith, le_rfl⟩ hxmid
      by_cases heq : mid = y
      · rwa [← heq]
      · have hflm : ⌊(mid + thetaWall0) / (2 * Real.pi)⌋ = k + 1 := by
          dsimp [mid]; rw [show -thetaWall0 + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) + thetaWall0 = ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) by ring,
            mul_div_cancel_right₀ _ h2pi.ne', Int.floor_intCast]
        exact h1.trans (ih mid y (lt_of_le_of_ne hmidy heq) (by rw [hflm]; omega))
  intro a b hab
  have hle : ⌊(a + thetaWall0) / (2 * Real.pi)⌋ ≤ ⌊(b + thetaWall0) / (2 * Real.pi)⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right (by linarith) h2pi.le)
  exact hstep (⌊(b + thetaWall0) / (2 * Real.pi)⌋ - ⌊(a + thetaWall0) / (2 * Real.pi)⌋).toNat a b hab (by omega)

end TightKnotC22b
