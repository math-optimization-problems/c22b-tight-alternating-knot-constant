module

public import C22b.IsotopyCapBodyB


@[expose] public section

open Real

namespace TightKnotC22b

lemma ambientIsotopic_conj {T Tinv : R3 → R3} (hTc : Continuous T) (hTic : Continuous Tinv)
    (hL : ∀ p, Tinv (T p) = p) (hR : ∀ p, T (Tinv p) = p) {S₁ S₂ : Set R3}
    (h : AmbientIsotopic (T '' S₁) (T '' S₂)) : AmbientIsotopic S₁ S₂ := by
  rcases h with ⟨H, hHc, hH0, hHinv, hHimg⟩
  let H' : ℝ → R3 → R3 := fun s p => Tinv (H s (T p))
  refine ⟨H', hTic.comp (hHc.comp (continuous_fst.prodMk (hTc.comp continuous_snd))),
    fun p => by simp [H', hH0, hL], fun s hs => ?_, ?_⟩
  · rcases hHinv s hs with ⟨G, hGc, hGl, hGr⟩
    exact ⟨fun p => Tinv (G (T p)), hTic.comp (hGc.comp hTc),
      fun p => by simp [H', hR, hGl, hL], fun p => by simp [H', hR, hGr, hL]⟩
  · have hcomp : H' 1 '' S₁ = Tinv '' (H 1 '' (T '' S₁)) := by rw [← Set.image_comp, ← Set.image_comp]; rfl
    rw [hcomp, hHimg, ← Set.image_comp]
    ext q; exact ⟨by rintro ⟨p, hp, rfl⟩; simpa [hL] using hp, fun hq => ⟨q, hq, by simp [hL]⟩⟩

lemma pwl1_gt_lo_c {lo hi a b x : ℝ} (hlo_a : lo < a) (ha_hi : a < hi)
    (hlo_b : lo < b) (hb_hi : b < hi) (hx : lo < x) : lo < pwl1 lo hi a b x := by
  unfold pwl1; simp only [not_le.mpr hx, ↓reduceIte]; split_ifs with h1 h2
  · have := mul_pos (div_pos (sub_pos.mpr hlo_b) (sub_pos.mpr hlo_a)) (sub_pos.mpr hx); linarith
  · have := mul_pos (div_pos (sub_pos.mpr hb_hi) (sub_pos.mpr ha_hi)) (by linarith : 0 < x - a); linarith
  · linarith

lemma convex_gt_of_gt {s lo x y : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hx : lo < x) (hy : lo < y) :
    lo < (1 - s) * x + s * y := by
  rcases eq_or_lt_of_le hs0 with rfl | hsp
  · simpa using hx
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_pos.mpr hx).le, mul_pos hsp (sub_pos.mpr hy)]

lemma convex_lt_of_lt {s x y hi : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hx : x < hi) (hy : y < hi) :
    (1 - s) * x + s * y < hi := by
  rcases eq_or_lt_of_le hs0 with rfl | hsp
  · simpa using hx
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_pos.mpr hx).le, mul_pos hsp (sub_pos.mpr hy)]

noncomputable def radScale (lo hi a b r : ℝ) : ℝ := if r ≤ lo then 1 else pwl1 lo hi a b r / r

lemma ambientIsotopic_radPwl1_around {lo hi cx : ℝ} (hlo0 : 0 < lo) (hlo_hi : lo < hi)
    {a b : ℝ → ℝ} (hac : Continuous a) (hbc : Continuous b)
    (ha1 : ∀ z, lo < a z) (ha2 : ∀ z, a z < hi)
    (hb1 : ∀ z, lo < b z) (hb2 : ∀ z, b z < hi) (S : Set R3) :
    AmbientIsotopic S ((fun p : R3 =>
      let dx := p 0 - cx; let dy := p 1; let r := Real.sqrt (dx ^ 2 + dy ^ 2)
      let sc := radScale lo hi (a (p 2)) (b (p 2)) r
      mkPt (cx + sc * dx) (sc * dy) (p 2)) '' S) := by
  have hsc_c : ∀ {α : Type} [TopologicalSpace α] {fa fb fr : α → ℝ},
      Continuous fa → Continuous fb → Continuous fr → (∀ t, lo < fa t) → (∀ t, fa t < hi) →
      Continuous (fun t => radScale lo hi (fa t) (fb t) (fr t)) := by
    intro α _ fa fb fr hfa hfb hfr hfa1 hfa2
    refine continuous_iff_continuousAt.mpr fun t₀ => ?_
    by_cases hlt : fr t₀ < lo
    · exact (continuousAt_const (y := (1 : ℝ))).congr (by filter_upwards [(isOpen_lt hfr continuous_const).mem_nhds hlt] with t ht; simp [radScale, ht.le])
    · push Not at hlt
      have hpwl : ContinuousAt (fun t => pwl1 lo hi (fa t) (fb t) (fr t)) t₀ :=
        (continuousAt_pwl1_of_interior (t₀ := t₀) (x₀ := fr t₀) hfa.continuousAt hfb.continuousAt (hfa1 t₀) (hfa2 t₀)).comp
          (f := fun t => (t, fr t)) (continuous_id.prodMk hfr).continuousAt
      have hd : ContinuousAt (fun t => pwl1 lo hi (fa t) (fb t) (fr t) / fr t) t₀ := hpwl.div hfr.continuousAt (by linarith)
      rcases eq_or_lt_of_le hlt with heq | hgt
      · rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
        filter_upwards [Metric.tendsto_nhds.mp hd.tendsto ε hε] with t ht
        have hv : pwl1 lo hi (fa t₀) (fb t₀) lo / lo = 1 := by rw [pwl1_le_lo le_rfl, div_self hlo0.ne']
        unfold radScale; simp only [← heq, le_rfl, ↓reduceIte]; split_ifs
        · simpa using hε
        · rwa [← heq, hv] at ht
      · exact hd.congr (by filter_upwards [(isOpen_lt continuous_const hfr).mem_nhds hgt] with t ht; simp [radScale, not_le.mpr ht])
  let bs : ℝ → ℝ → ℝ := fun s z => (1 - s) * a z + s * b z
  let mapRad : (ℝ → ℝ) → (ℝ → ℝ) → R3 → R3 := fun f1 f2 p =>
    let dx := p 0 - cx; let dy := p 1; let r := Real.sqrt (dx ^ 2 + dy ^ 2)
    let sc := radScale lo hi (f1 (p 2)) (f2 (p 2)) r
    mkPt (cx + sc * dx) (sc * dy) (p 2)
  have hinv_gen : ∀ (f1 f2 : ℝ → ℝ), (∀ z, lo < f1 z) → (∀ z, f1 z < hi) → (∀ z, lo < f2 z) → (∀ z, f2 z < hi) →
      ∀ p : R3, mapRad f2 f1 (mapRad f1 f2 p) = p := fun f1 f2 hf1a hf1b hf2a hf2b p => by
    set dx := p 0 - cx; set dy := p 1; set r := Real.sqrt (dx ^ 2 + dy ^ 2)
    by_cases hle : r ≤ lo
    · have hsc : radScale lo hi (f1 (p 2)) (f2 (p 2)) r = 1 := by simp [radScale, hle]
      have hr' : Real.sqrt ((cx + 1 * dx - cx) ^ 2 + (1 * dy) ^ 2) = r := by dsimp [r]; congr 1; ring
      have hsc' : radScale lo hi (f2 (p 2)) (f1 (p 2)) r = 1 := by simp [radScale, hle]
      have hmap : mapRad f1 f2 p = mkPt (cx + 1 * dx) (1 * dy) (p 2) := by
        dsimp only [mapRad]; change mkPt (cx + radScale lo hi (f1 (p 2)) (f2 (p 2)) r * dx) (radScale lo hi (f1 (p 2)) (f2 (p 2)) r * dy) (p 2) = _
        rw [hsc]
      rw [hmap]; ext i; fin_cases i
      · change cx + radScale lo hi (f2 (p 2)) (f1 (p 2)) (Real.sqrt ((cx + 1 * dx - cx) ^ 2 + (1 * dy) ^ 2)) * (cx + 1 * dx - cx) = p 0
        rw [hr', hsc']; dsimp [dx]; ring
      · change radScale lo hi (f2 (p 2)) (f1 (p 2)) (Real.sqrt ((cx + 1 * dx - cx) ^ 2 + (1 * dy) ^ 2)) * (1 * dy) = p 1
        rw [hr', hsc']; dsimp [dy]; ring
      · rfl
    · push Not at hle; have hrpos : 0 < r := hlo0.trans hle
      have hp_gt : lo < pwl1 lo hi (f1 (p 2)) (f2 (p 2)) r := pwl1_gt_lo_c (hf1a _) (hf1b _) (hf2a _) (hf2b _) hle
      set r1 := pwl1 lo hi (f1 (p 2)) (f2 (p 2)) r
      have hsc : radScale lo hi (f1 (p 2)) (f2 (p 2)) r = r1 / r := by simp [radScale, not_le.mpr hle, r1]
      have hr' : Real.sqrt ((cx + (r1 / r) * dx - cx) ^ 2 + ((r1 / r) * dy) ^ 2) = r1 := by
        have hsq : (cx + (r1 / r) * dx - cx) ^ 2 + ((r1 / r) * dy) ^ 2 = (r1 / r) ^ 2 * r ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; ring
        rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg (hlo0.trans hp_gt).le hrpos.le),
          Real.sqrt_sq hrpos.le, div_mul_cancel₀ _ hrpos.ne']
      have hsc' : radScale lo hi (f2 (p 2)) (f1 (p 2)) r1 = r / r1 := by
        unfold radScale; simp only [not_le.mpr hp_gt, ↓reduceIte]
        rw [pwl1_inv hlo_hi ⟨(hf1a _).le, (hf1b _).le⟩ ⟨(hf2a _).le, (hf2b _).le⟩
          ⟨fun h => by linarith [hf1a (p 2)], fun h => by linarith [hf2a (p 2)]⟩
          ⟨fun h => by linarith [hf1b (p 2)], fun h => by linarith [hf2b (p 2)]⟩]
      have hprod : (r / r1) * (r1 / r) = 1 := by field_simp [hrpos.ne', (hlo0.trans hp_gt).ne']
      have hmap : mapRad f1 f2 p = mkPt (cx + (r1 / r) * dx) ((r1 / r) * dy) (p 2) := by
        dsimp only [mapRad]; change mkPt (cx + radScale lo hi (f1 (p 2)) (f2 (p 2)) r * dx) (radScale lo hi (f1 (p 2)) (f2 (p 2)) r * dy) (p 2) = _
        rw [hsc]
      rw [hmap]; ext i; fin_cases i
      · change cx + radScale lo hi (f2 (p 2)) (f1 (p 2)) (Real.sqrt ((cx + (r1 / r) * dx - cx) ^ 2 + ((r1 / r) * dy) ^ 2)) * (cx + (r1 / r) * dx - cx) = p 0
        rw [hr', hsc', add_sub_cancel_left, ← mul_assoc, hprod, one_mul]; dsimp [dx]; ring
      · change radScale lo hi (f2 (p 2)) (f1 (p 2)) (Real.sqrt ((cx + (r1 / r) * dx - cx) ^ 2 + ((r1 / r) * dy) ^ 2)) * ((r1 / r) * dy) = p 1
        rw [hr', hsc', ← mul_assoc, hprod, one_mul]
      · rfl
  have hdxH : Continuous (fun q : ℝ × R3 => q.2 0 - cx) := ((continuous_proj3 0).comp continuous_snd).sub continuous_const
  have hdyH : Continuous (fun q : ℝ × R3 => q.2 1) := (continuous_proj3 1).comp continuous_snd
  have hrH : Continuous (fun q : ℝ × R3 => Real.sqrt ((q.2 0 - cx) ^ 2 + q.2 1 ^ 2)) := ((hdxH.pow 2).add (hdyH.pow 2)).sqrt
  have haH : Continuous (fun q : ℝ × R3 => a (q.2 2)) := hac.comp ((continuous_proj3 2).comp continuous_snd)
  have hbsH : Continuous (fun q : ℝ × R3 => bs q.1 (q.2 2)) :=
    ((continuous_const.sub continuous_fst).mul haH).add (continuous_fst.mul (hbc.comp ((continuous_proj3 2).comp continuous_snd)))
  have hscH := hsc_c haH hbsH hrH (fun q => ha1 (q.2 2)) (fun q => ha2 (q.2 2))
  have hG_c : ∀ s ∈ Set.Icc (0 : ℝ) 1, Continuous (mapRad (bs s) a) := fun s hs => by
    have hdx1 : Continuous (fun p : R3 => p 0 - cx) := (continuous_proj3 0).sub continuous_const
    have hr1 : Continuous (fun p : R3 => Real.sqrt ((p 0 - cx) ^ 2 + p 1 ^ 2)) := ((hdx1.pow 2).add ((continuous_proj3 1).pow 2)).sqrt
    have ha1c := hac.comp (continuous_proj3 2)
    have hbs1c : Continuous (fun p : R3 => bs s (p 2)) := (continuous_const.mul ha1c).add (continuous_const.mul (hbc.comp (continuous_proj3 2)))
    have hscG := hsc_c hbs1c ha1c hr1 (fun p => convex_gt_of_gt hs.1 hs.2 (ha1 _) (hb1 _)) (fun p => convex_lt_of_lt hs.1 hs.2 (ha2 _) (hb2 _))
    exact continuous_toLp3 (continuous_const.add (hscG.mul hdx1)) (hscG.mul (continuous_proj3 1)) (continuous_proj3 2)
  have h := ambientIsotopic_of_family (fun s => mapRad a (bs s)) (fun s => mapRad (bs s) a)
    (continuous_toLp3 (continuous_const.add (hscH.mul hdxH)) (hscH.mul hdyH) ((continuous_proj3 2).comp continuous_snd))
    hG_c
    (fun p => by
      have h1 : radScale lo hi (a (p 2)) (bs 0 (p 2)) (Real.sqrt ((p 0 - cx) ^ 2 + p 1 ^ 2)) = 1 := by
        unfold radScale bs; split_ifs with hle
        · rfl
        · simp only [sub_zero, one_mul, zero_mul, add_zero, pwl1_self]; exact div_self (by linarith)
      ext i; fin_cases i <;> simp [mapRad, h1])
    (fun s hs => hinv_gen a (bs s) ha1 ha2 (fun z => convex_gt_of_gt hs.1 hs.2 (ha1 z) (hb1 z)) (fun z => convex_lt_of_lt hs.1 hs.2 (ha2 z) (hb2 z)))
    (fun s hs => hinv_gen (bs s) a (fun z => convex_gt_of_gt hs.1 hs.2 (ha1 z) (hb1 z)) (fun z => convex_lt_of_lt hs.1 hs.2 (ha2 z) (hb2 z)) ha1 ha2) S
  have hEq : mapRad a (bs 1) = fun p : R3 =>
      let dx := p 0 - cx; let dy := p 1; let r := Real.sqrt (dx ^ 2 + dy ^ 2)
      let sc := radScale lo hi (a (p 2)) (b (p 2)) r
      mkPt (cx + sc * dx) (sc * dy) (p 2) := by ext p i; fin_cases i <;> simp [mapRad, bs]
  rw [hEq] at h; exact h

lemma ambientIsotopic_pwl1Y_interior {lo hi : ℝ} (hlo_hi : lo < hi)
    {a b : ℝ → ℝ → ℝ} (hac : Continuous (Function.uncurry a)) (hbc : Continuous (Function.uncurry b))
    (ha1 : ∀ x z, lo < a x z) (ha2 : ∀ x z, a x z < hi)
    (hb1 : ∀ x z, lo < b x z) (hb2 : ∀ x z, b x z < hi) (S : Set R3) :
    AmbientIsotopic S ((fun p : R3 => mkPt (p 0) (pwl1 lo hi (a (p 0) (p 2)) (b (p 0) (p 2)) (p 1)) (p 2)) '' S) := by
  let bs : ℝ → ℝ → ℝ → ℝ := fun s x z => (1 - s) * a x z + s * b x z
  have haH : Continuous (fun q : ℝ × R3 => a (q.2 0) (q.2 2)) :=
    hac.comp (((continuous_proj3 0).comp continuous_snd).prodMk ((continuous_proj3 2).comp continuous_snd))
  have hbsH : Continuous (fun q : ℝ × R3 => bs q.1 (q.2 0) (q.2 2)) :=
    ((continuous_const.sub continuous_fst).mul haH).add
      (continuous_fst.mul (hbc.comp (((continuous_proj3 0).comp continuous_snd).prodMk ((continuous_proj3 2).comp continuous_snd))))
  have hyH : Continuous (fun q : ℝ × R3 => pwl1 lo hi (a (q.2 0) (q.2 2)) (bs q.1 (q.2 0) (q.2 2)) (q.2 1)) :=
    continuous_iff_continuousAt.mpr fun q => (continuousAt_pwl1_of_interior haH.continuousAt hbsH.continuousAt (ha1 _ _) (ha2 _ _)).comp
      (f := fun q : ℝ × R3 => (q, q.2 1)) (continuous_id.prodMk ((continuous_proj3 1).comp continuous_snd)).continuousAt
  have h := ambientIsotopic_of_family
    (fun s p => mkPt (p 0) (pwl1 lo hi (a (p 0) (p 2)) (bs s (p 0) (p 2)) (p 1)) (p 2))
    (fun s p => mkPt (p 0) (pwl1 lo hi (bs s (p 0) (p 2)) (a (p 0) (p 2)) (p 1)) (p 2))
    (continuous_toLp3 ((continuous_proj3 0).comp continuous_snd) hyH ((continuous_proj3 2).comp continuous_snd))
    (fun s hs => by
      have ha1c := hac.comp ((continuous_proj3 0).prodMk (continuous_proj3 2))
      have hbs1c : Continuous (fun p : R3 => bs s (p 0) (p 2)) :=
        (continuous_const.mul ha1c).add (continuous_const.mul (hbc.comp ((continuous_proj3 0).prodMk (continuous_proj3 2))))
      exact continuous_toLp3 (continuous_proj3 0)
        (continuous_iff_continuousAt.mpr fun p => (continuousAt_pwl1_of_interior hbs1c.continuousAt ha1c.continuousAt
          (convex_gt_of_gt hs.1 hs.2 (ha1 _ _) (hb1 _ _)) (convex_lt_of_lt hs.1 hs.2 (ha2 _ _) (hb2 _ _))).comp
          (f := fun p : R3 => (p, p 1)) (continuous_id.prodMk (continuous_proj3 1)).continuousAt)
        (continuous_proj3 2))
    (fun p => by ext i; fin_cases i <;> simp [bs, pwl1_self])
    (fun s hs p => by
      have h1 := convex_gt_of_gt hs.1 hs.2 (ha1 (p 0) (p 2)) (hb1 (p 0) (p 2))
      have h2 := convex_lt_of_lt hs.1 hs.2 (ha2 (p 0) (p 2)) (hb2 (p 0) (p 2))
      ext i; fin_cases i <;> simp
      exact pwl1_inv hlo_hi ⟨(ha1 _ _).le, (ha2 _ _).le⟩ ⟨h1.le, h2.le⟩
        ⟨fun h => by linarith [ha1 (p 0) (p 2)], fun h => by linarith⟩ ⟨fun h => by linarith [ha2 (p 0) (p 2)], fun h => by linarith⟩)
    (fun s hs p => by
      have h1 := convex_gt_of_gt hs.1 hs.2 (ha1 (p 0) (p 2)) (hb1 (p 0) (p 2))
      have h2 := convex_lt_of_lt hs.1 hs.2 (ha2 (p 0) (p 2)) (hb2 (p 0) (p 2))
      ext i; fin_cases i <;> simp
      exact pwl1_inv hlo_hi ⟨h1.le, h2.le⟩ ⟨(ha1 _ _).le, (ha2 _ _).le⟩
        ⟨fun h => by linarith, fun h => by linarith [ha1 (p 0) (p 2)]⟩ ⟨fun h => by linarith, fun h => by linarith [ha2 (p 0) (p 2)]⟩) S
  have hEq : (fun p : R3 => mkPt (p 0) (pwl1 lo hi (a (p 0) (p 2)) (bs 1 (p 0) (p 2)) (p 1)) (p 2)) =
      fun p => mkPt (p 0) (pwl1 lo hi (a (p 0) (p 2)) (b (p 0) (p 2)) (p 1)) (p 2) := by ext p i; fin_cases i <;> simp [bs]
  rw [hEq] at h; exact h

lemma ambientIsotopic_pwl2X_interior {lo hi : ℝ} {a1 a2 b1 b2 : ℝ → ℝ → ℝ}
    (ha1c : Continuous (Function.uncurry a1)) (ha2c : Continuous (Function.uncurry a2))
    (hb1c : Continuous (Function.uncurry b1)) (hb2c : Continuous (Function.uncurry b2))
    (ha1 : ∀ y z, lo < a1 y z) (ha12 : ∀ y z, a1 y z < a2 y z) (ha2 : ∀ y z, a2 y z < hi)
    (hb1 : ∀ y z, lo < b1 y z) (hb12 : ∀ y z, b1 y z < b2 y z) (hb2 : ∀ y z, b2 y z < hi) (S : Set R3) :
    AmbientIsotopic S ((fun p : R3 =>
      mkPt (pwl2 lo hi (a1 (p 1) (p 2)) (a2 (p 1) (p 2)) (b1 (p 1) (p 2)) (b2 (p 1) (p 2)) (p 0)) (p 1) (p 2)) '' S) := by
  let b1s : ℝ → ℝ → ℝ → ℝ := fun s y z => (1 - s) * a1 y z + s * b1 y z
  let b2s : ℝ → ℝ → ℝ → ℝ := fun s y z => (1 - s) * a2 y z + s * b2 y z
  have hyzH : Continuous (fun q : ℝ × R3 => (q.2 1, q.2 2)) :=
    ((continuous_proj3 1).comp continuous_snd).prodMk ((continuous_proj3 2).comp continuous_snd)
  have hb1H : Continuous (fun q : ℝ × R3 => b1s q.1 (q.2 1) (q.2 2)) :=
    ((continuous_const.sub continuous_fst).mul (ha1c.comp hyzH)).add (continuous_fst.mul (hb1c.comp hyzH))
  have hb2H : Continuous (fun q : ℝ × R3 => b2s q.1 (q.2 1) (q.2 2)) :=
    ((continuous_const.sub continuous_fst).mul (ha2c.comp hyzH)).add (continuous_fst.mul (hb2c.comp hyzH))
  have hxH := (continuous_pwl2 (ha1c.comp hyzH) (ha2c.comp hyzH) hb1H hb2H (fun _ => ha1 _ _) (fun _ => ha12 _ _) (fun _ => ha2 _ _)).comp
    (continuous_id.prodMk ((continuous_proj3 0).comp continuous_snd))
  have hord : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y z, lo < b1s s y z ∧ b1s s y z < b2s s y z ∧ b2s s y z < hi := fun s hs y z =>
    ⟨convex_gt_of_gt hs.1 hs.2 (ha1 y z) (hb1 y z),
     by have := convex_gt_of_gt hs.1 hs.2 (sub_pos.mpr (ha12 y z)) (sub_pos.mpr (hb12 y z)); dsimp [b1s, b2s]; linarith,
     convex_lt_of_lt hs.1 hs.2 (ha2 y z) (hb2 y z)⟩
  have h := ambientIsotopic_of_family
    (fun s p => mkPt (pwl2 lo hi (a1 (p 1) (p 2)) (a2 (p 1) (p 2)) (b1s s (p 1) (p 2)) (b2s s (p 1) (p 2)) (p 0)) (p 1) (p 2))
    (fun s p => mkPt (pwl2 lo hi (b1s s (p 1) (p 2)) (b2s s (p 1) (p 2)) (a1 (p 1) (p 2)) (a2 (p 1) (p 2)) (p 0)) (p 1) (p 2))
    (continuous_toLp3 hxH ((continuous_proj3 1).comp continuous_snd) ((continuous_proj3 2).comp continuous_snd))
    (fun s hs => by
      have hyz : Continuous (fun p : R3 => (p 1, p 2)) := (continuous_proj3 1).prodMk (continuous_proj3 2)
      have hb1p : Continuous (fun p : R3 => b1s s (p 1) (p 2)) := (continuous_const.mul (ha1c.comp hyz)).add (continuous_const.mul (hb1c.comp hyz))
      have hb2p : Continuous (fun p : R3 => b2s s (p 1) (p 2)) := (continuous_const.mul (ha2c.comp hyz)).add (continuous_const.mul (hb2c.comp hyz))
      exact continuous_toLp3 ((continuous_pwl2 hb1p hb2p (ha1c.comp hyz) (ha2c.comp hyz)
        (fun p => (hord s hs (p 1) (p 2)).1) (fun p => (hord s hs (p 1) (p 2)).2.1) (fun p => (hord s hs (p 1) (p 2)).2.2)).comp
        (continuous_id.prodMk (continuous_proj3 0))) (continuous_proj3 1) (continuous_proj3 2))
    (fun p => by ext i; fin_cases i <;> simp [b1s, b2s, pwl2_self (ha1 _ _) (ha12 _ _) (ha2 _ _)])
    (fun s hs p => by
      obtain ⟨h1, h12, h2⟩ := hord s hs (p 1) (p 2)
      ext i; fin_cases i <;> simp; exact pwl2_inv (ha1 _ _) (ha12 _ _) (ha2 _ _) h1 h12 h2)
    (fun s hs p => by
      obtain ⟨h1, h12, h2⟩ := hord s hs (p 1) (p 2)
      ext i; fin_cases i <;> simp; exact pwl2_inv h1 h12 h2 (ha1 _ _) (ha12 _ _) (ha2 _ _)) S
  have hEq : (fun p : R3 => mkPt (pwl2 lo hi (a1 (p 1) (p 2)) (a2 (p 1) (p 2)) (b1s 1 (p 1) (p 2)) (b2s 1 (p 1) (p 2)) (p 0)) (p 1) (p 2)) =
      fun p => mkPt (pwl2 lo hi (a1 (p 1) (p 2)) (a2 (p 1) (p 2)) (b1 (p 1) (p 2)) (b2 (p 1) (p 2)) (p 0)) (p 1) (p 2) := by
    ext p i; fin_cases i <;> simp [b1s, b2s]
  rw [hEq] at h; exact h

lemma capX_false_sub_cCenter_lt : |capX false - cCenter| < (1 : ℝ) / 5 := by
  have hx : unwoundX false 0 = capX false := by
    unfold unwoundX capX; rw [(strand_zero_bdy false).2.1, zero_mul, Real.cos_zero, Real.sin_zero]; ring
  have hy : unwoundY false 0 = 0 := by
    unfold unwoundY; rw [(strand_zero_bdy false).2.1, (strand_zero_bdy false).1, zero_mul, Real.sin_zero, Real.cos_zero]; ring
  have hb := (unwound_bounds 0).1; rw [hx, hy, zero_pow two_ne_zero, add_zero] at hb
  exact (sq_lt_sq.mp (by linarith : (capX false - cCenter) ^ 2 < ((1 : ℝ) / 5) ^ 2)).trans_eq (abs_of_pos (by norm_num))

lemma body_step4b_rad_align (n : ℕ) (hn : 1 ≤ n) :
    AmbientIsotopic (bodyStep4aSet n ∪ capsPre n) (bodyStep4Set n ∪ capsPre n) := by
  have hZpos : 0 < paramZ n := by linarith [paramZ_gt_twenty hn]
  have hcc : (14 : ℝ) / 5 < cCenter := cCenter_gt_28
  have hcap_bd : |capX false - cCenter| < (1 : ℝ) / 5 := capX_false_sub_cCenter_lt
  let aOfZ : ℝ → ℝ := fun z => paramU n / paramZ n * min (paramZ n) (max 0 z)
  let rFrom : ℝ → ℝ := fun z => outerRad (aOfZ z)
  have hrf_c : Continuous rFrom := continuous_outerRad.comp (continuous_const.mul (continuous_const.min (continuous_const.max continuous_id)))
  have hrf1 : ∀ z, (1 : ℝ) < rFrom z := fun z => by linarith [(outerRad_bounds (aOfZ z)).1]
  have hrf2 : ∀ z, rFrom z < (11 : ℝ) / 4 := fun z => by linarith [(outerRad_bounds (aOfZ z)).2]
  have hrt1 : ∀ _ : ℝ, (1 : ℝ) < cR0 := fun _ => by linarith [cR0_bounds.1]
  have hrt2 : ∀ _ : ℝ, cR0 < (11 : ℝ) / 4 := fun _ => by linarith [cR0_bounds.2]
  let Fcx : ℝ → R3 → R3 := fun cx p =>
    let dx := p 0 - cx; let dy := p 1; let sc := radScale 1 ((11 : ℝ) / 4) (rFrom (p 2)) cR0 (Real.sqrt (dx ^ 2 + dy ^ 2))
    mkPt (cx + sc * dx) (sc * dy) (p 2)
  have hfix1 : ∀ cx p, radScale 1 ((11 : ℝ) / 4) (rFrom (p 2)) cR0 (Real.sqrt ((p 0 - cx) ^ 2 + p 1 ^ 2)) = 1 → Fcx cx p = p :=
    fun cx p h1 => by ext i; fin_cases i <;> simp [Fcx, h1]
  have hgehi : ∀ z r, (11 : ℝ) / 4 ≤ r → radScale 1 ((11 : ℝ) / 4) (rFrom z) cR0 r = 1 := fun z r hr => by
    unfold radScale; simp only [show ¬ r ≤ 1 by linarith, ↓reduceIte]
    rw [pwl1_of_hi_le (by norm_num) (hrf2 z).le (fun h => by linarith [hrf2 z]) hr, div_self (by linarith)]
  have hfix_caps : ∀ p ∈ capsPre n, Fcx cCenter p = p ∧ Fcx (-cCenter) p = p := fun p hp => by
    have hreq : rFrom (p 2) = cR0 := by
      rcases capsPre_z_out n p hp with hle | hge
      · have : aOfZ (p 2) = 0 := by dsimp [aOfZ]; rw [max_eq_left hle, min_eq_right hZpos.le, mul_zero]
        dsimp [rFrom]; rw [this]; exact (outer_at_zero_and_paramU n).2.2.1
      · have : aOfZ (p 2) = paramU n := by dsimp [aOfZ]; rw [max_eq_right (hZpos.le.trans hge), min_eq_left hge, div_mul_cancel₀ _ hZpos.ne']
        dsimp [rFrom]; rw [this]; exact (outer_at_zero_and_paramU n).2.2.2
    have hsc1 : ∀ r, radScale 1 ((11 : ℝ) / 4) (rFrom (p 2)) cR0 r = 1 := fun r => by
      unfold radScale; split_ifs with hle <;> [rfl; (rw [hreq, pwl1_self, div_self (by linarith)])]
    exact ⟨hfix1 cCenter p (hsc1 _), hfix1 (-cCenter) p (hsc1 _)⟩
  have h1 := ambientIsotopic_radPwl1_around (cx := cCenter) zero_lt_one (by norm_num) hrf_c continuous_const hrf1 hrf2 hrt1 hrt2 (bodyStep4aSet n ∪ capsPre n)
  have h2 := ambientIsotopic_radPwl1_around (cx := -cCenter) zero_lt_one (by norm_num) hrf_c continuous_const hrf1 hrf2 hrt1 hrt2 (Fcx cCenter '' (bodyStep4aSet n ∪ capsPre n))
  have himg : Fcx (-cCenter) '' (Fcx cCenter '' (bodyStep4aSet n ∪ capsPre n)) = bodyStep4Set n ∪ capsPre n := by
    rw [← Set.image_comp]; unfold bodyStep4aSet bodyStep4Set; simp only [Set.image_union]
    have hcaps : (Fcx (-cCenter) ∘ Fcx cCenter) '' capsPre n = capsPre n := by
      ext q; exact ⟨by rintro ⟨p, hp, rfl⟩; simp [(hfix_caps p hp).1, (hfix_caps p hp).2, hp], fun hq => ⟨q, hq, by simp [(hfix_caps q hq).1, (hfix_caps q hq).2]⟩⟩
    have hnear_far : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) → ∀ z,
        Fcx (-cCenter) (Fcx cCenter (mkPt (sgn * capX false) 0 z)) = mkPt (sgn * capX false) 0 z := fun sgn hsgn z => by
      have hr_same : Real.sqrt ((sgn * capX false - sgn * cCenter) ^ 2 + 0 ^ 2) ≤ 1 := by
        rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, ← mul_sub, abs_mul]; rcases hsgn with rfl | rfl <;> simp <;> linarith
      have hr_opp : (11 : ℝ) / 4 ≤ Real.sqrt ((sgn * capX false - (-sgn) * cCenter) ^ 2 + 0 ^ 2) := by
        rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
        rcases hsgn with rfl | rfl
        · rw [abs_of_pos (by linarith [(abs_lt.mp hcap_bd).1])]; linarith [(abs_lt.mp hcap_bd).1]
        · rw [abs_of_neg (by linarith [(abs_lt.mp hcap_bd).1])]; linarith [(abs_lt.mp hcap_bd).1]
      rcases hsgn with rfl | rfl
      · simp only [one_mul, neg_mul] at hr_same hr_opp ⊢
        rw [hfix1 cCenter _ (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, radScale, hr_same, ↓reduceIte])]
        exact hfix1 (-cCenter) _ (by simpa [mkPt] using hgehi _ _ hr_opp)
      · simp only [neg_one_mul, neg_neg, one_mul] at hr_same hr_opp ⊢
        rw [hfix1 cCenter _ (by simpa [mkPt] using hgehi _ _ hr_opp)]
        exact hfix1 (-cCenter) _ (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, radScale, hr_same, ↓reduceIte])
    have hout_map : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) → ∀ z ∈ Set.Icc 0 (paramZ n),
        let a := paramU n / paramZ n * z
        Fcx (-cCenter) (Fcx cCenter (mkPt (sgn * (cCenter + outerRad a * Real.cos a)) (sgn * (-(outerRad a * Real.sin a))) z)) =
          mkPt (sgn * (cCenter + cR0 * Real.cos a)) (sgn * (-(cR0 * Real.sin a))) z := fun sgn hsgn z hz => by
      dsimp only; set a := paramU n / paramZ n * z
      have ha_eq : aOfZ z = a := by dsimp [aOfZ, a]; rw [max_eq_right hz.1, min_eq_right hz.2]
      have hrp_pos : 0 < outerRad a := by linarith [(outerRad_bounds a).1]
      have hsc_hit : radScale 1 ((11 : ℝ) / 4) (rFrom z) cR0 (outerRad a) = cR0 / outerRad a := by
        unfold radScale; simp only [show ¬ outerRad a ≤ 1 by linarith [(outerRad_bounds a).1], ↓reduceIte]
        dsimp [rFrom]; rw [ha_eq, pwl1_at_a (by linarith [(outerRad_bounds a).1]) (fun h => by linarith [(outerRad_bounds a).1])]
      have hhit : ∀ r0 : ℝ, r0 = outerRad a →
          Fcx (sgn * cCenter) (mkPt (sgn * (cCenter + r0 * Real.cos a)) (sgn * (-(r0 * Real.sin a))) z) =
            mkPt (sgn * (cCenter + cR0 * Real.cos a)) (sgn * (-(cR0 * Real.sin a))) z := fun r0 hr0 => by
        subst hr0
        have hrad : Real.sqrt ((sgn * (cCenter + outerRad a * Real.cos a) - sgn * cCenter) ^ 2 + (sgn * (-(outerRad a * Real.sin a))) ^ 2) = outerRad a := by
          have hsq : (sgn * (cCenter + outerRad a * Real.cos a) - sgn * cCenter) ^ 2 + (sgn * (-(outerRad a * Real.sin a))) ^ 2 = outerRad a ^ 2 := by
            rcases hsgn with rfl | rfl <;> linear_combination outerRad a ^ 2 * Real.cos_sq_add_sin_sq a
          rw [hsq, Real.sqrt_sq hrp_pos.le]
        ext i; fin_cases i
        · change sgn * cCenter + radScale 1 ((11 : ℝ) / 4) (rFrom z) cR0
              (Real.sqrt ((sgn * (cCenter + outerRad a * Real.cos a) - sgn * cCenter) ^ 2 + (sgn * (-(outerRad a * Real.sin a))) ^ 2)) *
              (sgn * (cCenter + outerRad a * Real.cos a) - sgn * cCenter) = sgn * (cCenter + cR0 * Real.cos a)
          rw [hrad, hsc_hit]; field_simp [hrp_pos.ne']; ring
        · change radScale 1 ((11 : ℝ) / 4) (rFrom z) cR0
              (Real.sqrt ((sgn * (cCenter + outerRad a * Real.cos a) - sgn * cCenter) ^ 2 + (sgn * (-(outerRad a * Real.sin a))) ^ 2)) *
              (sgn * (-(outerRad a * Real.sin a))) = sgn * (-(cR0 * Real.sin a))
          rw [hrad, hsc_hit]; field_simp [hrp_pos.ne']
        · rfl
      have hfar : ∀ R : ℝ, (1 : ℝ) < R → R < (11 : ℝ) / 4 →
          (11 : ℝ) / 4 ≤ Real.sqrt ((sgn * (cCenter + R * Real.cos a) - (-sgn) * cCenter) ^ 2 + (sgn * (-(R * Real.sin a))) ^ 2) := fun R hR1 hR2 => by
        have hpos : (11 : ℝ) / 4 ≤ 2 * cCenter + R * Real.cos a := by
          have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos a) (by linarith : 0 ≤ R); linarith
        refine (Real.sqrt_sq (by norm_num)).symm.trans_le (Real.sqrt_le_sqrt ?_)
        rcases hsgn with rfl | rfl <;> nlinarith [sq_nonneg (R * Real.sin a)]
      rcases hsgn with rfl | rfl
      · have hA := hhit (outerRad a) rfl; simp only [one_mul] at hA
        have hB := hfar cR0 (by linarith [cR0_bounds.1]) (by linarith [cR0_bounds.2]); simp only [one_mul, neg_mul] at hB
        simp only [one_mul]; rw [hA]; exact hfix1 (-cCenter) _ (hgehi _ _ hB)
      · have hA := hfar (outerRad a) (by linarith [(outerRad_bounds a).1]) (by linarith [(outerRad_bounds a).2])
        simp only [neg_one_mul, neg_neg, one_mul] at hA
        have hB := hhit (outerRad a) rfl; simp only [neg_one_mul, neg_neg] at hB
        simp only [neg_one_mul, neg_neg]; rw [hfix1 cCenter _ (hgehi _ _ hA)]; exact hB
    have hi : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
        (Fcx (-cCenter) ∘ Fcx cCenter) '' {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = mkPt (sgn * capX false) 0 z} =
          {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = mkPt (sgn * capX false) 0 z} := fun sgn hsgn => by
      ext q; exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, hnear_far sgn hsgn z⟩,
        by rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, hnear_far sgn hsgn z⟩⟩
    have ho : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
        (Fcx (-cCenter) ∘ Fcx cCenter) '' {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z;
            q = mkPt (sgn * (cCenter + outerRad a * Real.cos a)) (sgn * (-(outerRad a * Real.sin a))) z} =
          {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z;
            q = mkPt (sgn * (cCenter + cR0 * Real.cos a)) (sgn * (-(cR0 * Real.sin a))) z} := fun sgn hsgn => by
      ext q; exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, hout_map sgn hsgn z hz⟩,
        by rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, hout_map sgn hsgn z hz⟩⟩
    have hiP := hi 1 (Or.inl rfl); have hiM := hi (-1) (Or.inr rfl)
    have hoP := ho 1 (Or.inl rfl); have hoM := ho (-1) (Or.inr rfl)
    simp only [one_mul, neg_one_mul, neg_neg] at hiP hiM hoP hoM
    rw [hcaps, hiP, hiM, hoP, hoM]
  exact ambientIsotopic_trans h1 (himg ▸ h2)

end TightKnotC22b
