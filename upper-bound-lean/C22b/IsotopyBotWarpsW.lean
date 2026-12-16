module

public import C22b.IsotopyBotWarps
import C22b.IsotopyCapTopGraph


@[expose] public section

open Real

namespace TightKnotC22b

private lemma wing_cvx_Ioo {s lo hi x y : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hx : lo < x ∧ x < hi) (hy : lo < y ∧ y < hi) :
    lo < (1 - s) * x + s * y ∧ (1 - s) * x + s * y < hi := by
  rcases eq_or_lt_of_le hs0 with rfl | hp
  · simpa using hx
  · exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_pos.mpr hx.1).le, mul_pos hp (sub_pos.mpr hy.1)],
           by nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_pos.mpr hx.2).le, mul_pos hp (sub_pos.mpr hy.2)]⟩

abbrev inBotWing (t : ℝ) : Prop :=
  t ∈ Set.Ioo (-2 : ℝ) (-(1 : ℝ) / 12) ∨ t ∈ Set.Ioo ((1 : ℝ) / 12) 2

lemma isOpen_inBotWing : IsOpen {t : ℝ | inBotWing t} := isOpen_Ioo.union isOpen_Ioo

lemma botWedge_warpW_pos {w1 w2 zRef : ℝ → ℝ}
    (hw1c : Continuous w1) (hw2c : Continuous w2) (hzRc : Continuous zRef)
    (heq_bdy : w1 (-2) = w2 (-2) ∧ w1 (-(1 : ℝ) / 12) = w2 (-(1 : ℝ) / 12) ∧
      w1 ((1 : ℝ) / 12) = w2 ((1 : ℝ) / 12) ∧ w1 2 = w2 2)
    (hw1_in : ∀ t, inBotWing t → (1 : ℝ) / 10 < w1 t ∧ w1 t < 200)
    (hw2_in : ∀ t, inBotWing t → (1 : ℝ) / 10 < w2 t ∧ w2 t < 200)
    (hzR_pos : ∀ t, inBotWing t → 0 < zRef t) (S : Set R3) :
    let F : R3 → R3 := fun p =>
      let act := p 1 < -(1 : ℝ) / 20 ∧ inBotWing (tBot p) ∧ 0 < p 2
      let a := if act then w1 (tBot p) else (1 : ℝ) / 10
      let u := if act then clamp01 (p 2 / zRef (tBot p)) else 0
      let b := a + u * (if act then w2 (tBot p) - w1 (tBot p) else 0)
      let w' := pwl1 ((1 : ℝ) / 10) 200 a b (-p 1)
      if p 1 < -(1 : ℝ) / 20 then WithLp.toLp 2 ![(w' / (-p 1)) * p 0, -w', p 2] else p
    AmbientIsotopic S (F '' S) := by
  intro F
  let act : R3 → Prop := fun p => p 1 < -(1 : ℝ) / 20 ∧ inBotWing (tBot p) ∧ 0 < p 2
  let a : R3 → ℝ := fun p => if act p then w1 (tBot p) else (1 : ℝ) / 10
  let u : R3 → ℝ := fun p => if act p then clamp01 (p 2 / zRef (tBot p)) else 0
  let b : R3 → ℝ := fun p => a p + u p * (if act p then w2 (tBot p) - w1 (tBot p) else 0)
  let bs : ℝ → R3 → ℝ := fun s p => (1 - s) * a p + s * b p
  let wMap : ℝ → R3 → ℝ := fun s p => pwl1 ((1 : ℝ) / 10) 200 (a p) (bs s p) (-p 1)
  let wInv : ℝ → R3 → ℝ := fun s p => pwl1 ((1 : ℝ) / 10) 200 (bs s p) (a p) (-p 1)
  let H : ℝ → R3 → R3 := fun s p => if p 1 < -(1 : ℝ) / 20 then mkPt ((wMap s p / (-p 1)) * p 0) (-wMap s p) (p 2) else p
  let G : ℝ → R3 → R3 := fun s p => if p 1 < -(1 : ℝ) / 20 then mkPt ((wInv s p / (-p 1)) * p 0) (-wInv s p) (p 2) else p
  have hab_in : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ p, act p →
      ((1 : ℝ) / 10 < a p ∧ a p < 200) ∧ ((1 : ℝ) / 10 < bs s p ∧ bs s p < 200) := fun s hs p hp => by
    have h1 := hw1_in (tBot p) hp.2.1; have h2 := hw2_in (tBot p) hp.2.1; have hu := clamp01_bounds (p 2 / zRef (tBot p))
    have ha : (1 : ℝ) / 10 < a p ∧ a p < 200 := by dsimp [a]; simp only [hp, ↓reduceIte]; exact h1
    have hbeq : b p = (1 - clamp01 (p 2 / zRef (tBot p))) * w1 (tBot p) + clamp01 (p 2 / zRef (tBot p)) * w2 (tBot p) := by
      dsimp [b, a, u]; simp only [hp, ↓reduceIte]; ring
    exact ⟨ha, wing_cvx_Ioo hs.1 hs.2 ha (hbeq ▸ wing_cvx_Ioo hu.1 hu.2 h1 h2)⟩
  have ha_le : ∀ p, a p ≤ 200 := fun p => by
    by_cases hp : act p
    · exact (hab_in 0 ⟨le_rfl, zero_le_one⟩ p hp).1.2.le
    · dsimp [a]; simp [hp]; norm_num
  have hbs_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ p, bs s p ≤ 200 := fun s hs p => by
    by_cases hp : act p
    · exact (hab_in s hs p hp).2.2.le
    · dsimp [bs, a, b, u]; simp [hp]; linarith
  have hdiff_le : ∀ p : R3, |b p - a p| ≤ if act p then clamp01 (p 2 / zRef (tBot p)) * |w2 (tBot p) - w1 (tBot p)| else 0 := fun p => by
    dsimp [b, a, u]; split_ifs with h
    · rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (clamp01_bounds _).1]
    · simp
  have hdiff_tendsto : ∀ p₀ : R3, p₀ 1 < -(1 : ℝ) / 20 → ¬ act p₀ →
      Filter.Tendsto (fun p => |b p - a p|) (nhds p₀) (nhds 0) := fun p₀ hy20 hnot => by
    have htC := continuousAt_tBot hy20
    by_cases hw : inBotWing (tBot p₀)
    · have hz0 : p₀ 2 ≤ 0 := by dsimp [act] at hnot; push Not at hnot; exact hnot hy20 hw
      have hzR := hzR_pos (tBot p₀) hw
      have hc : ContinuousAt (fun p : R3 => clamp01 (p 2 / zRef (tBot p)) * |w2 (tBot p) - w1 (tBot p)|) p₀ :=
        (continuous_clamp01.continuousAt.comp ((continuous_proj3 2).continuousAt.div (hzRc.continuousAt.comp htC) hzR.ne')).mul
          (((hw2c.continuousAt.comp htC).sub (hw1c.continuousAt.comp htC)).abs)
      refine squeeze_zero_norm' (a := fun p => clamp01 (p 2 / zRef (tBot p)) * |w2 (tBot p) - w1 (tBot p)|) ?_
        (by simpa only [clamp01_le_zero (div_nonpos_of_nonpos_of_nonneg hz0 hzR.le), zero_mul] using hc.tendsto)
      filter_upwards [Filter.inter_mem ((isOpen_lt (continuous_proj3 1) continuous_const).mem_nhds hy20)
        (htC.eventually (isOpen_inBotWing.mem_nhds hw))] with p hp
      rw [Real.norm_eq_abs, abs_abs]; by_cases hp2 : 0 < p 2
      · simpa [show act p from ⟨hp.1, hp.2, hp2⟩] using hdiff_le p
      · have h0 : |b p - a p| = 0 := le_antisymm (by simpa [show ¬ act p from fun h => hp2 h.2.2] using hdiff_le p) (abs_nonneg _)
        rw [h0]; exact mul_nonneg (clamp01_bounds _).1 (abs_nonneg _)
    · by_cases hfar : tBot p₀ < -2 ∨ (-(1 : ℝ) / 12 < tBot p₀ ∧ tBot p₀ < (1 : ℝ) / 12) ∨ 2 < tBot p₀
      · have hopen_far : IsOpen {t : ℝ | t < -2 ∨ (-(1 : ℝ) / 12 < t ∧ t < (1 : ℝ) / 12) ∨ 2 < t} :=
          (isOpen_lt continuous_id continuous_const).union
            (((isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_id continuous_const)).union (isOpen_lt continuous_const continuous_id))
        refine tendsto_const_nhds.congr' (Filter.EventuallyEq.symm ?_)
        filter_upwards [htC.eventually (hopen_far.mem_nhds hfar)] with p hp
        have hn : ¬ act p := fun h => by rcases h.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hp with hp | ⟨hp1, hp2⟩ | hp <;> linarith
        exact le_antisymm (by simpa [hn] using hdiff_le p) (abs_nonneg _)
      · have hpt : tBot p₀ = -2 ∨ tBot p₀ = -(1 : ℝ) / 12 ∨ tBot p₀ = (1 : ℝ) / 12 ∨ tBot p₀ = 2 := by
          push Not at hfar; dsimp [inBotWing] at hw; simp only [Set.mem_Ioo, not_or, not_and_or, not_lt] at hw
          by_cases h1 : tBot p₀ = -2; · exact Or.inl h1
          by_cases h2 : tBot p₀ = -(1 : ℝ) / 12; · exact Or.inr (Or.inl h2)
          by_cases h3 : tBot p₀ = (1 : ℝ) / 12; · exact Or.inr (Or.inr (Or.inl h3))
          by_cases h4 : tBot p₀ = 2; · exact Or.inr (Or.inr (Or.inr h4))
          exfalso; rcases hw.1 with hlt1 | hge1
          · exact h1 (le_antisymm hlt1 hfar.1)
          · have hge3 := hfar.2.1 (lt_of_le_of_ne hge1 (Ne.symm h2))
            rcases hw.2 with hlt2 | hge2 <;> [exact h3 (le_antisymm hlt2 hge3); exact h4 (le_antisymm hfar.2.2 hge2)]
        have hv0 : |w2 (tBot p₀) - w1 (tBot p₀)| = 0 := by
          rcases hpt with h | h | h | h
          · rw [h, heq_bdy.1, sub_self, abs_zero]
          · rw [h, heq_bdy.2.1, sub_self, abs_zero]
          · rw [h, heq_bdy.2.2.1, sub_self, abs_zero]
          · rw [h, heq_bdy.2.2.2, sub_self, abs_zero]
        have htend : Filter.Tendsto (fun p => |w2 (tBot p) - w1 (tBot p)|) (nhds p₀) (nhds 0) := by
          have h0 := (((hw2c.continuousAt.comp htC).sub (hw1c.continuousAt.comp htC)).abs).tendsto
          simpa [Function.comp, hv0] using h0
        refine squeeze_zero_norm' (a := fun p => |w2 (tBot p) - w1 (tBot p)|) ?_ htend
        filter_upwards with p; rw [Real.norm_eq_abs, abs_abs]; refine (hdiff_le p).trans ?_
        split_ifs
        · exact mul_le_of_le_one_left (abs_nonneg _) (clamp01_bounds _).2
        · exact abs_nonneg _
  have hact_open : IsOpen {p : R3 | act p} := isOpen_iff_mem_nhds.mpr fun p₀ hp₀ => by
    have htC := continuousAt_tBot hp₀.1
    filter_upwards [(isOpen_lt (continuous_proj3 1) continuous_const).mem_nhds hp₀.1,
      htC.eventually (isOpen_inBotWing.mem_nhds hp₀.2.1), (isOpen_lt continuous_const (continuous_proj3 2)).mem_nhds hp₀.2.2] with p h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hcont_ab : ∀ p₀, act p₀ → ContinuousAt a p₀ ∧ ContinuousAt b p₀ := fun p₀ hp₀ => by
    have htC := continuousAt_tBot hp₀.1
    have haC : ContinuousAt a p₀ := (hw1c.continuousAt.comp htC).congr (by filter_upwards [hact_open.mem_nhds hp₀] with p hp; dsimp [a]; simp [hp])
    have huC : ContinuousAt u p₀ := (continuous_clamp01.continuousAt.comp ((continuous_proj3 2).continuousAt.div
      (hzRc.continuousAt.comp htC) (hzR_pos (tBot p₀) hp₀.2.1).ne')).congr (by filter_upwards [hact_open.mem_nhds hp₀] with p hp; dsimp [u]; simp [hp])
    have hdC : ContinuousAt (fun p => if act p then w2 (tBot p) - w1 (tBot p) else 0) p₀ :=
      ((hw2c.continuousAt.comp htC).sub (hw1c.continuousAt.comp htC)).congr (by filter_upwards [hact_open.mem_nhds hp₀] with p hp; simp [hp])
    exact ⟨haC, haC.add (huC.mul hdC)⟩
  have hrad_id : ∀ (w : R3 → ℝ) (p : R3), (-(1 : ℝ) / 10 ≤ p 1 → w p = -p 1) → -(1 : ℝ) / 10 ≤ p 1 →
      (if p 1 < -(1 : ℝ) / 20 then mkPt ((w p / (-p 1)) * p 0) (-w p) (p 2) else p) = p := fun w p hw hp => by
    by_cases hlt : p 1 < -(1 : ℝ) / 20
    · simp only [hlt, ↓reduceIte, hw hp, div_self (by linarith : -p 1 ≠ 0), one_mul, neg_neg]; ext i; fin_cases i <;> rfl
    · simp [hlt]
  have hH_id : ∀ s p, -(1 : ℝ) / 10 ≤ p 1 → H s p = p := fun s p => hrad_id (wMap s) p fun hp => pwl1_le_lo (by linarith)
  have hG_id : ∀ s p, -(1 : ℝ) / 10 ≤ p 1 → G s p = p := fun s p => hrad_id (wInv s) p fun hp => pwl1_le_lo (by linarith)
  have hHc : Continuous (Function.uncurry H) := continuous_iff_continuousAt.mpr fun ⟨s₀, p₀⟩ => by
    by_cases h10 : -(1 : ℝ) / 10 < p₀ 1
    · exact continuous_snd.continuousAt.congr (by filter_upwards [(isOpen_lt continuous_const ((continuous_proj3 1).comp continuous_snd)).mem_nhds h10] with q hq; exact (hH_id q.1 q.2 hq.le).symm)
    · have h20 : p₀ 1 < -(1 : ℝ) / 20 := by linarith
      have hwC : ContinuousAt (fun q : ℝ × R3 => wMap q.1 q.2) (s₀, p₀) := by
        by_cases hp : act p₀
        · have hab := hcont_ab p₀ hp; have h1 := (hab_in 0 ⟨le_rfl, zero_le_one⟩ p₀ hp).1
          have ha_at : ContinuousAt (fun q : ℝ × R3 => a q.2) (s₀, p₀) := ContinuousAt.comp (g := a) hab.1 continuous_snd.continuousAt
          have hb_at : ContinuousAt (fun q : ℝ × R3 => b q.2) (s₀, p₀) := ContinuousAt.comp (g := b) hab.2 continuous_snd.continuousAt
          have hbs_at : ContinuousAt (fun q : ℝ × R3 => bs q.1 q.2) (s₀, p₀) :=
            ((continuousAt_const.sub continuous_fst.continuousAt).mul ha_at).add (continuous_fst.continuousAt.mul hb_at)
          exact (continuousAt_pwl1_of_interior ha_at hbs_at h1.1 h1.2).comp
            (f := fun q : ℝ × R3 => (q, -q.2 1)) (continuous_id.prodMk ((continuous_proj3 1).comp continuous_snd).neg).continuousAt
        · have hdt : Filter.Tendsto (fun q : ℝ × R3 => |bs q.1 q.2 - a q.2|) (nhds (s₀, p₀)) (nhds 0) := by
            have h1 : Filter.Tendsto (fun q : ℝ × R3 => |q.1| * |b q.2 - a q.2|) (nhds (s₀, p₀)) (nhds (|s₀| * 0)) :=
              (continuous_fst.abs.continuousAt (x := (s₀, p₀))).tendsto.mul
                ((hdiff_tendsto p₀ h20 hp).comp (continuous_snd.continuousAt (x := (s₀, p₀))).tendsto)
            rw [mul_zero] at h1; exact h1.congr fun q => by dsimp [bs]; rw [show (1 - q.1) * a q.2 + q.1 * b q.2 - a q.2 = q.1 * (b q.2 - a q.2) by ring, abs_mul]
          exact (continuousAt_pwl1_of_squeeze (fun q : ℝ × R3 => ha_le q.2) hdt).comp
            (f := fun q : ℝ × R3 => (q, -q.2 1)) (continuous_id.prodMk ((continuous_proj3 1).comp continuous_snd).neg).continuousAt
      exact (continuousAt_toLp3 ((hwC.div (((continuous_proj3 1).comp continuous_snd).neg.continuousAt) (by show -p₀ 1 ≠ 0; linarith)).mul
        ((continuous_proj3 0).comp continuous_snd).continuousAt) hwC.neg ((continuous_proj3 2).comp continuous_snd).continuousAt).congr
        (by filter_upwards [(isOpen_lt ((continuous_proj3 1).comp continuous_snd) continuous_const).mem_nhds h20] with q hq; dsimp [Function.uncurry, H, mkPt]; dsimp only [Function.comp] at hq; simp only [hq, ↓reduceIte])
  have hGc : ∀ s ∈ Set.Icc (0 : ℝ) 1, Continuous (G s) := fun s hs => continuous_iff_continuousAt.mpr fun p₀ => by
    by_cases h10 : -(1 : ℝ) / 10 < p₀ 1
    · exact continuous_id.continuousAt.congr (by filter_upwards [(isOpen_lt continuous_const (continuous_proj3 1)).mem_nhds h10] with p hp; exact (hG_id s p hp.le).symm)
    · have h20 : p₀ 1 < -(1 : ℝ) / 20 := by linarith
      have hwC : ContinuousAt (wInv s) p₀ := by
        by_cases hp : act p₀
        · have hab := hcont_ab p₀ hp; have hbi := (hab_in s hs p₀ hp).2
          have hbs_at : ContinuousAt (fun p => bs s p) p₀ := (continuousAt_const.mul hab.1).add (continuousAt_const.mul hab.2)
          exact (continuousAt_pwl1_of_interior hbs_at hab.1 hbi.1 hbi.2).comp
            (f := fun p : R3 => (p, -p 1)) (continuous_id.prodMk (continuous_proj3 1).neg).continuousAt
        · have hdt : Filter.Tendsto (fun p : R3 => |a p - bs s p|) (nhds p₀) (nhds 0) := by
            have h1 := (tendsto_const_nhds (x := |s|)).mul (hdiff_tendsto p₀ h20 hp); rw [mul_zero] at h1
            exact h1.congr fun p => by dsimp [bs]; rw [show a p - ((1 - s) * a p + s * b p) = -(s * (b p - a p)) by ring, abs_neg, abs_mul]
          exact (continuousAt_pwl1_of_squeeze (fun p : R3 => hbs_le s hs p) hdt).comp
            (f := fun p : R3 => (p, -p 1)) (continuous_id.prodMk (continuous_proj3 1).neg).continuousAt
      exact (continuousAt_toLp3 ((hwC.div (continuous_proj3 1).neg.continuousAt (by show -p₀ 1 ≠ 0; linarith)).mul (continuous_proj3 0).continuousAt)
        hwC.neg (continuous_proj3 2).continuousAt).congr
        (by filter_upwards [(isOpen_lt (continuous_proj3 1) continuous_const).mem_nhds h20] with p hp; dsimp [G, mkPt]; simp only [hp, ↓reduceIte])
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ p : R3, a p ∈ Set.Icc ((1 : ℝ) / 10) 200 ∧ bs s p ∈ Set.Icc ((1 : ℝ) / 10) 200 ∧
      (a p = (1 : ℝ) / 10 ↔ bs s p = (1 : ℝ) / 10) ∧ (a p = 200 ↔ bs s p = 200) := fun s hs p => by
    by_cases hp : act p
    · have hi := hab_in s hs p hp
      exact ⟨⟨hi.1.1.le, hi.1.2.le⟩, ⟨hi.2.1.le, hi.2.2.le⟩, ⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
    · have h0 : a p = (1 : ℝ) / 10 ∧ bs s p = (1 : ℝ) / 10 := ⟨by dsimp [a]; simp [hp], by dsimp [bs, a, b, u]; simp [hp]; ring⟩
      rw [h0.1, h0.2]; exact ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩, Iff.rfl, Iff.rfl⟩
  have hgt_lo : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ p, p 1 < -(1 : ℝ) / 10 → (1 : ℝ) / 10 < wMap s p ∧ (1 : ℝ) / 10 < wInv s p := fun s hs p hp => by
    by_cases hact : act p
    · have hi := hab_in s hs p hact
      exact ⟨pwl1_gt_lo (by linarith) hi.1.1 hi.1.2 hi.2.1 hi.2.2, pwl1_gt_lo (by linarith) hi.2.1 hi.2.2 hi.1.1 hi.1.2⟩
    · have h0 : a p = (1 : ℝ) / 10 ∧ bs s p = (1 : ℝ) / 10 := ⟨by dsimp [a]; simp [hact], by dsimp [bs, a, b, u]; simp [hact]; ring⟩
      dsimp [wMap, wInv]; rw [h0.1, h0.2, pwl1_self]; exact ⟨by linarith, by linarith⟩
  have hkeep : ∀ (s : ℝ) (p q : R3), p 1 < -(1 : ℝ) / 20 → q 1 < -(1 : ℝ) / 20 → tBot q = tBot p → q 2 = p 2 →
      a q = a p ∧ bs s q = bs s p := fun s p q hp20 hq20 ht hz => by
    have ha : act q ↔ act p := by dsimp [act]; rw [ht, hz]; exact ⟨fun h => ⟨hp20, h.2⟩, fun h => ⟨hq20, h.2⟩⟩
    exact ⟨by dsimp [a]; simp only [ha, ht], by dsimp [bs, b, a, u]; simp only [ha, ht, hz]⟩
  have h1 : H 1 = F := by ext p i; dsimp [H, F, wMap, bs, a, b, u, act]; simp only [sub_self, zero_mul, one_mul, zero_add]
  exact h1 ▸ ambientIsotopic_of_family H G hHc hGc
    (fun p => by
      dsimp [H]; by_cases hlt : p 1 < -(1 : ℝ) / 20
      · have hw : wMap 0 p = -p 1 := by dsimp [wMap, bs]; simp only [sub_zero, one_mul, zero_mul, add_zero, pwl1_self]
        simp only [hlt, ↓reduceIte, hw, div_self (by linarith : -p 1 ≠ 0), one_mul, neg_neg]; ext i; fin_cases i <;> rfl
      · simp [hlt])
    (fun s hs p => by
      by_cases h10 : -(1 : ℝ) / 10 ≤ p 1
      · rw [hH_id s p h10, hG_id s p h10]
      · push Not at h10; have hgt := (hgt_lo s hs p h10).1; have hm := hmem s hs p
        have hH_val : H s p = mkPt ((wMap s p / (-p 1)) * p 0) (-wMap s p) (p 2) := by dsimp [H]; simp [show p 1 < -(1 : ℝ) / 20 by linarith]
        have hrt := botWedge_radial_roundtrip (w1 := wMap s) (w2 := wInv s) h10 hgt (by
          set q := mkPt ((wMap s p / (-p 1)) * p 0) (-wMap s p) (p 2)
          have hq20 : q 1 < -(1 : ℝ) / 20 := by change -wMap s p < -(1 : ℝ) / 20; linarith
          have ht : tBot q = tBot p := by unfold tBot; simp only [hq20, show p 1 < -(1 : ℝ) / 20 by linarith, ↓reduceIte]; change ((wMap s p / (-p 1)) * p 0) / (-(-wMap s p)) = p 0 / (-p 1); field_simp [(by linarith : wMap s p ≠ 0), (by linarith : -p 1 ≠ 0)]
          have hk := hkeep s p q (by linarith) hq20 ht rfl
          dsimp [wInv]; rw [hk.1, hk.2]; change pwl1 _ _ _ _ (-(-wMap s p)) = -p 1; rw [neg_neg]; exact pwl1_inv (by norm_num) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2)
        rw [hH_val]; exact hrt.2.2)
    (fun s hs p => by
      by_cases h10 : -(1 : ℝ) / 10 ≤ p 1
      · rw [hG_id s p h10, hH_id s p h10]
      · push Not at h10; have hgt := (hgt_lo s hs p h10).2; have hm := hmem s hs p
        have hG_val : G s p = mkPt ((wInv s p / (-p 1)) * p 0) (-wInv s p) (p 2) := by dsimp [G]; simp [show p 1 < -(1 : ℝ) / 20 by linarith]
        have hrt := botWedge_radial_roundtrip (w1 := wInv s) (w2 := wMap s) h10 hgt (by
          set q := mkPt ((wInv s p / (-p 1)) * p 0) (-wInv s p) (p 2)
          have hq20 : q 1 < -(1 : ℝ) / 20 := by change -wInv s p < -(1 : ℝ) / 20; linarith
          have ht : tBot q = tBot p := by unfold tBot; simp only [hq20, show p 1 < -(1 : ℝ) / 20 by linarith, ↓reduceIte]; change ((wInv s p / (-p 1)) * p 0) / (-(-wInv s p)) = p 0 / (-p 1); field_simp [(by linarith : wInv s p ≠ 0), (by linarith : -p 1 ≠ 0)]
          have hk := hkeep s p q (by linarith) hq20 ht rfl
          dsimp [wMap]; rw [hk.1, hk.2]; change pwl1 _ _ _ _ (-(-wInv s p)) = -p 1; rw [neg_neg]; exact pwl1_inv (by norm_num) hm.2.1 hm.1 hm.2.2.1.symm hm.2.2.2.symm)
        rw [hG_val]; exact hrt.2.2) S

end TightKnotC22b
