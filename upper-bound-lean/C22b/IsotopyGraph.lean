module

public import C22b.IsotopyPwl
import C22b.HarmTableCoreB


@[expose] public section

open Real

namespace TightKnotC22b

noncomputable def clamp01 (t : ℝ) : ℝ := min 1 (max 0 t)

lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.min (continuous_const.max continuous_id)

lemma clamp01_bounds (t : ℝ) : 0 ≤ clamp01 t ∧ clamp01 t ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma clamp01_le_zero {t : ℝ} (ht : t ≤ 0) : clamp01 t = 0 := by
  unfold clamp01; rw [max_eq_left ht, min_eq_right zero_le_one]

lemma clamp01_ge_one {t : ℝ} (ht : 1 ≤ t) : clamp01 t = 1 := by
  unfold clamp01; rw [max_eq_right (zero_le_one.trans ht), min_eq_left ht]

private lemma if_eq_left {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn => absurd h hn

private lemma lerp_mem_Ioo {lo hi t x y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : x ∈ Set.Ioo lo hi) (hy : y ∈ Set.Ioo lo hi) :
    (1 - t) * x + t * y ∈ Set.Ioo lo hi := by
  have hmin : lo < min x y := lt_min hx.1 hy.1
  have hmax : max x y < hi := max_lt hx.2 hy.2
  exact ⟨by nlinarith [min_le_left x y, min_le_right x y], by nlinarith [le_max_left x y, le_max_right x y]⟩


private lemma gated_diff_tendsto {xL xR : ℝ} {f₁ f₂ g : ℝ → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg : Continuous g)
    (hb₁ : f₁ xL = f₂ xL) (hb₂ : f₁ xR = f₂ xR)
    (hg_pos : ∀ x ∈ Set.Ioo xL xR, 0 < g x)
    {q₀ : ℝ × ℝ} (hnot : ¬ (q₀.1 ∈ Set.Ioo xL xR ∧ 0 < q₀.2)) :
    Filter.Tendsto (fun q : ℝ × ℝ =>
      if q.1 ∈ Set.Ioo xL xR ∧ 0 < q.2 then clamp01 (q.2 / g q.1) * |f₂ q.1 - f₁ q.1| else 0)
      (nhds q₀) (nhds 0) := by
  set D : ℝ × ℝ → ℝ := fun q => if q.1 ∈ Set.Ioo xL xR ∧ 0 < q.2 then clamp01 (q.2 / g q.1) * |f₂ q.1 - f₁ q.1| else 0
  by_cases hin : q₀.1 ∈ Set.Ioo xL xR
  · have hq2 : q₀.2 ≤ 0 := by push Not at hnot; exact hnot hin
    have hcr : ContinuousAt (fun q : ℝ × ℝ => clamp01 (q.2 / g q.1) * |f₂ q.1 - f₁ q.1|) q₀ :=
      (continuous_clamp01.continuousAt.comp (continuous_snd.continuousAt.div
        (hg.comp continuous_fst).continuousAt (hg_pos q₀.1 hin).ne')).mul
        (((hf₂.comp continuous_fst).sub (hf₁.comp continuous_fst)).abs.continuousAt)
    have h0 : clamp01 (q₀.2 / g q₀.1) * |f₂ q₀.1 - f₁ q₀.1| = 0 := by
      rw [clamp01_le_zero (div_nonpos_of_nonpos_of_nonneg hq2 (hg_pos q₀.1 hin).le), zero_mul]
    refine squeeze_zero_norm' (a := fun q => clamp01 (q.2 / g q.1) * |f₂ q.1 - f₁ q.1|) ?_ (by simpa [h0] using hcr.tendsto)
    filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds hin] with q hq
    rw [Real.norm_eq_abs]; dsimp only [D]
    by_cases hpos : 0 < q.2
    · rw [if_eq_left ⟨hq, hpos⟩, abs_of_nonneg (mul_nonneg (clamp01_bounds _).1 (abs_nonneg _))]
    · simp [hpos]; exact mul_nonneg (clamp01_bounds _).1 (abs_nonneg _)
  · have hbd : ∀ q : ℝ × ℝ, |D q| ≤ if q.1 ∈ Set.Ioo xL xR then |f₂ q.1 - f₁ q.1| else 0 := fun q => by
      dsimp only [D]; split_ifs with h1 h2
      · rw [abs_of_nonneg (mul_nonneg (clamp01_bounds _).1 (abs_nonneg _))]
        exact mul_le_of_le_one_left (abs_nonneg _) (clamp01_bounds _).2
      · exact absurd h1.1 h2
      · simp [abs_nonneg]
      · simp
    by_cases hlt : q₀.1 < xL
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hlt] with q hq
      have hn : ¬ q.1 ∈ Set.Ioo xL xR := fun h => by linarith [h.1]
      exact (abs_eq_zero.mp (le_antisymm (by simpa [hn] using hbd q) (abs_nonneg _))).symm
    · by_cases hgt : xR < q₀.1
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hgt] with q hq
        have hn : ¬ q.1 ∈ Set.Ioo xL xR := fun h => by linarith [h.2]
        exact (abs_eq_zero.mp (le_antisymm (by simpa [hn] using hbd q) (abs_nonneg _))).symm
      · have hLR : q₀.1 = xL ∨ q₀.1 = xR := by
          push Not at hlt hgt; simp only [Set.mem_Ioo, not_and_or, not_lt] at hin
          rcases hin with h | h; exact Or.inl (le_antisymm h hlt); exact Or.inr (le_antisymm hgt h)
        have h0 : |f₂ q₀.1 - f₁ q₀.1| = 0 := by rcases hLR with h | h <;> simp [h, hb₁, hb₂]
        have hc0 : ContinuousAt (fun q : ℝ × ℝ => |f₂ q.1 - f₁ q.1|) q₀ :=
          ((hf₂.comp continuous_fst).sub (hf₁.comp continuous_fst)).abs.continuousAt
        refine squeeze_zero_norm' (a := fun q => |f₂ q.1 - f₁ q.1|) ?_ (by simpa [h0] using hc0.tendsto)
        filter_upwards with q; rw [Real.norm_eq_abs]
        exact (hbd q).trans (by split_ifs <;> [exact le_rfl; exact abs_nonneg _])

private lemma gated_pwl1_engine {xL xR lo hi defVal : ℝ} (hlo : lo < hi) (hdef : defVal = lo ∨ defVal = hi)
    {f₁ f₂ g : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg : Continuous g)
    (hb₁ : f₁ xL = f₂ xL) (hb₂ : f₁ xR = f₂ xR)
    (hf₁_in : ∀ x ∈ Set.Ioo xL xR, f₁ x ∈ Set.Ioo lo hi)
    (hf₂_in : ∀ x ∈ Set.Ioo xL xR, f₂ x ∈ Set.Ioo lo hi)
    (hg_pos : ∀ x ∈ Set.Ioo xL xR, 0 < g x)
    (gate coord : R3 → ℝ) (hgate : Continuous gate) (hcoord : Continuous coord) :
    let a : R3 → ℝ := fun p => if p 0 ∈ Set.Ioo xL xR ∧ 0 < gate p then f₁ (p 0) else defVal
    let w : R3 → ℝ := fun p => if p 0 ∈ Set.Ioo xL xR ∧ 0 < gate p then clamp01 (gate p / g (p 0)) else 0
    let b : R3 → ℝ := fun p => a p + w p * (if p 0 ∈ Set.Ioo xL xR ∧ 0 < gate p then f₂ (p 0) - f₁ (p 0) else 0)
    let bs : ℝ → R3 → ℝ := fun s p => (1 - s) * a p + s * b p
    Continuous (fun q : ℝ × R3 => pwl1 lo hi (a q.2) (bs q.1 q.2) (coord q.2)) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, Continuous (fun p : R3 => pwl1 lo hi (bs s p) (a p) (coord p))) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ p : R3,
      pwl1 lo hi (bs s p) (a p) (pwl1 lo hi (a p) (bs s p) (coord p)) = coord p ∧
      pwl1 lo hi (a p) (bs s p) (pwl1 lo hi (bs s p) (a p) (coord p)) = coord p) := by
  intro a w b bs
  have hdef_le : defVal ≤ hi := by rcases hdef with rfl | rfl <;> linarith
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ p : R3,
      a p ∈ Set.Icc lo hi ∧ bs s p ∈ Set.Icc lo hi ∧
      (a p = lo ↔ bs s p = lo) ∧ (a p = hi ↔ bs s p = hi) ∧
      (p 0 ∈ Set.Ioo xL xR ∧ 0 < gate p → a p ∈ Set.Ioo lo hi ∧ bs s p ∈ Set.Ioo lo hi) := fun s hs p => by
    by_cases hin : p 0 ∈ Set.Ioo xL xR ∧ 0 < gate p
    · have haI := hf₁_in (p 0) hin.1; have hw := clamp01_bounds (gate p / g (p 0))
      have ha_eq : a p = f₁ (p 0) := by dsimp [a]; exact if_eq_left hin
      have hb_eq : b p = (1 - clamp01 (gate p / g (p 0))) * f₁ (p 0) + clamp01 (gate p / g (p 0)) * f₂ (p 0) := by
        dsimp [b, a, w]; simp only [if_eq_left hin]; ring
      have hbI : b p ∈ Set.Ioo lo hi := hb_eq ▸ lerp_mem_Ioo hw.1 hw.2 haI (hf₂_in (p 0) hin.1)
      have hbsI : bs s p ∈ Set.Ioo lo hi := lerp_mem_Ioo hs.1 hs.2 (ha_eq ▸ haI) hbI
      exact ⟨⟨(ha_eq ▸ haI).1.le, (ha_eq ▸ haI).2.le⟩, ⟨hbsI.1.le, hbsI.2.le⟩,
        ⟨fun h => by linarith [(ha_eq ▸ haI).1], fun h => by linarith [hbsI.1]⟩,
        ⟨fun h => by linarith [(ha_eq ▸ haI).2], fun h => by linarith [hbsI.2]⟩,
        fun _ => ⟨ha_eq ▸ haI, hbsI⟩⟩
    · have hae : a p = defVal := by dsimp [a]; simp only [hin, ite_false]
      have hbe : bs s p = defVal := by dsimp [bs, a, b, w]; simp only [hin, ite_false]; ring
      have hdI : defVal ∈ Set.Icc lo hi := by rcases hdef with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
      exact ⟨hae ▸ hdI, hbe ▸ hdI, by rw [hae, hbe], by rw [hae, hbe], fun h => absurd h hin⟩
  have hdiff_eq : ∀ p : R3, |b p - a p| =
      if p 0 ∈ Set.Ioo xL xR ∧ 0 < gate p then clamp01 (gate p / g (p 0)) * |f₂ (p 0) - f₁ (p 0)| else 0 := fun p => by
    dsimp only [b, a, w]; split_ifs with h
    · rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (clamp01_bounds _).1]
    · simp
  have hopen : IsOpen {p : R3 | p 0 ∈ Set.Ioo xL xR ∧ 0 < gate p} :=
    (isOpen_Ioo.preimage (continuous_proj3 0)).inter (isOpen_lt continuous_const hgate)
  have hcont_ab : ∀ p₀ : R3, p₀ 0 ∈ Set.Ioo xL xR ∧ 0 < gate p₀ →
      ContinuousAt a p₀ ∧ ContinuousAt b p₀ := fun p₀ hin => by
    have ha_at : ContinuousAt a p₀ := (hf₁.comp (continuous_proj3 0)).continuousAt.congr
      (by filter_upwards [hopen.mem_nhds hin] with p hp; dsimp [a]; rw [if_eq_left hp])
    have hw_at : ContinuousAt w p₀ := (continuous_clamp01.continuousAt.comp
      (hgate.continuousAt.div (hg.comp (continuous_proj3 0)).continuousAt (hg_pos (p₀ 0) hin.1).ne')).congr
      (by filter_upwards [hopen.mem_nhds hin] with p hp; dsimp [w]; rw [if_eq_left hp])
    have hd_at : ContinuousAt (fun p => if p 0 ∈ Set.Ioo xL xR ∧ 0 < gate p then f₂ (p 0) - f₁ (p 0) else 0) p₀ :=
      ((hf₂.comp (continuous_proj3 0)).sub (hf₁.comp (continuous_proj3 0))).continuousAt.congr
        (by filter_upwards [hopen.mem_nhds hin] with p hp; dsimp; rw [if_eq_left hp])
    exact ⟨ha_at, ha_at.add (hw_at.mul hd_at)⟩
  refine ⟨continuous_iff_continuousAt.mpr fun ⟨t₀, p₀⟩ => ?_, fun s hs => continuous_iff_continuousAt.mpr fun p₀ => ?_,
    fun s hs p => ?_⟩
  · by_cases hin : p₀ 0 ∈ Set.Ioo xL xR ∧ 0 < gate p₀
    · obtain ⟨ha0, hb0⟩ := hcont_ab p₀ hin
      have ha_at : ContinuousAt (fun q : ℝ × R3 => a q.2) (t₀, p₀) := by
        simpa [Function.comp_def] using ha0.comp (continuous_snd.continuousAt (x := (t₀, p₀)))
      have hb_at : ContinuousAt (fun q : ℝ × R3 => b q.2) (t₀, p₀) := by
        simpa [Function.comp_def] using hb0.comp (continuous_snd.continuousAt (x := (t₀, p₀)))
      have hbs_at : ContinuousAt (fun q : ℝ × R3 => bs q.1 q.2) (t₀, p₀) :=
        ((continuousAt_const.sub continuous_fst.continuousAt).mul ha_at).add (continuous_fst.continuousAt.mul hb_at)
      have haI := (hmem 0 ⟨le_rfl, zero_le_one⟩ p₀).2.2.2.2 hin |>.1
      exact (continuousAt_pwl1_of_interior ha_at hbs_at haI.1 haI.2).comp
        (f := fun q : ℝ × R3 => (q, coord q.2)) (continuous_id.prodMk (hcoord.comp continuous_snd)).continuousAt
    · have hdt : Filter.Tendsto (fun q : ℝ × R3 => |bs q.1 q.2 - a q.2|) (nhds (t₀, p₀)) (nhds 0) := by
        have hpair : Continuous (fun q : ℝ × R3 => (q.2 0, gate q.2)) :=
          ((continuous_proj3 0).comp continuous_snd).prodMk (hgate.comp continuous_snd)
        have h1 := (continuous_fst.abs.continuousAt (x := (t₀, p₀))).tendsto.mul
          ((gated_diff_tendsto hf₁ hf₂ hg hb₁ hb₂ hg_pos (q₀ := (p₀ 0, gate p₀)) hin).comp
            (hpair.continuousAt (x := (t₀, p₀))).tendsto)
        rw [mul_zero] at h1
        refine h1.congr fun q => ?_
        dsimp only [Function.comp_def, bs]
        rw [← hdiff_eq q.2, show (1 - q.1) * a q.2 + q.1 * b q.2 - a q.2 = q.1 * (b q.2 - a q.2) by ring, abs_mul]
      exact (continuousAt_pwl1_of_squeeze (fun q : ℝ × R3 => (hmem 0 ⟨le_rfl, zero_le_one⟩ q.2).1.2) hdt).comp
        (f := fun q : ℝ × R3 => (q, coord q.2)) (continuous_id.prodMk (hcoord.comp continuous_snd)).continuousAt
  · by_cases hin : p₀ 0 ∈ Set.Ioo xL xR ∧ 0 < gate p₀
    · obtain ⟨ha0, hb0⟩ := hcont_ab p₀ hin
      have hbs0 : ContinuousAt (bs s) p₀ := (continuousAt_const.mul ha0).add (continuousAt_const.mul hb0)
      have hbsI := (hmem s hs p₀).2.2.2.2 hin |>.2
      exact (continuousAt_pwl1_of_interior hbs0 ha0 hbsI.1 hbsI.2).comp
        (f := fun p : R3 => (p, coord p)) (continuous_id.prodMk hcoord).continuousAt
    · have hdt : Filter.Tendsto (fun p : R3 => |a p - bs s p|) (nhds p₀) (nhds 0) := by
        have h1 := (tendsto_const_nhds (x := |s|)).mul
          ((gated_diff_tendsto hf₁ hf₂ hg hb₁ hb₂ hg_pos (q₀ := (p₀ 0, gate p₀)) hin).comp
            ((continuous_proj3 0).prodMk hgate).continuousAt.tendsto)
        rw [mul_zero] at h1
        refine h1.congr fun p => ?_
        dsimp only [Function.comp_def, bs]
        rw [← hdiff_eq p, show a p - ((1 - s) * a p + s * b p) = -(s * (b p - a p)) by ring, abs_neg, abs_mul]
      exact (continuousAt_pwl1_of_squeeze (fun p : R3 => (hmem s hs p).2.1.2) hdt).comp
        (f := fun p : R3 => (p, coord p)) (continuous_id.prodMk hcoord).continuousAt
  · obtain ⟨haI, hbsI, hloI, hhiI, -⟩ := hmem s hs p
    exact ⟨pwl1_inv hlo haI hbsI hloI hhiI, pwl1_inv hlo hbsI haI hloI.symm hhiI.symm⟩


lemma ambientIsotopic_graph_warpY {xL xR My : ℝ} (_hLR : xL < xR) (hMy : 1 < My)
    {y1 y2 z1 : ℝ → ℝ} (hy1c : Continuous y1) (hy2c : Continuous y2) (hz1c : Continuous z1)
    (hy1_bdy : y1 xL = 1 ∧ y1 xR = 1) (hy2_bdy : y2 xL = 1 ∧ y2 xR = 1)
    (hy1_in : ∀ x ∈ Set.Ioo xL xR, 1 < y1 x ∧ y1 x < My)
    (hy2_in : ∀ x ∈ Set.Ioo xL xR, 1 < y2 x ∧ y2 x < My)
    (hz1_neg : ∀ x ∈ Set.Ioo xL xR, z1 x < 0) (S : Set R3) :
    let F : R3 → R3 := fun p =>
      let a := if p 0 ∈ Set.Ioo xL xR ∧ p 2 < 0 then y1 (p 0) else 1
      let w := if p 0 ∈ Set.Ioo xL xR ∧ p 2 < 0 then clamp01 (-p 2 / (-z1 (p 0))) else 0
      let b := a + w * (if p 0 ∈ Set.Ioo xL xR ∧ p 2 < 0 then y2 (p 0) - y1 (p 0) else 0)
      mkPt (p 0) (pwl1 1 My a b (p 1)) (p 2)
    AmbientIsotopic S (F '' S) := by
  intro F
  obtain ⟨hHc, hGc, hInv⟩ := gated_pwl1_engine (defVal := 1) hMy (Or.inl rfl) hy1c hy2c hz1c.neg
    (by rw [hy1_bdy.1, hy2_bdy.1]) (by rw [hy1_bdy.2, hy2_bdy.2]) hy1_in hy2_in
    (fun x hx => neg_pos.mpr (hz1_neg x hx))
    (fun p : R3 => -p 2) (fun p : R3 => p 1) (continuous_proj3 2).neg (continuous_proj3 1)
  have h := ambientIsotopic_of_family
    (fun s p => mkPt (p 0) (pwl1 1 My
      (if p 0 ∈ Set.Ioo xL xR ∧ 0 < -p 2 then y1 (p 0) else 1)
      ((1 - s) * (if p 0 ∈ Set.Ioo xL xR ∧ 0 < -p 2 then y1 (p 0) else 1) +
        s * ((if p 0 ∈ Set.Ioo xL xR ∧ 0 < -p 2 then y1 (p 0) else 1) +
          (if p 0 ∈ Set.Ioo xL xR ∧ 0 < -p 2 then clamp01 (-p 2 / -z1 (p 0)) else 0) *
            (if p 0 ∈ Set.Ioo xL xR ∧ 0 < -p 2 then y2 (p 0) - y1 (p 0) else 0))) (p 1)) (p 2))
    (fun s p => mkPt (p 0) (pwl1 1 My
      ((1 - s) * (if p 0 ∈ Set.Ioo xL xR ∧ 0 < -p 2 then y1 (p 0) else 1) +
        s * ((if p 0 ∈ Set.Ioo xL xR ∧ 0 < -p 2 then y1 (p 0) else 1) +
          (if p 0 ∈ Set.Ioo xL xR ∧ 0 < -p 2 then clamp01 (-p 2 / -z1 (p 0)) else 0) *
            (if p 0 ∈ Set.Ioo xL xR ∧ 0 < -p 2 then y2 (p 0) - y1 (p 0) else 0)))
      (if p 0 ∈ Set.Ioo xL xR ∧ 0 < -p 2 then y1 (p 0) else 1) (p 1)) (p 2))
    (continuous_toLp3 ((continuous_proj3 0).comp continuous_snd) hHc ((continuous_proj3 2).comp continuous_snd))
    (fun s hs => continuous_toLp3 (continuous_proj3 0) (hGc s hs) (continuous_proj3 2))
    (fun p => by ext i; fin_cases i <;> simp [pwl1_self])
    (fun s hs p => by ext i; fin_cases i <;> simp; simpa [Pi.neg_apply, Pi.sub_apply] using (hInv s hs p).1)
    (fun s hs p => by ext i; fin_cases i <;> simp; simpa [Pi.neg_apply, Pi.sub_apply] using (hInv s hs p).2) S
  have hEq : (fun p : R3 => mkPt (p 0) (pwl1 1 My
      (if p 0 ∈ Set.Ioo xL xR ∧ 0 < -p 2 then y1 (p 0) else 1)
      ((1 - 1) * (if p 0 ∈ Set.Ioo xL xR ∧ 0 < -p 2 then y1 (p 0) else 1) +
        1 * ((if p 0 ∈ Set.Ioo xL xR ∧ 0 < -p 2 then y1 (p 0) else 1) +
          (if p 0 ∈ Set.Ioo xL xR ∧ 0 < -p 2 then clamp01 (-p 2 / -z1 (p 0)) else 0) *
            (if p 0 ∈ Set.Ioo xL xR ∧ 0 < -p 2 then y2 (p 0) - y1 (p 0) else 0))) (p 1)) (p 2)) = F := by
    ext p i; fin_cases i <;> simp [F]
  exact hEq ▸ h

lemma ambientIsotopic_graph_warpZ {xL xR Mz : ℝ} (_hLR : xL < xR) (hMz : 0 < Mz)
    {y2 z1 z2 : ℝ → ℝ} (hy2c : Continuous y2) (hz1c : Continuous z1) (hz2c : Continuous z2)
    (hz1_bdy : z1 xL = 0 ∧ z1 xR = 0) (hz2_bdy : z2 xL = 0 ∧ z2 xR = 0)
    (hy2_gt : ∀ x ∈ Set.Ioo xL xR, 1 < y2 x)
    (hz1_in : ∀ x ∈ Set.Ioo xL xR, -Mz < z1 x ∧ z1 x < 0)
    (hz2_in : ∀ x ∈ Set.Ioo xL xR, -Mz < z2 x ∧ z2 x < 0) (S : Set R3) :
    let F : R3 → R3 := fun p =>
      let a := if p 0 ∈ Set.Ioo xL xR ∧ 1 < p 1 then z1 (p 0) else 0
      let w := if p 0 ∈ Set.Ioo xL xR ∧ 1 < p 1 then clamp01 ((p 1 - 1) / (y2 (p 0) - 1)) else 0
      let b := a + w * (if p 0 ∈ Set.Ioo xL xR ∧ 1 < p 1 then z2 (p 0) - z1 (p 0) else 0)
      mkPt (p 0) (p 1) (pwl1 (-Mz) 0 a b (p 2))
    AmbientIsotopic S (F '' S) := by
  intro F
  obtain ⟨hHc, hGc, hInv⟩ := gated_pwl1_engine (defVal := 0) (neg_lt_zero.mpr hMz) (Or.inr rfl)
    hz1c hz2c (hy2c.sub continuous_const) (by rw [hz1_bdy.1, hz2_bdy.1]) (by rw [hz1_bdy.2, hz2_bdy.2])
    hz1_in hz2_in (fun x hx => sub_pos.mpr (hy2_gt x hx))
    (fun p : R3 => p 1 - 1) (fun p : R3 => p 2) ((continuous_proj3 1).sub continuous_const) (continuous_proj3 2)
  have h := ambientIsotopic_of_family
    (fun s p => mkPt (p 0) (p 1) (pwl1 (-Mz) 0
      (if p 0 ∈ Set.Ioo xL xR ∧ 0 < p 1 - 1 then z1 (p 0) else 0)
      ((1 - s) * (if p 0 ∈ Set.Ioo xL xR ∧ 0 < p 1 - 1 then z1 (p 0) else 0) +
        s * ((if p 0 ∈ Set.Ioo xL xR ∧ 0 < p 1 - 1 then z1 (p 0) else 0) +
          (if p 0 ∈ Set.Ioo xL xR ∧ 0 < p 1 - 1 then clamp01 ((p 1 - 1) / (y2 (p 0) - 1)) else 0) *
            (if p 0 ∈ Set.Ioo xL xR ∧ 0 < p 1 - 1 then z2 (p 0) - z1 (p 0) else 0))) (p 2)))
    (fun s p => mkPt (p 0) (p 1) (pwl1 (-Mz) 0
      ((1 - s) * (if p 0 ∈ Set.Ioo xL xR ∧ 0 < p 1 - 1 then z1 (p 0) else 0) +
        s * ((if p 0 ∈ Set.Ioo xL xR ∧ 0 < p 1 - 1 then z1 (p 0) else 0) +
          (if p 0 ∈ Set.Ioo xL xR ∧ 0 < p 1 - 1 then clamp01 ((p 1 - 1) / (y2 (p 0) - 1)) else 0) *
            (if p 0 ∈ Set.Ioo xL xR ∧ 0 < p 1 - 1 then z2 (p 0) - z1 (p 0) else 0)))
      (if p 0 ∈ Set.Ioo xL xR ∧ 0 < p 1 - 1 then z1 (p 0) else 0) (p 2)))
    (continuous_toLp3 ((continuous_proj3 0).comp continuous_snd) ((continuous_proj3 1).comp continuous_snd) hHc)
    (fun s hs => continuous_toLp3 (continuous_proj3 0) (continuous_proj3 1) (hGc s hs))
    (fun p => by ext i; fin_cases i <;> simp [pwl1_self])
    (fun s hs p => by ext i; fin_cases i <;> simp; simpa [Pi.neg_apply, Pi.sub_apply] using (hInv s hs p).1)
    (fun s hs p => by ext i; fin_cases i <;> simp; simpa [Pi.neg_apply, Pi.sub_apply] using (hInv s hs p).2) S
  have hEq : (fun p : R3 => mkPt (p 0) (p 1) (pwl1 (-Mz) 0
      (if p 0 ∈ Set.Ioo xL xR ∧ 0 < p 1 - 1 then z1 (p 0) else 0)
      ((1 - 1) * (if p 0 ∈ Set.Ioo xL xR ∧ 0 < p 1 - 1 then z1 (p 0) else 0) +
        1 * ((if p 0 ∈ Set.Ioo xL xR ∧ 0 < p 1 - 1 then z1 (p 0) else 0) +
          (if p 0 ∈ Set.Ioo xL xR ∧ 0 < p 1 - 1 then clamp01 ((p 1 - 1) / (y2 (p 0) - 1)) else 0) *
            (if p 0 ∈ Set.Ioo xL xR ∧ 0 < p 1 - 1 then z2 (p 0) - z1 (p 0) else 0))) (p 2))) = F := by
    ext p i; fin_cases i <;> simp [F, sub_pos]
  exact hEq ▸ h

private lemma image_graph_and_fixed {xL xR : ℝ} {F : R3 → R3} {f g : ℝ → R3} {S_fixed : Set R3}
    (hgr : ∀ x ∈ Set.Icc xL xR, F (f x) = g x) (hfx : ∀ p ∈ S_fixed, F p = p) :
    F '' ({q | ∃ x ∈ Set.Icc xL xR, q = f x} ∪ S_fixed) = {q | ∃ x ∈ Set.Icc xL xR, q = g x} ∪ S_fixed := by
  rw [Set.image_union]; congr 1
  · ext q; exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, hgr x hx⟩,
      by rintro ⟨x, hx, rfl⟩; exact ⟨f x, ⟨x, hx, rfl⟩, hgr x hx⟩⟩
  · ext q; exact ⟨by rintro ⟨p, hp, rfl⟩; rwa [hfx p hp], fun hq => ⟨q, hq, hfx q hq⟩⟩

lemma ambientIsotopic_graph_halfspace {xL xR My Mz : ℝ} (hLR : xL < xR) (hMy : 1 < My) (hMz : 0 < Mz)
    {y1 y2 z1 z2 : ℝ → ℝ} (hy1c : Continuous y1) (hy2c : Continuous y2) (hz1c : Continuous z1) (hz2c : Continuous z2)
    (hy1_bdy : y1 xL = 1 ∧ y1 xR = 1) (hy2_bdy : y2 xL = 1 ∧ y2 xR = 1)
    (hz1_bdy : z1 xL = 0 ∧ z1 xR = 0) (hz2_bdy : z2 xL = 0 ∧ z2 xR = 0)
    (hy1_in : ∀ x ∈ Set.Ioo xL xR, 1 < y1 x ∧ y1 x < My) (hy2_in : ∀ x ∈ Set.Ioo xL xR, 1 < y2 x ∧ y2 x < My)
    (hz1_in : ∀ x ∈ Set.Ioo xL xR, -Mz < z1 x ∧ z1 x < 0) (hz2_in : ∀ x ∈ Set.Ioo xL xR, -Mz < z2 x ∧ z2 x < 0)
    (S_fixed : Set R3) (hfix : ∀ p ∈ S_fixed, p 1 ≤ 1 ∨ 0 ≤ p 2) :
    AmbientIsotopic
      ({q | ∃ x ∈ Set.Icc xL xR, q = mkPt x (y1 x) (z1 x)} ∪ S_fixed)
      ({q | ∃ x ∈ Set.Icc xL xR, q = mkPt x (y2 x) (z2 x)} ∪ S_fixed) := by
  let F1 : R3 → R3 := fun p =>
    let a := if p 0 ∈ Set.Ioo xL xR ∧ p 2 < 0 then y1 (p 0) else 1
    let w := if p 0 ∈ Set.Ioo xL xR ∧ p 2 < 0 then clamp01 (-p 2 / (-z1 (p 0))) else 0
    mkPt (p 0) (pwl1 1 My a (a + w * (if p 0 ∈ Set.Ioo xL xR ∧ p 2 < 0 then y2 (p 0) - y1 (p 0) else 0)) (p 1)) (p 2)
  let F2 : R3 → R3 := fun p =>
    let a := if p 0 ∈ Set.Ioo xL xR ∧ 1 < p 1 then z1 (p 0) else 0
    let w := if p 0 ∈ Set.Ioo xL xR ∧ 1 < p 1 then clamp01 ((p 1 - 1) / (y2 (p 0) - 1)) else 0
    mkPt (p 0) (p 1) (pwl1 (-Mz) 0 a (a + w * (if p 0 ∈ Set.Ioo xL xR ∧ 1 < p 1 then z2 (p 0) - z1 (p 0) else 0)) (p 2))
  have h1 := ambientIsotopic_graph_warpY hLR hMy hy1c hy2c hz1c hy1_bdy hy2_bdy hy1_in hy2_in
    (fun x hx => (hz1_in x hx).2) ({q | ∃ x ∈ Set.Icc xL xR, q = mkPt x (y1 x) (z1 x)} ∪ S_fixed)
  have himg1 : F1 '' ({q | ∃ x ∈ Set.Icc xL xR, q = mkPt x (y1 x) (z1 x)} ∪ S_fixed) =
      {q | ∃ x ∈ Set.Icc xL xR, q = mkPt x (y2 x) (z1 x)} ∪ S_fixed := image_graph_and_fixed
    (fun x hx => by
      by_cases hin : x ∈ Set.Ioo xL xR
      · have hz := (hz1_in x hin).2
        have hw1 : clamp01 (z1 x / z1 x) = 1 := by rw [div_self hz.ne]; exact clamp01_ge_one le_rfl
        ext i; fin_cases i <;> simp [F1, hin, hz, hw1]
        exact pwl1_at_a (hy1_in x hin).1.le (fun h => by linarith [(hy1_in x hin).1])
      · have heq : x = xL ∨ x = xR := by
          simp only [Set.mem_Ioo, not_and_or, not_lt] at hin
          rcases hin with h | h; exact Or.inl (le_antisymm h hx.1); exact Or.inr (le_antisymm hx.2 h)
        have hye : y1 x = 1 ∧ y2 x = 1 := by rcases heq with rfl | rfl <;> exact ⟨by tauto, by tauto⟩
        ext i; fin_cases i <;> simp [F1, hin, hye.1, hye.2, pwl1_self])
    (fun p hp => by
      rcases hfix p hp with hy | hz
      · ext i; fin_cases i <;> simp [F1, pwl1_le_lo hy]
      · ext i; fin_cases i <;> simp [F1, not_lt.mpr hz, pwl1_self])
  have h2 := ambientIsotopic_graph_warpZ hLR hMz hy2c hz1c hz2c hz1_bdy hz2_bdy
    (fun x hx => (hy2_in x hx).1) hz1_in hz2_in ({q | ∃ x ∈ Set.Icc xL xR, q = mkPt x (y2 x) (z1 x)} ∪ S_fixed)
  have himg2 : F2 '' ({q | ∃ x ∈ Set.Icc xL xR, q = mkPt x (y2 x) (z1 x)} ∪ S_fixed) =
      {q | ∃ x ∈ Set.Icc xL xR, q = mkPt x (y2 x) (z2 x)} ∪ S_fixed := image_graph_and_fixed
    (fun x hx => by
      by_cases hin : x ∈ Set.Ioo xL xR
      · have hy := (hy2_in x hin).1
        have hw1 : clamp01 ((y2 x - 1) / (y2 x - 1)) = 1 := by rw [div_self (by linarith)]; exact clamp01_ge_one le_rfl
        ext i; fin_cases i <;> simp [F2, hin, hy, hw1]
        exact pwl1_at_a (hz1_in x hin).1.le (fun h => by linarith [(hz1_in x hin).1])
      · have heq : x = xL ∨ x = xR := by
          simp only [Set.mem_Ioo, not_and_or, not_lt] at hin
          rcases hin with h | h; exact Or.inl (le_antisymm h hx.1); exact Or.inr (le_antisymm hx.2 h)
        have hze : z1 x = 0 ∧ z2 x = 0 := by rcases heq with rfl | rfl <;> exact ⟨by tauto, by tauto⟩
        ext i; fin_cases i <;> simp [F2, hin, hze.1, hze.2, pwl1_self])
    (fun p hp => by
      rcases hfix p hp with hy | hz
      · ext i; fin_cases i <;> simp [F2, not_lt.mpr hy, pwl1_self]
      · ext i; fin_cases i
        · rfl
        · rfl
        · change pwl1 (-Mz) 0 _ _ (p 2) = p 2
          by_cases hin : p 0 ∈ Set.Ioo xL xR ∧ 1 < p 1
          · simp only [if_eq_left hin]
            exact pwl1_of_hi_le (by linarith) (hz1_in (p 0) hin.1).2.le (fun h => by linarith [(hz1_in (p 0) hin.1).2]) hz
          · simp only [hin, ite_false, zero_mul, add_zero, pwl1_self])
  dsimp only at h1 h2
  change AmbientIsotopic _ (F1 '' _) at h1
  change AmbientIsotopic _ (F2 '' _) at h2
  rw [himg1] at h1; rw [himg2] at h2
  exact ambientIsotopic_trans h1 h2

end TightKnotC22b
