module

public import C22b.IsotopyElem
import C22b.IsotopyFan
import C22b.IsotopyTorusModel


@[expose] public section

open Real

namespace TightKnotC22b


noncomputable def pwl1 (lo hi a b x : ℝ) : ℝ :=
  if x ≤ lo then x
  else if x ≤ a then lo + ((b - lo) / (a - lo)) * (x - lo)
  else if x ≤ hi then b + ((hi - b) / (hi - a)) * (x - a)
  else x

lemma pwl1_le_lo {lo hi a b x : ℝ} (hx : x ≤ lo) : pwl1 lo hi a b x = x := by
  simp [pwl1, hx]

lemma pwl1_of_hi_le {lo hi a b x : ℝ} (hlo : lo < hi) (ha : a ≤ hi)
    (hhi_iff : a = hi → b = hi) (hx : hi ≤ x) : pwl1 lo hi a b x = x := by
  unfold pwl1; simp only [show ¬ x ≤ lo by linarith, ↓reduceIte]
  by_cases h2 : x ≤ a
  · have hxh : x = hi := le_antisymm (h2.trans ha) hx
    have hah : a = hi := le_antisymm ha (hxh ▸ h2)
    subst hxh hah; rw [hhi_iff rfl]; simp only [le_rfl, ↓reduceIte, div_self (sub_ne_zero.mpr hlo.ne')]; ring
  · simp only [h2, ↓reduceIte]
    split_ifs with h3
    · have hxh : x = hi := le_antisymm h3 hx
      subst hxh; rw [div_mul_cancel₀ _ (by linarith [not_le.mp h2] : x - a ≠ 0)]; ring
    · rfl

lemma pwl1_at_a {lo hi a b : ℝ} (hlo : lo ≤ a) (hlo_iff : a = lo → b = lo) : pwl1 lo hi a b a = b := by
  unfold pwl1
  by_cases hal : a ≤ lo
  · have heq := le_antisymm hal hlo; rw [heq]; simp [hlo_iff heq]
  · simp only [hal, le_rfl, ↓reduceIte]; rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt (not_le.mp hal)))]; ring

lemma pwl1_self {lo hi a x : ℝ} : pwl1 lo hi a a x = x := by
  unfold pwl1; split_ifs with h1 h2 h3
  · rfl
  · rw [div_self (by linarith : a - lo ≠ 0)]; ring
  · rw [div_self (by linarith : hi - a ≠ 0)]; ring
  · rfl

lemma pwl1_abs_sub_le {lo hi a b x : ℝ} (ha : a ≤ hi) : |pwl1 lo hi a b x - x| ≤ |b - a| := by
  unfold pwl1; split_ifs with h1 h2 h3
  · simp [abs_nonneg]
  · have hden : 0 < a - lo := sub_pos.mpr (lt_of_not_ge fun h => h1 (h2.trans h))
    have heq : lo + (b - lo) / (a - lo) * (x - lo) - x = (b - a) * ((x - lo) / (a - lo)) := by field_simp [hden.ne']; ring
    rw [heq, abs_mul, abs_of_nonneg (div_nonneg (by linarith) hden.le)]
    exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hden).mpr (by linarith))
  · have hden : 0 < hi - a := sub_pos.mpr (lt_of_le_of_ne ha fun h => by linarith [h ▸ h2, h ▸ h3])
    have heq : b + (hi - b) / (hi - a) * (x - a) - x = (b - a) * ((hi - x) / (hi - a)) := by field_simp [hden.ne']; ring
    rw [heq, abs_mul, abs_of_nonneg (div_nonneg (by linarith) hden.le)]
    exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hden).mpr (by linarith))
  · simp [abs_nonneg]

private lemma affine_seg_bounds {u v p q x : ℝ} (huv : u < v) (hpq : p < q) (hx1 : u < x) (hx2 : x ≤ v) :
    p < p + (q - p) / (v - u) * (x - u) ∧ p + (q - p) / (v - u) * (x - u) ≤ q := by
  have h1 : 0 < (q - p) / (v - u) * (x - u) := mul_pos (div_pos (sub_pos.mpr hpq) (sub_pos.mpr huv)) (sub_pos.mpr hx1)
  have h2 : (q - p) / (v - u) * (x - u) ≤ q - p := by
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right hx2 u) (div_nonneg (sub_pos.mpr hpq).le (sub_pos.mpr huv).le)
    rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr huv.ne')] at this
  exact ⟨by linarith, by linarith⟩

lemma pwl1_inv {lo hi a b x : ℝ} (_hlo : lo < hi) (ha : a ∈ Set.Icc lo hi) (hb : b ∈ Set.Icc lo hi)
    (hlo_iff : a = lo ↔ b = lo) (hhi_iff : a = hi ↔ b = hi) : pwl1 lo hi b a (pwl1 lo hi a b x) = x := by
  by_cases hal : a = lo
  · subst hal; rw [hlo_iff.mp rfl, pwl1_self, pwl1_self]
  · by_cases hah : a = hi
    · subst hah; rw [hhi_iff.mp rfl, pwl1_self, pwl1_self]
    · have ha1 : lo < a := lt_of_le_of_ne ha.1 (Ne.symm hal)
      have ha2 : a < hi := lt_of_le_of_ne ha.2 hah
      have hb1 : lo < b := lt_of_le_of_ne hb.1 (Ne.symm fun h => hal (hlo_iff.mpr h))
      have hb2 : b < hi := lt_of_le_of_ne hb.2 (fun h => hah (hhi_iff.mpr h))
      unfold pwl1; by_cases h1 : x ≤ lo
      · simp [h1]
      · by_cases h2 : x ≤ a
        · obtain ⟨hy1, hy2⟩ := affine_seg_bounds ha1 hb1 (not_le.mp h1) h2
          simp only [h1, h2, not_le.mpr hy1, hy2, ↓reduceIte]
          field_simp [sub_ne_zero.mpr hb1.ne', sub_ne_zero.mpr ha1.ne']; ring
        · by_cases h3 : x ≤ hi
          · obtain ⟨hy1, hy2⟩ := affine_seg_bounds ha2 hb2 (not_le.mp h2) h3
            simp only [h1, h2, h3, show ¬ b + (hi - b) / (hi - a) * (x - a) ≤ lo by linarith,
              not_le.mpr hy1, hy2, ↓reduceIte]
            field_simp [sub_ne_zero.mpr hb2.ne', sub_ne_zero.mpr ha2.ne']; ring
          · simp only [h1, h2, h3, ↓reduceIte, show ¬ x ≤ b by linarith]

private lemma continuousAt_if_le {α : Type*} [TopologicalSpace α] {f g p q : α → ℝ} {x₀ : α}
    (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀) (hp : ContinuousAt p x₀) (hq : ContinuousAt q x₀)
    (heq : p x₀ = q x₀ → f x₀ = g x₀) : ContinuousAt (fun x => if p x ≤ q x then f x else g x) x₀ := by
  rcases lt_trichotomy (p x₀) (q x₀) with hlt | hpeq | hgt
  · refine hf.congr ?_
    filter_upwards [(hp.prodMk hq).eventually ((isOpen_lt continuous_fst continuous_snd).mem_nhds hlt)] with x hx
    simp [hx.le]
  · rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hf.tendsto ε hε, Metric.tendsto_nhds.mp hg.tendsto ε hε] with x hfx hgx
    simp only [hpeq, le_rfl, ↓reduceIte]; split_ifs
    · exact hfx
    · rwa [heq hpeq]
  · refine hg.congr ?_
    filter_upwards [(hq.prodMk hp).eventually ((isOpen_lt continuous_fst continuous_snd).mem_nhds hgt)] with x hx
    simp [not_le.mpr hx]

lemma continuousAt_pwl1_of_interior {α : Type*} [TopologicalSpace α] {lo hi : ℝ} {a b : α → ℝ} {t₀ : α} {x₀ : ℝ}
    (ha_c : ContinuousAt a t₀) (hb_c : ContinuousAt b t₀) (ha1 : lo < a t₀) (ha2 : a t₀ < hi) :
    ContinuousAt (fun p : α × ℝ => pwl1 lo hi (a p.1) (b p.1) p.2) (t₀, x₀) := by
  have haF : ContinuousAt (fun p : α × ℝ => a p.1) (t₀, x₀) := ha_c.comp continuous_fst.continuousAt
  have hbF : ContinuousAt (fun p : α × ℝ => b p.1) (t₀, x₀) := hb_c.comp continuous_fst.continuousAt
  have hx : ContinuousAt (fun p : α × ℝ => p.2) (t₀, x₀) := continuous_snd.continuousAt
  have h2 : ContinuousAt (fun p : α × ℝ => lo + (b p.1 - lo) / (a p.1 - lo) * (p.2 - lo)) (t₀, x₀) :=
    continuousAt_const.add (((hbF.sub continuousAt_const).div (haF.sub continuousAt_const) (sub_ne_zero.mpr ha1.ne')).mul (hx.sub continuousAt_const))
  have h3 : ContinuousAt (fun p : α × ℝ => b p.1 + (hi - b p.1) / (hi - a p.1) * (p.2 - a p.1)) (t₀, x₀) :=
    hbF.add (((continuousAt_const.sub hbF).div (continuousAt_const.sub haF) (sub_ne_zero.mpr ha2.ne')).mul (hx.sub haF))
  have hc3 : ContinuousAt (fun p : α × ℝ => if p.2 ≤ hi then b p.1 + (hi - b p.1) / (hi - a p.1) * (p.2 - a p.1) else p.2) (t₀, x₀) :=
    continuousAt_if_le h3 hx hx continuousAt_const (fun heq => by dsimp only at heq; rw [heq, div_mul_cancel₀ _ (sub_ne_zero.mpr ha2.ne')]; ring)
  have hc2 : ContinuousAt (fun p : α × ℝ => if p.2 ≤ a p.1 then lo + (b p.1 - lo) / (a p.1 - lo) * (p.2 - lo)
      else if p.2 ≤ hi then b p.1 + (hi - b p.1) / (hi - a p.1) * (p.2 - a p.1) else p.2) (t₀, x₀) :=
    continuousAt_if_le h2 hc3 hx haF (fun heq => by dsimp only at heq; rw [heq, div_mul_cancel₀ _ (sub_ne_zero.mpr ha1.ne')]; simp only [ha2.le, ↓reduceIte]; ring)
  exact continuousAt_if_le hx hc2 hx continuousAt_const (fun heq => by dsimp only at heq; simp only [heq, ha1.le, ↓reduceIte]; ring)

lemma continuousAt_pwl1_of_squeeze {α : Type*} [TopologicalSpace α] {lo hi : ℝ} {a b : α → ℝ} {t₀ : α} {x₀ : ℝ}
    (ha_hi : ∀ t, a t ≤ hi) (hdiff : Filter.Tendsto (fun t => |b t - a t|) (nhds t₀) (nhds 0)) :
    ContinuousAt (fun p : α × ℝ => pwl1 lo hi (a p.1) (b p.1) p.2) (t₀, x₀) := by
  have hval0 : pwl1 lo hi (a t₀) (b t₀) x₀ = x₀ := by
    have h0 : |b t₀ - a t₀| = 0 := tendsto_nhds_unique (tendsto_const_nhds.mono_left (pure_le_nhds t₀)) (hdiff.mono_left (pure_le_nhds t₀))
    rw [show b t₀ = a t₀ by linarith [abs_eq_zero.mp h0]]; exact pwl1_self
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hU1 : {t : α | |b t - a t| < ε / 2} ∈ nhds t₀ := by
    filter_upwards [Metric.tendsto_nhds.mp hdiff (ε / 2) (half_pos hε)] with t ht; simpa [Real.dist_eq, abs_abs] using ht
  have hU2 : {x : ℝ | |x - x₀| < ε / 2} ∈ nhds x₀ := by
    filter_upwards [Metric.ball_mem_nhds x₀ (half_pos hε)] with x hx; simpa [Metric.mem_ball, Real.dist_eq] using hx
  have hmem : {t : α | |b t - a t| < ε / 2} ×ˢ {x : ℝ | |x - x₀| < ε / 2} ∈ nhds (t₀, x₀) := by
    rw [nhds_prod_eq]; exact Filter.prod_mem_prod hU1 hU2
  filter_upwards [hmem] with ⟨t, x⟩ ⟨ht, hx⟩
  change |b t - a t| < ε / 2 at ht; change |x - x₀| < ε / 2 at hx
  rw [Real.dist_eq, hval0]
  calc |pwl1 lo hi (a t) (b t) x - x₀| = |(pwl1 lo hi (a t) (b t) x - x) + (x - x₀)| := by ring_nf
    _ ≤ |pwl1 lo hi (a t) (b t) x - x| + |x - x₀| := abs_add_le _ _
    _ ≤ |b t - a t| + |x - x₀| := add_le_add (pwl1_abs_sub_le (lo := lo) (ha_hi t)) le_rfl
    _ < ε := by linarith


noncomputable def pwl2 (lo hi a1 a2 b1 b2 x : ℝ) : ℝ :=
  if x ≤ lo then x
  else if x ≤ a1 then lo + ((b1 - lo) / (a1 - lo)) * (x - lo)
  else if x ≤ a2 then b1 + ((b2 - b1) / (a2 - a1)) * (x - a1)
  else if x ≤ hi then b2 + ((hi - b2) / (hi - a2)) * (x - a2)
  else x

lemma pwl2_at_a1 {lo hi a1 a2 b1 b2 : ℝ} (h1 : lo < a1) : pwl2 lo hi a1 a2 b1 b2 a1 = b1 := by
  unfold pwl2; simp only [not_le.mpr h1, le_rfl, ↓reduceIte]; rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h1.ne')]; ring

lemma pwl2_at_a2 {lo hi a1 a2 b1 b2 : ℝ} (h1 : lo < a1) (h2 : a1 < a2) : pwl2 lo hi a1 a2 b1 b2 a2 = b2 := by
  unfold pwl2; simp only [show ¬ a2 ≤ lo by linarith, not_le.mpr h2, le_rfl, ↓reduceIte]
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h2.ne')]; ring

lemma pwl2_self {lo hi a1 a2 x : ℝ} (h1 : lo < a1) (h2 : a1 < a2) (h3 : a2 < hi) : pwl2 lo hi a1 a2 a1 a2 x = x := by
  unfold pwl2; split_ifs
  · rfl
  · rw [div_self (sub_ne_zero.mpr h1.ne')]; ring
  · rw [div_self (sub_ne_zero.mpr h2.ne')]; ring
  · rw [div_self (sub_ne_zero.mpr h3.ne')]; ring
  · rfl

lemma pwl2_le_lo {lo hi a1 a2 b1 b2 x : ℝ} (hx : x ≤ lo) : pwl2 lo hi a1 a2 b1 b2 x = x := by
  simp [pwl2, hx]

lemma pwl2_ge_hi {lo hi a1 a2 b1 b2 x : ℝ} (h1 : lo < a1) (h2 : a1 < a2) (h3 : a2 < hi) (hx : hi ≤ x) :
    pwl2 lo hi a1 a2 b1 b2 x = x := by
  unfold pwl2; simp only [show ¬ x ≤ lo by linarith, show ¬ x ≤ a1 by linarith, show ¬ x ≤ a2 by linarith, ↓reduceIte]
  split_ifs with h4
  · have heq : x = hi := le_antisymm h4 hx
    subst heq; rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h3.ne')]; ring
  · rfl

lemma pwl2_inv {lo hi a1 a2 b1 b2 x : ℝ}
    (ha1 : lo < a1) (ha2 : a1 < a2) (ha3 : a2 < hi) (hb1 : lo < b1) (hb2 : b1 < b2) (hb3 : b2 < hi) :
    pwl2 lo hi b1 b2 a1 a2 (pwl2 lo hi a1 a2 b1 b2 x) = x := by
  unfold pwl2; by_cases h0 : x ≤ lo
  · simp [h0]
  · by_cases h1 : x ≤ a1
    · obtain ⟨hy1, hy2⟩ := affine_seg_bounds ha1 hb1 (not_le.mp h0) h1
      simp only [h0, h1, not_le.mpr hy1, hy2, ↓reduceIte]
      field_simp [sub_ne_zero.mpr hb1.ne', sub_ne_zero.mpr ha1.ne']; ring
    · by_cases h2 : x ≤ a2
      · obtain ⟨hy1, hy2⟩ := affine_seg_bounds ha2 hb2 (not_le.mp h1) h2
        simp only [h0, h1, h2, show ¬ b1 + (b2 - b1) / (a2 - a1) * (x - a1) ≤ lo by linarith,
          not_le.mpr hy1, hy2, ↓reduceIte]
        field_simp [sub_ne_zero.mpr hb2.ne', sub_ne_zero.mpr ha2.ne']; ring
      · by_cases h3 : x ≤ hi
        · obtain ⟨hy1, hy2⟩ := affine_seg_bounds ha3 hb3 (not_le.mp h2) h3
          simp only [h0, h1, h2, h3, show ¬ b2 + (hi - b2) / (hi - a2) * (x - a2) ≤ lo by linarith,
            show ¬ b2 + (hi - b2) / (hi - a2) * (x - a2) ≤ b1 by linarith, not_le.mpr hy1, hy2, ↓reduceIte]
          field_simp [sub_ne_zero.mpr hb3.ne', sub_ne_zero.mpr ha3.ne']; ring
        · simp only [h0, h1, h2, h3, ↓reduceIte, show ¬ x ≤ b1 by linarith, show ¬ x ≤ b2 by linarith]

lemma continuous_pwl2 {α : Type*} [TopologicalSpace α] {lo hi : ℝ} {a1 a2 b1 b2 : α → ℝ}
    (ha1c : Continuous a1) (ha2c : Continuous a2) (hb1c : Continuous b1) (hb2c : Continuous b2)
    (h1 : ∀ t, lo < a1 t) (h2 : ∀ t, a1 t < a2 t) (h3 : ∀ t, a2 t < hi) :
    Continuous (fun p : α × ℝ => pwl2 lo hi (a1 p.1) (a2 p.1) (b1 p.1) (b2 p.1) p.2) := by
  have ha1 : Continuous (fun p : α × ℝ => a1 p.1) := ha1c.comp continuous_fst
  have ha2 : Continuous (fun p : α × ℝ => a2 p.1) := ha2c.comp continuous_fst
  have hb1 : Continuous (fun p : α × ℝ => b1 p.1) := hb1c.comp continuous_fst
  have hb2 : Continuous (fun p : α × ℝ => b2 p.1) := hb2c.comp continuous_fst
  have hx : Continuous (fun p : α × ℝ => p.2) := continuous_snd
  have hf1 : Continuous (fun p : α × ℝ => lo + (b1 p.1 - lo) / (a1 p.1 - lo) * (p.2 - lo)) :=
    continuous_const.add (((hb1.sub continuous_const).div (ha1.sub continuous_const) fun p => sub_ne_zero.mpr (h1 p.1).ne').mul (hx.sub continuous_const))
  have hf2 : Continuous (fun p : α × ℝ => b1 p.1 + (b2 p.1 - b1 p.1) / (a2 p.1 - a1 p.1) * (p.2 - a1 p.1)) :=
    hb1.add (((hb2.sub hb1).div (ha2.sub ha1) fun p => sub_ne_zero.mpr (h2 p.1).ne').mul (hx.sub ha1))
  have hf3 : Continuous (fun p : α × ℝ => b2 p.1 + (hi - b2 p.1) / (hi - a2 p.1) * (p.2 - a2 p.1)) :=
    hb2.add (((continuous_const.sub hb2).div (continuous_const.sub ha2) fun p => sub_ne_zero.mpr (h3 p.1).ne').mul (hx.sub ha2))
  have hc3 : Continuous (fun p : α × ℝ => if p.2 ≤ hi then b2 p.1 + (hi - b2 p.1) / (hi - a2 p.1) * (p.2 - a2 p.1) else p.2) :=
    Continuous.if_le hf3 hx hx continuous_const (fun p hp => by rw [hp, div_mul_cancel₀ _ (sub_ne_zero.mpr (h3 p.1).ne')]; ring)
  have hc2 : Continuous (fun p : α × ℝ => if p.2 ≤ a2 p.1 then b1 p.1 + (b2 p.1 - b1 p.1) / (a2 p.1 - a1 p.1) * (p.2 - a1 p.1)
      else if p.2 ≤ hi then b2 p.1 + (hi - b2 p.1) / (hi - a2 p.1) * (p.2 - a2 p.1) else p.2) :=
    Continuous.if_le hf2 hc3 hx ha2 (fun p hp => by rw [hp, div_mul_cancel₀ _ (sub_ne_zero.mpr (h2 p.1).ne')]; simp only [(h3 p.1).le, ↓reduceIte]; ring)
  have hc1 : Continuous (fun p : α × ℝ => if p.2 ≤ a1 p.1 then lo + (b1 p.1 - lo) / (a1 p.1 - lo) * (p.2 - lo)
      else if p.2 ≤ a2 p.1 then b1 p.1 + (b2 p.1 - b1 p.1) / (a2 p.1 - a1 p.1) * (p.2 - a1 p.1)
      else if p.2 ≤ hi then b2 p.1 + (hi - b2 p.1) / (hi - a2 p.1) * (p.2 - a2 p.1) else p.2) :=
    Continuous.if_le hf1 hc2 hx ha1 (fun p hp => by rw [hp, div_mul_cancel₀ _ (sub_ne_zero.mpr (h1 p.1).ne')]; simp only [(h2 p.1).le, ↓reduceIte]; ring)
  exact Continuous.if_le hx hc1 hx continuous_const (fun p hp => by simp only [hp, (h1 p.1).le, ↓reduceIte]; ring)

end TightKnotC22b
