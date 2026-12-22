module

public import C22b.IsotopyGraph
public import C22b.IsotopyCapBodyC


@[expose] public section

open Real

namespace TightKnotC22b

private lemma cvx_Ioo {s lo hi x y : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hx : lo < x ∧ x < hi) (hy : lo < y ∧ y < hi) :
    lo < (1 - s) * x + s * y ∧ (1 - s) * x + s * y < hi := by
  rcases eq_or_lt_of_le hs0 with rfl | hp
  · simpa using hx
  · exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_pos.mpr hx.1).le, mul_pos hp (sub_pos.mpr hy.1)],
           by nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_pos.mpr hx.2).le, mul_pos hp (sub_pos.mpr hy.2)]⟩

noncomputable def negZ (p : R3) : R3 := mkPt (p 0) (p 1) (-p 2)

lemma continuous_negZ : Continuous negZ :=
  continuous_toLp3 (continuous_proj3 0) (continuous_proj3 1) (continuous_proj3 2).neg

lemma negZ_invol (p : R3) : negZ (negZ p) = p := by ext i; fin_cases i <;> simp [negZ]

lemma continuousAt_toLp3 {α : Type*} [TopologicalSpace α] {f0 f1 f2 : α → ℝ} {a : α}
    (h0 : ContinuousAt f0 a) (h1 : ContinuousAt f1 a) (h2 : ContinuousAt f2 a) :
    ContinuousAt (fun x => WithLp.toLp 2 ![f0 x, f1 x, f2 x]) a := by
  let e0 : R3 := mkPt 1 0 0; let e1 : R3 := mkPt 0 1 0; let e2 : R3 := mkPt 0 0 1
  have hfn : (fun x => WithLp.toLp 2 ![f0 x, f1 x, f2 x]) = fun x => (f0 x • e0 + f1 x • e1) + f2 x • e2 := by
    ext x i; fin_cases i <;> simp [e0, e1, e2]
  rw [hfn]; exact ((h0.smul continuousAt_const).add (h1.smul continuousAt_const)).add (h2.smul continuousAt_const)

noncomputable def tBot (p : R3) : ℝ := if p 1 < -(1 : ℝ) / 20 then p 0 / (-p 1) else 0
noncomputable def etaBot (y : ℝ) : ℝ := clamp01 ((-y - (1 : ℝ) / 20) * 20)

lemma continuous_etaBot : Continuous etaBot :=
  continuous_clamp01.comp (((continuous_id.neg).sub continuous_const).mul continuous_const)

lemma etaBot_bounds (y : ℝ) : 0 ≤ etaBot y ∧ etaBot y ≤ 1 := clamp01_bounds _
lemma etaBot_ge_neg20 {y : ℝ} (hy : -(1 : ℝ) / 20 ≤ y) : etaBot y = 0 := clamp01_le_zero (by linarith)
lemma etaBot_le_neg10 {y : ℝ} (hy : y ≤ -(1 : ℝ) / 10) : etaBot y = 1 := clamp01_ge_one (by linarith)

lemma continuousAt_tBot {p₀ : R3} (hy : p₀ 1 < -(1 : ℝ) / 20) : ContinuousAt tBot p₀ := by
  have hc : ContinuousAt (fun p : R3 => p 0 / (-p 1)) p₀ :=
    (continuous_proj3 0).continuousAt.div (continuous_proj3 1).neg.continuousAt (by show -p₀ 1 ≠ 0; linarith)
  refine hc.congr ?_
  filter_upwards [(isOpen_lt (continuous_proj3 1) continuous_const).mem_nhds hy] with p hp
  unfold tBot; simp only [hp, ↓reduceIte]

lemma pwl1_gt_lo {lo hi a b x : ℝ} (hx : lo < x)
    (ha1 : lo < a) (ha2 : a < hi) (hb1 : lo < b) (hb2 : b < hi) : lo < pwl1 lo hi a b x := by
  unfold pwl1; simp only [not_le.mpr hx, ↓reduceIte]; split_ifs with h1 h2
  · linarith [mul_pos (div_pos (sub_pos.mpr hb1) (sub_pos.mpr ha1)) (sub_pos.mpr hx)]
  · linarith [mul_pos (div_pos (sub_pos.mpr hb2) (sub_pos.mpr ha2)) (show 0 < x - a by linarith)]
  · linarith

lemma pwl2_gt_lo {lo hi a1 a2 b1 b2 x : ℝ} (hx : lo < x)
    (ha1 : lo < a1) (ha2 : a1 < a2) (ha3 : a2 < hi) (hb1 : lo < b1) (hb2 : b1 < b2) (hb3 : b2 < hi) :
    lo < pwl2 lo hi a1 a2 b1 b2 x := by
  unfold pwl2; simp only [not_le.mpr hx, ↓reduceIte]; split_ifs with h1 h2 h3
  · linarith [mul_pos (div_pos (sub_pos.mpr hb1) (sub_pos.mpr ha1)) (sub_pos.mpr hx)]
  · linarith [mul_pos (div_pos (sub_pos.mpr hb2) (sub_pos.mpr ha2)) (show 0 < x - a1 by linarith)]
  · linarith [mul_pos (div_pos (sub_pos.mpr hb3) (sub_pos.mpr ha3)) (show 0 < x - a2 by linarith)]
  · linarith

lemma tBot_of_slope {t w z : ℝ} (hw : (1 : ℝ) / 10 ≤ w) :
    tBot (WithLp.toLp 2 ![t * w, -w, z]) = t := by
  unfold tBot; change (if -w < -(1 : ℝ) / 20 then (t * w) / (-(-w)) else 0) = t
  simp only [show -w < -(1 : ℝ) / 20 by linarith, ↓reduceIte, neg_neg, mul_div_cancel_right₀ _ (by linarith : w ≠ 0)]

lemma botWedge_radial_roundtrip {w1 w2 : R3 → ℝ} {p : R3} (h10 : p 1 < -(1 : ℝ) / 10)
    (hw1_gt : (1 : ℝ) / 10 < w1 p)
    (hw2_eq : w2 (mkPt ((w1 p / (-p 1)) * p 0) (-w1 p) (p 2)) = -p 1) :
    let q := mkPt ((w1 p / (-p 1)) * p 0) (-w1 p) (p 2)
    tBot q = tBot p ∧ q 1 < -(1 : ℝ) / 20 ∧
      (if q 1 < -(1 : ℝ) / 20 then mkPt ((w2 q / (-q 1)) * q 0) (-w2 q) (q 2) else q) = p := by
  have h20 : p 1 < -(1 : ℝ) / 20 := by linarith
  set q := mkPt ((w1 p / (-p 1)) * p 0) (-w1 p) (p 2)
  have hq20 : q 1 < -(1 : ℝ) / 20 := by change -w1 p < -(1 : ℝ) / 20; linarith
  have ht_eq : tBot q = tBot p := by
    unfold tBot; simp only [hq20, h20, ↓reduceIte]
    change ((w1 p / (-p 1)) * p 0) / (-(-w1 p)) = p 0 / (-p 1)
    field_simp [(by linarith : w1 p ≠ 0), (by linarith : -p 1 ≠ 0)]
  refine ⟨ht_eq, hq20, ?_⟩
  simp only [hq20, ↓reduceIte, hw2_eq]
  ext i; fin_cases i
  · change (-p 1 / -(-w1 p)) * ((w1 p / -p 1) * p 0) = p 0
    rw [neg_neg, ← mul_assoc, div_mul_div_comm, mul_comm (-p 1) (w1 p),
      div_self (mul_ne_zero (by linarith) (by linarith)), one_mul]
  · change -(-p 1) = p 1; ring
  · rfl


lemma botWedge_warpZ_pos {z1 z2 : ℝ → ℝ} (hz1c : Continuous z1) (hz2c : Continuous z2)
    (hz1_0 : z1 (-2) = 0 ∧ z1 0 = 0 ∧ z1 2 = 0) (hz2_0 : z2 (-2) = 0 ∧ z2 0 = 0 ∧ z2 2 = 0)
    (hz1_in : ∀ t ∈ Set.Ioo (-2 : ℝ) 2, t ≠ 0 → 0 < z1 t ∧ z1 t < 50)
    (hz2_in : ∀ t ∈ Set.Ioo (-2 : ℝ) 2, t ≠ 0 → 0 < z2 t ∧ z2 t < 50) (S : Set R3) :
    let F : R3 → R3 := fun p =>
      let act := p 1 < -(1 : ℝ) / 20 ∧ tBot p ∈ Set.Ioo (-2 : ℝ) 2 ∧ tBot p ≠ 0
      let a := if act then z1 (tBot p) else 0
      let b := a + etaBot (p 1) * (if act then z2 (tBot p) - z1 (tBot p) else 0)
      WithLp.toLp 2 ![p 0, p 1, pwl1 0 50 a b (p 2)]
    AmbientIsotopic S (F '' S) := by
  intro F
  let act : R3 → Prop := fun p => p 1 < -(1 : ℝ) / 20 ∧ tBot p ∈ Set.Ioo (-2 : ℝ) 2 ∧ tBot p ≠ 0
  let a : R3 → ℝ := fun p => if act p then z1 (tBot p) else 0
  let b : R3 → ℝ := fun p => a p + etaBot (p 1) * (if act p then z2 (tBot p) - z1 (tBot p) else 0)
  let bs : ℝ → R3 → ℝ := fun s p => (1 - s) * a p + s * b p
  have hab_in : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ p, act p → (0 < a p ∧ a p < 50) ∧ (0 < bs s p ∧ bs s p < 50) := fun s hs p hp => by
    have h1 := hz1_in (tBot p) hp.2.1 hp.2.2; have h2 := hz2_in (tBot p) hp.2.1 hp.2.2; have he := etaBot_bounds (p 1)
    have ha : 0 < a p ∧ a p < 50 := by dsimp [a]; simp only [hp, ↓reduceIte]; exact h1
    have hbeq : b p = (1 - etaBot (p 1)) * z1 (tBot p) + etaBot (p 1) * z2 (tBot p) := by dsimp [b, a]; simp only [hp, ↓reduceIte]; ring
    exact ⟨ha, cvx_Ioo hs.1 hs.2 ha (hbeq ▸ cvx_Ioo he.1 he.2 h1 h2)⟩
  have ha_le : ∀ p, a p ≤ 50 := fun p => by
    by_cases hp : act p
    · exact (hab_in 0 ⟨le_rfl, zero_le_one⟩ p hp).1.2.le
    · dsimp [a]; simp [hp]
  have hbs_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ p, bs s p ≤ 50 := fun s hs p => by
    by_cases hp : act p
    · exact (hab_in s hs p hp).2.2.le
    · dsimp [bs, a, b]; simp [hp]
  have hdiff_le : ∀ p : R3, |b p - a p| ≤ if act p then etaBot (p 1) * |z2 (tBot p) - z1 (tBot p)| else 0 := fun p => by
    dsimp [b, a]; split_ifs with h
    · rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (etaBot_bounds (p 1)).1]
    · simp
  have hdiff_tendsto : ∀ p₀ : R3, ¬ act p₀ → Filter.Tendsto (fun p => |b p - a p|) (nhds p₀) (nhds 0) := fun p₀ hnot => by
    by_cases hy_gt : -(1 : ℝ) / 20 < p₀ 1
    · refine tendsto_const_nhds.congr' (Filter.EventuallyEq.symm ?_)
      filter_upwards [(isOpen_lt continuous_const (continuous_proj3 1)).mem_nhds hy_gt] with p hp
      exact le_antisymm (by simpa [show ¬ act p from fun h => by linarith [h.1]] using hdiff_le p) (abs_nonneg _)
    · by_cases hy_eq : p₀ 1 = -(1 : ℝ) / 20
      · have hc : ContinuousAt (fun p : R3 => etaBot (p 1) * 100) p₀ :=
          (continuous_etaBot.comp (continuous_proj3 1)).continuousAt.mul continuousAt_const
        refine squeeze_zero_norm' (a := fun p => etaBot (p 1) * 100) ?_
          (by simpa only [hy_eq, etaBot_ge_neg20 le_rfl, zero_mul] using hc.tendsto)
        filter_upwards with p; rw [Real.norm_eq_abs, abs_abs]; refine (hdiff_le p).trans ?_
        split_ifs with hp
        · have h1 := hz1_in (tBot p) hp.2.1 hp.2.2; have h2 := hz2_in (tBot p) hp.2.1 hp.2.2
          exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (etaBot_bounds (p 1)).1
        · exact mul_nonneg (etaBot_bounds (p 1)).1 (by norm_num)
      · have htC := continuousAt_tBot (lt_of_le_of_ne (not_lt.mp hy_gt) hy_eq)
        by_cases hfar : tBot p₀ < -2 ∨ 2 < tBot p₀
        · have hopen : IsOpen {t : ℝ | t < -2 ∨ 2 < t} :=
            (isOpen_lt continuous_id continuous_const).union (isOpen_lt continuous_const continuous_id)
          refine tendsto_const_nhds.congr' (Filter.EventuallyEq.symm ?_)
          filter_upwards [htC.eventually (hopen.mem_nhds hfar)] with p hp
          have hn : ¬ act p := fun h => hp.elim (fun h1 => by linarith [h.2.1.1]) (fun h2 => by linarith [h.2.1.2])
          exact le_antisymm (by simpa [hn] using hdiff_le p) (abs_nonneg _)
        · have hzero : tBot p₀ = -2 ∨ tBot p₀ = 0 ∨ tBot p₀ = 2 := by
            push Not at hfar; by_cases h0 : tBot p₀ = 0; · exact Or.inr (Or.inl h0)
            by_cases hm : tBot p₀ = -2; · exact Or.inl hm
            by_cases hp : tBot p₀ = 2; · exact Or.inr (Or.inr hp)
            exact absurd ⟨lt_of_le_of_ne (not_lt.mp hy_gt) hy_eq, ⟨lt_of_le_of_ne hfar.1 (Ne.symm hm), lt_of_le_of_ne hfar.2 hp⟩, h0⟩ hnot
          have hv0 : |z2 (tBot p₀) - z1 (tBot p₀)| = 0 := by
            rcases hzero with h | h | h <;> simp [h, hz1_0.1, hz1_0.2.1, hz1_0.2.2, hz2_0.1, hz2_0.2.1, hz2_0.2.2]
          have htend : Filter.Tendsto (fun p => |z2 (tBot p) - z1 (tBot p)|) (nhds p₀) (nhds 0) := by
            have h0 := (((hz2c.continuousAt.comp htC).sub (hz1c.continuousAt.comp htC)).abs).tendsto
            simpa [Function.comp, hv0] using h0
          refine squeeze_zero_norm' (a := fun p => |z2 (tBot p) - z1 (tBot p)|) ?_ htend
          filter_upwards with p; rw [Real.norm_eq_abs, abs_abs]; refine (hdiff_le p).trans ?_
          split_ifs
          · exact mul_le_of_le_one_left (abs_nonneg _) (etaBot_bounds (p 1)).2
          · exact abs_nonneg _
  have hact_open : IsOpen {p : R3 | act p} := isOpen_iff_mem_nhds.mpr fun p₀ hp₀ => by
    have htC := continuousAt_tBot hp₀.1
    filter_upwards [(isOpen_lt (continuous_proj3 1) continuous_const).mem_nhds hp₀.1,
      htC.eventually (isOpen_Ioo.mem_nhds hp₀.2.1), htC.eventually (isOpen_ne.mem_nhds hp₀.2.2)] with p h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hcont_ab : ∀ p₀, act p₀ → ContinuousAt a p₀ ∧ ContinuousAt b p₀ := fun p₀ hp₀ => by
    have htC := continuousAt_tBot hp₀.1
    have haC : ContinuousAt a p₀ := (hz1c.continuousAt.comp htC).congr (by filter_upwards [hact_open.mem_nhds hp₀] with p hp; dsimp [a]; simp [hp])
    have hdC : ContinuousAt (fun p => if act p then z2 (tBot p) - z1 (tBot p) else 0) p₀ :=
      ((hz2c.continuousAt.comp htC).sub (hz1c.continuousAt.comp htC)).congr (by filter_upwards [hact_open.mem_nhds hp₀] with p hp; simp [hp])
    exact ⟨haC, haC.add ((continuous_etaBot.comp (continuous_proj3 1)).continuousAt.mul hdC)⟩
  let H : ℝ → R3 → R3 := fun s p => mkPt (p 0) (p 1) (pwl1 0 50 (a p) (bs s p) (p 2))
  let G : ℝ → R3 → R3 := fun s p => mkPt (p 0) (p 1) (pwl1 0 50 (bs s p) (a p) (p 2))
  have hHc : Continuous (Function.uncurry H) :=
    continuous_toLp3 ((continuous_proj3 0).comp continuous_snd) ((continuous_proj3 1).comp continuous_snd)
      (continuous_iff_continuousAt.mpr fun ⟨t₀, p₀⟩ => by
        by_cases hp : act p₀
        · have hab := hcont_ab p₀ hp
          have ha_at : ContinuousAt (fun q : ℝ × R3 => a q.2) (t₀, p₀) := ContinuousAt.comp (g := a) hab.1 continuous_snd.continuousAt
          have hb_at : ContinuousAt (fun q : ℝ × R3 => b q.2) (t₀, p₀) := ContinuousAt.comp (g := b) hab.2 continuous_snd.continuousAt
          have hbs_at : ContinuousAt (fun q : ℝ × R3 => bs q.1 q.2) (t₀, p₀) :=
            ((continuousAt_const.sub continuous_fst.continuousAt).mul ha_at).add (continuous_fst.continuousAt.mul hb_at)
          have h1 := (hab_in 0 ⟨le_rfl, zero_le_one⟩ p₀ hp).1
          exact (continuousAt_pwl1_of_interior ha_at hbs_at h1.1 h1.2).comp
            (f := fun q : ℝ × R3 => (q, q.2 2)) (continuous_id.prodMk ((continuous_proj3 2).comp continuous_snd)).continuousAt
        · have hdt : Filter.Tendsto (fun q : ℝ × R3 => |bs q.1 q.2 - a q.2|) (nhds (t₀, p₀)) (nhds 0) := by
            have h1 : Filter.Tendsto (fun q : ℝ × R3 => |q.1| * |b q.2 - a q.2|) (nhds (t₀, p₀)) (nhds (|t₀| * 0)) :=
              (continuous_fst.abs.continuousAt (x := (t₀, p₀))).tendsto.mul
                ((hdiff_tendsto p₀ hp).comp (continuous_snd.continuousAt (x := (t₀, p₀))).tendsto)
            rw [mul_zero] at h1; exact h1.congr fun q => by dsimp [bs]; rw [show (1 - q.1) * a q.2 + q.1 * b q.2 - a q.2 = q.1 * (b q.2 - a q.2) by ring, abs_mul]
          exact (continuousAt_pwl1_of_squeeze (fun q : ℝ × R3 => ha_le q.2) hdt).comp
            (f := fun q : ℝ × R3 => (q, q.2 2)) (continuous_id.prodMk ((continuous_proj3 2).comp continuous_snd)).continuousAt)
  have hGc : ∀ s ∈ Set.Icc (0 : ℝ) 1, Continuous (G s) := fun s hs =>
    continuous_toLp3 (continuous_proj3 0) (continuous_proj3 1) (continuous_iff_continuousAt.mpr fun p₀ => by
      by_cases hp : act p₀
      · have hab := hcont_ab p₀ hp; have hbi := (hab_in s hs p₀ hp).2
        have hbs_at : ContinuousAt (fun p => bs s p) p₀ := (continuousAt_const.mul hab.1).add (continuousAt_const.mul hab.2)
        exact (continuousAt_pwl1_of_interior hbs_at hab.1 hbi.1 hbi.2).comp
          (f := fun p : R3 => (p, p 2)) (continuous_id.prodMk (continuous_proj3 2)).continuousAt
      · have hdt : Filter.Tendsto (fun p : R3 => |a p - bs s p|) (nhds p₀) (nhds 0) := by
          have h1 := (tendsto_const_nhds (x := |s|)).mul (hdiff_tendsto p₀ hp); rw [mul_zero] at h1
          exact h1.congr fun p => by dsimp [bs]; rw [show a p - ((1 - s) * a p + s * b p) = -(s * (b p - a p)) by ring, abs_neg, abs_mul]
        exact (continuousAt_pwl1_of_squeeze (fun p : R3 => hbs_le s hs p) hdt).comp
          (f := fun p : R3 => (p, p 2)) (continuous_id.prodMk (continuous_proj3 2)).continuousAt)
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ p : R3, a p ∈ Set.Icc 0 50 ∧ bs s p ∈ Set.Icc 0 50 ∧
      (a p = 0 ↔ bs s p = 0) ∧ (a p = 50 ↔ bs s p = 50) := fun s hs p => by
    by_cases hp : act p
    · have hi := hab_in s hs p hp
      exact ⟨⟨hi.1.1.le, hi.1.2.le⟩, ⟨hi.2.1.le, hi.2.2.le⟩, ⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
    · have h0 : a p = 0 ∧ bs s p = 0 := ⟨by dsimp [a]; simp [hp], by dsimp [bs, a, b]; simp [hp]⟩
      rw [h0.1, h0.2]; exact ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩, Iff.rfl, Iff.rfl⟩
  have hkeep : ∀ (s : ℝ) (p q : R3), q 0 = p 0 → q 1 = p 1 → a q = a p ∧ bs s q = bs s p := fun s p q h0 h1 => by
    have ht : tBot q = tBot p := by unfold tBot; rw [h0, h1]
    have ha : act q ↔ act p := by dsimp [act]; rw [h1, ht]
    exact ⟨by dsimp [a]; simp only [ha, ht], by dsimp [bs, b, a]; simp only [h1, ha, ht]⟩
  have h1 : H 1 = F := by ext p i; dsimp [H, F, bs, a, b, act]; simp only [sub_self, zero_mul, one_mul, zero_add]
  exact h1 ▸ ambientIsotopic_of_family H G hHc hGc
    (fun p => by ext i; fin_cases i <;> simp [H, bs, pwl1_self])
    (fun s hs p => by
      have hm := hmem s hs p; have hk := hkeep s p (H s p) rfl rfl
      ext i; fin_cases i <;> [rfl; rfl; (change pwl1 0 50 (bs s (H s p)) (a (H s p)) (pwl1 0 50 (a p) (bs s p) (p 2)) = p 2; rw [hk.1, hk.2]; exact pwl1_inv (by norm_num) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2)])
    (fun s hs p => by
      have hm := hmem s hs p; have hk := hkeep s p (G s p) rfl rfl
      ext i; fin_cases i <;> [rfl; rfl; (change pwl1 0 50 (a (G s p)) (bs s (G s p)) (pwl1 0 50 (bs s p) (a p) (p 2)) = p 2; rw [hk.1, hk.2]; exact pwl1_inv (by norm_num) hm.2.1 hm.1 hm.2.2.1.symm hm.2.2.2.symm)]) S


noncomputable def tClamp6 (p : R3) : ℝ := max (-(1 : ℝ) / 6) (min ((1 : ℝ) / 6) (tBot p))

lemma tClamp6_mem (p : R3) : tClamp6 p ∈ Set.Icc (-(1 : ℝ) / 6) ((1 : ℝ) / 6) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma continuousAt_tClamp6 {p₀ : R3} (hy : p₀ 1 < -(1 : ℝ) / 20) : ContinuousAt tClamp6 p₀ :=
  continuousAt_const.max (continuousAt_const.min (continuousAt_tBot hy))

lemma botWedge_warpW_center {a1 a2 b1 b2 : ℝ → ℝ}
    (ha1c : Continuous a1) (ha2c : Continuous a2) (hb1c : Continuous b1) (hb2c : Continuous b2)
    (ha_ord : ∀ t ∈ Set.Icc (-(1 : ℝ) / 6) ((1 : ℝ) / 6), (1 : ℝ) / 10 < a1 t ∧ a1 t < a2 t ∧ a2 t < 200)
    (hb_ord : ∀ t ∈ Set.Icc (-(1 : ℝ) / 6) ((1 : ℝ) / 6), (1 : ℝ) / 10 < b1 t ∧ b1 t < b2 t ∧ b2 t < 200)
    (S : Set R3) :
    let F : R3 → R3 := fun p =>
      let tc := tClamp6 p; let w' := pwl2 ((1 : ℝ) / 10) 200 (a1 tc) (a2 tc) (b1 tc) (b2 tc) (-p 1)
      if p 1 < -(1 : ℝ) / 20 then WithLp.toLp 2 ![(w' / (-p 1)) * p 0, -w', p 2] else p
    AmbientIsotopic S (F '' S) := by
  intro F
  let bs1 : ℝ → ℝ → ℝ := fun s t => (1 - s) * a1 t + s * b1 t
  let bs2 : ℝ → ℝ → ℝ := fun s t => (1 - s) * a2 t + s * b2 t
  let wMap : ℝ → R3 → ℝ := fun s p => pwl2 ((1 : ℝ) / 10) 200 (a1 (tClamp6 p)) (a2 (tClamp6 p)) (bs1 s (tClamp6 p)) (bs2 s (tClamp6 p)) (-p 1)
  let wInv : ℝ → R3 → ℝ := fun s p => pwl2 ((1 : ℝ) / 10) 200 (bs1 s (tClamp6 p)) (bs2 s (tClamp6 p)) (a1 (tClamp6 p)) (a2 (tClamp6 p)) (-p 1)
  let H : ℝ → R3 → R3 := fun s p => if p 1 < -(1 : ℝ) / 20 then mkPt ((wMap s p / (-p 1)) * p 0) (-wMap s p) (p 2) else p
  let G : ℝ → R3 → R3 := fun s p => if p 1 < -(1 : ℝ) / 20 then mkPt ((wInv s p / (-p 1)) * p 0) (-wInv s p) (p 2) else p
  have hcl_c : Continuous (fun t : ℝ => max (-(1 : ℝ) / 6) (min ((1 : ℝ) / 6) t)) := continuous_const.max (continuous_const.min continuous_id)
  have hcl_m : ∀ t : ℝ, max (-(1 : ℝ) / 6) (min ((1 : ℝ) / 6) t) ∈ Set.Icc (-(1 : ℝ) / 6) ((1 : ℝ) / 6) :=
    fun t => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hbs_ord : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (-(1 : ℝ) / 6) ((1 : ℝ) / 6),
      (1 : ℝ) / 10 < bs1 s t ∧ bs1 s t < bs2 s t ∧ bs2 s t < 200 := fun s hs t ht => by
    have ha := ha_ord t ht; have hb := hb_ord t ht
    have h1 := cvx_Ioo hs.1 hs.2 ⟨ha.1, ha.2.1.trans ha.2.2⟩ ⟨hb.1, hb.2.1.trans hb.2.2⟩
    have h2 := cvx_Ioo hs.1 hs.2 ⟨ha.1.trans ha.2.1, ha.2.2⟩ ⟨hb.1.trans hb.2.1, hb.2.2⟩
    have hd := (cvx_Ioo hs.1 hs.2 ⟨sub_pos.mpr ha.2.1, show a2 t - a1 t < 400 by linarith⟩
      ⟨sub_pos.mpr hb.2.1, show b2 t - b1 t < 400 by linarith⟩).1
    exact ⟨h1.1, by dsimp [bs1, bs2]; linarith, h2.2⟩
  have hrad_id : ∀ (w : R3 → ℝ) (p : R3), (-(1 : ℝ) / 10 ≤ p 1 → w p = -p 1) → -(1 : ℝ) / 10 ≤ p 1 →
      (if p 1 < -(1 : ℝ) / 20 then mkPt ((w p / (-p 1)) * p 0) (-w p) (p 2) else p) = p := fun w p hw hp => by
    by_cases hlt : p 1 < -(1 : ℝ) / 20
    · simp only [hlt, ↓reduceIte, hw hp, div_self (by linarith : -p 1 ≠ 0), one_mul, neg_neg]; ext i; fin_cases i <;> rfl
    · simp [hlt]
  have hH_id : ∀ s p, -(1 : ℝ) / 10 ≤ p 1 → H s p = p := fun s p => hrad_id (wMap s) p fun hp => pwl2_le_lo (by linarith)
  have hG_id : ∀ s p, -(1 : ℝ) / 10 ≤ p 1 → G s p = p := fun s p => hrad_id (wInv s) p fun hp => pwl2_le_lo (by linarith)
  have hHc : Continuous (Function.uncurry H) := continuous_iff_continuousAt.mpr fun ⟨s₀, p₀⟩ => by
    by_cases h10 : -(1 : ℝ) / 10 < p₀ 1
    · exact continuous_snd.continuousAt.congr (by filter_upwards [(isOpen_lt continuous_const ((continuous_proj3 1).comp continuous_snd)).mem_nhds h10] with q hq; exact (hH_id q.1 q.2 hq.le).symm)
    · have h20 : p₀ 1 < -(1 : ℝ) / 20 := by linarith
      have hpwl_c : Continuous (fun p : (ℝ × ℝ) × ℝ => pwl2 ((1 : ℝ) / 10) 200
          (a1 (max (-(1 : ℝ) / 6) (min ((1 : ℝ) / 6) p.1.2))) (a2 (max (-(1 : ℝ) / 6) (min ((1 : ℝ) / 6) p.1.2)))
          (bs1 p.1.1 (max (-(1 : ℝ) / 6) (min ((1 : ℝ) / 6) p.1.2))) (bs2 p.1.1 (max (-(1 : ℝ) / 6) (min ((1 : ℝ) / 6) p.1.2))) p.2) :=
        continuous_pwl2 (ha1c.comp (hcl_c.comp continuous_snd)) (ha2c.comp (hcl_c.comp continuous_snd))
          (((continuous_const.sub continuous_fst).mul (ha1c.comp (hcl_c.comp continuous_snd))).add (continuous_fst.mul (hb1c.comp (hcl_c.comp continuous_snd))))
          (((continuous_const.sub continuous_fst).mul (ha2c.comp (hcl_c.comp continuous_snd))).add (continuous_fst.mul (hb2c.comp (hcl_c.comp continuous_snd))))
          (fun u => (ha_ord _ (hcl_m u.2)).1) (fun u => (ha_ord _ (hcl_m u.2)).2.1) (fun u => (ha_ord _ (hcl_m u.2)).2.2)
      have hwC : ContinuousAt (fun q : ℝ × R3 => wMap q.1 q.2) (s₀, p₀) :=
        hpwl_c.continuousAt.comp ((continuous_fst.continuousAt.prodMk (ContinuousAt.comp (g := tBot) (continuousAt_tBot h20) continuous_snd.continuousAt)).prodMk
          (((continuous_proj3 1).comp continuous_snd).neg.continuousAt))
      exact (continuousAt_toLp3 ((hwC.div (((continuous_proj3 1).comp continuous_snd).neg.continuousAt) (by show -p₀ 1 ≠ 0; linarith)).mul
        ((continuous_proj3 0).comp continuous_snd).continuousAt) hwC.neg ((continuous_proj3 2).comp continuous_snd).continuousAt).congr
        (by filter_upwards [(isOpen_lt ((continuous_proj3 1).comp continuous_snd) continuous_const).mem_nhds h20] with q hq; dsimp [Function.uncurry, H, mkPt]; dsimp only [Function.comp] at hq; simp only [hq, ↓reduceIte])
  have hGc : ∀ s ∈ Set.Icc (0 : ℝ) 1, Continuous (G s) := fun s hs => continuous_iff_continuousAt.mpr fun p₀ => by
    by_cases h10 : -(1 : ℝ) / 10 < p₀ 1
    · exact continuous_id.continuousAt.congr (by filter_upwards [(isOpen_lt continuous_const (continuous_proj3 1)).mem_nhds h10] with p hp; exact (hG_id s p hp.le).symm)
    · have h20 : p₀ 1 < -(1 : ℝ) / 20 := by linarith
      have hpwl_c : Continuous (fun q : ℝ × ℝ => pwl2 ((1 : ℝ) / 10) 200
          (bs1 s (max (-(1 : ℝ) / 6) (min ((1 : ℝ) / 6) q.1))) (bs2 s (max (-(1 : ℝ) / 6) (min ((1 : ℝ) / 6) q.1)))
          (a1 (max (-(1 : ℝ) / 6) (min ((1 : ℝ) / 6) q.1))) (a2 (max (-(1 : ℝ) / 6) (min ((1 : ℝ) / 6) q.1))) q.2) :=
        continuous_pwl2 ((continuous_const.mul (ha1c.comp hcl_c)).add (continuous_const.mul (hb1c.comp hcl_c)))
          ((continuous_const.mul (ha2c.comp hcl_c)).add (continuous_const.mul (hb2c.comp hcl_c)))
          (ha1c.comp hcl_c) (ha2c.comp hcl_c) (fun t => (hbs_ord s hs _ (hcl_m t)).1)
          (fun t => (hbs_ord s hs _ (hcl_m t)).2.1) (fun t => (hbs_ord s hs _ (hcl_m t)).2.2)
      have hwC : ContinuousAt (wInv s) p₀ := hpwl_c.continuousAt.comp ((continuousAt_tBot h20).prodMk (continuous_proj3 1).neg.continuousAt)
      exact (continuousAt_toLp3 ((hwC.div (continuous_proj3 1).neg.continuousAt (by show -p₀ 1 ≠ 0; linarith)).mul (continuous_proj3 0).continuousAt)
        hwC.neg (continuous_proj3 2).continuousAt).congr
        (by filter_upwards [(isOpen_lt (continuous_proj3 1) continuous_const).mem_nhds h20] with p hp; dsimp [G, mkPt]; simp only [hp, ↓reduceIte])
  have h1 : H 1 = F := by ext p i; dsimp [H, F, wMap, bs1, bs2]; simp only [sub_self, zero_mul, one_mul, zero_add]
  exact h1 ▸ ambientIsotopic_of_family H G hHc hGc
    (fun p => by
      dsimp [H]; by_cases hlt : p 1 < -(1 : ℝ) / 20
      · have ho := ha_ord (tClamp6 p) (tClamp6_mem p)
        have hw : wMap 0 p = -p 1 := by dsimp [wMap, bs1, bs2]; simp only [sub_zero, one_mul, zero_mul, add_zero]; exact pwl2_self ho.1 ho.2.1 ho.2.2
        simp only [hlt, ↓reduceIte, hw, div_self (by linarith : -p 1 ≠ 0), one_mul, neg_neg]; ext i; fin_cases i <;> rfl
      · simp [hlt])
    (fun s hs p => by
      by_cases h10 : -(1 : ℝ) / 10 ≤ p 1
      · rw [hH_id s p h10, hG_id s p h10]
      · push Not at h10; have ha := ha_ord (tClamp6 p) (tClamp6_mem p); have hb := hbs_ord s hs (tClamp6 p) (tClamp6_mem p)
        have hgt := pwl2_gt_lo (x := -p 1) (by linarith) ha.1 ha.2.1 ha.2.2 hb.1 hb.2.1 hb.2.2
        have hH_val : H s p = mkPt ((wMap s p / (-p 1)) * p 0) (-wMap s p) (p 2) := by dsimp [H]; simp [show p 1 < -(1 : ℝ) / 20 by linarith]
        have hrt := botWedge_radial_roundtrip (w1 := wMap s) (w2 := wInv s) h10 hgt (by
          set q := mkPt ((wMap s p / (-p 1)) * p 0) (-wMap s p) (p 2)
          have hq20 : q 1 < -(1 : ℝ) / 20 := by change -wMap s p < -(1 : ℝ) / 20; linarith
          have ht : tBot q = tBot p := by unfold tBot; simp only [hq20, show p 1 < -(1 : ℝ) / 20 by linarith, ↓reduceIte]; change ((wMap s p / (-p 1)) * p 0) / (-(-wMap s p)) = p 0 / (-p 1); field_simp [(by linarith : wMap s p ≠ 0), (by linarith : -p 1 ≠ 0)]
          dsimp [wInv]; rw [show tClamp6 q = tClamp6 p by unfold tClamp6; rw [ht]]; change pwl2 _ _ _ _ _ _ (-(-wMap s p)) = -p 1; rw [neg_neg]; exact pwl2_inv ha.1 ha.2.1 ha.2.2 hb.1 hb.2.1 hb.2.2)
        rw [hH_val]; exact hrt.2.2)
    (fun s hs p => by
      by_cases h10 : -(1 : ℝ) / 10 ≤ p 1
      · rw [hG_id s p h10, hH_id s p h10]
      · push Not at h10; have ha := ha_ord (tClamp6 p) (tClamp6_mem p); have hb := hbs_ord s hs (tClamp6 p) (tClamp6_mem p)
        have hgt := pwl2_gt_lo (x := -p 1) (by linarith) hb.1 hb.2.1 hb.2.2 ha.1 ha.2.1 ha.2.2
        have hG_val : G s p = mkPt ((wInv s p / (-p 1)) * p 0) (-wInv s p) (p 2) := by dsimp [G]; simp [show p 1 < -(1 : ℝ) / 20 by linarith]
        have hrt := botWedge_radial_roundtrip (w1 := wInv s) (w2 := wMap s) h10 hgt (by
          set q := mkPt ((wInv s p / (-p 1)) * p 0) (-wInv s p) (p 2)
          have hq20 : q 1 < -(1 : ℝ) / 20 := by change -wInv s p < -(1 : ℝ) / 20; linarith
          have ht : tBot q = tBot p := by unfold tBot; simp only [hq20, show p 1 < -(1 : ℝ) / 20 by linarith, ↓reduceIte]; change ((wInv s p / (-p 1)) * p 0) / (-(-wInv s p)) = p 0 / (-p 1); field_simp [(by linarith : wInv s p ≠ 0), (by linarith : -p 1 ≠ 0)]
          dsimp [wMap]; rw [show tClamp6 q = tClamp6 p by unfold tClamp6; rw [ht]]; change pwl2 _ _ _ _ _ _ (-(-wInv s p)) = -p 1; rw [neg_neg]; exact pwl2_inv hb.1 hb.2.1 hb.2.2 ha.1 ha.2.1 ha.2.2)
        rw [hG_val]; exact hrt.2.2) S

noncomputable def tClamp2 (p : R3) : ℝ := max (-2 : ℝ) (min 2 (tBot p))

lemma tClamp2_mem (p : R3) : tClamp2 p ∈ Set.Icc (-2 : ℝ) 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma continuousAt_tClamp2 {p₀ : R3} (hy : p₀ 1 < -(1 : ℝ) / 20) : ContinuousAt tClamp2 p₀ :=
  continuousAt_const.max (continuousAt_const.min (continuousAt_tBot hy))

lemma botWedge_flattenZ {w1 w2 z1 z2 : ℝ → ℝ}
    (hw1c : Continuous w1) (hw2c : Continuous w2) (hz1c : Continuous z1) (hz2c : Continuous z2)
    (hw_sep : ∀ t ∈ Set.Icc (-2 : ℝ) 2, w1 t < w2 t)
    (hz_bd : ∀ t ∈ Set.Icc (-2 : ℝ) 2, |z1 t| < 50 ∧ |z2 t| < 50) (S : Set R3) :
    let zShift : ℝ → ℝ → ℝ := fun t w =>
      let u := clamp01 ((w - w1 t) / (w2 t - w1 t))
      (1 - u) * z1 t + u * z2 t
    let F : R3 → R3 := fun p => mkPt (p 0) (p 1) (p 2 - etaBot (p 1) * zShift (tClamp2 p) (-p 1))
    AmbientIsotopic S (F '' S) := by
  intro zShift F
  let g : R3 → ℝ := fun p => etaBot (p 1) * zShift (tClamp2 p) (-p 1)
  have hzs_bd : ∀ t ∈ Set.Icc (-2 : ℝ) 2, ∀ w : ℝ, |zShift t w| ≤ 50 := fun t ht w => by
    have hu := clamp01_bounds ((w - w1 t) / (w2 t - w1 t))
    have h1 := (hz_bd t ht).1; have h2 := (hz_bd t ht).2
    dsimp only [zShift]
    calc |(1 - clamp01 ((w - w1 t) / (w2 t - w1 t))) * z1 t + clamp01 ((w - w1 t) / (w2 t - w1 t)) * z2 t|
        ≤ |(1 - clamp01 ((w - w1 t) / (w2 t - w1 t))) * z1 t| + |clamp01 ((w - w1 t) / (w2 t - w1 t)) * z2 t| := abs_add_le _ _
      _ = (1 - clamp01 ((w - w1 t) / (w2 t - w1 t))) * |z1 t| + clamp01 ((w - w1 t) / (w2 t - w1 t)) * |z2 t| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hu.2]), abs_of_nonneg hu.1]
      _ ≤ 50 := by nlinarith [hu.1, hu.2]
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun p₀ => by
    by_cases hy : p₀ 1 < -(1 : ℝ) / 20
    · have htC := continuousAt_tClamp2 hy
      have hden : w2 (tClamp2 p₀) - w1 (tClamp2 p₀) ≠ 0 :=
        sub_ne_zero.mpr (hw_sep _ (tClamp2_mem p₀)).ne'
      have huC : ContinuousAt (fun p : R3 => clamp01 ((-p 1 - w1 (tClamp2 p)) / (w2 (tClamp2 p) - w1 (tClamp2 p)))) p₀ :=
        continuous_clamp01.continuousAt.comp (((continuous_proj3 1).neg.continuousAt.sub (hw1c.continuousAt.comp htC)).div
          ((hw2c.continuousAt.comp htC).sub (hw1c.continuousAt.comp htC)) hden)
      exact ((continuous_etaBot.comp (continuous_proj3 1)).continuousAt).mul
        (((continuousAt_const.sub huC).mul (hz1c.continuousAt.comp htC)).add (huC.mul (hz2c.continuousAt.comp htC)))
    · by_cases hgt : -(1 : ℝ) / 20 < p₀ 1
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [(isOpen_lt continuous_const (continuous_proj3 1)).mem_nhds hgt] with p hp
        dsimp [g]; rw [etaBot_ge_neg20 hp.le, zero_mul]
      · have heq : p₀ 1 = -(1 : ℝ) / 20 := le_antisymm (not_lt.mp hgt) (not_lt.mp hy)
        have hg0 : g p₀ = 0 := by dsimp [g]; rw [heq, etaBot_ge_neg20 le_rfl, zero_mul]
        rw [ContinuousAt, hg0]
        have htop : Filter.Tendsto (fun p : R3 => etaBot (p 1) * 50) (nhds p₀) (nhds 0) := by
          have hc : ContinuousAt (fun p : R3 => etaBot (p 1) * 50) p₀ :=
            ((continuous_etaBot.comp (continuous_proj3 1)).mul continuous_const).continuousAt
          simpa [heq, etaBot_ge_neg20 le_rfl] using hc.tendsto
        refine squeeze_zero_norm' (a := fun p : R3 => etaBot (p 1) * 50) ?_ htop
        filter_upwards with p
        rw [Real.norm_eq_abs]; dsimp only [g]
        rw [abs_mul, abs_of_nonneg (etaBot_bounds (p 1)).1]
        exact mul_le_mul_of_nonneg_left (hzs_bd _ (tClamp2_mem p) (-p 1)) (etaBot_bounds (p 1)).1
  let H : ℝ → R3 → R3 := fun s p => mkPt (p 0) (p 1) (p 2 - s * g p)
  let G : ℝ → R3 → R3 := fun s p => mkPt (p 0) (p 1) (p 2 + s * g p)
  have hkeep : ∀ (s : ℝ) (p : R3), g (H s p) = g p ∧ g (G s p) = g p := fun s p => by
    constructor <;> (dsimp [g, H, G]; rfl)
  have hHc : Continuous (Function.uncurry H) :=
    continuous_toLp3 ((continuous_proj3 0).comp continuous_snd) ((continuous_proj3 1).comp continuous_snd)
      (((continuous_proj3 2).comp continuous_snd).sub (continuous_fst.mul (hgc.comp continuous_snd)))
  have hGc : ∀ s ∈ Set.Icc (0 : ℝ) 1, Continuous (G s) := fun s _ =>
    continuous_toLp3 (continuous_proj3 0) (continuous_proj3 1)
      ((continuous_proj3 2).add (continuous_const.mul hgc))
  have h1 : H 1 = F := by ext p i; fin_cases i <;> simp [H, F, g]
  exact h1 ▸ ambientIsotopic_of_family H G hHc hGc
    (fun p => by ext i; fin_cases i <;> simp [H])
    (fun s _ p => by ext i; fin_cases i <;> [rfl; rfl; (change (p 2 - s * g p) + s * g (H s p) = p 2; rw [(hkeep s p).1]; ring)])
    (fun s _ p => by ext i; fin_cases i <;> [rfl; rfl; (change (p 2 + s * g p) - s * g (G s p) = p 2; rw [(hkeep s p).2]; ring)]) S

lemma botWedge_warpW_full {a1 a2 b1 b2 : ℝ → ℝ}
    (ha1c : Continuous a1) (ha2c : Continuous a2) (hb1c : Continuous b1) (hb2c : Continuous b2)
    (ha_ord : ∀ t ∈ Set.Icc (-2 : ℝ) 2, (1 : ℝ) / 10 < a1 t ∧ a1 t < a2 t ∧ a2 t < 200)
    (hb_ord : ∀ t ∈ Set.Icc (-2 : ℝ) 2, (1 : ℝ) / 10 < b1 t ∧ b1 t < b2 t ∧ b2 t < 200)
    (S : Set R3) :
    let F : R3 → R3 := fun p =>
      let tc := tClamp2 p; let w' := pwl2 ((1 : ℝ) / 10) 200 (a1 tc) (a2 tc) (b1 tc) (b2 tc) (-p 1)
      if p 1 < -(1 : ℝ) / 20 then WithLp.toLp 2 ![(w' / (-p 1)) * p 0, -w', p 2] else p
    AmbientIsotopic S (F '' S) := by
  intro F
  let bs1 : ℝ → ℝ → ℝ := fun s t => (1 - s) * a1 t + s * b1 t
  let bs2 : ℝ → ℝ → ℝ := fun s t => (1 - s) * a2 t + s * b2 t
  let wMap : ℝ → R3 → ℝ := fun s p => pwl2 ((1 : ℝ) / 10) 200 (a1 (tClamp2 p)) (a2 (tClamp2 p)) (bs1 s (tClamp2 p)) (bs2 s (tClamp2 p)) (-p 1)
  let wInv : ℝ → R3 → ℝ := fun s p => pwl2 ((1 : ℝ) / 10) 200 (bs1 s (tClamp2 p)) (bs2 s (tClamp2 p)) (a1 (tClamp2 p)) (a2 (tClamp2 p)) (-p 1)
  let H : ℝ → R3 → R3 := fun s p => if p 1 < -(1 : ℝ) / 20 then mkPt ((wMap s p / (-p 1)) * p 0) (-wMap s p) (p 2) else p
  let G : ℝ → R3 → R3 := fun s p => if p 1 < -(1 : ℝ) / 20 then mkPt ((wInv s p / (-p 1)) * p 0) (-wInv s p) (p 2) else p
  have hcl_c : Continuous (fun t : ℝ => max (-2 : ℝ) (min 2 t)) := continuous_const.max (continuous_const.min continuous_id)
  have hcl_m : ∀ t : ℝ, max (-2 : ℝ) (min 2 t) ∈ Set.Icc (-2 : ℝ) 2 :=
    fun t => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hbs_ord : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (-2 : ℝ) 2,
      (1 : ℝ) / 10 < bs1 s t ∧ bs1 s t < bs2 s t ∧ bs2 s t < 200 := fun s hs t ht => by
    have ha := ha_ord t ht; have hb := hb_ord t ht
    have h1 := cvx_Ioo hs.1 hs.2 ⟨ha.1, ha.2.1.trans ha.2.2⟩ ⟨hb.1, hb.2.1.trans hb.2.2⟩
    have h2 := cvx_Ioo hs.1 hs.2 ⟨ha.1.trans ha.2.1, ha.2.2⟩ ⟨hb.1.trans hb.2.1, hb.2.2⟩
    have hd := (cvx_Ioo hs.1 hs.2 ⟨sub_pos.mpr ha.2.1, show a2 t - a1 t < 400 by linarith⟩
      ⟨sub_pos.mpr hb.2.1, show b2 t - b1 t < 400 by linarith⟩).1
    exact ⟨h1.1, by dsimp [bs1, bs2]; linarith, h2.2⟩
  have hrad_id : ∀ (w : R3 → ℝ) (p : R3), (-(1 : ℝ) / 10 ≤ p 1 → w p = -p 1) → -(1 : ℝ) / 10 ≤ p 1 →
      (if p 1 < -(1 : ℝ) / 20 then mkPt ((w p / (-p 1)) * p 0) (-w p) (p 2) else p) = p := fun w p hw hp => by
    by_cases hlt : p 1 < -(1 : ℝ) / 20
    · simp only [hlt, ↓reduceIte, hw hp, div_self (by linarith : -p 1 ≠ 0), one_mul, neg_neg]; ext i; fin_cases i <;> rfl
    · simp [hlt]
  have hH_id : ∀ s p, -(1 : ℝ) / 10 ≤ p 1 → H s p = p := fun s p => hrad_id (wMap s) p fun hp => pwl2_le_lo (by linarith)
  have hG_id : ∀ s p, -(1 : ℝ) / 10 ≤ p 1 → G s p = p := fun s p => hrad_id (wInv s) p fun hp => pwl2_le_lo (by linarith)
  have hHc : Continuous (Function.uncurry H) := continuous_iff_continuousAt.mpr fun ⟨s₀, p₀⟩ => by
    by_cases h10 : -(1 : ℝ) / 10 < p₀ 1
    · exact continuous_snd.continuousAt.congr (by filter_upwards [(isOpen_lt continuous_const ((continuous_proj3 1).comp continuous_snd)).mem_nhds h10] with q hq; exact (hH_id q.1 q.2 hq.le).symm)
    · have h20 : p₀ 1 < -(1 : ℝ) / 20 := by linarith
      have hpwl_c : Continuous (fun p : (ℝ × ℝ) × ℝ => pwl2 ((1 : ℝ) / 10) 200
          (a1 (max (-2 : ℝ) (min 2 p.1.2))) (a2 (max (-2 : ℝ) (min 2 p.1.2)))
          (bs1 p.1.1 (max (-2 : ℝ) (min 2 p.1.2))) (bs2 p.1.1 (max (-2 : ℝ) (min 2 p.1.2))) p.2) :=
        continuous_pwl2 (ha1c.comp (hcl_c.comp continuous_snd)) (ha2c.comp (hcl_c.comp continuous_snd))
          (((continuous_const.sub continuous_fst).mul (ha1c.comp (hcl_c.comp continuous_snd))).add (continuous_fst.mul (hb1c.comp (hcl_c.comp continuous_snd))))
          (((continuous_const.sub continuous_fst).mul (ha2c.comp (hcl_c.comp continuous_snd))).add (continuous_fst.mul (hb2c.comp (hcl_c.comp continuous_snd))))
          (fun u => (ha_ord _ (hcl_m u.2)).1) (fun u => (ha_ord _ (hcl_m u.2)).2.1) (fun u => (ha_ord _ (hcl_m u.2)).2.2)
      have hwC : ContinuousAt (fun q : ℝ × R3 => wMap q.1 q.2) (s₀, p₀) :=
        hpwl_c.continuousAt.comp ((continuous_fst.continuousAt.prodMk (ContinuousAt.comp (g := tBot) (continuousAt_tBot h20) continuous_snd.continuousAt)).prodMk
          (((continuous_proj3 1).comp continuous_snd).neg.continuousAt))
      exact (continuousAt_toLp3 ((hwC.div (((continuous_proj3 1).comp continuous_snd).neg.continuousAt) (by show -p₀ 1 ≠ 0; linarith)).mul
        ((continuous_proj3 0).comp continuous_snd).continuousAt) hwC.neg ((continuous_proj3 2).comp continuous_snd).continuousAt).congr
        (by filter_upwards [(isOpen_lt ((continuous_proj3 1).comp continuous_snd) continuous_const).mem_nhds h20] with q hq; dsimp [Function.uncurry, H, mkPt]; dsimp only [Function.comp] at hq; simp only [hq, ↓reduceIte])
  have hGc : ∀ s ∈ Set.Icc (0 : ℝ) 1, Continuous (G s) := fun s hs => continuous_iff_continuousAt.mpr fun p₀ => by
    by_cases h10 : -(1 : ℝ) / 10 < p₀ 1
    · exact continuous_id.continuousAt.congr (by filter_upwards [(isOpen_lt continuous_const (continuous_proj3 1)).mem_nhds h10] with p hp; exact (hG_id s p hp.le).symm)
    · have h20 : p₀ 1 < -(1 : ℝ) / 20 := by linarith
      have hpwl_c : Continuous (fun q : ℝ × ℝ => pwl2 ((1 : ℝ) / 10) 200
          (bs1 s (max (-2 : ℝ) (min 2 q.1))) (bs2 s (max (-2 : ℝ) (min 2 q.1)))
          (a1 (max (-2 : ℝ) (min 2 q.1))) (a2 (max (-2 : ℝ) (min 2 q.1))) q.2) :=
        continuous_pwl2 ((continuous_const.mul (ha1c.comp hcl_c)).add (continuous_const.mul (hb1c.comp hcl_c)))
          ((continuous_const.mul (ha2c.comp hcl_c)).add (continuous_const.mul (hb2c.comp hcl_c)))
          (ha1c.comp hcl_c) (ha2c.comp hcl_c) (fun t => (hbs_ord s hs _ (hcl_m t)).1)
          (fun t => (hbs_ord s hs _ (hcl_m t)).2.1) (fun t => (hbs_ord s hs _ (hcl_m t)).2.2)
      have hwC : ContinuousAt (wInv s) p₀ := hpwl_c.continuousAt.comp ((continuousAt_tBot h20).prodMk (continuous_proj3 1).neg.continuousAt)
      exact (continuousAt_toLp3 ((hwC.div (continuous_proj3 1).neg.continuousAt (by show -p₀ 1 ≠ 0; linarith)).mul (continuous_proj3 0).continuousAt)
        hwC.neg (continuous_proj3 2).continuousAt).congr
        (by filter_upwards [(isOpen_lt (continuous_proj3 1) continuous_const).mem_nhds h20] with p hp; dsimp [G, mkPt]; simp only [hp, ↓reduceIte])
  have h1 : H 1 = F := by ext p i; dsimp [H, F, wMap, bs1, bs2]; simp only [sub_self, zero_mul, one_mul, zero_add]
  exact h1 ▸ ambientIsotopic_of_family H G hHc hGc
    (fun p => by
      dsimp [H]; by_cases hlt : p 1 < -(1 : ℝ) / 20
      · have ho := ha_ord (tClamp2 p) (tClamp2_mem p)
        have hw : wMap 0 p = -p 1 := by dsimp [wMap, bs1, bs2]; simp only [sub_zero, one_mul, zero_mul, add_zero]; exact pwl2_self ho.1 ho.2.1 ho.2.2
        simp only [hlt, ↓reduceIte, hw, div_self (by linarith : -p 1 ≠ 0), one_mul, neg_neg]; ext i; fin_cases i <;> rfl
      · simp [hlt])
    (fun s hs p => by
      by_cases h10 : -(1 : ℝ) / 10 ≤ p 1
      · rw [hH_id s p h10, hG_id s p h10]
      · push Not at h10; have ha := ha_ord (tClamp2 p) (tClamp2_mem p); have hb := hbs_ord s hs (tClamp2 p) (tClamp2_mem p)
        have hgt := pwl2_gt_lo (x := -p 1) (by linarith) ha.1 ha.2.1 ha.2.2 hb.1 hb.2.1 hb.2.2
        have hH_val : H s p = mkPt ((wMap s p / (-p 1)) * p 0) (-wMap s p) (p 2) := by dsimp [H]; simp [show p 1 < -(1 : ℝ) / 20 by linarith]
        have hrt := botWedge_radial_roundtrip (w1 := wMap s) (w2 := wInv s) h10 hgt (by
          set q := mkPt ((wMap s p / (-p 1)) * p 0) (-wMap s p) (p 2)
          have hq20 : q 1 < -(1 : ℝ) / 20 := by change -wMap s p < -(1 : ℝ) / 20; linarith
          have ht : tBot q = tBot p := by unfold tBot; simp only [hq20, show p 1 < -(1 : ℝ) / 20 by linarith, ↓reduceIte]; change ((wMap s p / (-p 1)) * p 0) / (-(-wMap s p)) = p 0 / (-p 1); field_simp [(by linarith : wMap s p ≠ 0), (by linarith : -p 1 ≠ 0)]
          dsimp [wInv]; rw [show tClamp2 q = tClamp2 p by unfold tClamp2; rw [ht]]; change pwl2 _ _ _ _ _ _ (-(-wMap s p)) = -p 1; rw [neg_neg]; exact pwl2_inv ha.1 ha.2.1 ha.2.2 hb.1 hb.2.1 hb.2.2)
        rw [hH_val]; exact hrt.2.2)
    (fun s hs p => by
      by_cases h10 : -(1 : ℝ) / 10 ≤ p 1
      · rw [hG_id s p h10, hH_id s p h10]
      · push Not at h10; have ha := ha_ord (tClamp2 p) (tClamp2_mem p); have hb := hbs_ord s hs (tClamp2 p) (tClamp2_mem p)
        have hgt := pwl2_gt_lo (x := -p 1) (by linarith) hb.1 hb.2.1 hb.2.2 ha.1 ha.2.1 ha.2.2
        have hG_val : G s p = mkPt ((wInv s p / (-p 1)) * p 0) (-wInv s p) (p 2) := by dsimp [G]; simp [show p 1 < -(1 : ℝ) / 20 by linarith]
        have hrt := botWedge_radial_roundtrip (w1 := wInv s) (w2 := wMap s) h10 hgt (by
          set q := mkPt ((wInv s p / (-p 1)) * p 0) (-wInv s p) (p 2)
          have hq20 : q 1 < -(1 : ℝ) / 20 := by change -wInv s p < -(1 : ℝ) / 20; linarith
          have ht : tBot q = tBot p := by unfold tBot; simp only [hq20, show p 1 < -(1 : ℝ) / 20 by linarith, ↓reduceIte]; change ((wInv s p / (-p 1)) * p 0) / (-(-wInv s p)) = p 0 / (-p 1); field_simp [(by linarith : wInv s p ≠ 0), (by linarith : -p 1 ≠ 0)]
          dsimp [wMap]; rw [show tClamp2 q = tClamp2 p by unfold tClamp2; rw [ht]]; change pwl2 _ _ _ _ _ _ (-(-wInv s p)) = -p 1; rw [neg_neg]; exact pwl2_inv hb.1 hb.2.1 hb.2.2 ha.1 ha.2.1 ha.2.2)
        rw [hG_val]; exact hrt.2.2) S

end TightKnotC22b
