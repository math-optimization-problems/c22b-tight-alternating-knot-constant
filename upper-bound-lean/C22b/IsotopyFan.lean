module

public import C22b.IsotopyElem
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import C22b.FlatCover


@[expose] public section

open Real

namespace TightKnotC22b

noncomputable def thetaWall0 : ℝ := Real.arctan ((1 : ℝ) / 2)

lemma thetaWall0_pos : 0 < thetaWall0 := Real.arctan_pos.mpr (by norm_num)

lemma thetaWall0_lt_pi_fourth : thetaWall0 < Real.pi / 4 := by
  simpa [thetaWall0, Real.arctan_one] using Real.arctan_strictMono (show (1 : ℝ) / 2 < 1 by norm_num)

private lemma sqrt_five_div_four : Real.sqrt (1 + ((1 : ℝ) / 2) ^ 2) = Real.sqrt 5 / 2 := by
  rw [show (1 : ℝ) + ((1 : ℝ) / 2) ^ 2 = 5 / 4 by norm_num, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

lemma cos_thetaWall0 : Real.cos thetaWall0 = 2 / Real.sqrt 5 := by
  rw [thetaWall0, Real.cos_arctan, sqrt_five_div_four]; field_simp

lemma sin_thetaWall0 : Real.sin thetaWall0 = 1 / Real.sqrt 5 := by
  rw [thetaWall0, Real.sin_arctan, sqrt_five_div_four]; field_simp

private lemma two_div_sqrt5_le_one : 2 / Real.sqrt 5 ≤ 1 :=
  (div_le_one (by positivity)).mpr (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5])

noncomputable def cScale (x : ℝ) : ℝ := min 4 (max ((2 : ℝ) / 5) |x|) / 2

lemma cScale_pos (x : ℝ) : 0 < cScale x := by
  have : (2 : ℝ) / 5 ≤ min 4 (max ((2 : ℝ) / 5) |x|) := le_min (by norm_num) (le_max_left _ _)
  unfold cScale; linarith

lemma cScale_eq_half_abs {x : ℝ} (h1 : 1 ≤ |x|) (h2 : |x| ≤ 3) : cScale x = |x| / 2 := by
  unfold cScale; rw [max_eq_right (by linarith), min_eq_right (by linarith)]

lemma continuous_cScale : Continuous cScale :=
  (continuous_const.min (continuous_const.max continuous_abs)).div_const 2

noncomputable def rFactor (cx cy : ℝ) : ℝ :=
  let r := Real.sqrt (cx ^ 2 + cy ^ 2)
  if r = 0 then 1 else max (2 / Real.sqrt 5) (min 1 (|cx| / r))

lemma rFactor_bounds (cx cy : ℝ) : 2 / Real.sqrt 5 ≤ rFactor cx cy ∧ rFactor cx cy ≤ 1 := by
  unfold rFactor; dsimp only
  split_ifs
  · exact ⟨two_div_sqrt5_le_one, le_rfl⟩
  · exact ⟨le_max_left _ _, max_le two_div_sqrt5_le_one (min_le_left _ _)⟩

lemma rFactor_pos (cx cy : ℝ) : 0 < rFactor cx cy :=
  lt_of_lt_of_le (by positivity) (rFactor_bounds cx cy).1

lemma rFactor_scale {t cx cy : ℝ} (ht : 0 < t) : rFactor (t * cx) (t * cy) = rFactor cx cy := by
  have hr : Real.sqrt ((t * cx) ^ 2 + (t * cy) ^ 2) = t * Real.sqrt (cx ^ 2 + cy ^ 2) := by
    rw [show (t * cx) ^ 2 + (t * cy) ^ 2 = t ^ 2 * (cx ^ 2 + cy ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  unfold rFactor; dsimp only; rw [hr]
  by_cases h0 : Real.sqrt (cx ^ 2 + cy ^ 2) = 0
  · simp [h0]
  · simp only [mul_ne_zero ht.ne' h0, h0, ↓reduceIte, abs_mul, abs_of_pos ht, mul_div_mul_left _ _ ht.ne']

private lemma continuousAt_rFactor {cx cy : ℝ} (hne : cx ≠ 0 ∨ cy ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ => rFactor q.1 q.2) (cx, cy) := by
  have hr_pos : 0 < Real.sqrt (cx ^ 2 + cy ^ 2) := Real.sqrt_pos.mpr (by rcases hne with h | h <;> positivity)
  have hr_c : Continuous (fun q : ℝ × ℝ => Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) :=
    ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt
  have hev : (fun q : ℝ × ℝ => rFactor q.1 q.2) =ᶠ[nhds (cx, cy)]
      fun q : ℝ × ℝ => max (2 / Real.sqrt 5) (min 1 (|q.1| / Real.sqrt (q.1 ^ 2 + q.2 ^ 2))) := by
    filter_upwards [(isOpen_lt continuous_const hr_c).mem_nhds hr_pos] with q hq
    simp [rFactor, hq.ne']
  exact ContinuousAt.congr (continuousAt_const.max (continuousAt_const.min
    (continuous_fst.abs.continuousAt.div hr_c.continuousAt hr_pos.ne'))) hev.symm

noncomputable def cScaleS (s x : ℝ) : ℝ := (1 - s) + s * cScale x
noncomputable def rFactorS (s cx cy : ℝ) : ℝ := (1 - s) + s * rFactor cx cy

lemma cScaleS_pos {s : ℝ} (hs : s ∈ Set.Icc 0 1) (x : ℝ) : 0 < cScaleS s x := by
  have hc := cScale_pos x
  rcases eq_or_lt_of_le hs.1 with rfl | hsp
  · simp [cScaleS]
  · unfold cScaleS; nlinarith [hs.2]

lemma rFactorS_bounds {s : ℝ} (hs : s ∈ Set.Icc 0 1) (cx cy : ℝ) :
    2 / Real.sqrt 5 ≤ rFactorS s cx cy ∧ rFactorS s cx cy ≤ 1 := by
  have hr := rFactor_bounds cx cy
  unfold rFactorS; constructor <;> nlinarith [hs.1, hs.2, hr.1, hr.2, two_div_sqrt5_le_one]

lemma rFactorS_pos {s : ℝ} (hs : s ∈ Set.Icc 0 1) (cx cy : ℝ) : 0 < rFactorS s cx cy :=
  lt_of_lt_of_le (by positivity) (rFactorS_bounds hs cx cy).1

noncomputable def hFanS (s : ℝ) (p : R3) : R3 :=
  let ys := p 1 * cScaleS s (p 0)
  let rf := rFactorS s (p 0) ys
  mkPt (rf * p 0) (rf * ys) (p 2)

noncomputable def gFanS (s : ℝ) (q : R3) : R3 :=
  let rf := rFactorS s (q 0) (q 1)
  let x := q 0 / rf
  mkPt x ((q 1 / rf) / cScaleS s x) (q 2)

noncomputable def hFan (p : R3) : R3 := hFanS 1 p
noncomputable def gFan (q : R3) : R3 := gFanS 1 q

lemma gFanS_hFanS {s : ℝ} (hs : s ∈ Set.Icc 0 1) (p : R3) : gFanS s (hFanS s p) = p := by
  have hrf_pos := rFactorS_pos hs (p 0) (p 1 * cScaleS s (p 0))
  have hcs_pos := cScaleS_pos hs (p 0)
  have hrf_eq : rFactorS s (rFactorS s (p 0) (p 1 * cScaleS s (p 0)) * p 0)
      (rFactorS s (p 0) (p 1 * cScaleS s (p 0)) * (p 1 * cScaleS s (p 0))) =
      rFactorS s (p 0) (p 1 * cScaleS s (p 0)) := by
    change (1 - s) + s * rFactor (rFactorS s (p 0) (p 1 * cScaleS s (p 0)) * p 0)
        (rFactorS s (p 0) (p 1 * cScaleS s (p 0)) * (p 1 * cScaleS s (p 0))) =
      (1 - s) + s * rFactor (p 0) (p 1 * cScaleS s (p 0))
    rw [rFactor_scale hrf_pos]
  ext i; fin_cases i
  · simp [gFanS, hFanS, hrf_eq, mul_div_cancel_left₀ _ hrf_pos.ne']
  · simp [gFanS, hFanS, hrf_eq, mul_div_cancel_left₀ _ hrf_pos.ne', mul_div_cancel_right₀ _ hcs_pos.ne']
  · simp [gFanS, hFanS]

lemma hFanS_gFanS {s : ℝ} (hs : s ∈ Set.Icc 0 1) (q : R3) : hFanS s (gFanS s q) = q := by
  have hrf_pos := rFactorS_pos hs (q 0) (q 1)
  have hcs_pos := cScaleS_pos hs (q 0 / rFactorS s (q 0) (q 1))
  have hrf_eq : rFactorS s (q 0 / rFactorS s (q 0) (q 1)) (q 1 / rFactorS s (q 0) (q 1)) =
      rFactorS s (q 0) (q 1) := by
    have hsc : rFactor (q 0 / rFactorS s (q 0) (q 1)) (q 1 / rFactorS s (q 0) (q 1)) = rFactor (q 0) (q 1) := by
      simpa [div_eq_inv_mul] using rFactor_scale (cx := q 0) (cy := q 1) (inv_pos.mpr hrf_pos)
    change (1 - s) + s * rFactor (q 0 / rFactorS s (q 0) (q 1)) (q 1 / rFactorS s (q 0) (q 1)) =
      (1 - s) + s * rFactor (q 0) (q 1)
    rw [hsc]
  ext i; fin_cases i
  · simp [gFanS, hFanS, div_mul_cancel₀ _ hcs_pos.ne', hrf_eq, mul_div_cancel₀ _ hrf_pos.ne']
  · simp [gFanS, hFanS, div_mul_cancel₀ _ hcs_pos.ne', hrf_eq, mul_div_cancel₀ _ hrf_pos.ne']
  · simp [gFanS, hFanS]

lemma gFan_hFan (p : R3) : gFan (hFan p) = p := gFanS_hFanS ⟨zero_le_one, le_rfl⟩ p
lemma hFan_gFan (q : R3) : hFan (gFan q) = q := hFanS_gFanS ⟨zero_le_one, le_rfl⟩ q

private lemma continuous_rFactorS_mul :
    Continuous (fun q : ℝ × ℝ × ℝ => rFactorS q.1 q.2.1 q.2.2 * q.2.1) ∧
    Continuous (fun q : ℝ × ℝ × ℝ => rFactorS q.1 q.2.1 q.2.2 * q.2.2) := by
  have hmul : ∀ idx : Bool,
      Continuous (fun q : ℝ × ℝ × ℝ => rFactorS q.1 q.2.1 q.2.2 * (if idx then q.2.1 else q.2.2)) := fun idx =>
    continuous_iff_continuousAt.mpr fun ⟨s₀, x₀, y₀⟩ => by
      by_cases hne : x₀ ≠ 0 ∨ y₀ ≠ 0
      · have hcomp : ContinuousAt (fun q : ℝ × ℝ × ℝ => rFactor q.2.1 q.2.2) (s₀, x₀, y₀) :=
          (continuousAt_rFactor hne).comp (f := fun q : ℝ × ℝ × ℝ => q.2) (x := (s₀, x₀, y₀)) continuous_snd.continuousAt
        have hrf : ContinuousAt (fun q : ℝ × ℝ × ℝ => rFactorS q.1 q.2.1 q.2.2) (s₀, x₀, y₀) :=
          (continuousAt_const.sub continuous_fst.continuousAt).add (continuous_fst.continuousAt.mul hcomp)
        have hcoord : ContinuousAt (fun q : ℝ × ℝ × ℝ => if idx then q.2.1 else q.2.2) (s₀, x₀, y₀) := by
          cases idx
          · exact (continuous_snd.comp continuous_snd).continuousAt
          · exact (continuous_fst.comp continuous_snd).continuousAt
        exact hrf.mul hcoord
      · push Not at hne; rcases hne with ⟨rfl, rfl⟩
        rw [Metric.continuousAt_iff]; intro ε hε
        set M : ℝ := 1 + 2 * (|s₀| + 1)
        have hM : 0 < M := by dsimp only [M]; positivity
        refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun ⟨s, x, y⟩ hdist => ?_⟩
        have hs : |s - s₀| < 1 := lt_of_lt_of_le (by simpa [Prod.dist_eq, Real.dist_eq] using
          (le_max_left (dist s s₀) (dist (x, y) (0, 0))).trans_lt hdist) (min_le_left _ _)
        have hxy : max |x| |y| < ε / M := by
          simpa [Prod.dist_eq, Real.dist_eq] using
            lt_of_lt_of_le ((le_max_right (dist s s₀) (dist (x, y) (0, 0))).trans_lt hdist) (min_le_right 1 (ε / M))
        have hrf_abs : |rFactorS s x y| ≤ M := by
          have hrf1 : |rFactor x y| ≤ 1 := abs_le.mpr ⟨by linarith [rFactor_pos x y], (rFactor_bounds x y).2⟩
          have hs_bd : |s| ≤ |s₀| + 1 := by linarith [(abs_sub_abs_le_abs_sub s s₀).trans hs.le]
          have h1s : |1 - s| ≤ 1 + |s| := by simpa [sub_eq_add_neg, abs_neg] using abs_add_le (1 : ℝ) (-s)
          calc |rFactorS s x y| ≤ |1 - s| + |s * rFactor x y| := abs_add_le _ _
            _ ≤ (1 + |s|) + |s| * 1 := by rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left hrf1 (abs_nonneg s)]
            _ ≤ M := by dsimp only [M]; linarith
        have hc_lt : |if idx then x else y| < ε / M := by
          cases idx
          · exact lt_of_le_of_lt (le_max_right |x| |y|) hxy
          · exact lt_of_le_of_lt (le_max_left |x| |y|) hxy
        have h0 : rFactorS s₀ 0 0 * (if idx then (0 : ℝ) else 0) = 0 := by cases idx <;> simp
        rw [Real.dist_eq, h0, sub_zero, abs_mul]
        calc |rFactorS s x y| * |if idx then x else y|
            ≤ M * |if idx then x else y| := mul_le_mul_of_nonneg_right hrf_abs (abs_nonneg _)
          _ < M * (ε / M) := mul_lt_mul_of_pos_left hc_lt hM
          _ = ε := mul_div_cancel₀ ε hM.ne'
  exact ⟨by simpa using hmul true, by simpa using hmul false⟩

private lemma continuous_gFanS {s : ℝ} (hs : s ∈ Set.Icc 0 1) : Continuous (gFanS s) := by
  have hdiv : ∀ idx : Bool, Continuous (fun q : R3 => (if idx then q 0 else q 1) / rFactorS s (q 0) (q 1)) := fun idx =>
    continuous_iff_continuousAt.mpr fun q₀ => by
      by_cases hne : q₀ 0 ≠ 0 ∨ q₀ 1 ≠ 0
      · have hrf : ContinuousAt (fun q : R3 => rFactorS s (q 0) (q 1)) q₀ :=
          continuousAt_const.add (continuousAt_const.mul ((continuousAt_rFactor hne).comp
            (f := fun q : R3 => (q 0, q 1)) ((continuous_proj3 0).prodMk (continuous_proj3 1)).continuousAt))
        have hnum : ContinuousAt (fun q : R3 => if idx then q 0 else q 1) q₀ := by
          cases idx
          · exact (continuous_proj3 1).continuousAt
          · exact (continuous_proj3 0).continuousAt
        exact hnum.div hrf (rFactorS_pos hs _ _).ne'
      · push Not at hne; rw [Metric.continuousAt_iff]; intro ε hε
        set c_lb : ℝ := 2 / Real.sqrt 5
        refine ⟨c_lb * ε, mul_pos (by dsimp only [c_lb]; positivity) hε, fun q hdist => ?_⟩
        have hcoord : |if idx then q 0 else q 1| < c_lb * ε := by
          have hle : |if idx then q 0 - q₀ 0 else q 1 - q₀ 1| ≤ ‖q - q₀‖ := by
            cases idx
            · simpa [PiLp.sub_apply] using PiLp.norm_apply_le (q - q₀) 1
            · simpa [PiLp.sub_apply] using PiLp.norm_apply_le (q - q₀) 0
          have hsub : (if idx then q 0 - q₀ 0 else q 1 - q₀ 1) = (if idx then q 0 else q 1) := by
            cases idx <;> simp [hne.1, hne.2]
          rw [hsub] at hle; exact lt_of_le_of_lt hle (by simpa [dist_eq_norm] using hdist)
        have h0 : (if idx then q₀ 0 else q₀ 1) / rFactorS s (q₀ 0) (q₀ 1) = 0 := by cases idx <;> simp [hne.1, hne.2]
        rw [Real.dist_eq, h0, sub_zero, abs_div, abs_of_pos (rFactorS_pos hs _ _), div_lt_iff₀ (rFactorS_pos hs _ _)]
        calc |if idx then q 0 else q 1| < c_lb * ε := hcoord
          _ ≤ rFactorS s (q 0) (q 1) * ε := mul_le_mul_of_nonneg_right (rFactorS_bounds hs _ _).1 hε.le
          _ = ε * rFactorS s (q 0) (q 1) := mul_comm _ _
  have hx : Continuous (fun q : R3 => q 0 / rFactorS s (q 0) (q 1)) := by simpa using hdiv true
  have hy : Continuous (fun q : R3 => q 1 / rFactorS s (q 0) (q 1)) := by simpa using hdiv false
  exact continuous_toLp3 hx (hy.div (continuous_const.add (continuous_const.mul (continuous_cScale.comp hx)))
    fun q => (cScaleS_pos hs _).ne') (continuous_proj3 2)

lemma ambientIsotopic_hFan (S : Set R3) : AmbientIsotopic S (hFan '' S) := by
  have hcs_c : Continuous (fun q : ℝ × R3 => cScaleS q.1 (q.2 0)) :=
    (continuous_const.sub continuous_fst).add
      (continuous_fst.mul (continuous_cScale.comp ((continuous_proj3 0).comp continuous_snd)))
  have harg : Continuous (fun q : ℝ × R3 => (q.1, (q.2 0, q.2 1 * cScaleS q.1 (q.2 0)))) :=
    continuous_fst.prodMk (((continuous_proj3 0).comp continuous_snd).prodMk
      (((continuous_proj3 1).comp continuous_snd).mul hcs_c))
  exact ambientIsotopic_of_family hFanS gFanS
    (continuous_toLp3 (continuous_rFactorS_mul.1.comp harg) (continuous_rFactorS_mul.2.comp harg)
      ((continuous_proj3 2).comp continuous_snd))
    (fun _ hs => continuous_gFanS hs)
    (fun p => by ext i; fin_cases i <;> simp [hFanS, rFactorS, cScaleS])
    (fun _ hs => gFanS_hFanS hs) (fun _ hs => hFanS_gFanS hs) S


private lemma rFactorS_tube {x y : ℝ} (hx1 : 1 ≤ |x|) (hx3 : |x| ≤ 3) (hy1 : -1 ≤ y) (hy2 : y ≤ 1) :
    cScaleS 1 x = |x| / 2 ∧ rFactorS 1 x (y * (|x| / 2)) = Real.cos (Real.arctan (y / 2)) := by
  have hxpos : 0 < |x| := by linarith
  have hcs : cScaleS 1 x = |x| / 2 := by unfold cScaleS; rw [sub_self, zero_add, one_mul, cScale_eq_half_abs hx1 hx3]
  have hrad : Real.sqrt (x ^ 2 + (y * (|x| / 2)) ^ 2) = |x| * Real.sqrt (1 + (y / 2) ^ 2) := by
    rw [show x ^ 2 + (y * (|x| / 2)) ^ 2 = |x| ^ 2 * (1 + (y / 2) ^ 2) by
      rw [mul_pow, div_pow, sq_abs]; ring,
      Real.sqrt_mul (sq_nonneg |x|), Real.sqrt_sq hxpos.le]
  have hsq_pos : 0 < Real.sqrt (1 + (y / 2) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hge : 2 / Real.sqrt 5 ≤ 1 / Real.sqrt (1 + (y / 2) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) hsq_pos, one_mul]
    have hsq : (2 * Real.sqrt (1 + (y / 2) ^ 2)) ^ 2 ≤ (Real.sqrt 5) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]; nlinarith
    nlinarith [Real.sqrt_nonneg 5, Real.sqrt_nonneg (1 + (y / 2) ^ 2)]
  have hle : 1 / Real.sqrt (1 + (y / 2) ^ 2) ≤ 1 :=
    (div_le_one hsq_pos).mpr (Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (y / 2)]))
  refine ⟨hcs, ?_⟩
  unfold rFactorS rFactor; dsimp only; rw [sub_self, zero_add, one_mul, hrad]
  simp only [mul_ne_zero hxpos.ne' hsq_pos.ne', ↓reduceIte, div_mul_eq_div_div, div_self hxpos.ne', Real.cos_arctan]
  rw [min_eq_right hle, max_eq_right hge]

lemma hFan_right_tube {r y z : ℝ} (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (hy1 : -1 ≤ y) (hy2 : y ≤ 1) :
    hFan (mkPt r y z) = mkPt (r * Real.cos (Real.arctan (y / 2))) (r * Real.sin (Real.arctan (y / 2))) z := by
  have hrp : 0 < r := by linarith
  obtain ⟨hcs, hrf⟩ := rFactorS_tube (x := r) (by rwa [abs_of_pos hrp]) (by rwa [abs_of_pos hrp]) hy1 hy2
  rw [abs_of_pos hrp] at hcs hrf
  ext i; fin_cases i
  · simp [hFan, hFanS, hcs, hrf]; ring
  · simp [hFan, hFanS, hcs, hrf, Real.sin_arctan, Real.cos_arctan]; ring
  · simp [hFan, hFanS]

lemma hFan_left_tube {r y z : ℝ} (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (hy1 : -1 ≤ y) (hy2 : y ≤ 1) :
    hFan (mkPt (-r) y z) =
      mkPt (r * Real.cos (Real.pi + Real.arctan (-y / 2))) (r * Real.sin (Real.pi + Real.arctan (-y / 2))) z := by
  have hrp : 0 < r := by linarith
  have hab : |-r| = r := by rw [abs_neg, abs_of_pos hrp]
  obtain ⟨hcs, hrf⟩ := rFactorS_tube (x := -r) (by rwa [hab]) (by rwa [hab]) hy1 hy2
  rw [hab] at hcs hrf
  have hrf' : rFactorS 1 (-r) (y * (r / 2)) = Real.cos (Real.arctan (-y / 2)) := by
    rw [hrf, neg_div, Real.arctan_neg, Real.cos_neg]
  ext i; fin_cases i
  · simp [hFan, hFanS, hcs, hrf', add_comm Real.pi, Real.cos_add_pi]; ring
  · simp [hFan, hFanS, hcs, hrf', add_comm Real.pi, Real.sin_add_pi, Real.sin_arctan, Real.cos_arctan]; ring
  · simp [hFan, hFanS]

end TightKnotC22b
