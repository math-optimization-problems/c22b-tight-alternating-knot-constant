module

public import C22b.Thickness
public import C22b.CapGeom


@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b

structure ArcPiece where
  len : ℝ
  hlen : 0 < len
  pos : ℝ → R3
  vel : ℝ → R3
  hvel_cont : ContinuousOn vel (Set.Icc 0 len)
  hvel_unit : ∀ s ∈ Set.Icc 0 len, ‖vel s‖ = 1
  hpos_ftc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ len → pos b - pos a = ∫ t in a..b, vel t
  hvel_lip : ∀ η, 0 < η → η < 1 → ∀ e : R3, ‖e‖ = 1 →
    ∀ a b, 0 ≤ a → a ≤ b → b ≤ len →
      |Real.arcsin (η * inner ℝ (vel b) e) - Real.arcsin (η * inner ℝ (vel a) e)| ≤ b - a


lemma abs_deriv_arcsin_inner_le {T T' : ℝ → R3} {e : R3} {x η w : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hw : 0 ≤ w)
    (he : ‖e‖ = 1) (hTx : ‖T x‖ = 1)
    (hTderiv : HasDerivAt T (T' x) x)
    (hT'_le : ‖T' x‖ ≤ w)
    (hT_orth : inner ℝ (T x) (T' x) = 0) :
    HasDerivAt (fun t => Real.arcsin (η * inner ℝ (T t) e))
      ((Real.sqrt (1 - (η * inner ℝ (T x) e) ^ 2))⁻¹ * (η * inner ℝ (T' x) e)) x ∧
    |(Real.sqrt (1 - (η * inner ℝ (T x) e) ^ 2))⁻¹ * (η * inner ℝ (T' x) e)| ≤ w := by
  have hinner_d : HasDerivAt (fun t => η * inner ℝ (T t) e) (η * inner ℝ (T' x) e) x := by
    have h1 : HasDerivAt (fun t => inner ℝ (T t) e) (inner ℝ (T' x) e) x := by
      have h0 : HasDerivAt (fun t => inner ℝ e (T t)) (inner ℝ e (T' x)) x :=
        (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt x hTderiv
      simpa [real_inner_comm] using h0
    exact h1.const_mul η
  have hfx_bd : |inner ℝ (T x) e| ≤ 1 := by
    calc |inner ℝ (T x) e| ≤ ‖T x‖ * ‖e‖ := abs_real_inner_le_norm _ _
      _ = 1 := by rw [hTx, he, mul_one]
  have hrad_pos : 0 < 1 - (η * inner ℝ (T x) e) ^ 2 := by
    have hsq : (inner ℝ (T x) e) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hfx_bd]
    have hη2 : η ^ 2 < 1 := by nlinarith
    have hmul : (η * inner ℝ (T x) e) ^ 2 = η ^ 2 * (inner ℝ (T x) e) ^ 2 := by ring
    nlinarith [sq_nonneg η]
  have hlt1 : η * inner ℝ (T x) e < 1 := by nlinarith [abs_le.mp hfx_bd]
  have hgt_neg1 : -1 < η * inner ℝ (T x) e := by nlinarith [abs_le.mp hfx_bd]
  have hderiv : HasDerivAt (fun t => Real.arcsin (η * inner ℝ (T t) e))
      ((Real.sqrt (1 - (η * inner ℝ (T x) e) ^ 2))⁻¹ * (η * inner ℝ (T' x) e)) x := by
    have hcomp := (Real.hasDerivAt_arcsin hgt_neg1.ne' hlt1.ne).comp x hinner_d
    have hval : 1 / Real.sqrt (1 - (η * inner ℝ (T x) e) ^ 2) * (η * inner ℝ (T' x) e) =
        (Real.sqrt (1 - (η * inner ℝ (T x) e) ^ 2))⁻¹ * (η * inner ℝ (T' x) e) := by rw [one_div]
    rwa [hval] at hcomp
  refine ⟨hderiv, ?_⟩
  have hsqrt_pos : 0 < Real.sqrt (1 - (η * inner ℝ (T x) e) ^ 2) := Real.sqrt_pos.mpr hrad_pos
  rw [abs_mul, abs_inv, abs_of_pos hsqrt_pos, abs_mul, abs_of_pos hη0]
  rw [inv_mul_le_iff₀ hsqrt_pos]
  let e_perp : R3 := e - inner ℝ (T x) e • T x
  have horth_e : inner ℝ (T' x) e = inner ℝ (T' x) e_perp := by
    dsimp only [e_perp]
    rw [inner_sub_right, inner_smul_right, real_inner_comm (T x) (T' x), hT_orth, mul_zero, sub_zero]
  have he_perp_norm : ‖e_perp‖ ^ 2 = 1 - (inner ℝ (T x) e) ^ 2 := by
    have h1 : ‖e_perp‖ ^ 2 = inner ℝ e_perp e_perp := (real_inner_self_eq_norm_sq e_perp).symm
    rw [h1]; dsimp only [e_perp]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      he, hTx, real_inner_comm e (T x)]
    simp only [conj_trivial]; ring
  have hcs : |inner ℝ (T' x) e| ≤ ‖T' x‖ * ‖e_perp‖ := by
    rw [horth_e]; exact abs_real_inner_le_norm _ _
  have hsq_le : (η * |inner ℝ (T' x) e|) ^ 2 ≤ (w * Real.sqrt (1 - (η * inner ℝ (T x) e) ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hrad_pos.le]
    have h1 : |inner ℝ (T' x) e| ^ 2 ≤ ‖T' x‖ ^ 2 * (1 - (inner ℝ (T x) e) ^ 2) := by
      calc |inner ℝ (T' x) e| ^ 2 ≤ (‖T' x‖ * ‖e_perp‖) ^ 2 := by nlinarith [abs_nonneg (inner ℝ (T' x) e)]
        _ = ‖T' x‖ ^ 2 * ‖e_perp‖ ^ 2 := by ring
        _ = ‖T' x‖ ^ 2 * (1 - (inner ℝ (T x) e) ^ 2) := by rw [he_perp_norm]
    have hT2 : ‖T' x‖ ^ 2 ≤ w ^ 2 := by nlinarith [norm_nonneg (T' x)]
    have hrad_cmp : η ^ 2 * (1 - (inner ℝ (T x) e) ^ 2) ≤ 1 - (η * inner ℝ (T x) e) ^ 2 := by
      have : 1 - (η * inner ℝ (T x) e) ^ 2 - η ^ 2 * (1 - (inner ℝ (T x) e) ^ 2) = 1 - η ^ 2 := by ring
      nlinarith
    have h2 : η ^ 2 * |inner ℝ (T' x) e| ^ 2 ≤ w ^ 2 * (η ^ 2 * (1 - (inner ℝ (T x) e) ^ 2)) := by
      calc η ^ 2 * |inner ℝ (T' x) e| ^ 2
          ≤ η ^ 2 * (‖T' x‖ ^ 2 * (1 - (inner ℝ (T x) e) ^ 2)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = ‖T' x‖ ^ 2 * (η ^ 2 * (1 - (inner ℝ (T x) e) ^ 2)) := by ring
        _ ≤ w ^ 2 * (η ^ 2 * (1 - (inner ℝ (T x) e) ^ 2)) :=
            mul_le_mul_of_nonneg_right hT2 (mul_nonneg (sq_nonneg _) (by nlinarith [abs_le.mp hfx_bd]))
    exact h2.trans (mul_le_mul_of_nonneg_left hrad_cmp (sq_nonneg _))
  nlinarith [mul_nonneg hη0.le (abs_nonneg (inner ℝ (T' x) e)), mul_nonneg hw hsqrt_pos.le]


noncomputable def ArcPiece.ofConstSpeed
    {R Tmax : ℝ} (hR : 1 ≤ R) (hT : 0 < Tmax)
    (p v v' : ℝ → R3)
    (hp : ∀ t, HasDerivAt p (R • v t) t)
    (hv : ∀ t, HasDerivAt v (v' t) t)
    (hv'_cont : Continuous v')
    (hv_unit : ∀ t, ‖v t‖ = 1)
    (hv'_le : ∀ t, ‖v' t‖ ≤ 1)
    (hv_orth : ∀ t, inner ℝ (v t) (v' t) = 0) : ArcPiece where
  len := R * Tmax
  hlen := by positivity
  pos := fun s => p (s / R)
  vel := fun s => v (s / R)
  hvel_cont := ((continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt).comp
    (continuous_id.div_const R)).continuousOn
  hvel_unit := fun s _ => hv_unit (s / R)
  hpos_ftc := by
    intro a b _ _ _
    have hR0 : R ≠ 0 := by linarith
    have hd : ∀ s, HasDerivAt (fun x => p (x / R)) (v (s / R)) s := by
      intro s
      have hdiv : HasDerivAt (fun x => x / R) (1 / R) s := by
        simpa using (hasDerivAt_id s).div_const R
      have hc := (hp (s / R)).scomp s hdiv
      have hval : (1 / R) • (R • v (s / R)) = v (s / R) := by
        rw [smul_smul, one_div_mul_cancel hR0, one_smul]
      rwa [hval] at hc
    have hcont : Continuous (fun s => v (s / R)) :=
      (continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt).comp (continuous_id.div_const R)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (hcont.intervalIntegrable a b)).symm
  hvel_lip := by
    intro η hη0 hη1 e he a b _ hab _
    have hRpos : 0 < R := by linarith
    have hTd : ∀ s, HasDerivAt (fun x => v (x / R)) ((1 / R) • v' (s / R)) s := by
      intro s
      have hdiv : HasDerivAt (fun x => x / R) (1 / R) s := by
        simpa using (hasDerivAt_id s).div_const R
      exact (hv (s / R)).scomp s hdiv
    let g : ℝ → ℝ := fun s => Real.arcsin (η * inner ℝ (v (s / R)) e)
    let g' : ℝ → ℝ := fun s =>
      (Real.sqrt (1 - (η * inner ℝ (v (s / R)) e) ^ 2))⁻¹ * (η * inner ℝ ((1 / R) • v' (s / R)) e)
    have hgd : ∀ s, HasDerivAt g (g' s) s ∧ |g' s| ≤ 1 := by
      intro s
      have hT'_le : ‖(1 / R) • v' (s / R)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have h1 : 1 / R ≤ 1 := by rw [div_le_one hRpos]; exact hR
        nlinarith [hv'_le (s / R), norm_nonneg (v' (s / R))]
      have horth : inner ℝ (v (s / R)) ((1 / R) • v' (s / R)) = 0 := by
        rw [inner_smul_right, hv_orth, mul_zero]
      exact abs_deriv_arcsin_inner_le (T := fun x => v (x / R)) (T' := fun x => (1 / R) • v' (x / R))
        hη0 hη1 zero_le_one he (hv_unit _) (hTd s) hT'_le horth
    have hcont_g' : Continuous g' := by
      have hv_c : Continuous (fun s => v (s / R)) :=
        (continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt).comp (continuous_id.div_const R)
      have hv'_c : Continuous (fun s => (1 / R) • v' (s / R)) :=
        (hv'_cont.comp (continuous_id.div_const R)).const_smul (1 / R)
      have hrad : Continuous (fun s => Real.sqrt (1 - (η * inner ℝ (v (s / R)) e) ^ 2)) :=
        (continuous_const.sub ((continuous_const.mul (hv_c.inner continuous_const)).pow 2)).sqrt
      have hne : ∀ s, Real.sqrt (1 - (η * inner ℝ (v (s / R)) e) ^ 2) ≠ 0 := by
        intro s; apply (Real.sqrt_pos.mpr _).ne'
        have hbd : |inner ℝ (v (s / R)) e| ≤ 1 := by
          calc |inner ℝ (v (s / R)) e| ≤ ‖v (s / R)‖ * ‖e‖ := abs_real_inner_le_norm _ _
            _ = 1 := by rw [hv_unit, he, mul_one]
        have : (inner ℝ (v (s / R)) e) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hbd]
        have hη2 : η ^ 2 < 1 := by nlinarith
        have hmul : (η * inner ℝ (v (s / R)) e) ^ 2 = η ^ 2 * (inner ℝ (v (s / R)) e) ^ 2 := by ring
        nlinarith [sq_nonneg η]
      exact (hrad.inv₀ hne).mul (continuous_const.mul (hv'_c.inner continuous_const))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => (hgd s).1) (hcont_g'.intervalIntegrable a b)
    rw [← hftc]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := a) (b := b) (f := g')
      (fun s _ => by simpa [Real.norm_eq_abs] using (hgd s).2)
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using h1


noncomputable def arcLenFn (v : ℝ → R3) (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..u, ‖v t‖

lemma hasDerivAt_arcLenFn {v : ℝ → R3} (hv : Continuous v) (u : ℝ) :
    HasDerivAt (arcLenFn v) ‖v u‖ u :=
  intervalIntegral.integral_hasDerivAt_right (hv.norm.intervalIntegrable 0 u)
    (hv.norm.stronglyMeasurableAtFilter volume (nhds u)) hv.norm.continuousAt

lemma strictMono_arcLenFn {v : ℝ → R3} (hv : Continuous v) (hpos : ∀ u, 0 < ‖v u‖) :
    StrictMono (arcLenFn v) :=
  strictMono_of_deriv_pos fun u => by rw [(hasDerivAt_arcLenFn hv u).deriv]; exact hpos u

lemma arcLenFn_surj_Icc {v : ℝ → R3} {U : ℝ} (hU : 0 < U) (hv : Continuous v)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (arcLenFn v U)) :
    ∃ u ∈ Set.Icc 0 U, arcLenFn v u = s :=
  intermediate_value_Icc hU.le
    (continuous_iff_continuousAt.mpr fun u => (hasDerivAt_arcLenFn hv u).continuousAt).continuousOn
    (by simpa [arcLenFn] using hs)

noncomputable def arcLenInv {v : ℝ → R3} {U : ℝ} (hU : 0 < U) (hv : Continuous v)
    (_hpos : ∀ u, 0 < ‖v u‖) (s : ℝ) : ℝ :=
  if hs : s ∈ Set.Icc (0 : ℝ) (arcLenFn v U) then
    Classical.choose (arcLenFn_surj_Icc hU hv hs)
  else if s < 0 then 0 else U

lemma arcLenInv_spec {v : ℝ → R3} {U : ℝ} (hU : 0 < U) (hv : Continuous v)
    (hpos : ∀ u, 0 < ‖v u‖) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (arcLenFn v U)) :
    arcLenInv hU hv hpos s ∈ Set.Icc 0 U ∧ arcLenFn v (arcLenInv hU hv hpos s) = s := by
  unfold arcLenInv; simp only [hs, ↓reduceDIte]
  exact Classical.choose_spec (arcLenFn_surj_Icc hU hv hs)

lemma arcLenInv_left {v : ℝ → R3} {U : ℝ} (hU : 0 < U) (hv : Continuous v)
    (hpos : ∀ u, 0 < ‖v u‖) {u : ℝ} (hu : u ∈ Set.Icc 0 U) :
    arcLenInv hU hv hpos (arcLenFn v u) = u := by
  have hsm := strictMono_arcLenFn hv hpos
  have hs : arcLenFn v u ∈ Set.Icc (0 : ℝ) (arcLenFn v U) :=
    ⟨by simpa [arcLenFn] using hsm.monotone hu.1, hsm.monotone hu.2⟩
  exact hsm.injective (arcLenInv_spec hU hv hpos hs).2

lemma continuousOn_arcLenInv {v : ℝ → R3} {U : ℝ} (hU : 0 < U) (hv : Continuous v)
    (hpos : ∀ u, 0 < ‖v u‖) :
    ContinuousOn (arcLenInv hU hv hpos) (Set.Icc 0 (arcLenFn v U)) := by
  have hsm := strictMono_arcLenFn hv hpos
  have hsc : Continuous (arcLenFn v) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_arcLenFn hv u).continuousAt
  intro s₀ hs₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set u₀ : ℝ := arcLenInv hU hv hpos s₀
  have hu₀ := arcLenInv_spec hU hv hpos hs₀
  set dL : ℝ := if u₀ = 0 then 1 else s₀ - arcLenFn v (max 0 (u₀ - ε / 2))
  set dR : ℝ := if u₀ = U then 1 else arcLenFn v (min U (u₀ + ε / 2)) - s₀
  have hdL : 0 < dL := by
    dsimp only [dL]; split_ifs with h0
    · norm_num
    · have hu0_pos : 0 < u₀ := lt_of_le_of_ne hu₀.1.1 (Ne.symm h0)
      have hlt : max 0 (u₀ - ε / 2) < u₀ := max_lt hu0_pos (by linarith)
      linarith [hsm hlt, hu₀.2]
  have hdR : 0 < dR := by
    dsimp only [dR]; split_ifs with hU0
    · norm_num
    · have hu0_lt : u₀ < U := lt_of_le_of_ne hu₀.1.2 hU0
      have hlt : u₀ < min U (u₀ + ε / 2) := lt_min hu0_lt (by linarith)
      linarith [hsm hlt, hu₀.2]
  refine ⟨min dL dR, lt_min hdL hdR, ?_⟩
  intro s hs hdist
  have hus := arcLenInv_spec hU hv hpos hs
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  have h1 : u₀ - ε < arcLenInv hU hv hpos s := by
    by_cases h0 : u₀ = 0
    · linarith [hus.1.1]
    · have hlt : arcLenFn v (max 0 (u₀ - ε / 2)) < arcLenFn v (arcLenInv hU hv hpos s) := by
        rw [hus.2]
        have : dL = s₀ - arcLenFn v (max 0 (u₀ - ε / 2)) := by dsimp only [dL]; simp only [h0, ↓reduceIte]
        have : s₀ - s < dL := lt_of_lt_of_le (by linarith) (min_le_left dL dR)
        linarith
      have := hsm.lt_iff_lt.mp hlt
      have := le_max_right (0 : ℝ) (u₀ - ε / 2)
      linarith
  have h2 : arcLenInv hU hv hpos s < u₀ + ε := by
    by_cases hU0 : u₀ = U
    · linarith [hus.1.2]
    · have hlt : arcLenFn v (arcLenInv hU hv hpos s) < arcLenFn v (min U (u₀ + ε / 2)) := by
        rw [hus.2]
        have : dR = arcLenFn v (min U (u₀ + ε / 2)) - s₀ := by dsimp only [dR]; simp only [hU0, ↓reduceIte]
        have : s - s₀ < dR := lt_of_lt_of_le (by linarith) (min_le_right dL dR)
        linarith
      have := hsm.lt_iff_lt.mp hlt
      have := min_le_right U (u₀ + ε / 2)
      linarith
  exact ⟨by linarith, by linarith⟩

lemma continuous_arcLenInv {v : ℝ → R3} {U : ℝ} (hU : 0 < U) (hv : Continuous v)
    (hpos : ∀ u, 0 < ‖v u‖) : Continuous (arcLenInv hU hv hpos) := by
  have hLpos : 0 < arcLenFn v U := by simpa [arcLenFn] using strictMono_arcLenFn hv hpos hU
  have h0 : arcLenInv hU hv hpos 0 = 0 := by
    simpa [arcLenFn] using arcLenInv_left hU hv hpos ⟨le_rfl, hU.le⟩
  have hUeq : arcLenInv hU hv hpos (arcLenFn v U) = U :=
    arcLenInv_left hU hv hpos ⟨hU.le, le_rfl⟩
  have hL : ContinuousOn (arcLenInv hU hv hpos) (Set.Iic 0) :=
    continuousOn_const.congr fun s hs => by
      by_cases hs0 : s = 0
      · subst hs0; exact h0
      · have hlt : s < 0 := lt_of_le_of_ne hs hs0
        have hnot : s ∉ Set.Icc (0 : ℝ) (arcLenFn v U) := fun h => by linarith [h.1]
        unfold arcLenInv; simp only [hnot, ↓reduceDIte, hlt, ↓reduceIte]
  have hR : ContinuousOn (arcLenInv hU hv hpos) (Set.Ici (arcLenFn v U)) :=
    continuousOn_const.congr fun s hs => by
      by_cases hsU : s = arcLenFn v U
      · subst hsU; exact hUeq
      · have hgt : arcLenFn v U < s := lt_of_le_of_ne hs (Ne.symm hsU)
        have hnot : s ∉ Set.Icc (0 : ℝ) (arcLenFn v U) := fun h => by linarith [h.2]
        have hnotlt : ¬ s < 0 := by linarith
        unfold arcLenInv; simp only [hnot, ↓reduceDIte, hnotlt, ↓reduceIte]
  have h12 : ContinuousOn (arcLenInv hU hv hpos) (Set.Iic 0 ∪ Set.Icc 0 (arcLenFn v U)) :=
    hL.union_of_isClosed (continuousOn_arcLenInv hU hv hpos) isClosed_Iic isClosed_Icc
  have h123 : ContinuousOn (arcLenInv hU hv hpos) ((Set.Iic 0 ∪ Set.Icc 0 (arcLenFn v U)) ∪ Set.Ici (arcLenFn v U)) :=
    h12.union_of_isClosed hR (isClosed_Iic.union isClosed_Icc) isClosed_Ici
  rw [← continuousOn_univ]; refine h123.mono fun s _ => ?_
  rcases le_total s 0 with h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases le_total s (arcLenFn v U) with h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr h2

noncomputable def ArcPiece.ofSmooth
    {U : ℝ} (hU : 0 < U) (f v a : ℝ → R3)
    (hf : ∀ u, HasDerivAt f (v u) u) (hv : ∀ u, HasDerivAt v (a u) u)
    (ha_cont : Continuous a)
    (hpos : ∀ u, 0 < ‖v u‖)
    (hcurv : ∀ u, ‖cross3 (v u) (a u)‖ ≤ ‖v u‖ ^ 3) : ArcPiece where
  len := arcLenFn v U
  hlen := by
    have hv_c : Continuous v := continuous_iff_continuousAt.mpr fun u => (hv u).continuousAt
    have hsm := strictMono_arcLenFn hv_c hpos
    simpa [arcLenFn] using hsm hU
  pos := fun s => f (arcLenInv hU (continuous_iff_continuousAt.mpr fun u => (hv u).continuousAt) hpos s)
  vel := fun s =>
    let hv_c : Continuous v := continuous_iff_continuousAt.mpr fun u => (hv u).continuousAt
    let u := arcLenInv hU hv_c hpos s
    ‖v u‖⁻¹ • v u
  hvel_cont := by
    have hv_c : Continuous v := continuous_iff_continuousAt.mpr fun u => (hv u).continuousAt
    have hinv_c := continuousOn_arcLenInv hU hv_c hpos
    have hT_c : Continuous (fun u => ‖v u‖⁻¹ • v u) :=
      (hv_c.norm.inv₀ fun u => (hpos u).ne').smul hv_c
    exact hT_c.comp_continuousOn hinv_c
  hvel_unit := fun s _ => by
    have hv_c : Continuous v := continuous_iff_continuousAt.mpr fun u => (hv u).continuousAt
    set u := arcLenInv hU hv_c hpos s
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos u).le), inv_mul_cancel₀ (hpos u).ne']
  hpos_ftc := by
    intro s1 s2 hs1 h12 hs2
    have hv_c : Continuous v := continuous_iff_continuousAt.mpr fun u => (hv u).continuousAt
    have hsm := strictMono_arcLenFn hv_c hpos
    set u1 := arcLenInv hU hv_c hpos s1
    set u2 := arcLenInv hU hv_c hpos s2
    have hu1 := arcLenInv_spec hU hv_c hpos ⟨hs1, h12.trans hs2⟩
    have hu2 := arcLenInv_spec hU hv_c hpos ⟨hs1.trans h12, hs2⟩
    have hu12 : u1 ≤ u2 := hsm.le_iff_le.mp (by rw [hu1.2, hu2.2]; exact h12)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hf u)
      (hv_c.intervalIntegrable u1 u2)
    let w : ℝ → R3 := fun s => ‖v (arcLenInv hU hv_c hpos s)‖⁻¹ • v (arcLenInv hU hv_c hpos s)
    have hw_cont : Continuous w :=
      ((hv_c.norm.inv₀ fun u => (hpos u).ne').smul hv_c).comp (continuous_arcLenInv hU hv_c hpos)
    let G : ℝ → R3 := fun u => ∫ t in s1..(arcLenFn v u), w t
    have hGd : ∀ u ∈ Set.uIcc u1 u2, HasDerivAt G (v u) u := by
      intro u hu
      rw [Set.uIcc_of_le hu12] at hu
      have huI : u ∈ Set.Icc 0 U := ⟨hu1.1.1.trans hu.1, hu.2.trans hu2.1.2⟩
      have hint_d : HasDerivAt (fun s => ∫ t in s1..s, w t) (w (arcLenFn v u)) (arcLenFn v u) :=
        intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable s1 _)
          (hw_cont.stronglyMeasurableAtFilter volume (nhds _)) hw_cont.continuousAt
      have hcomp := hint_d.scomp u (hasDerivAt_arcLenFn hv_c u)
      have hval : ‖v u‖ • w (arcLenFn v u) = v u := by
        dsimp only [w]
        rw [arcLenInv_left hU hv_c hpos huI, smul_smul, mul_inv_cancel₀ (hpos u).ne', one_smul]
      rwa [hval] at hcomp
    have hGftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hGd (hv_c.intervalIntegrable u1 u2)
    have hG1 : G u1 = 0 := by dsimp only [G]; rw [hu1.2, intervalIntegral.integral_same]
    have hG2 : G u2 = ∫ t in s1..s2, w t := by dsimp only [G]; rw [hu2.2]
    change f u2 - f u1 = ∫ t in s1..s2, w t
    rw [← hftc, hGftc, hG1, sub_zero, hG2]
  hvel_lip := by
    intro η hη0 hη1 e he s1 s2 hs1 h12 hs2
    have hv_c : Continuous v := continuous_iff_continuousAt.mpr fun u => (hv u).continuousAt
    have hsm := strictMono_arcLenFn hv_c hpos
    set u1 := arcLenInv hU hv_c hpos s1
    set u2 := arcLenInv hU hv_c hpos s2
    have hu1 := arcLenInv_spec hU hv_c hpos ⟨hs1, h12.trans hs2⟩
    have hu2 := arcLenInv_spec hU hv_c hpos ⟨hs1.trans h12, hs2⟩
    have hu12 : u1 ≤ u2 := hsm.le_iff_le.mp (by rw [hu1.2, hu2.2]; exact h12)
    let T : ℝ → R3 := fun u => ‖v u‖⁻¹ • v u
    let T' : ℝ → R3 := fun u => ‖v u‖⁻¹ • (a u - (inner ℝ (v u) (a u) / ‖v u‖ ^ 2) • v u)
    have hT_unit : ∀ u, ‖T u‖ = 1 := fun u => by
      dsimp only [T]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos u).le),
        inv_mul_cancel₀ (hpos u).ne']
    have hT_deriv : ∀ u, HasDerivAt T (T' u) u := by
      intro u
      have hvn : 0 < ‖v u‖ := hpos u
      have hsq : HasDerivAt (fun x => inner ℝ (v x) (v x)) (2 * inner ℝ (v u) (a u)) u := by
        have hc : ∀ i : Fin 3, HasDerivAt (fun x => v x i) (a u i) u := fun i =>
          ((ContinuousLinearMap.proj i).comp
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt u (hv u)
        have hfn : (fun x => inner ℝ (v x) (v x)) =
            fun x => v x 0 * v x 0 + v x 1 * v x 1 + v x 2 * v x 2 := by
          ext x; exact inner_R3 (v x) (v x)
        rw [hfn]
        have hd0 := (((hc 0).mul (hc 0)).add ((hc 1).mul (hc 1))).add ((hc 2).mul (hc 2))
        have hval : (a u 0 * v u 0 + v u 0 * a u 0 + (a u 1 * v u 1 + v u 1 * a u 1)) +
            (a u 2 * v u 2 + v u 2 * a u 2) = 2 * inner ℝ (v u) (a u) := by
          rw [inner_R3]; ring
        rwa [hval] at hd0
      have hsqrt_d : ∀ y : ℝ, 0 < y → HasDerivAt Real.sqrt (1 / (2 * Real.sqrt y)) y := by
        intro y hy
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hopen : ∀ᶠ h in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ, 0 < y + h :=
          nhdsWithin_le_nhds ((isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds (by simpa using hy))
        have heq_f : (fun h : ℝ => h⁻¹ • (Real.sqrt (y + h) - Real.sqrt y)) =ᶠ[nhdsWithin 0 {(0 : ℝ)}ᶜ]
            fun h : ℝ => 1 / (Real.sqrt (y + h) + Real.sqrt y) := by
          filter_upwards [hopen, self_mem_nhdsWithin] with h hyh hh0
          have hne0 : h ≠ 0 := hh0
          have hsum_pos : 0 < Real.sqrt (y + h) + Real.sqrt y := add_pos (Real.sqrt_pos.mpr hyh) (Real.sqrt_pos.mpr hy)
          rw [smul_eq_mul, inv_mul_eq_div, div_eq_div_iff hne0 hsum_pos.ne', one_mul]
          have hdiff : (Real.sqrt (y + h) - Real.sqrt y) * (Real.sqrt (y + h) + Real.sqrt y) =
              Real.sqrt (y + h) ^ 2 - Real.sqrt y ^ 2 := by ring
          rw [hdiff, Real.sq_sqrt hyh.le, Real.sq_sqrt hy.le]; ring
        have htend : Filter.Tendsto (fun h : ℝ => 1 / (Real.sqrt (y + h) + Real.sqrt y))
            (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (1 / (2 * Real.sqrt y))) := by
          have hcont : ContinuousAt (fun h : ℝ => 1 / (Real.sqrt (y + h) + Real.sqrt y)) 0 :=
            continuousAt_const.div
              ((Real.continuous_sqrt.comp (continuous_const.add continuous_id)).continuousAt.add continuousAt_const)
              (by simpa [add_zero] using (add_pos (Real.sqrt_pos.mpr hy) (Real.sqrt_pos.mpr hy)).ne')
          simpa [add_zero, two_mul] using hcont.tendsto.mono_left nhdsWithin_le_nhds
        exact htend.congr' heq_f.symm
      have hnorm : HasDerivAt (fun x => ‖v x‖) (inner ℝ (v u) (a u) / ‖v u‖) u := by
        have hfn : (fun x => ‖v x‖) = fun x => Real.sqrt (inner ℝ (v x) (v x)) := by
          ext x; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
        rw [hfn]
        have hpos_sq : 0 < inner ℝ (v u) (v u) := by rw [real_inner_self_eq_norm_sq]; positivity
        have hcomp := (hsqrt_d (inner ℝ (v u) (v u)) hpos_sq).comp u hsq
        have hval : 1 / (2 * Real.sqrt (inner ℝ (v u) (v u))) * (2 * inner ℝ (v u) (a u)) =
            inner ℝ (v u) (a u) / ‖v u‖ := by
          rw [real_inner_self_eq_norm_sq, Real.sqrt_sq hvn.le]; field_simp [hvn.ne']
        rwa [hval] at hcomp
      have hinv := hnorm.inv hvn.ne'
      have hsm := hinv.smul (hv u)
      have heq : ‖v u‖⁻¹ • a u + (-(inner ℝ (v u) (a u) / ‖v u‖) / ‖v u‖ ^ 2) • v u = T' u := by
        dsimp only [T']; rw [smul_sub, smul_smul]; ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hvn.ne']; ring
      exact heq ▸ hsm
    have hT_orth : ∀ u, inner ℝ (T u) (T' u) = 0 := by
      intro u
      have hvn : ‖v u‖ ≠ 0 := (hpos u).ne'
      dsimp only [T, T']
      rw [inner_smul_left, inner_smul_right, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
      simp only [conj_trivial]; field_simp [hvn]; ring
    have hT'_le : ∀ u, ‖T' u‖ ≤ ‖v u‖ := by
      intro u
      have hvn : 0 < ‖v u‖ := hpos u
      have hsq_eq : ‖a u - (inner ℝ (v u) (a u) / ‖v u‖ ^ 2) • v u‖ ^ 2 * ‖v u‖ ^ 2 =
          ‖cross3 (v u) (a u)‖ ^ 2 := by
        have h1 : ‖a u - (inner ℝ (v u) (a u) / ‖v u‖ ^ 2) • v u‖ ^ 2 =
            ‖a u‖ ^ 2 - (inner ℝ (v u) (a u)) ^ 2 / ‖v u‖ ^ 2 := by
          rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_right,
            real_inner_comm (a u) (v u)]
          field_simp [hvn.ne']; ring
        rw [h1]
        have hcr := norm_cross3_sq_add_inner_sq (v u) (a u)
        field_simp [hvn.ne']; linarith
      have hT'2 : ‖T' u‖ ^ 2 = ‖cross3 (v u) (a u)‖ ^ 2 / ‖v u‖ ^ 4 := by
        dsimp only [T']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), mul_pow, inv_pow]
        have : ‖a u - (inner ℝ (v u) (a u) / ‖v u‖ ^ 2) • v u‖ ^ 2 =
            ‖cross3 (v u) (a u)‖ ^ 2 / ‖v u‖ ^ 2 := by
          rw [eq_div_iff (pow_ne_zero 2 hvn.ne')]; exact hsq_eq
        rw [this]; field_simp [hvn.ne']
      have hc2 : ‖cross3 (v u) (a u)‖ ^ 2 ≤ (‖v u‖ ^ 3) ^ 2 := by nlinarith [hcurv u, norm_nonneg (cross3 (v u) (a u))]
      have hbound2 : ‖T' u‖ ^ 2 ≤ ‖v u‖ ^ 2 := by
        rw [hT'2, div_le_iff₀ (by positivity)]
        calc ‖cross3 (v u) (a u)‖ ^ 2 ≤ (‖v u‖ ^ 3) ^ 2 := hc2
          _ = ‖v u‖ ^ 2 * ‖v u‖ ^ 4 := by ring
      nlinarith [norm_nonneg (T' u)]
    let g : ℝ → ℝ := fun u => Real.arcsin (η * inner ℝ (T u) e)
    let g' : ℝ → ℝ := fun u =>
      (Real.sqrt (1 - (η * inner ℝ (T u) e) ^ 2))⁻¹ * (η * inner ℝ (T' u) e)
    have hgd : ∀ u, HasDerivAt g (g' u) u ∧ |g' u| ≤ ‖v u‖ := fun u =>
      abs_deriv_arcsin_inner_le hη0 hη1 (hpos u).le he (hT_unit u) (hT_deriv u) (hT'_le u) (hT_orth u)
    have hcont_g' : Continuous g' := by
      have hT_c : Continuous T := (hv_c.norm.inv₀ fun u => (hpos u).ne').smul hv_c
      have hT'_c : Continuous T' :=
        (hv_c.norm.inv₀ fun u => (hpos u).ne').smul
          (ha_cont.sub (((hv_c.inner ha_cont).div (hv_c.norm.pow 2) fun u => pow_ne_zero 2 (hpos u).ne').smul hv_c))
      have hrad : Continuous (fun u => Real.sqrt (1 - (η * inner ℝ (T u) e) ^ 2)) :=
        (continuous_const.sub ((continuous_const.mul (hT_c.inner continuous_const)).pow 2)).sqrt
      have hne : ∀ u, Real.sqrt (1 - (η * inner ℝ (T u) e) ^ 2) ≠ 0 := by
        intro u; apply (Real.sqrt_pos.mpr _).ne'
        have hbd : |inner ℝ (T u) e| ≤ 1 := by
          calc |inner ℝ (T u) e| ≤ ‖T u‖ * ‖e‖ := abs_real_inner_le_norm _ _
            _ = 1 := by rw [hT_unit, he, mul_one]
        have : (inner ℝ (T u) e) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hbd]
        have hη2 : η ^ 2 < 1 := by nlinarith
        have hmul : (η * inner ℝ (T u) e) ^ 2 = η ^ 2 * (inner ℝ (T u) e) ^ 2 := by ring
        nlinarith [sq_nonneg η]
      exact (hrad.inv₀ hne).mul (continuous_const.mul (hT'_c.inner continuous_const))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => (hgd u).1) (hcont_g'.intervalIntegrable u1 u2)
    have hlen_eq : s2 - s1 = ∫ u in u1..u2, ‖v u‖ := by
      rw [← hu1.2, ← hu2.2]
      unfold arcLenFn
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hv_c.norm.intervalIntegrable 0 u1) (hv_c.norm.intervalIntegrable u1 u2)
      linarith
    rw [hlen_eq]
    change |g u2 - g u1| ≤ ∫ u in u1..u2, ‖v u‖
    rw [← hftc]
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hu12 (f := g')
    have h2 : ∫ u in u1..u2, ‖g' u‖ ≤ ∫ u in u1..u2, ‖v u‖ :=
      intervalIntegral.integral_mono_on (μ := volume) hu12 (hcont_g'.norm.intervalIntegrable u1 u2)
        (hv_c.norm.intervalIntegrable u1 u2) (fun u _ => by simpa [Real.norm_eq_abs] using (hgd u).2)
    simpa [Real.norm_eq_abs] using h1.trans h2


noncomputable def ArcPiece.reverse (P : ArcPiece) : ArcPiece where
  len := P.len
  hlen := P.hlen
  pos := fun s => P.pos (P.len - s)
  vel := fun s => -P.vel (P.len - s)
  hvel_cont :=
    (P.hvel_cont.comp (continuous_const.sub continuous_id).continuousOn
      (show Set.MapsTo (fun s => P.len - s) (Set.Icc 0 P.len) (Set.Icc 0 P.len) from
        fun _ hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)).neg
  hvel_unit := fun s hs => by rw [norm_neg]; exact P.hvel_unit _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  hpos_ftc := by
    intro a b ha hab hb
    have h1 := P.hpos_ftc (P.len - b) (P.len - a) (by linarith) (by linarith) (by linarith)
    have hcomp := intervalIntegral.integral_comp_sub_left (fun t => P.vel t) P.len (a := a) (b := b)
    rw [intervalIntegral.integral_neg, hcomp, ← h1]; abel
  hvel_lip := by
    intro η hη0 hη1 e he a b ha hab hb
    have h1 := P.hvel_lip η hη0 hη1 e he (P.len - b) (P.len - a) (by linarith) (by linarith) (by linarith)
    simp only [inner_neg_left, mul_neg, Real.arcsin_neg]
    have heq : -Real.arcsin (η * inner ℝ (P.vel (P.len - b)) e) -
        -Real.arcsin (η * inner ℝ (P.vel (P.len - a)) e) =
        Real.arcsin (η * inner ℝ (P.vel (P.len - a)) e) -
        Real.arcsin (η * inner ℝ (P.vel (P.len - b)) e) := by ring
    rw [heq]; linarith

noncomputable def ArcPiece.append (P Q : ArcPiece)
    (hpos : P.pos P.len = Q.pos 0) (hvel : P.vel P.len = Q.vel 0) : ArcPiece where
  len := P.len + Q.len
  hlen := by linarith [P.hlen, Q.hlen]
  pos := fun s => if s ≤ P.len then P.pos s else Q.pos (s - P.len)
  vel := fun s => if s ≤ P.len then P.vel s else Q.vel (s - P.len)
  hvel_cont := by
    have hunion : Set.Icc (0 : ℝ) (P.len + Q.len) =
        Set.Icc 0 P.len ∪ Set.Icc P.len (P.len + Q.len) :=
      (Set.Icc_union_Icc_eq_Icc P.hlen.le (by linarith [Q.hlen])).symm
    rw [hunion]
    have hL : ContinuousOn (fun s => if s ≤ P.len then P.vel s else Q.vel (s - P.len))
        (Set.Icc 0 P.len) :=
      P.hvel_cont.congr fun s hs => by simp only [hs.2, ↓reduceIte]
    have hR : ContinuousOn (fun s => if s ≤ P.len then P.vel s else Q.vel (s - P.len))
        (Set.Icc P.len (P.len + Q.len)) := by
      have hQ := Q.hvel_cont.comp (continuous_id.sub continuous_const).continuousOn
        (show Set.MapsTo (fun s => s - P.len) (Set.Icc P.len (P.len + Q.len)) (Set.Icc 0 Q.len) from
          fun _ hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      exact hQ.congr fun s hs => by
        by_cases hle : s ≤ P.len
        · have heq : s = P.len := le_antisymm hle hs.1
          subst heq; simp [hvel]
        · simp [hle]
    exact hL.union_of_isClosed hR isClosed_Icc isClosed_Icc
  hvel_unit := fun s hs => by
    split_ifs with h
    · exact P.hvel_unit s ⟨hs.1, h⟩
    · push Not at h; exact Q.hvel_unit (s - P.len) ⟨by linarith, by linarith [hs.2]⟩
  hpos_ftc := by
    intro a b ha hab hb
    have hintP : ∀ x y, x ∈ Set.Icc 0 P.len → y ∈ Set.Icc 0 P.len →
        ∫ t in x..y, (if t ≤ P.len then P.vel t else Q.vel (t - P.len)) = ∫ t in x..y, P.vel t := by
      intro x y hx hy
      apply intervalIntegral.integral_congr
      intro t ht
      have hle : t ≤ P.len := by
        rcases le_total x y with hxy | hyx
        · rw [Set.uIcc_of_le hxy] at ht; exact ht.2.trans hy.2
        · rw [Set.uIcc_of_ge hyx] at ht; exact ht.2.trans hx.2
      simp [hle]
    have hintQ : ∀ x y, x ∈ Set.Icc P.len (P.len + Q.len) → y ∈ Set.Icc P.len (P.len + Q.len) →
        ∫ t in x..y, (if t ≤ P.len then P.vel t else Q.vel (t - P.len)) =
          ∫ t in (x - P.len)..(y - P.len), Q.vel t := by
      intro x y hx hy
      have hcongr : ∫ t in x..y, (if t ≤ P.len then P.vel t else Q.vel (t - P.len)) =
          ∫ t in x..y, Q.vel (t - P.len) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have hge : P.len ≤ t := by
          rcases le_total x y with hxy | hyx
          · rw [Set.uIcc_of_le hxy] at ht; exact hx.1.trans ht.1
          · rw [Set.uIcc_of_ge hyx] at ht; exact hy.1.trans ht.1
        by_cases hle : t ≤ P.len
        · have heq : t = P.len := le_antisymm hle hge
          subst heq; simp [hvel]
        · simp [hle]
      rw [hcongr, intervalIntegral.integral_comp_sub_right (fun u => Q.vel u) P.len]
    by_cases hbL : b ≤ P.len
    · simp only [hbL, hab.trans hbL, ↓reduceIte]
      rw [hintP a b ⟨ha, hab.trans hbL⟩ ⟨ha.trans hab, hbL⟩]
      exact P.hpos_ftc a b ha hab hbL
    · push Not at hbL
      by_cases haL : P.len ≤ a
      · simp only [not_le.mpr hbL, ↓reduceIte]
        have hpos_a : (if a ≤ P.len then P.pos a else Q.pos (a - P.len)) = Q.pos (a - P.len) := by
          by_cases he : a ≤ P.len
          · have heq : a = P.len := le_antisymm he haL
            subst heq; simp [hpos]
          · simp [he]
        rw [hpos_a, hintQ a b ⟨haL, hab.trans hb⟩ ⟨hbL.le, hb⟩]
        exact Q.hpos_ftc (a - P.len) (b - P.len) (by linarith) (by linarith) (by linarith)
      · push Not at haL
        simp only [not_le.mpr hbL, haL.le, ↓reduceIte]
        have h1 := P.hpos_ftc a P.len ha haL.le le_rfl
        have h2 := Q.hpos_ftc 0 (b - P.len) le_rfl (by linarith) (by linarith)
        have hcontP : IntervalIntegrable (fun t => if t ≤ P.len then P.vel t else Q.vel (t - P.len))
            volume a P.len := by
          have hc : ContinuousOn (fun t => if t ≤ P.len then P.vel t else Q.vel (t - P.len))
              (Set.Icc a P.len) :=
            (P.hvel_cont.mono (Set.Icc_subset_Icc ha le_rfl)).congr fun t ht => by simp only [ht.2, ↓reduceIte]
          exact hc.intervalIntegrable_of_Icc haL.le
        have hcontQ : IntervalIntegrable (fun t => if t ≤ P.len then P.vel t else Q.vel (t - P.len))
            volume P.len b := by
          have hQc : ContinuousOn (fun t => Q.vel (t - P.len)) (Set.Icc P.len b) :=
            Q.hvel_cont.comp (continuous_id.sub continuous_const).continuousOn
              (show Set.MapsTo (fun t => t - P.len) (Set.Icc P.len b) (Set.Icc 0 Q.len) from
                fun _ ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          have hc : ContinuousOn (fun t => if t ≤ P.len then P.vel t else Q.vel (t - P.len))
              (Set.Icc P.len b) :=
            hQc.congr fun t ht => by
              by_cases hle : t ≤ P.len
              · have heq : t = P.len := le_antisymm hle ht.1
                subst heq; simp [hvel]
              · simp [hle]
          exact hc.intervalIntegrable_of_Icc hbL.le
        rw [← intervalIntegral.integral_add_adjacent_intervals hcontP hcontQ,
          hintP a P.len ⟨ha, haL.le⟩ ⟨P.hlen.le, le_rfl⟩,
          hintQ P.len b ⟨le_rfl, by linarith [Q.hlen]⟩ ⟨hbL.le, hb⟩, sub_self, ← h1, ← h2, hpos]
        abel
  hvel_lip := by
    intro η hη0 hη1 e he a b ha hab hb
    by_cases hbL : b ≤ P.len
    · simp only [hbL, hab.trans hbL, ↓reduceIte]
      exact P.hvel_lip η hη0 hη1 e he a b ha hab hbL
    · push Not at hbL
      by_cases haL : P.len ≤ a
      · have hva : (if a ≤ P.len then P.vel a else Q.vel (a - P.len)) = Q.vel (a - P.len) := by
          by_cases hle : a ≤ P.len
          · have heq : a = P.len := le_antisymm hle haL
            subst heq; simp [hvel]
          · simp [hle]
        simp only [not_le.mpr hbL, ↓reduceIte, hva]
        have hq := Q.hvel_lip η hη0 hη1 e he (a - P.len) (b - P.len)
          (by linarith) (by linarith) (by linarith)
        linarith
      · push Not at haL
        simp only [not_le.mpr hbL, haL.le, ↓reduceIte]
        have h1 := P.hvel_lip η hη0 hη1 e he a P.len ha haL.le le_rfl
        have h2 := Q.hvel_lip η hη0 hη1 e he 0 (b - P.len) le_rfl (by linarith) (by linarith)
        rw [hvel] at h1
        have htri := abs_sub_le
          (Real.arcsin (η * inner ℝ (Q.vel (b - P.len)) e))
          (Real.arcsin (η * inner ℝ (Q.vel 0) e))
          (Real.arcsin (η * inner ℝ (P.vel a) e))
        linarith

end TightKnotC22b
