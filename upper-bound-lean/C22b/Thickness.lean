module

public import C22b.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus


@[expose] public section

open Real MeasureTheory Filter Topology

namespace TightKnotC22b

lemma inner_R3 (u v : R3) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_three, mul_comm, add_assoc]

lemma norm_sq_R3 (u : R3) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, sq_abs, add_assoc]

lemma norm_cross3_sq_add_inner_sq (u v : R3) :
    ‖cross3 u v‖ ^ 2 + (inner ℝ u v) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sq_R3, norm_sq_R3, norm_sq_R3, inner_R3]
  simp only [cross3, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma norm_cross3_le (u v : R3) : ‖cross3 u v‖ ≤ ‖u‖ * ‖v‖ := by
  have h1 : ‖cross3 u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    have hL := norm_cross3_sq_add_inner_sq u v
    nlinarith [sq_nonneg (inner ℝ u v)]
  nlinarith [norm_nonneg (cross3 u v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]

lemma cross3_triangle_eq (p₁ p₂ p₃ : R3) :
    cross3 (p₂ - p₁) (p₃ - p₁) = cross3 (p₂ - p₁) (p₃ - p₂) := by
  ext i
  fin_cases i <;>
    simp [cross3, PiLp.sub_apply] <;> ring

lemma cross3_triangle_eq' (p₁ p₂ p₃ : R3) :
    cross3 (p₂ - p₁) (p₃ - p₁) = cross3 (p₃ - p₂) (p₁ - p₃) := by
  ext i
  fin_cases i <;>
    simp [cross3, PiLp.sub_apply] <;> ring

lemma cross3_triangle_eq'' (p₁ p₂ p₃ : R3) :
    cross3 (p₂ - p₁) (p₃ - p₁) = cross3 (p₁ - p₃) (p₂ - p₁) := by
  ext i
  fin_cases i <;>
    simp [cross3, PiLp.sub_apply] <;> ring

lemma cross3_zero_left (v : R3) : cross3 0 v = 0 := by
  ext i; fin_cases i <;> simp [cross3]

lemma cross3_zero_right (u : R3) : cross3 u 0 = 0 := by
  ext i; fin_cases i <;> simp [cross3]

lemma norm_cross3_perm (p₁ p₂ p₃ : R3) :
    ‖cross3 (p₂ - p₁) (p₃ - p₁)‖ = ‖cross3 (p₃ - p₁) (p₂ - p₁)‖ := by
  have hneg : cross3 (p₂ - p₁) (p₃ - p₁) = -cross3 (p₃ - p₁) (p₂ - p₁) := by
    ext i; fin_cases i <;> simp [cross3, PiLp.sub_apply] <;> ring
  rw [hneg, norm_neg]

lemma thick_of_chord_ge_two {p₁ p₂ p₃ : R3}
    (h : 2 ≤ ‖p₂ - p₁‖ ∨ 2 ≤ ‖p₃ - p₂‖ ∨ 2 ≤ ‖p₁ - p₃‖) :
    2 * ‖cross3 (p₂ - p₁) (p₃ - p₁)‖ ≤
      ‖p₂ - p₁‖ * ‖p₃ - p₂‖ * ‖p₁ - p₃‖ := by
  rcases h with h12 | h23 | h31
  · have hc : ‖cross3 (p₂ - p₁) (p₃ - p₁)‖ ≤ ‖p₃ - p₂‖ * ‖p₁ - p₃‖ := by
      rw [cross3_triangle_eq']; exact norm_cross3_le _ _
    have hnn : 0 ≤ ‖cross3 (p₂ - p₁) (p₃ - p₁)‖ := norm_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right h12 hnn,
               mul_le_mul_of_nonneg_left hc (norm_nonneg (p₂ - p₁))]
  · have hc : ‖cross3 (p₂ - p₁) (p₃ - p₁)‖ ≤ ‖p₁ - p₃‖ * ‖p₂ - p₁‖ := by
      rw [cross3_triangle_eq'']; exact norm_cross3_le _ _
    have hnn : 0 ≤ ‖cross3 (p₂ - p₁) (p₃ - p₁)‖ := norm_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right h23 hnn,
               mul_le_mul_of_nonneg_left hc (norm_nonneg (p₃ - p₂))]
  · have hc : ‖cross3 (p₂ - p₁) (p₃ - p₁)‖ ≤ ‖p₂ - p₁‖ * ‖p₃ - p₂‖ := by
      rw [cross3_triangle_eq]; exact norm_cross3_le _ _
    have hnn : 0 ≤ ‖cross3 (p₂ - p₁) (p₃ - p₁)‖ := norm_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right h31 hnn,
               mul_le_mul_of_nonneg_left hc (norm_nonneg (p₁ - p₃))]

lemma inner_unit_ge_cos_of_arcsin_lip {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ Real.pi)
    (hf_bd : ∀ x ∈ Set.Icc a b, |f x| ≤ 1)
    (hf_a : f a = 1)
    (hf_lip : ∀ η : ℝ, 0 < η → η < 1 →
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
        |Real.arcsin (η * f y) - Real.arcsin (η * f x)| ≤ |y - x|) :
    Real.cos (b - a) ≤ f b := by
  have hbound : ∀ η : ℝ, 0 < η → η < 1 → Real.arcsin η - (b - a) ≤ Real.arcsin (η * f b) := by
    intro η hη0 hη1
    have h := hf_lip η hη0 hη1 a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩
    rw [hf_a, mul_one, abs_of_nonneg (sub_nonneg.mpr hab)] at h
    have := (abs_sub_le_iff.mp h).2
    linarith
  have ht1 : Tendsto (fun η : ℝ => Real.arcsin η - (b - a)) (𝓝[<] (1 : ℝ)) (𝓝 (Real.arcsin 1 - (b - a))) :=
    (Real.continuous_arcsin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
  have ht2 : Tendsto (fun η : ℝ => Real.arcsin (η * f b)) (𝓝[<] (1 : ℝ)) (𝓝 (Real.arcsin (1 * f b))) := by
    have hmul : Tendsto (fun η : ℝ => η * f b) (𝓝[<] (1 : ℝ)) (𝓝 (1 * f b)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
    exact Real.continuous_arcsin.continuousAt.tendsto.comp hmul
  have hev : ∀ᶠ η in 𝓝[<] (1 : ℝ), Real.arcsin η - (b - a) ≤ Real.arcsin (η * f b) := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [hmem] with η hη
    exact hbound η hη.1 hη.2
  have hlim : Real.arcsin 1 - (b - a) ≤ Real.arcsin (1 * f b) :=
    le_of_tendsto_of_tendsto ht1 ht2 hev
  rw [one_mul, Real.arcsin_one] at hlim
  have hfb_le : f b ≤ 1 := (abs_le.mp (hf_bd b ⟨hab, le_rfl⟩)).2
  have hfb_ge : -1 ≤ f b := (abs_le.mp (hf_bd b ⟨hab, le_rfl⟩)).1
  have hsin_mono : Real.sin (Real.pi / 2 - (b - a)) ≤ Real.sin (Real.arcsin (f b)) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · linarith
    · exact Real.arcsin_le_pi_div_two _
    · exact hlim
  rw [Real.sin_pi_div_two_sub, Real.sin_arcsin hfb_ge hfb_le] at hsin_mono
  exact hsin_mono

lemma abs_deriv_arcsin_inner_le_one {T T' : ℝ → R3} {e : R3} {x η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1)
    (he : ‖e‖ = 1) (hTx : ‖T x‖ = 1)
    (hTderiv : HasDerivAt T (T' x) x)
    (hT'_le : ‖T' x‖ ≤ 1)
    (hT_orth : inner ℝ (T x) (T' x) = 0) :
    HasDerivAt (fun t => Real.arcsin (η * inner ℝ (T t) e))
      ((Real.sqrt (1 - (η * inner ℝ (T x) e) ^ 2))⁻¹ * (η * inner ℝ (T' x) e)) x ∧
    |(Real.sqrt (1 - (η * inner ℝ (T x) e) ^ 2))⁻¹ * (η * inner ℝ (T' x) e)| ≤ 1 := by
  have hinner_d : HasDerivAt (fun t => η * inner ℝ (T t) e) (η * inner ℝ (T' x) e) x := by
    have h1 : HasDerivAt (fun t => inner ℝ (T t) e) (inner ℝ (T' x) e) x := by
      have h0 : HasDerivAt (fun t => inner ℝ e (T t)) (inner ℝ e (T' x)) x :=
        (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt x hTderiv
      simpa [real_inner_comm] using h0
    exact h1.const_mul η
  have hfx_bd : |inner ℝ (T x) e| ≤ 1 := by
    calc |inner ℝ (T x) e| ≤ ‖T x‖ * ‖e‖ := abs_real_inner_le_norm _ _
      _ = 1 := by rw [hTx, he, mul_one]
  have hne1 : η * inner ℝ (T x) e ≠ 1 := by
    intro h
    have : |η * inner ℝ (T x) e| = 1 := by rw [h, abs_one]
    rw [abs_mul, abs_of_pos hη0] at this
    nlinarith [abs_nonneg (inner ℝ (T x) e)]
  have hnem1 : η * inner ℝ (T x) e ≠ -1 := by
    intro h
    have : |η * inner ℝ (T x) e| = 1 := by rw [h, abs_neg, abs_one]
    rw [abs_mul, abs_of_pos hη0] at this
    nlinarith [abs_nonneg (inner ℝ (T x) e)]
  have hd_arc : HasDerivAt (fun t => Real.arcsin (η * inner ℝ (T t) e))
      ((Real.sqrt (1 - (η * inner ℝ (T x) e) ^ 2))⁻¹ * (η * inner ℝ (T' x) e)) x := by
    simpa [one_div, Function.comp_def] using HasDerivAt.comp x (Real.hasDerivAt_arcsin hnem1 hne1) hinner_d
  refine ⟨hd_arc, ?_⟩
  have hT_orth' : inner ℝ (T' x) (T x) = 0 := by rw [real_inner_comm]; exact hT_orth
  have horth_proj : inner ℝ (T' x) e = inner ℝ (T' x) (e - (inner ℝ (T x) e) • T x) := by
    rw [inner_sub_right, inner_smul_right, hT_orth', mul_zero, sub_zero]
  have hperp_sq : ‖e - (inner ℝ (T x) e) • T x‖ ^ 2 = 1 - (inner ℝ (T x) e) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hTx, mul_one,
        inner_smul_right, real_inner_comm e (T x), he, one_pow, sq_abs]
    ring
  have h1mf_nn : 0 ≤ 1 - (inner ℝ (T x) e) ^ 2 := by nlinarith [sq_abs (inner ℝ (T x) e)]
  have hinner_bd : |inner ℝ (T' x) e| ≤ Real.sqrt (1 - (inner ℝ (T x) e) ^ 2) := by
    rw [horth_proj]
    calc |inner ℝ (T' x) (e - (inner ℝ (T x) e) • T x)|
        ≤ ‖T' x‖ * ‖e - (inner ℝ (T x) e) • T x‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖e - (inner ℝ (T x) e) • T x‖ := mul_le_mul_of_nonneg_right hT'_le (norm_nonneg _)
      _ = Real.sqrt (1 - (inner ℝ (T x) e) ^ 2) := by
          rw [one_mul, ← Real.sqrt_sq (norm_nonneg _), hperp_sq]
  have hden_pos : 0 < 1 - (η * inner ℝ (T x) e) ^ 2 := by
    have : (η * inner ℝ (T x) e) ^ 2 ≤ η ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg η, sq_abs (inner ℝ (T x) e)]
    nlinarith
  have hsq_pos : 0 < Real.sqrt (1 - (η * inner ℝ (T x) e) ^ 2) := Real.sqrt_pos.mpr hden_pos
  rw [abs_mul, abs_inv, abs_of_pos hsq_pos, abs_mul, abs_of_pos hη0,
      inv_mul_le_iff₀ hsq_pos, mul_one]
  have hnum_le : η * Real.sqrt (1 - (inner ℝ (T x) e) ^ 2) ≤
      Real.sqrt (1 - (η * inner ℝ (T x) e) ^ 2) := by
    have hsq_le : (η * Real.sqrt (1 - (inner ℝ (T x) e) ^ 2)) ^ 2 ≤
        1 - (η * inner ℝ (T x) e) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1mf_nn, mul_pow]
      nlinarith
    have h1 := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (mul_nonneg hη0.le (Real.sqrt_nonneg _))] at h1
  exact (mul_le_mul_of_nonneg_left hinner_bd hη0.le).trans hnum_le

lemma norm_perp_unit {u e : R3} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) :
    ‖u - (inner ℝ u e) • e‖ = Real.sqrt (1 - (inner ℝ u e) ^ 2) := by
  have hsq : ‖u - (inner ℝ u e) • e‖ ^ 2 = 1 - (inner ℝ u e) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he, mul_one,
        inner_smul_right, hu, one_pow, sq_abs]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

lemma inner_intervalIntegral {T : ℝ → R3} {a b : ℝ} (e : R3)
    (hT : IntervalIntegrable T volume a b) :
    inner ℝ (∫ u in a..b, T u) e = ∫ u in a..b, inner ℝ (T u) e := by
  have h := (innerSL ℝ e).intervalIntegral_comp_comm hT
  have h1 : inner ℝ e (∫ u in a..b, T u) = ∫ u in a..b, inner ℝ e (T u) := h.symm
  rw [real_inner_comm]
  convert h1 using 1
  apply intervalIntegral.integral_congr
  intro u _; exact real_inner_comm e (T u)

lemma chord_tangent_angle_le_half {T : ℝ → R3} {a b s₀ : ℝ}
    (hab : a < b) (hlen : b - a ≤ Real.pi) (hs₀ : s₀ = a ∨ s₀ = b)
    (hT_cont : ContinuousOn T (Set.Icc a b))
    (hT_unit : ∀ u ∈ Set.Icc a b, ‖T u‖ = 1)
    (hT_cos : ∀ u ∈ Set.Icc a b, Real.cos |u - s₀| ≤ inner ℝ (T u) (T s₀)) :
    let d : R3 := ∫ u in a..b, T u
    let e : R3 := T s₀
    let ℓ : ℝ := b - a
    0 ≤ inner ℝ d e ∧
    Real.cos (ℓ / 2) * ‖d‖ ≤ inner ℝ d e ∧
    ‖d - (inner ℝ d e) • e‖ ≤ Real.sin (ℓ / 2) * ‖d‖ := by
  intro d e ℓ
  have hs₀_mem : s₀ ∈ Set.Icc a b := by
    rcases hs₀ with rfl | rfl
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
  have he_unit : ‖e‖ = 1 := hT_unit s₀ hs₀_mem
  have hint_T : IntervalIntegrable T volume a b := hT_cont.intervalIntegrable_of_Icc hab.le
  have hpar_eq : inner ℝ d e = ∫ u in a..b, inner ℝ (T u) e :=
    inner_intervalIntegral e hint_T
  have hcont_in : ContinuousOn (fun u => inner ℝ (T u) e) (Set.Icc a b) :=
    hT_cont.inner continuousOn_const
  have hint_par : IntervalIntegrable (fun u => inner ℝ (T u) e) volume a b :=
    hcont_in.intervalIntegrable_of_Icc hab.le
  have hperp_eq : d - (inner ℝ d e) • e = ∫ u in a..b, (T u - (inner ℝ (T u) e) • e) := by
    have hint_smul : IntervalIntegrable (fun u => (inner ℝ (T u) e) • e) volume a b :=
      (hcont_in.smul continuousOn_const).intervalIntegrable_of_Icc hab.le
    rw [hpar_eq, intervalIntegral.integral_sub hint_T hint_smul,
        intervalIntegral.integral_smul_const]
  have hsin_nn : 0 ≤ Real.sin (ℓ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcos_nn : 0 ≤ Real.cos (ℓ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hpt : ∀ u ∈ Set.Icc a b,
      Real.sin (ℓ / 2 - |u - s₀|) ≤
        Real.sin (ℓ / 2) * inner ℝ (T u) e - Real.cos (ℓ / 2) * ‖T u - (inner ℝ (T u) e) • e‖ := by
    intro u hu
    let θ : ℝ := Real.arccos (inner ℝ (T u) e)
    have hcs_bd : |inner ℝ (T u) e| ≤ 1 := by
      calc |inner ℝ (T u) e| ≤ ‖T u‖ * ‖e‖ := abs_real_inner_le_norm _ _
        _ = 1 := by rw [hT_unit u hu, he_unit, mul_one]
    have hge : -1 ≤ inner ℝ (T u) e := (abs_le.mp hcs_bd).1
    have hle : inner ℝ (T u) e ≤ 1 := (abs_le.mp hcs_bd).2
    have hcos_θ : Real.cos θ = inner ℝ (T u) e := Real.cos_arccos hge hle
    have hsin_θ : Real.sin θ = ‖T u - (inner ℝ (T u) e) • e‖ := by
      rw [norm_perp_unit (hT_unit u hu) he_unit, Real.sin_arccos]
    have hθ_nn : 0 ≤ θ := Real.arccos_nonneg _
    have hu_le_ℓ : |u - s₀| ≤ ℓ := by
      rcases hs₀ with rfl | rfl
      · rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2]
      · rw [abs_of_nonpos (sub_nonpos.mpr hu.2)]; linarith [hu.1]
    have hθ_le : θ ≤ |u - s₀| := by
      have h1 : Real.cos |u - s₀| ≤ Real.cos θ := by rw [hcos_θ]; exact hT_cos u hu
      have h2 := Real.arccos_le_arccos h1
      rw [Real.arccos_cos (abs_nonneg _) (hu_le_ℓ.trans hlen),
          Real.arccos_cos hθ_nn (Real.arccos_le_pi _)] at h2
      exact h2
    have hsub_sin : Real.sin (ℓ / 2) * Real.cos θ - Real.cos (ℓ / 2) * Real.sin θ =
        Real.sin (ℓ / 2 - θ) := (Real.sin_sub (ℓ / 2) θ).symm
    rw [← hsin_θ, ← hcos_θ, hsub_sin]
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · linarith
    · linarith
    · linarith
  have hzero_int : ∫ u in a..b, Real.sin (ℓ / 2 - |u - s₀|) = 0 := by
    rcases hs₀ with hEq | hEq
    · rw [hEq]
      have heq : ∀ u ∈ Set.Icc a b, Real.sin (ℓ / 2 - |u - a|) = Real.sin (ℓ / 2 - (u - a)) := by
        intro u hu; rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
      rw [intervalIntegral.integral_congr (fun u hu => heq u (by simpa [Set.uIcc_of_le hab.le] using hu))]
      have heq2 : (fun u => Real.sin (ℓ / 2 - (u - a))) = fun u => Real.sin ((ℓ / 2 + a) - u) := by
        ext u; congr 1; ring
      rw [heq2, intervalIntegral.integral_comp_sub_left (fun x => Real.sin x) (ℓ / 2 + a), integral_sin]
      have h1 : ℓ / 2 + a - b = -(ℓ / 2) := by dsimp only [ℓ]; ring
      have h2 : ℓ / 2 + a - a = ℓ / 2 := by ring
      rw [h1, h2, Real.cos_neg]; ring
    · rw [hEq]
      have heq : ∀ u ∈ Set.Icc a b, Real.sin (ℓ / 2 - |u - b|) = Real.sin (u - (b - ℓ / 2)) := by
        intro u hu; rw [abs_of_nonpos (sub_nonpos.mpr hu.2)]; congr 1; ring
      rw [intervalIntegral.integral_congr (fun u hu => heq u (by simpa [Set.uIcc_of_le hab.le] using hu))]
      rw [intervalIntegral.integral_comp_sub_right (fun x => Real.sin x) (b - ℓ / 2), integral_sin]
      have h1 : a - (b - ℓ / 2) = -(ℓ / 2) := by dsimp only [ℓ]; ring
      have h2 : b - (b - ℓ / 2) = ℓ / 2 := by ring
      rw [h1, h2, Real.cos_neg]; ring
  have hint_perp_n : IntervalIntegrable (fun u => ‖T u - (inner ℝ (T u) e) • e‖) volume a b := by
    have hc : ContinuousOn (fun u => ‖T u - (inner ℝ (T u) e) • e‖) (Set.Icc a b) :=
      (hT_cont.sub (hcont_in.smul continuousOn_const)).norm
    exact hc.intervalIntegrable_of_Icc hab.le
  have hmono_int : (0 : ℝ) ≤ Real.sin (ℓ / 2) * inner ℝ d e -
      Real.cos (ℓ / 2) * ∫ u in a..b, ‖T u - (inner ℝ (T u) e) • e‖ := by
    rw [← hzero_int, hpar_eq, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hint_par.const_mul _) (hint_perp_n.const_mul _)]
    apply intervalIntegral.integral_mono_on hab.le
    · have hc : Continuous (fun u => Real.sin (ℓ / 2 - |u - s₀|)) := by fun_prop
      exact hc.intervalIntegrable _ _
    · exact (hint_par.const_mul _).sub (hint_perp_n.const_mul _)
    · exact hpt
  have hnorm_perp : ‖d - (inner ℝ d e) • e‖ ≤ ∫ u in a..b, ‖T u - (inner ℝ (T u) e) • e‖ := by
    rw [hperp_eq]; exact intervalIntegral.norm_integral_le_integral_norm hab.le
  have hangle_ineq : Real.cos (ℓ / 2) * ‖d - (inner ℝ d e) • e‖ ≤ Real.sin (ℓ / 2) * inner ℝ d e := by
    have h1 := mul_le_mul_of_nonneg_left hnorm_perp hcos_nn
    linarith
  have hpar_nn : 0 ≤ inner ℝ d e := by
    have hsin_pos : 0 < Real.sin (ℓ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h0 : 0 ≤ Real.cos (ℓ / 2) * ‖d - (inner ℝ d e) • e‖ := mul_nonneg hcos_nn (norm_nonneg _)
    nlinarith
  have hpyth : ‖d‖ ^ 2 = (inner ℝ d e) ^ 2 + ‖d - (inner ℝ d e) • e‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he_unit, mul_one, inner_smul_right, sq_abs]
    ring
  have hsc : Real.sin (ℓ / 2) ^ 2 + Real.cos (ℓ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have h1 : Real.cos (ℓ / 2) * ‖d‖ ≤ inner ℝ d e := by
    have hsq : (Real.cos (ℓ / 2) * ‖d‖) ^ 2 ≤ (inner ℝ d e) ^ 2 := by
      have h2 : (Real.cos (ℓ / 2) * ‖d - (inner ℝ d e) • e‖) ^ 2 ≤ (Real.sin (ℓ / 2) * inner ℝ d e) ^ 2 :=
        sq_le_sq' (by nlinarith [mul_nonneg hcos_nn (norm_nonneg (d - (inner ℝ d e) • e))]) hangle_ineq
      nlinarith [mul_pow (Real.cos (ℓ / 2)) ‖d‖ 2,
                 mul_pow (Real.cos (ℓ / 2)) ‖d - (inner ℝ d e) • e‖ 2,
                 mul_pow (Real.sin (ℓ / 2)) (inner ℝ d e) 2]
    nlinarith [mul_nonneg hcos_nn (norm_nonneg d)]
  have h2 : ‖d - (inner ℝ d e) • e‖ ≤ Real.sin (ℓ / 2) * ‖d‖ := by
    have hsq : ‖d - (inner ℝ d e) • e‖ ^ 2 ≤ (Real.sin (ℓ / 2) * ‖d‖) ^ 2 := by
      have hsq1 : (Real.cos (ℓ / 2) * ‖d‖) ^ 2 ≤ (inner ℝ d e) ^ 2 :=
        sq_le_sq' (by nlinarith [mul_nonneg hcos_nn (norm_nonneg d)]) h1
      nlinarith [mul_pow (Real.cos (ℓ / 2)) ‖d‖ 2, mul_pow (Real.sin (ℓ / 2)) ‖d‖ 2]
    nlinarith [norm_nonneg (d - (inner ℝ d e) • e), mul_nonneg hsin_nn (norm_nonneg d)]
  exact ⟨hpar_nn, h1, h2⟩

lemma thick_on_short_arc {γ T : ℝ → R3} {s₁ s₂ s₃ : ℝ}
    (h12 : s₁ ≤ s₂) (h23 : s₂ ≤ s₃) (hlen : s₃ - s₁ ≤ Real.pi)
    (hT_cont : ContinuousOn T (Set.Icc s₁ s₃))
    (hT_unit : ∀ u ∈ Set.Icc s₁ s₃, ‖T u‖ = 1)
    (hγ_ftc : ∀ a b, s₁ ≤ a → a ≤ b → b ≤ s₃ → γ b - γ a = ∫ u in a..b, T u)
    (hT_cos : ∀ u ∈ Set.Icc s₁ s₃, ∀ v ∈ Set.Icc s₁ s₃, Real.cos |u - v| ≤ inner ℝ (T u) (T v)) :
    2 * ‖cross3 (γ s₂ - γ s₁) (γ s₃ - γ s₁)‖ ≤
      ‖γ s₂ - γ s₁‖ * ‖γ s₃ - γ s₂‖ * ‖γ s₁ - γ s₃‖ := by
  by_cases h12eq : s₁ = s₂
  · subst h12eq; rw [sub_self, cross3_zero_left, norm_zero]; simp
  by_cases h23eq : s₂ = s₃
  · subst h23eq; rw [cross3_triangle_eq, sub_self, cross3_zero_right, norm_zero]; simp
  have h12lt : s₁ < s₂ := lt_of_le_of_ne h12 h12eq
  have h23lt : s₂ < s₃ := lt_of_le_of_ne h23 h23eq
  let ℓ₁ : ℝ := s₂ - s₁
  let ℓ₂ : ℝ := s₃ - s₂
  let ℓ : ℝ := s₃ - s₁
  let d₁ : R3 := γ s₂ - γ s₁
  let d₂ : R3 := γ s₃ - γ s₂
  let d₃ : R3 := γ s₃ - γ s₁
  have hd3_norm : ‖γ s₁ - γ s₃‖ = ‖d₃‖ := by
    dsimp only [d₃]; rw [← neg_sub, norm_neg]
  let m : ℝ := (s₁ + s₃) / 2
  have hm_mem : m ∈ Set.Icc s₁ s₃ := by dsimp only [m]; constructor <;> linarith
  have hTm_unit : ‖T m‖ = 1 := hT_unit m hm_mem
  have hd3_ge : 2 * Real.sin (ℓ / 2) ≤ ‖d₃‖ := by
    have hcs : inner ℝ d₃ (T m) ≤ ‖d₃‖ := by
      calc inner ℝ d₃ (T m) ≤ ‖d₃‖ * ‖T m‖ := real_inner_le_norm d₃ (T m)
        _ = ‖d₃‖ := by rw [hTm_unit, mul_one]
    have hint_T : IntervalIntegrable T volume s₁ s₃ :=
      hT_cont.intervalIntegrable_of_Icc (by linarith)
    have hinner_int : inner ℝ d₃ (T m) = ∫ u in s₁..s₃, inner ℝ (T u) (T m) := by
      dsimp only [d₃]
      rw [hγ_ftc s₁ s₃ le_rfl (by linarith) le_rfl]
      exact inner_intervalIntegral (T m) hint_T
    have hcos_int : ∫ u in s₁..s₃, Real.cos (u - m) = 2 * Real.sin (ℓ / 2) := by
      rw [intervalIntegral.integral_comp_sub_right (fun x => Real.cos x) m, integral_cos]
      have ha : s₁ - m = -(ℓ / 2) := by dsimp only [m, ℓ]; ring
      have hb : s₃ - m = ℓ / 2 := by dsimp only [m, ℓ]; ring
      rw [ha, hb, Real.sin_neg]; ring
    have hmono : ∫ u in s₁..s₃, Real.cos (u - m) ≤ ∫ u in s₁..s₃, inner ℝ (T u) (T m) := by
      apply intervalIntegral.integral_mono_on (by linarith)
      · exact (Real.continuous_cos.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
      · exact (hT_cont.inner continuousOn_const).intervalIntegrable_of_Icc (by linarith)
      · intro u hu
        rw [← Real.cos_abs (u - m)]
        exact hT_cos u hu m hm_mem
    linarith
  let e : R3 := T s₂
  have he_unit : ‖e‖ = 1 := hT_unit s₂ ⟨h12, h23⟩
  have hA1 := chord_tangent_angle_le_half h12lt (by linarith) (Or.inr rfl)
    (hT_cont.mono (Set.Icc_subset_Icc le_rfl h23))
    (fun u hu => hT_unit u ⟨hu.1, hu.2.trans h23⟩)
    (fun u hu => hT_cos u ⟨hu.1, hu.2.trans h23⟩ s₂ ⟨h12, h23⟩)
  have hA2 := chord_tangent_angle_le_half h23lt (by linarith) (Or.inl rfl)
    (hT_cont.mono (Set.Icc_subset_Icc h12 le_rfl))
    (fun u hu => hT_unit u ⟨h12.trans hu.1, hu.2⟩)
    (fun u hu => hT_cos u ⟨h12.trans hu.1, hu.2⟩ s₂ ⟨h12, h23⟩)
  rw [← hγ_ftc s₁ s₂ le_rfl h12 h23] at hA1
  rw [← hγ_ftc s₂ s₃ h12 h23 le_rfl] at hA2
  let p₁ : R3 := d₁ - (inner ℝ d₁ e) • e
  let p₂ : R3 := d₂ - (inner ℝ d₂ e) • e
  have hp1_orth : inner ℝ p₁ e = 0 := by
    dsimp only [p₁]
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he_unit]
    simp
  have hp2_orth : inner ℝ p₂ e = 0 := by
    dsimp only [p₂]
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he_unit]
    simp
  have hinner_split : inner ℝ d₁ d₂ = inner ℝ d₁ e * inner ℝ d₂ e + inner ℝ p₁ p₂ := by
    have hd1_eq : d₁ = (inner ℝ d₁ e) • e + p₁ := by dsimp only [p₁]; abel
    have hd2_eq : d₂ = (inner ℝ d₂ e) • e + p₂ := by dsimp only [p₂]; abel
    conv_lhs => rw [hd1_eq, hd2_eq]
    rw [inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, he_unit, real_inner_comm p₂ e, hp2_orth, hp1_orth]
    simp
  have hinner_ge : ‖d₁‖ * ‖d₂‖ * Real.cos (ℓ / 2) ≤ inner ℝ d₁ d₂ := by
    have hp12 : -(‖p₁‖ * ‖p₂‖) ≤ inner ℝ p₁ p₂ := by
      have := (abs_le.mp (abs_real_inner_le_norm p₁ p₂)).1; linarith
    have hcos1_nn : 0 ≤ Real.cos (ℓ₁ / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hcos2_nn : 0 ≤ Real.cos (ℓ₂ / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hsin1_nn : 0 ≤ Real.sin (ℓ₁ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hsin2_nn : 0 ≤ Real.sin (ℓ₂ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hprod_par : (Real.cos (ℓ₁ / 2) * ‖d₁‖) * (Real.cos (ℓ₂ / 2) * ‖d₂‖) ≤
        inner ℝ d₁ e * inner ℝ d₂ e :=
      mul_le_mul hA1.2.1 hA2.2.1 (mul_nonneg hcos2_nn (norm_nonneg _)) hA1.1
    have hprod_perp : ‖p₁‖ * ‖p₂‖ ≤ (Real.sin (ℓ₁ / 2) * ‖d₁‖) * (Real.sin (ℓ₂ / 2) * ‖d₂‖) :=
      mul_le_mul hA1.2.2 hA2.2.2 (norm_nonneg _) (mul_nonneg hsin1_nn (norm_nonneg _))
    have hcos_add : Real.cos (ℓ / 2) =
        Real.cos (ℓ₁ / 2) * Real.cos (ℓ₂ / 2) - Real.sin (ℓ₁ / 2) * Real.sin (ℓ₂ / 2) := by
      have : ℓ / 2 = ℓ₁ / 2 + ℓ₂ / 2 := by dsimp only [ℓ, ℓ₁, ℓ₂]; ring
      rw [this, Real.cos_add]
    rw [hinner_split, hcos_add]
    nlinarith
  have hcos_ℓ_nn : 0 ≤ Real.cos (ℓ / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsin_ℓ_nn : 0 ≤ Real.sin (ℓ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcross_le : ‖cross3 d₁ d₂‖ ≤ ‖d₁‖ * ‖d₂‖ * Real.sin (ℓ / 2) := by
    have hsq_in : (‖d₁‖ * ‖d₂‖ * Real.cos (ℓ / 2)) ^ 2 ≤ (inner ℝ d₁ d₂) ^ 2 :=
      sq_le_sq' (by nlinarith [mul_nonneg (mul_nonneg (norm_nonneg d₁) (norm_nonneg d₂)) hcos_ℓ_nn]) hinner_ge
    have hL := norm_cross3_sq_add_inner_sq d₁ d₂
    have hsc := Real.sin_sq_add_cos_sq (ℓ / 2)
    have hsq_cr : ‖cross3 d₁ d₂‖ ^ 2 ≤ (‖d₁‖ * ‖d₂‖ * Real.sin (ℓ / 2)) ^ 2 := by
      nlinarith [mul_pow (‖d₁‖ * ‖d₂‖) (Real.cos (ℓ / 2)) 2,
                 mul_pow (‖d₁‖ * ‖d₂‖) (Real.sin (ℓ / 2)) 2,
                 mul_pow ‖d₁‖ ‖d₂‖ 2]
    nlinarith [norm_nonneg (cross3 d₁ d₂),
               mul_nonneg (mul_nonneg (norm_nonneg d₁) (norm_nonneg d₂)) hsin_ℓ_nn]
  rw [cross3_triangle_eq, hd3_norm]
  calc 2 * ‖cross3 d₁ d₂‖
      ≤ 2 * (‖d₁‖ * ‖d₂‖ * Real.sin (ℓ / 2)) := by linarith
    _ = (‖d₁‖ * ‖d₂‖) * (2 * Real.sin (ℓ / 2)) := by ring
    _ ≤ (‖d₁‖ * ‖d₂‖) * ‖d₃‖ :=
        mul_le_mul_of_nonneg_left hd3_ge (mul_nonneg (norm_nonneg _) (norm_nonneg _))

noncomputable def circDist (L s t : ℝ) : ℝ :=
  min ((t - s) - L * ⌊(t - s) / L⌋) (L - ((t - s) - L * ⌊(t - s) / L⌋))

noncomputable def mkThickClosedCurve
    {L : ℝ} (hL3 : 3 * Real.pi < L)
    (γ T : ℝ → R3)
    (hPeriodic : ∀ t, γ (t + L) = γ t)
    (hT_cont : Continuous T)
    (hT_unit : ∀ t, ‖T t‖ = 1)
    (hγ_ftc : ∀ a b, a ≤ b → γ b - γ a = ∫ u in a..b, T u)
    (hT_cos : ∀ u v, |u - v| ≤ Real.pi → Real.cos |u - v| ≤ inner ℝ (T u) (T v))
    (hFar : ∀ s t, Real.pi ≤ circDist L s t → 2 ≤ ‖γ s - γ t‖) :
    ThickClosedCurve L 1 := by
  have hL : 0 < L := by linarith [Real.pi_pos]
  have hLip : ∀ s t, ‖γ s - γ t‖ ≤ |s - t| := by
    intro s t
    rcases le_total s t with hst | hts
    · rw [← norm_neg, neg_sub, hγ_ftc s t hst, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
      calc ‖∫ u in s..t, T u‖ ≤ ∫ u in s..t, ‖T u‖ := intervalIntegral.norm_integral_le_integral_norm hst
        _ = ∫ _u in s..t, (1 : ℝ) := intervalIntegral.integral_congr (fun u _ => hT_unit u)
        _ = t - s := by simp
    · rw [hγ_ftc t s hts, abs_of_nonneg (sub_nonneg.mpr hts)]
      calc ‖∫ u in t..s, T u‖ ≤ ∫ u in t..s, ‖T u‖ := intervalIntegral.norm_integral_le_integral_norm hts
        _ = ∫ _u in t..s, (1 : ℝ) := intervalIntegral.integral_congr (fun u _ => hT_unit u)
        _ = s - t := by simp
  have hPerZ : ∀ (k : ℤ) (t : ℝ), γ (t + (k : ℝ) * L) = γ t := by
    intro k
    induction k using Int.induction_on with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      have h1 : t + (((n : ℤ) + 1 : ℤ) : ℝ) * L = (t + ((n : ℤ) : ℝ) * L) + L := by push_cast; ring
      rw [h1, hPeriodic, ih]
    | pred n ih =>
      intro t
      have h1 : γ (t + (((-(n : ℤ) - 1 : ℤ) : ℝ) * L) + L) = γ (t + (((-(n : ℤ) - 1 : ℤ) : ℝ) * L)) :=
        hPeriodic _
      have h2 : t + (((-(n : ℤ) - 1 : ℤ) : ℝ) * L) + L = t + ((-(n : ℤ) : ℤ) : ℝ) * L := by push_cast; ring
      rw [h2, ih] at h1
      exact h1.symm
  have hShort_pos : ∀ a b, a < b → b - a ≤ Real.pi → 0 < ‖γ b - γ a‖ := by
    intro a b hab hlen
    let m : ℝ := (a + b) / 2
    have hTm : ‖T m‖ = 1 := hT_unit m
    have hcs : inner ℝ (γ b - γ a) (T m) ≤ ‖γ b - γ a‖ := by
      calc inner ℝ (γ b - γ a) (T m) ≤ ‖γ b - γ a‖ * ‖T m‖ := real_inner_le_norm _ _
        _ = ‖γ b - γ a‖ := by rw [hTm, mul_one]
    have hint_T : IntervalIntegrable T volume a b := hT_cont.intervalIntegrable a b
    have hinner_int : inner ℝ (γ b - γ a) (T m) = ∫ u in a..b, inner ℝ (T u) (T m) := by
      rw [hγ_ftc a b hab.le]
      exact inner_intervalIntegral (T m) hint_T
    have hcos_int : ∫ u in a..b, Real.cos (u - m) = 2 * Real.sin ((b - a) / 2) := by
      rw [intervalIntegral.integral_comp_sub_right (fun x => Real.cos x) m, integral_cos]
      have ha : a - m = -((b - a) / 2) := by dsimp only [m]; ring
      have hb : b - m = (b - a) / 2 := by dsimp only [m]; ring
      rw [ha, hb, Real.sin_neg]; ring
    have hmono : ∫ u in a..b, Real.cos (u - m) ≤ ∫ u in a..b, inner ℝ (T u) (T m) := by
      apply intervalIntegral.integral_mono_on hab.le
      · exact (Real.continuous_cos.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
      · exact (hT_cont.inner continuous_const).intervalIntegrable a b
      · intro u hu
        rw [← Real.cos_abs (u - m)]
        apply hT_cos u m
        dsimp only [m]; rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
    have hsin_pos : 0 < Real.sin ((b - a) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    linarith
  have hInj : ∀ s t, 0 ≤ s → s < L → 0 ≤ t → t < L → γ s = γ t → s = t := by
    intro s t hs0 hsL ht0 htL hst
    by_contra hne
    wlog hlt : s < t generalizing s t
    · exact this t s ht0 htL hs0 hsL hst.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    have hnorm0 : ‖γ s - γ t‖ = 0 := by rw [hst, sub_self, norm_zero]
    have hcd : circDist L s t = min (t - s) (L - (t - s)) := by
      unfold circDist
      have hfl : ⌊(t - s) / L⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by positivity, (div_lt_one hL).mpr (by linarith)⟩
      simp [hfl]
    by_cases hfar : Real.pi ≤ circDist L s t
    · have := hFar s t hfar; linarith
    · rw [hcd] at hfar
      have hlt_or : t - s < Real.pi ∨ L - (t - s) < Real.pi := by
        by_contra hboth
        push Not at hboth
        exact hfar (le_min hboth.1 hboth.2)
      rcases hlt_or with h1 | h2
      · have hpos := hShort_pos s t hlt h1.le
        rw [hst, sub_self, norm_zero] at hpos; linarith
      · have hpos := hShort_pos t (s + L) (by linarith) (by linarith)
        rw [hPeriodic s, hst, sub_self, norm_zero] at hpos; linarith
  have hThick : ∀ s₁ s₂ s₃,
      2 * (1 : ℝ) * ‖cross3 (γ s₂ - γ s₁) (γ s₃ - γ s₁)‖ ≤
        ‖γ s₂ - γ s₁‖ * ‖γ s₃ - γ s₂‖ * ‖γ s₁ - γ s₃‖ := by
    intro s₁ s₂ s₃
    rw [mul_one]
    let r₁ := s₁ - L * ⌊s₁ / L⌋
    let r₂ := s₂ - L * ⌊s₂ / L⌋
    let r₃ := s₃ - L * ⌊s₃ / L⌋
    have hγr : ∀ s : ℝ, γ (s - L * ⌊s / L⌋) = γ s := by
      intro s
      have := hPerZ (-⌊s / L⌋) s
      have heq : s + ((-⌊s / L⌋ : ℤ) : ℝ) * L = s - L * ⌊s / L⌋ := by push_cast; ring
      rwa [heq] at this
    rw [← hγr s₁, ← hγr s₂, ← hγr s₃]
    have hr_mem : ∀ s : ℝ, 0 ≤ s - L * ⌊s / L⌋ ∧ s - L * ⌊s / L⌋ < L := by
      intro s
      have h1 : (⌊s / L⌋ : ℝ) ≤ s / L := Int.floor_le _
      have h2 : s / L < (⌊s / L⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have h1' := (le_div_iff₀ hL).mp h1
      have h2' := (div_lt_iff₀ hL).mp h2
      constructor <;> linarith
    by_cases hbig : 2 ≤ ‖γ r₂ - γ r₁‖ ∨ 2 ≤ ‖γ r₃ - γ r₂‖ ∨ 2 ≤ ‖γ r₁ - γ r₃‖
    · exact thick_of_chord_ge_two hbig
    have hlt12 : circDist L r₁ r₂ < Real.pi := by
      by_contra hc; exact hbig (Or.inl (by rw [norm_sub_rev]; exact hFar r₁ r₂ (not_lt.mp hc)))
    have hlt23 : circDist L r₂ r₃ < Real.pi := by
      by_contra hc; exact hbig (Or.inr (Or.inl (by rw [norm_sub_rev]; exact hFar r₂ r₃ (not_lt.mp hc))))
    have hlt31 : circDist L r₃ r₁ < Real.pi := by
      by_contra hc; exact hbig (Or.inr (Or.inr (by rw [norm_sub_rev]; exact hFar r₃ r₁ (not_lt.mp hc))))
    have hsym : ∀ (a b c : ℝ), 0 ≤ a → a ≤ b → b ≤ c → c < L →
        circDist L a b < Real.pi → circDist L b c < Real.pi → circDist L c a < Real.pi →
        2 * ‖cross3 (γ b - γ a) (γ c - γ a)‖ ≤ ‖γ b - γ a‖ * ‖γ c - γ b‖ * ‖γ a - γ c‖ := by
      intro a b c ha0 hab hbc hcL hd1 hd2 hd3
      have hcd_le : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y < L → circDist L x y = min (y - x) (L - (y - x)) := by
        intro x y hx0 hxy hyL
        unfold circDist
        have hfl : ⌊(y - x) / L⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by positivity, (div_lt_one hL).mpr (by linarith)⟩
        simp [hfl]
      have hcd_ca : circDist L c a = min (c - a) (L - (c - a)) := by
        unfold circDist
        by_cases hca : a = c
        · subst hca; simp [hL.le]
        · have hfl : ⌊(a - c) / L⌋ = -1 := by
            apply Int.floor_eq_iff.mpr
            push_cast
            constructor
            · rw [le_div_iff₀ hL]; linarith
            · rw [div_lt_iff₀ hL]; linarith [lt_of_le_of_ne (hab.trans hbc) hca]
          simp [hfl]; rw [min_comm]; congr 1; ring
      rw [hcd_le a b ha0 hab (hbc.trans_lt hcL)] at hd1
      rw [hcd_le b c (ha0.trans hab) hbc hcL] at hd2
      rw [hcd_ca] at hd3
      by_cases hca_le : c - a ≤ Real.pi
      · exact thick_on_short_arc hab hbc hca_le hT_cont.continuousOn (fun u _ => hT_unit u)
          (fun x y _ hxy _ => hγ_ftc x y hxy)
          (fun u hu v hv => hT_cos u v (by rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]))
      · have hLca : L - (c - a) < Real.pi := by
          rcases lt_or_ge (c - a) Real.pi with h | h
          · exact absurd h.le hca_le
          · exact (min_lt_iff.mp hd3).resolve_left (not_lt.mpr h)
        by_cases hba_gt : Real.pi < b - a
        · have hLba : L - (b - a) < Real.pi := (min_lt_iff.mp hd1).resolve_left (not_lt.mpr hba_gt.le)
          have hth := thick_on_short_arc (s₁ := b) (s₂ := c) (s₃ := a + L) hbc (by linarith) (by linarith)
            hT_cont.continuousOn (fun u _ => hT_unit u)
            (fun x y _ hxy _ => hγ_ftc x y hxy)
            (fun u hu v hv => hT_cos u v (by rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]))
          rw [hPeriodic a] at hth
          have hc1 : cross3 (γ b - γ a) (γ c - γ a) = cross3 (γ c - γ b) (γ a - γ b) := by
            ext i; fin_cases i <;> simp [cross3, PiLp.sub_apply] <;> ring
          rw [hc1]
          have hne : ‖γ c - γ b‖ * ‖γ a - γ c‖ * ‖γ b - γ a‖ = ‖γ b - γ a‖ * ‖γ c - γ b‖ * ‖γ a - γ c‖ := by ring
          linarith [hth]
        · have hcb_gt : Real.pi < c - b := by linarith
          have hLcb : L - (c - b) < Real.pi := (min_lt_iff.mp hd2).resolve_left (not_lt.mpr hcb_gt.le)
          have hth := thick_on_short_arc (s₁ := c - L) (s₂ := a) (s₃ := b) (by linarith) hab (by linarith)
            hT_cont.continuousOn (fun u _ => hT_unit u)
            (fun x y _ hxy _ => hγ_ftc x y hxy)
            (fun u hu v hv => hT_cos u v (by rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]))
          have hpc : γ (c - L) = γ c := by have := hPerZ (-1) c; simpa [sub_eq_add_neg] using this
          rw [hpc] at hth
          have hc1 : cross3 (γ b - γ a) (γ c - γ a) = cross3 (γ a - γ c) (γ b - γ c) := by
            ext i; fin_cases i <;> simp [cross3, PiLp.sub_apply] <;> ring
          rw [hc1]
          have hmul : ‖γ a - γ c‖ * ‖γ b - γ a‖ * ‖γ c - γ b‖ = ‖γ b - γ a‖ * ‖γ c - γ b‖ * ‖γ a - γ c‖ := by ring
          linarith [hth, hmul]
    have hcd_sym : ∀ x y : ℝ, circDist L x y = circDist L y x := by
      intro x y
      unfold circDist
      have hneg_div : (x - y) / L = -((y - x) / L) := by ring
      by_cases hInt : ∃ k : ℤ, (y - x) / L = k
      · rcases hInt with ⟨k, hk⟩
        have hk' : (x - y) / L = ((-k : ℤ) : ℝ) := by rw [hneg_div, hk]; push_cast; ring
        have hf1 : ⌊(y - x) / L⌋ = k := by rw [hk]; exact Int.floor_intCast k
        have hf2 : ⌊(x - y) / L⌋ = -k := by rw [hk']; exact Int.floor_intCast (-k)
        have he1 : y - x - L * (k : ℝ) = 0 := by have := (div_eq_iff hL.ne').mp hk; linarith
        have he2 : x - y - L * ((-k : ℤ) : ℝ) = 0 := by push_cast; linarith
        rw [hf1, hf2, he1, he2]
      · have hnot : (y - x) / L ≠ (⌊(y - x) / L⌋ : ℝ) := fun h => hInt ⟨_, h⟩
        have hlt : (⌊(y - x) / L⌋ : ℝ) < (y - x) / L := lt_of_le_of_ne (Int.floor_le _) (Ne.symm hnot)
        have hlt1 : (y - x) / L < (⌊(y - x) / L⌋ : ℝ) + 1 := Int.lt_floor_add_one _
        have hfl_neg : ⌊(x - y) / L⌋ = -⌊(y - x) / L⌋ - 1 := by
          apply Int.floor_eq_iff.mpr
          rw [hneg_div]; push_cast
          constructor <;> linarith
        rw [hfl_neg, min_comm]
        push_cast; congr 1 <;> ring
    have hr1 := hr_mem s₁; have hr2 := hr_mem s₂; have hr3 := hr_mem s₃
    have hperm_eq : ∀ (p q w : R3),
        (2 * ‖cross3 (q - p) (w - p)‖ ≤ ‖q - p‖ * ‖w - q‖ * ‖p - w‖) →
        (2 * ‖cross3 (w - p) (q - p)‖ ≤ ‖w - p‖ * ‖q - w‖ * ‖p - q‖) ∧
        (2 * ‖cross3 (w - q) (p - q)‖ ≤ ‖w - q‖ * ‖p - w‖ * ‖q - p‖) := by
      intro p q w h
      constructor
      · rw [norm_cross3_perm, norm_sub_rev q w, norm_sub_rev p q, norm_sub_rev w p]
        linarith
      · have hc : ‖cross3 (w - q) (p - q)‖ = ‖cross3 (q - p) (w - p)‖ := by
          have : cross3 (w - q) (p - q) = cross3 (q - p) (w - p) := by
            ext i; fin_cases i <;> simp [cross3, PiLp.sub_apply] <;> ring
          rw [this]
        rw [hc]; linarith
    rcases le_total r₁ r₂ with h12 | h21
    · rcases le_total r₂ r₃ with h23 | h32
      · exact hsym r₁ r₂ r₃ hr1.1 h12 h23 hr3.2 hlt12 hlt23 hlt31
      · rcases le_total r₁ r₃ with h13 | h31
        · exact (hperm_eq (γ r₁) (γ r₃) (γ r₂)
            (hsym r₁ r₃ r₂ hr1.1 h13 h32 hr2.2 (by rwa [hcd_sym]) (by rwa [hcd_sym]) (by rwa [hcd_sym]))).1
        · exact (hperm_eq (γ r₃) (γ r₁) (γ r₂)
            (hsym r₃ r₁ r₂ hr3.1 h31 h12 hr2.2 hlt31 hlt12 hlt23)).2
    · rcases le_total r₁ r₃ with h13 | h31
      · have h := hsym r₂ r₁ r₃ hr2.1 h21 h13 hr3.2 (by rwa [hcd_sym]) (by rwa [hcd_sym]) (by rwa [hcd_sym])
        exact (hperm_eq (γ r₁) (γ r₃) (γ r₂) (hperm_eq (γ r₂) (γ r₁) (γ r₃) h).2).1
      · rcases le_total r₂ r₃ with h23 | h32
        · exact (hperm_eq (γ r₂) (γ r₃) (γ r₁)
            (hsym r₂ r₃ r₁ hr2.1 h23 h31 hr1.2 hlt23 hlt31 hlt12)).2 |> fun h => (hperm_eq _ _ _ h).2
        · have h := hsym r₃ r₂ r₁ hr3.1 h32 h21 hr1.2 (by rwa [hcd_sym]) (by rwa [hcd_sym]) (by rwa [hcd_sym])
          exact (hperm_eq (γ r₁) (γ r₃) (γ r₂) (hperm_eq (γ r₂) (γ r₁) (γ r₃) (hperm_eq (γ r₃) (γ r₂) (γ r₁) h).2).2).1
  exact ⟨γ, hL, one_pos, hPeriodic, hLip, hInj, hThick⟩

end TightKnotC22b
