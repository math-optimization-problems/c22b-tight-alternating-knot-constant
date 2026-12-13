module

public import C22b.PieceChain


@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b

noncomputable def wrapMod (L t : ℝ) : ℝ := t - L * (⌊t / L⌋ : ℝ)

lemma wrapMod_mem {L : ℝ} (hL : 0 < L) (t : ℝ) :
    wrapMod L t ∈ Set.Ico 0 L := by
  unfold wrapMod
  have h1 : (⌊t / L⌋ : ℝ) ≤ t / L := Int.floor_le _
  have h2 : t / L < (⌊t / L⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have h1' := (le_div_iff₀ hL).mp h1
  have h2' := (div_lt_iff₀ hL).mp h2
  exact ⟨by linarith, by linarith⟩

lemma wrapMod_add_L {L : ℝ} (hL : 0 < L) (t : ℝ) :
    wrapMod L (t + L) = wrapMod L t := by
  unfold wrapMod
  have hdiv : (t + L) / L = t / L + 1 := by field_simp [hL.ne']
  rw [hdiv, Int.floor_add_one]; push_cast; ring

lemma wrapMod_eq_sub {L : ℝ} (hL : 0 < L) {k : ℤ} {t : ℝ}
    (h1 : (k : ℝ) * L ≤ t) (h2 : t < ((k + 1 : ℤ) : ℝ) * L) :
    wrapMod L t = t - (k : ℝ) * L := by
  unfold wrapMod
  have hfl : ⌊t / L⌋ = k := by
    rw [Int.floor_eq_iff]
    constructor
    · exact (le_div_iff₀ hL).mpr h1
    · rw [div_lt_iff₀ hL]; push_cast at h2; linarith
  rw [hfl]; ring

lemma wrapPos_eq_on_Icc (P : ArcPiece) (hpos : P.pos P.len = P.pos 0) (k : ℤ) {t : ℝ}
    (ht : t ∈ Set.Icc ((k : ℝ) * P.len) (((k + 1 : ℤ) : ℝ) * P.len)) :
    P.pos (wrapMod P.len t) = P.pos (t - (k : ℝ) * P.len) := by
  by_cases hlt : t < ((k + 1 : ℤ) : ℝ) * P.len
  · rw [wrapMod_eq_sub P.hlen ht.1 hlt]
  · have heq : t = ((k + 1 : ℤ) : ℝ) * P.len := le_antisymm ht.2 (not_lt.mp hlt)
    rw [heq]
    have hfl : ⌊(((k + 1 : ℤ) : ℝ) * P.len) / P.len⌋ = k + 1 := by
      rw [mul_div_cancel_right₀ _ P.hlen.ne', Int.floor_intCast]
    have hw : wrapMod P.len (((k + 1 : ℤ) : ℝ) * P.len) = 0 := by
      unfold wrapMod; rw [hfl]; ring
    have hsub : ((k + 1 : ℤ) : ℝ) * P.len - (k : ℝ) * P.len = P.len := by push_cast; ring
    rw [hw, hsub, hpos]

lemma wrapVel_eq_on_Icc (P : ArcPiece) (hvel : P.vel P.len = P.vel 0) (k : ℤ) {t : ℝ}
    (ht : t ∈ Set.Icc ((k : ℝ) * P.len) (((k + 1 : ℤ) : ℝ) * P.len)) :
    P.vel (wrapMod P.len t) = P.vel (t - (k : ℝ) * P.len) := by
  by_cases hlt : t < ((k + 1 : ℤ) : ℝ) * P.len
  · rw [wrapMod_eq_sub P.hlen ht.1 hlt]
  · have heq : t = ((k + 1 : ℤ) : ℝ) * P.len := le_antisymm ht.2 (not_lt.mp hlt)
    rw [heq]
    have hfl : ⌊(((k + 1 : ℤ) : ℝ) * P.len) / P.len⌋ = k + 1 := by
      rw [mul_div_cancel_right₀ _ P.hlen.ne', Int.floor_intCast]
    have hw : wrapMod P.len (((k + 1 : ℤ) : ℝ) * P.len) = 0 := by
      unfold wrapMod; rw [hfl]; ring
    have hsub : ((k + 1 : ℤ) : ℝ) * P.len - (k : ℝ) * P.len = P.len := by push_cast; ring
    rw [hw, hsub, hvel]

lemma continuous_wrapVel (P : ArcPiece) (hvel : P.vel P.len = P.vel 0) :
    Continuous (fun t => P.vel (wrapMod P.len t)) := by
  have hIcc : ∀ k : ℤ, ContinuousOn (fun t => P.vel (wrapMod P.len t))
      (Set.Icc ((k : ℝ) * P.len) (((k + 1 : ℤ) : ℝ) * P.len)) := by
    intro k
    have hc : ContinuousOn (fun t => P.vel (t - (k : ℝ) * P.len))
        (Set.Icc ((k : ℝ) * P.len) (((k + 1 : ℤ) : ℝ) * P.len)) :=
      P.hvel_cont.comp (continuous_id.sub continuous_const).continuousOn
        (fun t ht => ⟨by linarith [ht.1], by push_cast at ht; linarith [ht.2]⟩)
    exact hc.congr fun t ht => wrapVel_eq_on_Icc P hvel k ht
  rw [continuous_iff_continuousAt]
  intro t₀
  set k : ℤ := ⌊t₀ / P.len⌋
  have hmem1 : Set.Icc (((k - 1 : ℤ) : ℝ) * P.len) (((k + 1 : ℤ) : ℝ) * P.len) ∈ nhds t₀ := by
    have hlo : ((k - 1 : ℤ) : ℝ) * P.len < t₀ := by
      have h1 : (k : ℝ) * P.len ≤ t₀ := (le_div_iff₀ P.hlen).mp (Int.floor_le _)
      push_cast; linarith [P.hlen]
    have hhi : t₀ < ((k + 1 : ℤ) : ℝ) * P.len := by
      have h2 := (div_lt_iff₀ P.hlen).mp (Int.lt_floor_add_one (t₀ / P.len))
      push_cast; linarith
    exact Icc_mem_nhds hlo hhi
  have hunion : Set.Icc (((k - 1 : ℤ) : ℝ) * P.len) (((k + 1 : ℤ) : ℝ) * P.len) =
      Set.Icc (((k - 1 : ℤ) : ℝ) * P.len) ((k : ℝ) * P.len) ∪
      Set.Icc ((k : ℝ) * P.len) (((k + 1 : ℤ) : ℝ) * P.len) := by
    refine (Set.Icc_union_Icc_eq_Icc ?_ ?_).symm
    · push_cast; linarith [P.hlen]
    · push_cast; linarith [P.hlen]
  have hc_prev : ContinuousOn (fun t => P.vel (wrapMod P.len t))
      (Set.Icc (((k - 1 : ℤ) : ℝ) * P.len) ((k : ℝ) * P.len)) := by
    simpa [show ((k - 1 + 1 : ℤ) : ℝ) = (k : ℝ) by push_cast; ring] using hIcc (k - 1)
  have hcomb : ContinuousOn (fun t => P.vel (wrapMod P.len t))
      (Set.Icc (((k - 1 : ℤ) : ℝ) * P.len) (((k + 1 : ℤ) : ℝ) * P.len)) := by
    rw [hunion]
    exact hc_prev.union_of_isClosed (hIcc k) isClosed_Icc isClosed_Icc
  exact hcomb.continuousAt hmem1

private lemma wrap_ftc_single (P : ArcPiece) (hpos : P.pos P.len = P.pos 0)
    (hvel : P.vel P.len = P.vel 0) (k : ℤ) {a b : ℝ}
    (ha : a ∈ Set.Icc ((k : ℝ) * P.len) (((k + 1 : ℤ) : ℝ) * P.len))
    (hb : b ∈ Set.Icc ((k : ℝ) * P.len) (((k + 1 : ℤ) : ℝ) * P.len)) (hab : a ≤ b) :
    P.pos (wrapMod P.len b) - P.pos (wrapMod P.len a) =
      ∫ t in a..b, P.vel (wrapMod P.len t) := by
  rw [wrapPos_eq_on_Icc P hpos k hb, wrapPos_eq_on_Icc P hpos k ha]
  have hcongr : ∫ t in a..b, P.vel (wrapMod P.len t) = ∫ t in a..b, P.vel (t - (k : ℝ) * P.len) := by
    apply intervalIntegral.integral_congr; intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact wrapVel_eq_on_Icc P hvel k ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
  rw [hcongr, intervalIntegral.integral_comp_sub_right (fun u => P.vel u) ((k : ℝ) * P.len)]
  exact P.hpos_ftc (a - (k : ℝ) * P.len) (b - (k : ℝ) * P.len)
    (by linarith [ha.1]) (by linarith) (by push_cast at hb; linarith [hb.2])

lemma wrap_ftc (P : ArcPiece) (hpos : P.pos P.len = P.pos 0)
    (hvel : P.vel P.len = P.vel 0) (a b : ℝ) (hab : a ≤ b) :
    P.pos (wrapMod P.len b) - P.pos (wrapMod P.len a) =
      ∫ t in a..b, P.vel (wrapMod P.len t) := by
  have hcont := continuous_wrapVel P hvel
  set ka : ℤ := ⌊a / P.len⌋
  set kb : ℤ := ⌊b / P.len⌋
  have hkab : ka ≤ kb := Int.floor_mono (div_le_div_of_nonneg_right hab P.hlen.le)
  have hstep : ∀ d : ℕ, ∀ a b : ℝ, a ≤ b → ⌊b / P.len⌋ - ⌊a / P.len⌋ = (d : ℤ) →
      P.pos (wrapMod P.len b) - P.pos (wrapMod P.len a) =
        ∫ t in a..b, P.vel (wrapMod P.len t) := by
    intro d
    induction d with
    | zero =>
      intro a b hab hd
      have hkeq : ⌊b / P.len⌋ = ⌊a / P.len⌋ := by omega
      set k : ℤ := ⌊a / P.len⌋
      have ha1 : (k : ℝ) * P.len ≤ a := (le_div_iff₀ P.hlen).mp (Int.floor_le _)
      have hb2 : b ≤ ((k + 1 : ℤ) : ℝ) * P.len := by
        have := (div_lt_iff₀ P.hlen).mp (Int.lt_floor_add_one (b / P.len))
        rw [hkeq] at this; push_cast; linarith
      exact wrap_ftc_single P hpos hvel k ⟨ha1, hab.trans hb2⟩ ⟨ha1.trans hab, hb2⟩ hab
    | succ m ih =>
      intro a b hab hd
      set k : ℤ := ⌊a / P.len⌋
      set mid : ℝ := ((k + 1 : ℤ) : ℝ) * P.len
      have ha1 : (k : ℝ) * P.len ≤ a := (le_div_iff₀ P.hlen).mp (Int.floor_le _)
      have hamid : a ≤ mid := by
        have := (div_lt_iff₀ P.hlen).mp (Int.lt_floor_add_one (a / P.len))
        dsimp only [mid]; push_cast; linarith
      have hmidb : mid ≤ b := by
        have h1 : (k + 1 : ℤ) ≤ ⌊b / P.len⌋ := by omega
        have h2 : ((k + 1 : ℤ) : ℝ) ≤ (⌊b / P.len⌋ : ℝ) := by exact_mod_cast h1
        have h3 : (⌊b / P.len⌋ : ℝ) ≤ b / P.len := Int.floor_le _
        exact (le_div_iff₀ P.hlen).mp (h2.trans h3)
      have hfl_mid : ⌊mid / P.len⌋ = k + 1 := by
        dsimp only [mid]; rw [mul_div_cancel_right₀ _ P.hlen.ne', Int.floor_intCast]
      have h1 := wrap_ftc_single P hpos hvel k ⟨ha1, hamid⟩ ⟨by push_cast; linarith [P.hlen], le_rfl⟩ hamid
      have h2 := ih mid b hmidb (by rw [hfl_mid]; omega)
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont.intervalIntegrable a mid) (hcont.intervalIntegrable mid b)
      rw [← hadd, ← h1, ← h2]; abel
  exact hstep (kb - ka).toNat a b hab (by omega)

lemma wrap_vel_lip (P : ArcPiece) (hvel : P.vel P.len = P.vel 0)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {e : R3} (he : ‖e‖ = 1) (a b : ℝ) (hab : a ≤ b) :
    |Real.arcsin (η * inner ℝ (P.vel (wrapMod P.len b)) e) -
      Real.arcsin (η * inner ℝ (P.vel (wrapMod P.len a)) e)| ≤ b - a := by
  have hsingle : ∀ k : ℤ, ∀ a b : ℝ,
      a ∈ Set.Icc ((k : ℝ) * P.len) (((k + 1 : ℤ) : ℝ) * P.len) →
      b ∈ Set.Icc ((k : ℝ) * P.len) (((k + 1 : ℤ) : ℝ) * P.len) → a ≤ b →
      |Real.arcsin (η * inner ℝ (P.vel (wrapMod P.len b)) e) -
        Real.arcsin (η * inner ℝ (P.vel (wrapMod P.len a)) e)| ≤ b - a := by
    intro k a b ha hb hab
    rw [wrapVel_eq_on_Icc P hvel k hb, wrapVel_eq_on_Icc P hvel k ha]
    have h1 := P.hvel_lip η hη0 hη1 e he (a - (k : ℝ) * P.len) (b - (k : ℝ) * P.len)
      (by linarith [ha.1]) (by linarith) (by push_cast at hb; linarith [hb.2])
    linarith
  have hstep : ∀ d : ℕ, ∀ a b : ℝ, a ≤ b → ⌊b / P.len⌋ - ⌊a / P.len⌋ = (d : ℤ) →
      |Real.arcsin (η * inner ℝ (P.vel (wrapMod P.len b)) e) -
        Real.arcsin (η * inner ℝ (P.vel (wrapMod P.len a)) e)| ≤ b - a := by
    intro d
    induction d with
    | zero =>
      intro a b hab hd
      have hkeq : ⌊b / P.len⌋ = ⌊a / P.len⌋ := by omega
      set k : ℤ := ⌊a / P.len⌋
      have ha1 : (k : ℝ) * P.len ≤ a := (le_div_iff₀ P.hlen).mp (Int.floor_le _)
      have hb2 : b ≤ ((k + 1 : ℤ) : ℝ) * P.len := by
        have := (div_lt_iff₀ P.hlen).mp (Int.lt_floor_add_one (b / P.len))
        rw [hkeq] at this; push_cast; linarith
      exact hsingle k a b ⟨ha1, hab.trans hb2⟩ ⟨ha1.trans hab, hb2⟩ hab
    | succ m ih =>
      intro a b hab hd
      set k : ℤ := ⌊a / P.len⌋
      set mid : ℝ := ((k + 1 : ℤ) : ℝ) * P.len
      have ha1 : (k : ℝ) * P.len ≤ a := (le_div_iff₀ P.hlen).mp (Int.floor_le _)
      have hamid : a ≤ mid := by
        have := (div_lt_iff₀ P.hlen).mp (Int.lt_floor_add_one (a / P.len))
        dsimp only [mid]; push_cast; linarith
      have hmidb : mid ≤ b := by
        have h1 : (k + 1 : ℤ) ≤ ⌊b / P.len⌋ := by omega
        have h2 : ((k + 1 : ℤ) : ℝ) ≤ (⌊b / P.len⌋ : ℝ) := by exact_mod_cast h1
        exact (le_div_iff₀ P.hlen).mp (h2.trans (Int.floor_le _))
      have hfl_mid : ⌊mid / P.len⌋ = k + 1 := by
        dsimp only [mid]; rw [mul_div_cancel_right₀ _ P.hlen.ne', Int.floor_intCast]
      have h1 := hsingle k a mid ⟨ha1, hamid⟩ ⟨by dsimp only [mid]; push_cast; linarith [P.hlen], le_rfl⟩ hamid
      have h2 := ih mid b hmidb (by rw [hfl_mid]; omega)
      have htri := abs_sub_le
        (Real.arcsin (η * inner ℝ (P.vel (wrapMod P.len b)) e))
        (Real.arcsin (η * inner ℝ (P.vel (wrapMod P.len mid)) e))
        (Real.arcsin (η * inner ℝ (P.vel (wrapMod P.len a)) e))
      linarith
  have hkab : ⌊a / P.len⌋ ≤ ⌊b / P.len⌋ := Int.floor_mono (div_le_div_of_nonneg_right hab P.hlen.le)
  exact hstep (⌊b / P.len⌋ - ⌊a / P.len⌋).toNat a b hab (by omega)

lemma circDist_wrapMod {L : ℝ} (hL : 0 < L) (s t : ℝ) :
    circDist L (wrapMod L s) (wrapMod L t) = circDist L s t := by
  unfold circDist wrapMod
  have hdiff : (t - L * (⌊t / L⌋ : ℝ)) - (s - L * (⌊s / L⌋ : ℝ)) =
      (t - s) - L * ((⌊t / L⌋ - ⌊s / L⌋ : ℤ) : ℝ) := by push_cast; ring
  have hdiv : ((t - s) - L * ((⌊t / L⌋ - ⌊s / L⌋ : ℤ) : ℝ)) / L =
      (t - s) / L - ((⌊t / L⌋ - ⌊s / L⌋ : ℤ) : ℝ) := by field_simp [hL.ne']
  have hfl : ⌊((t - L * (⌊t / L⌋ : ℝ)) - (s - L * (⌊s / L⌋ : ℝ))) / L⌋ =
      ⌊(t - s) / L⌋ - (⌊t / L⌋ - ⌊s / L⌋) := by
    rw [hdiff, hdiv, Int.floor_sub_intCast]
  have hrem : ((t - L * (⌊t / L⌋ : ℝ)) - (s - L * (⌊s / L⌋ : ℝ))) -
      L * (⌊((t - L * (⌊t / L⌋ : ℝ)) - (s - L * (⌊s / L⌋ : ℝ))) / L⌋ : ℝ) =
      (t - s) - L * (⌊(t - s) / L⌋ : ℝ) := by
    rw [hfl, hdiff]; push_cast; ring
  rw [hrem]

noncomputable def ArcPiece.closeLoop (P : ArcPiece)
    (hL3 : 3 * Real.pi < P.len)
    (hpos : P.pos P.len = P.pos 0) (hvel : P.vel P.len = P.vel 0)
    (hFar : ∀ s t, s ∈ Set.Ico 0 P.len → t ∈ Set.Ico 0 P.len →
      Real.pi ≤ circDist P.len s t → 2 ≤ ‖P.pos s - P.pos t‖) :
    ThickClosedCurve P.len 1 :=
  mkThickClosedCurve hL3
    (fun t => P.pos (wrapMod P.len t))
    (fun t => P.vel (wrapMod P.len t))
    (fun t => by rw [wrapMod_add_L P.hlen])
    (continuous_wrapVel P hvel)
    (fun t => P.hvel_unit _ ⟨(wrapMod_mem P.hlen t).1, (wrapMod_mem P.hlen t).2.le⟩)
    (fun a b hab => wrap_ftc P hpos hvel a b hab)
    (by
      intro u v huv
      have hunit : ∀ t, ‖P.vel (wrapMod P.len t)‖ = 1 :=
        fun t => P.hvel_unit _ ⟨(wrapMod_mem P.hlen t).1, (wrapMod_mem P.hlen t).2.le⟩
      rcases le_total u v with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at huv ⊢
        simpa [real_inner_comm] using inner_unit_ge_cos_of_arcsin_lip
          (f := fun t => inner ℝ (P.vel (wrapMod P.len t)) (P.vel (wrapMod P.len u)))
          hle huv
          (fun x _ => by
            calc |inner ℝ (P.vel (wrapMod P.len x)) (P.vel (wrapMod P.len u))|
                ≤ ‖P.vel (wrapMod P.len x)‖ * ‖P.vel (wrapMod P.len u)‖ := abs_real_inner_le_norm _ _
              _ = 1 := by rw [hunit, hunit, mul_one])
          (by rw [real_inner_self_eq_norm_sq, hunit, one_pow])
          (fun η hη0 hη1 x _ y _ => by
            rcases le_total x y with hxy | hyx
            · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
              exact wrap_vel_lip P hvel hη0 hη1 (hunit u) x y hxy
            · rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub]
              exact wrap_vel_lip P hvel hη0 hη1 (hunit u) y x hyx)
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at huv ⊢
        simpa [real_inner_comm] using inner_unit_ge_cos_of_arcsin_lip
          (f := fun t => inner ℝ (P.vel (wrapMod P.len t)) (P.vel (wrapMod P.len v)))
          hle huv
          (fun x _ => by
            calc |inner ℝ (P.vel (wrapMod P.len x)) (P.vel (wrapMod P.len v))|
                ≤ ‖P.vel (wrapMod P.len x)‖ * ‖P.vel (wrapMod P.len v)‖ := abs_real_inner_le_norm _ _
              _ = 1 := by rw [hunit, hunit, mul_one])
          (by rw [real_inner_self_eq_norm_sq, hunit, one_pow])
          (fun η hη0 hη1 x _ y _ => by
            rcases le_total x y with hxy | hyx
            · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
              exact wrap_vel_lip P hvel hη0 hη1 (hunit v) x y hxy
            · rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub]
              exact wrap_vel_lip P hvel hη0 hη1 (hunit v) y x hyx))
    (fun s t hcd => hFar _ _ (wrapMod_mem P.hlen s) (wrapMod_mem P.hlen t)
      (by rwa [circDist_wrapMod P.hlen]))

noncomputable def ThickClosedCurve.mapReflectY {L τ : ℝ} (C : ThickClosedCurve L τ) :
    ThickClosedCurve L τ where
  γ := fun t => reflectY (C.γ t)
  hL := C.hL
  hτ := C.hτ
  hPeriodic := fun t => by rw [C.hPeriodic t]
  hLip := fun s t => by rw [← reflectY_sub, norm_reflectY]; exact C.hLip s t
  hInj := fun s t hs0 hs1 ht0 ht1 heq => by
    apply C.hInj s t hs0 hs1 ht0 ht1
    have h := congrArg reflectY heq
    simpa [reflectY_reflectY] using h
  hThick := fun s₁ s₂ s₃ => by
    simp only [← reflectY_sub, norm_cross3_reflectY, norm_reflectY]
    exact C.hThick s₁ s₂ s₃

end TightKnotC22b
