module

public import C22b.IsotopyPwl
public import C22b.VZMono
public import C22b.KnotImage


@[expose] public section

open Real

namespace TightKnotC22b

lemma rawCaps_z_bounds {n : ℕ} :
    (∀ p ∈ rawBotInSet ∪ rawBotOutSet, p 2 ≤ 0) ∧
    (∀ p ∈ rawTop1Set n ∪ rawTop2Set n, paramZ n ≤ p 2) := by
  have hcz : ∀ o, 0 < capZ o := fun o => by cases o <;> [exact capZ_in_gt_two.trans' (by norm_num); exact capZ_out_pos]
  have hbf : ∀ o cs φ, φ ∈ Set.Icc 0 (capΘ o) → bfPos o cs φ 2 ≤ 0 := fun o cs φ hφ => bfPos_z_nonpos o cs hφ.1 hφ.2
  have hbs : ∀ o α, α ∈ Set.Icc 0 Real.pi → bsPos o α 2 ≤ 0 := fun o α hα => by
    change -capZ o - capD o * Real.sin α ≤ 0
    nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2, hcz o, capD_pos o]
  have htf : ∀ o cs φ, φ ∈ Set.Icc 0 (capΘ o) → paramZ n ≤ tfPos n o cs φ 2 := fun o cs φ hφ => by
    change paramZ n ≤ paramZ n - bfPos o cs φ 2; linarith [hbf o cs φ hφ]
  have htv : ∀ o cs s, s ∈ Set.Icc 0 (capZstar - capZ o) → paramZ n ≤ tvPos n o cs s 2 := fun o cs s hs => by
    change paramZ n ≤ paramZ n + capZ o + s; linarith [hcz o, hs.1]
  have hts : ∀ sec α, α ∈ Set.Icc 0 Real.pi → paramZ n ≤ tsPos sec n α 2 := fun sec α hα => by
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2
    cases sec <;> (change paramZ n ≤ paramZ n + capZstar + capNormUp / 2 * Real.sin α; nlinarith [capZstar_gt_nine, capNormUp_pos])
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rcases hp with ((⟨φ, hφ, rfl⟩ | ⟨α, hα, rfl⟩) | ⟨φ, hφ, rfl⟩) | ((⟨φ, hφ, rfl⟩ | ⟨α, hα, rfl⟩) | ⟨φ, hφ, rfl⟩)
    · exact hbf false (-1) φ hφ
    · exact hbs false α hα
    · exact hbf false 1 φ hφ
    · exact hbf true (-1) φ hφ
    · exact hbs true α hα
    · exact hbf true 1 φ hφ
  · rcases hp with ((((⟨φ, hφ, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨α, hα, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨φ, hφ, rfl⟩) |
                   ((((⟨φ, hφ, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨α, hα, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨φ, hφ, rfl⟩)
    · exact htf true 1 φ hφ
    · exact htv true 1 s hs
    · exact hts false α hα
    · exact htv false (-1) s hs
    · exact htf false (-1) φ hφ
    · exact htf false 1 φ hφ
    · exact htv false 1 s hs
    · exact hts true α hα
    · exact htv true (-1) s hs
    · exact htf true (-1) φ hφ

lemma cCenter_gt_28 : (14 : ℝ) / 5 < cCenter := by
  have hx : unwoundX false 0 = capX false := by
    unfold unwoundX capX; rw [(strand_zero_bdy false 1).2.1, zero_mul, Real.cos_zero, Real.sin_zero]; ring
  have hy : unwoundY false 0 = 0 := by
    unfold unwoundY; rw [(strand_zero_bdy false 1).2.1, (strand_zero_bdy false 1).1, zero_mul, Real.sin_zero, Real.cos_zero]; ring
  have hb := (unwound_bounds 0).1
  rw [hx, hy, zero_pow two_ne_zero, add_zero] at hb
  have habs : |capX false - cCenter| < (1 : ℝ) / 5 :=
    (sq_lt_sq.mp (by linarith : (capX false - cCenter) ^ 2 < ((1 : ℝ) / 5) ^ 2)).trans_eq (abs_of_pos (by norm_num))
  linarith [capX_out_gt_one, capX_sep_gt_two, (abs_lt.mp habs).2]

lemma strandZ_zero (o : Bool) : strandZ o 0 = 0 := (strand_zero_bdy o 1).2.1

lemma strandZ_paramU (o : Bool) (n : ℕ) : strandZ o (paramU n) = paramZ n := by
  simpa [strandPos, strandZ_zero] using congrArg (fun p : R3 => p 2) (strandPos_add_paramU o 1 n 0)

lemma paramZ_mul_cAlpha (n : ℕ) : paramZ n * cAlpha = ((31 * n : ℤ) : ℝ) * (2 * Real.pi) := by
  have hm : (fmul lam_iv_lit h_iv_lit).Mem (clam * ch) := by
    rw [fmul_eq]
    exact Iv.mem_mul (by rw [scalar_iv_lit_eq.2.1]; exact mem_lam_iv)
      (by rw [scalar_iv_lit_eq.2.2.1]; exact mem_h_iv)
  rcases mul_ne_zero_iff.mp ((div_pos (by exact_mod_cast vz_unwound_decide.2.2.2.2.1) scaleR_pos).trans_le hm.1).ne' with ⟨hl, hh⟩
  unfold paramZ cAlpha paramQ; push_cast; field_simp [hl, hh]

lemma exists_inv_strandZ (o : Bool) (n : ℕ) (_hn : 1 ≤ n) :
    ∃ uInv : ℝ → ℝ,
      Continuous uInv ∧ StrictMono uInv ∧ Function.Surjective uInv ∧
      (∀ u, uInv (strandZ o u) = u) ∧ (∀ z, strandZ o (uInv z) = z) ∧
      uInv 0 = 0 ∧ uInv (paramZ n) = paramU n := by
  have hcont : Continuous (strandZ o) := continuous_iff_continuousAt.mpr fun u => (hasDerivAt_strandZ o u).continuousAt
  have hmono : StrictMono (strandZ o) := strictMono_strandZ o
  have hsurj : Function.Surjective (strandZ o) := fun y => by
    have hZpos : 0 < paramZ 1 := by linarith [paramZ_gt_twenty (n := 1) le_rfl]
    have hper : ∀ k : ℤ, strandZ o ((k : ℝ) * paramU 1) = (k : ℝ) * paramZ 1 := fun k => by
      induction k using Int.induction_on with
      | zero => simp [strandZ_zero]
      | succ m ih =>
        have hs := congrArg (fun p : R3 => p 2) (strandPos_add_paramU o 1 1 ((m : ℝ) * paramU 1))
        dsimp [strandPos] at hs; push_cast at ih ⊢
        rw [show ((m : ℝ) + 1) * paramU 1 = (m : ℝ) * paramU 1 + paramU 1 by ring, hs, ih]; ring
      | pred m ih =>
        have hs := congrArg (fun p : R3 => p 2) (strandPos_add_paramU o 1 1 (((-(m : ℤ) - 1 : ℤ) : ℝ) * paramU 1))
        dsimp [strandPos] at hs
        rw [show (((-(m : ℤ) - 1 : ℤ) : ℝ) * paramU 1) + paramU 1 = ((-(m : ℤ) : ℤ) : ℝ) * paramU 1 by push_cast; ring, ih] at hs
        push_cast at hs ⊢; linarith
    set k : ℤ := ⌊y / paramZ 1⌋
    have hlo : strandZ o ((k : ℝ) * paramU 1) ≤ y := hper k ▸ (le_div_iff₀ hZpos).mp (Int.floor_le _)
    have hhi : y ≤ strandZ o (((k + 1 : ℤ) : ℝ) * paramU 1) := by
      rw [hper]; push_cast; linarith [(div_lt_iff₀ hZpos).mp (Int.lt_floor_add_one (y / paramZ 1))]
    rcases intermediate_value_Icc (by push_cast; linarith [paramU_pos (n := 1) le_rfl]) hcont.continuousOn ⟨hlo, hhi⟩ with ⟨u, _, hu⟩
    exact ⟨u, hu⟩
  rcases continuous_param_inv (f := fun _ : Unit => strandZ o)
    (hcont.comp continuous_snd) (fun _ => hmono) (fun _ => hsurj) with ⟨g, hgc, hgl, hgr⟩
  refine ⟨g (), hgc.comp ((continuous_const (y := ())).prodMk continuous_id),
    fun a b hab => by by_contra hle; push Not at hle; exact absurd (hmono.monotone hle) (by rw [hgr () a, hgr () b]; linarith),
    fun u => ⟨strandZ o u, hgl () u⟩, fun u => hgl () u, fun z => hgr () z,
    by simpa [strandZ_zero] using hgl () 0, by simpa [strandZ_paramU] using hgl () (paramU n)⟩

noncomputable def bodyStep1Set (n : ℕ) : Set R3 :=
  {q | ∃ u ∈ Set.Icc 0 (paramU n), q = mkPt (unwoundX true u) (unwoundY true u) (strandZ true u)} ∪
  {q | ∃ u ∈ Set.Icc 0 (paramU n), q = mkPt (unwoundX false u) (unwoundY false u) (strandZ false u)} ∪
  {q | ∃ u ∈ Set.Icc 0 (paramU n), q = mkPt (-unwoundX true u) (-unwoundY true u) (strandZ true u)} ∪
  {q | ∃ u ∈ Set.Icc 0 (paramU n), q = mkPt (-unwoundX false u) (-unwoundY false u) (strandZ false u)}

noncomputable def bodyStep2Set (n : ℕ) : Set R3 :=
  {q | ∃ u ∈ Set.Icc 0 (paramU n), q = mkPt (unwoundX true u) (unwoundY true u) (strandZ true u)} ∪
  {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = mkPt (capX false) 0 z} ∪
  {q | ∃ u ∈ Set.Icc 0 (paramU n), q = mkPt (-unwoundX true u) (-unwoundY true u) (strandZ true u)} ∪
  {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = mkPt (-capX false) 0 z}

noncomputable def bodyStep3Set (n : ℕ) : Set R3 :=
  {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z; q = mkPt (unwoundX true a) (unwoundY true a) z} ∪
  {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = mkPt (capX false) 0 z} ∪
  {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z; q = mkPt (-unwoundX true a) (-unwoundY true a) z} ∪
  {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = mkPt (-capX false) 0 z}

noncomputable def capsReflected (n : ℕ) : Set R3 :=
  reflectY '' (rawTop1Set n ∪ rawTop2Set n ∪ rawBotInSet ∪ rawBotOutSet)

lemma capsReflected_z_out {n : ℕ} {p : R3} (hp : p ∈ capsReflected n) : p 2 ≤ 0 ∨ paramZ n ≤ p 2 := by
  rcases hp with ⟨q, ((ht1 | ht2) | hbi) | hbo, rfl⟩
  · exact Or.inr (rawCaps_z_bounds.2 q (Or.inl ht1))
  · exact Or.inr (rawCaps_z_bounds.2 q (Or.inr ht2))
  · exact Or.inl ((rawCaps_z_bounds (n := n)).1 q (Or.inl hbi))
  · exact Or.inl ((rawCaps_z_bounds (n := n)).1 q (Or.inr hbo))

lemma body_step1_unwind (n : ℕ) (hn : 1 ≤ n) :
    AmbientIsotopic (reflectY '' (rawBodySet n ∪ rawTop1Set n ∪ rawTop2Set n ∪ rawBotInSet ∪ rawBotOutSet))
      (bodyStep1Set n ∪ capsReflected n) := by
  let θ : ℝ → ℝ := fun z => -min (paramZ n) (max 0 z) * cAlpha
  have hθc : Continuous θ := ((continuous_const.min (continuous_const.max continuous_id)).neg).mul continuous_const
  let F : R3 → R3 := fun p => mkPt (Real.cos (θ (p 2)) * p 0 - Real.sin (θ (p 2)) * p 1)
    (Real.sin (θ (p 2)) * p 0 + Real.cos (θ (p 2)) * p 1) (p 2)
  have hZpos : 0 < paramZ n := by linarith [paramZ_gt_twenty hn]
  have hF_caps : ∀ p ∈ capsReflected n, F p = p := fun p hp => by
    rcases capsReflected_z_out hp with hle | hge
    · have hθ0 : θ (p 2) = 0 := by dsimp only [θ]; rw [max_eq_left hle, min_eq_right hZpos.le]; ring
      ext i; fin_cases i <;> simp [F, hθ0]
    · have hθ1 : θ (p 2) = -(((31 * n : ℤ) : ℝ) * (2 * Real.pi)) := by
        dsimp only [θ]; rw [max_eq_right (hZpos.le.trans hge), min_eq_left hge, neg_mul, paramZ_mul_cAlpha]
      have hc : Real.cos (θ (p 2)) = 1 := by
        rw [hθ1, Real.cos_neg, show ((31 * n : ℤ) : ℝ) * (2 * Real.pi) = 0 + ((31 * n : ℤ) : ℝ) * (2 * Real.pi) by ring,
          Real.cos_add_int_mul_two_pi, Real.cos_zero]
      have hs : Real.sin (θ (p 2)) = 0 := by
        rw [hθ1, Real.sin_neg, show ((31 * n : ℤ) : ℝ) * (2 * Real.pi) = 0 + ((31 * n : ℤ) : ℝ) * (2 * Real.pi) by ring,
          Real.sin_add_int_mul_two_pi, Real.sin_zero, neg_zero]
      ext i; fin_cases i <;> simp [F, hc, hs]
  have hF_strand : ∀ (o : Bool) (cs : Int) (u : ℝ), u ∈ Set.Icc 0 (paramU n) →
      F (reflectY (strandPos o cs u)) = mkPt ((cs : ℝ) * unwoundX o u) ((cs : ℝ) * unwoundY o u) (strandZ o u) := by
    intro o cs u hu
    have hθu : θ ((reflectY (strandPos o cs u)) 2) = -(strandZ o u * cAlpha) := by
      change -min (paramZ n) (max 0 (strandZ o u)) * cAlpha = _
      rw [max_eq_right (strandZ_zero o ▸ (strictMono_strandZ o).monotone hu.1),
          min_eq_right (strandZ_paramU o n ▸ (strictMono_strandZ o).monotone hu.2)]; ring
    have hxc : strandX o cs u = (cs : ℝ) * strandX o 1 u := by unfold strandX; push_cast; ring
    have hyc : strandY o cs u = (cs : ℝ) * strandY o 1 u := by unfold strandY; push_cast; ring
    ext i; fin_cases i
    · change Real.cos (θ ((reflectY (strandPos o cs u)) 2)) * strandX o cs u -
          Real.sin (θ ((reflectY (strandPos o cs u)) 2)) * (-strandY o cs u) = (cs : ℝ) * unwoundX o u
      rw [hθu, Real.cos_neg, Real.sin_neg, hxc, hyc]; unfold unwoundX; ring
    · change Real.sin (θ ((reflectY (strandPos o cs u)) 2)) * strandX o cs u +
          Real.cos (θ ((reflectY (strandPos o cs u)) 2)) * (-strandY o cs u) = (cs : ℝ) * unwoundY o u
      rw [hθu, Real.cos_neg, Real.sin_neg, hxc, hyc]; unfold unwoundY; ring
    · rfl
  have hset_eq : F '' (reflectY '' (rawBodySet n ∪ rawTop1Set n ∪ rawTop2Set n ∪ rawBotInSet ∪ rawBotOutSet)) =
      bodyStep1Set n ∪ capsReflected n := by
    have hU : rawBodySet n ∪ rawTop1Set n ∪ rawTop2Set n ∪ rawBotInSet ∪ rawBotOutSet =
        rawBodySet n ∪ (rawTop1Set n ∪ rawTop2Set n ∪ rawBotInSet ∪ rawBotOutSet) := by ext x; simp only [Set.mem_union]; tauto
    rw [hU, Set.image_union, Set.image_union]
    have hcaps : F '' capsReflected n = capsReflected n := by
      ext x; exact ⟨by rintro ⟨p, hp, rfl⟩; rwa [hF_caps p hp], fun hx => ⟨x, hx, hF_caps x hx⟩⟩
    have h1 : ∀ (o : Bool) (cs : Int), F '' (reflectY '' (strandPos o cs '' Set.Icc 0 (paramU n))) =
        {q | ∃ u ∈ Set.Icc 0 (paramU n), q = mkPt ((cs : ℝ) * unwoundX o u) ((cs : ℝ) * unwoundY o u) (strandZ o u)} := by
      intro o cs; ext q; constructor
      · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩; exact ⟨u, hu, hF_strand o cs u hu⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨reflectY (strandPos o cs u), ⟨strandPos o cs u, ⟨u, hu, rfl⟩, rfl⟩, hF_strand o cs u hu⟩
    change F '' (reflectY '' rawBodySet n) ∪ F '' capsReflected n = _
    rw [hcaps]; congr 1; unfold rawBodySet bodyStep1Set; simp only [Set.image_union, h1]
    congr 1; congr 1; congr 1
    · ext q; simp
    · ext q; simp
    · ext q; push_cast; simp
    · ext q; push_cast; simp
  rw [← hset_eq]; exact ambientIsotopic_rotZ hθc _

end TightKnotC22b
