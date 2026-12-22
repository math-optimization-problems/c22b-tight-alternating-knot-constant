module

public import C22b.IsotopyPwl
public import C22b.VZMono
public import C22b.KnotImage


@[expose] public section

open Real

namespace TightKnotC22b

lemma ambientIsotopic_shiftZ {g : ℝ → ℝ → ℝ} (hgc : Continuous (Function.uncurry g)) (S : Set R3) :
    AmbientIsotopic S ((fun p : R3 => mkPt (p 0) (p 1) (p 2 + g (p 0) (p 1))) '' S) := by
  let H : ℝ → R3 → R3 := fun s p => mkPt (p 0) (p 1) (p 2 + s * g (p 0) (p 1))
  let G : ℝ → R3 → R3 := fun s p => mkPt (p 0) (p 1) (p 2 - s * g (p 0) (p 1))
  have hgH : Continuous (fun q : ℝ × R3 => g (q.2 0) (q.2 1)) :=
    hgc.comp (((continuous_proj3 0).comp continuous_snd).prodMk ((continuous_proj3 1).comp continuous_snd))
  have hHc : Continuous (Function.uncurry H) :=
    continuous_toLp3 ((continuous_proj3 0).comp continuous_snd)
      ((continuous_proj3 1).comp continuous_snd)
      (((continuous_proj3 2).comp continuous_snd).add (continuous_fst.mul hgH))
  have hGc : ∀ s ∈ Set.Icc (0 : ℝ) 1, Continuous (G s) := fun s _ =>
    continuous_toLp3 (continuous_proj3 0) (continuous_proj3 1)
      ((continuous_proj3 2).sub
        (continuous_const.mul (hgc.comp ((continuous_proj3 0).prodMk (continuous_proj3 1)))))
  have h1 : H 1 = fun p : R3 => mkPt (p 0) (p 1) (p 2 + g (p 0) (p 1)) := by
    ext p i; fin_cases i <;> simp [H]
  exact h1 ▸ ambientIsotopic_of_family H G hHc hGc
    (fun p => by ext i; fin_cases i <;> simp [H])
    (fun s _ p => by ext i; fin_cases i <;> simp [H, G])
    (fun s _ p => by ext i; fin_cases i <;> simp [H, G]) S

lemma cCenter_gt_28 : (14 : ℝ) / 5 < cCenter := by
  have hc0 : cCenterIv.Mem cCenter := by
    unfold cCenterIv cCenter; rw [fmul_eq]
    exact Iv.mem_mul (by rw [scalar_iv_lit_eq.2.1]; exact mem_lam_iv)
      (by rw [scalar_iv_lit_eq.1]; exact mem_R_iv)
  have hlt : 14 * SCALE < 5 * cCenterIv.lo := by decide
  have hr : (14 : ℝ) * scaleR < 5 * (cCenterIv.lo : ℝ) := by unfold scaleR; exact_mod_cast hlt
  have hdiv : (14 : ℝ) / 5 < (cCenterIv.lo : ℝ) / scaleR := by
    rw [div_lt_div_iff₀ (by norm_num) scaleR_pos]; linarith
  exact hdiv.trans_le hc0.1

lemma strandZ_zero (o : Bool) : strandZ o 0 = 0 := (strand_zero_bdy o).2.1

lemma strandZ_paramU (o : Bool) (n : ℕ) : strandZ o (paramU n) = paramZ n := by
  simpa [strandPos, strandZOf, strandZ_zero] using congrArg (fun p : R3 => p 2) (strandPos_add_paramU o 1 n 0)

lemma unwoundY_zero (o : Bool) : unwoundY o 0 = 0 := by
  unfold unwoundY
  rw [(strand_zero_bdy o).2.1, (strand_zero_bdy o).1, zero_mul, Real.sin_zero, Real.cos_zero]
  ring

lemma unwoundX_zero (o : Bool) : unwoundX o 0 = capX o := by
  unfold unwoundX capX
  rw [(strand_zero_bdy o).2.1, zero_mul, Real.cos_zero, Real.sin_zero]
  ring

lemma shearZ_zero (o : Bool) : shearZ o 0 = 0 := by
  unfold shearZ; rw [strandZ_zero, unwoundY_zero]; ring

lemma paramZ_mul_cAlpha (n : ℕ) : paramZ n * cAlpha = ((paramQ * n : ℤ) : ℝ) * (2 * Real.pi) := by
  have hm : (fmul lam_iv_lit h_iv_lit).Mem (clam * ch) := by
    rw [fmul_eq]
    exact Iv.mem_mul (by rw [scalar_iv_lit_eq.2.1]; exact mem_lam_iv)
      (by rw [scalar_iv_lit_eq.2.2.1]; exact mem_h_iv)
  rcases mul_ne_zero_iff.mp ((div_pos (by exact_mod_cast lam_mul_h_iv_pos) scaleR_pos).trans_le hm.1).ne' with ⟨hl, hh⟩
  unfold paramZ cAlpha paramQ; push_cast; field_simp [hl, hh]

lemma z2Off_mul_cAlpha : z2Off * cAlpha = capDelta := by
  have hm : (fmul lam_iv_lit h_iv_lit).Mem (clam * ch) := by
    rw [fmul_eq]
    exact Iv.mem_mul (by rw [scalar_iv_lit_eq.2.1]; exact mem_lam_iv)
      (by rw [scalar_iv_lit_eq.2.2.1]; exact mem_h_iv)
  rcases mul_ne_zero_iff.mp ((div_pos (by exact_mod_cast lam_mul_h_iv_pos) scaleR_pos).trans_le hm.1).ne' with ⟨hl, hh⟩
  unfold z2Off cAlpha capDelta; field_simp [hl, hh]

lemma shearZ_paramU (o : Bool) (n : ℕ) : shearZ o (paramU n) = paramZ n := by
  unfold shearZ
  have hsh : unwoundY o (paramU n) = 0 := by
    have hp := unwound_shift o 0 ((n * paramP : ℕ) : Int)
    have hu : (0 : ℝ) + (((n * paramP : ℕ) : Int) : ℝ) * (2 * Real.pi) = paramU n := by
      unfold paramU; push_cast; ring
    rw [hu] at hp
    rw [hp.2, unwoundY_zero]
  rw [strandZ_paramU, hsh]; ring

lemma strandZ_le_paramZ (o : Bool) {n : ℕ} {u : ℝ} (hu : u ∈ Set.Icc 0 (paramU n)) :
    strandZ o u ≤ paramZ n := by
  have htau := congrArg (fun p : R3 => p 2) (tauTop_strandPos_one o n u)
  change paramZ n - strandZ o u = strandZ o (paramU n - u) at htau
  have hnn : 0 ≤ strandZ o (paramU n - u) := strandZ_nonneg_of_nonneg o (by linarith [hu.2])
  linarith

lemma exists_inv_shearZ (o : Bool) (n : ℕ) (_hn : 1 ≤ n) :
    ∃ uInv : ℝ → ℝ,
      Continuous uInv ∧ StrictMono uInv ∧ Function.Surjective uInv ∧
      (∀ u, uInv (shearZ o u) = u) ∧ (∀ z, shearZ o (uInv z) = z) ∧
      uInv 0 = 0 ∧ uInv (paramZ n) = paramU n := by
  have hcont : Continuous (shearZ o) := continuous_iff_continuousAt.mpr fun u => (hasDerivAt_shearZ o u).continuousAt
  have hmono : StrictMono (shearZ o) := strictMono_shearZ o
  have hsurj : Function.Surjective (shearZ o) := fun y => by
    have hZpos : 0 < paramZ 1 := by linarith [paramZ_gt_twenty (n := 1) le_rfl]
    have hstep : clam * ch * ((paramP : ℝ) * (2 * Real.pi) * cinvN) = paramZ 1 := by
      unfold paramZ cinvN paramP paramQ; push_cast; ring
    have hper : ∀ k : ℤ, shearZ o ((k : ℝ) * paramU 1) = (k : ℝ) * paramZ 1 := fun k => by
      have hs := shearZ_add_int_two_pi o 0 (k * (paramP : Int))
      have hu : (0 : ℝ) + ((k * (paramP : Int) : Int) : ℝ) * (2 * Real.pi) = (k : ℝ) * paramU 1 := by
        unfold paramU; push_cast; ring
      rw [hu, shearZ_zero, zero_add] at hs
      rw [hs]; push_cast
      calc clam * ch * ((k : ℝ) * (paramP : ℝ) * (2 * Real.pi) * cinvN)
          = (k : ℝ) * (clam * ch * ((paramP : ℝ) * (2 * Real.pi) * cinvN)) := by ring
        _ = (k : ℝ) * paramZ 1 := by rw [hstep]
    set k : ℤ := ⌊y / paramZ 1⌋
    have hlo : shearZ o ((k : ℝ) * paramU 1) ≤ y := hper k ▸ (le_div_iff₀ hZpos).mp (Int.floor_le _)
    have hhi : y ≤ shearZ o (((k + 1 : ℤ) : ℝ) * paramU 1) := by
      rw [hper]; push_cast; linarith [(div_lt_iff₀ hZpos).mp (Int.lt_floor_add_one (y / paramZ 1))]
    rcases intermediate_value_Icc (by push_cast; linarith [paramU_pos (n := 1) le_rfl]) hcont.continuousOn ⟨hlo, hhi⟩ with ⟨u, _, hu⟩
    exact ⟨u, hu⟩
  rcases continuous_param_inv (f := fun _ : Unit => shearZ o)
    (hcont.comp continuous_snd) (fun _ => hmono) (fun _ => hsurj) with ⟨g, hgc, hgl, hgr⟩
  refine ⟨g (), hgc.comp ((continuous_const (y := ())).prodMk continuous_id),
    fun a b hab => by by_contra hle; push Not at hle; exact absurd (hmono.monotone hle) (by rw [hgr () a, hgr () b]; linarith),
    fun u => ⟨shearZ o u, hgl () u⟩, fun u => hgl () u, fun z => hgr () z,
    by simpa [shearZ_zero] using hgl () 0, by simpa [shearZ_paramU] using hgl () (paramU n)⟩

noncomputable def rotUnwind (n : ℕ) (p : R3) : R3 :=
  let θ := -min (paramZ n + z2Off) (max 0 (p 2)) * cAlpha
  mkPt (Real.cos θ * p 0 - Real.sin θ * p 1) (Real.sin θ * p 0 + Real.cos θ * p 1) (p 2)

noncomputable def shiftZ2 (p : R3) : R3 :=
  mkPt (p 0) (p 1) (p 2 - min 1 (max 0 (-2 * p 0)) * z2Off)

noncomputable def phiShear (p : R3) : R3 :=
  mkPt (p 0) (p 1) (p 2 + (11 : ℝ) / 25 * min 1 (max (-1) (2 * p 0)) * p 1)

noncomputable def preBodyMap (n : ℕ) (p : R3) : R3 :=
  phiShear (shiftZ2 (rotUnwind n p))

noncomputable def bodyStep1Set (n : ℕ) : Set R3 :=
  {q | ∃ u ∈ Set.Icc 0 (paramU n), q = mkPt (unwoundX true u) (unwoundY true u) (shearZ true u)} ∪
  {q | ∃ u ∈ Set.Icc 0 (paramU n), q = mkPt (unwoundX false u) (unwoundY false u) (shearZ false u)} ∪
  {q | ∃ u ∈ Set.Icc 0 (paramU n), q = mkPt (-unwoundX true u) (-unwoundY true u) (shearZ true u)} ∪
  {q | ∃ u ∈ Set.Icc 0 (paramU n), q = mkPt (-unwoundX false u) (-unwoundY false u) (shearZ false u)}

noncomputable def bodyStep2Set (n : ℕ) : Set R3 :=
  {q | ∃ u ∈ Set.Icc 0 (paramU n), q = mkPt (unwoundX true u) (unwoundY true u) (shearZ true u)} ∪
  {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = mkPt (capX false) 0 z} ∪
  {q | ∃ u ∈ Set.Icc 0 (paramU n), q = mkPt (-unwoundX true u) (-unwoundY true u) (shearZ true u)} ∪
  {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = mkPt (-capX false) 0 z}

noncomputable def bodyStep3Set (n : ℕ) : Set R3 :=
  {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z; q = mkPt (unwoundX true a) (unwoundY true a) z} ∪
  {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = mkPt (capX false) 0 z} ∪
  {q | ∃ z ∈ Set.Icc 0 (paramZ n), let a := paramU n / paramZ n * z; q = mkPt (-unwoundX true a) (-unwoundY true a) z} ∪
  {q | ∃ z ∈ Set.Icc 0 (paramZ n), q = mkPt (-capX false) 0 z}

noncomputable def capsReflected (n : ℕ) : Set R3 :=
  reflectY '' (rawTop1Set n ∪ rawTop2Set n ∪ rawBotInSet ∪ rawBotOutSet)

noncomputable def capsPre (n : ℕ) : Set R3 :=
  preBodyMap n '' capsReflected n

lemma preBodyMap_strand (o : Bool) (cs : Int) (hcs : cs = 1 ∨ cs = -1) {n : ℕ} {u : ℝ}
    (hu : u ∈ Set.Icc 0 (paramU n)) :
    preBodyMap n (reflectY (strandPos o cs u)) =
      mkPt ((cs : ℝ) * unwoundX o u) ((cs : ℝ) * unwoundY o u) (shearZ o u) := by
  have hz0 : 0 ≤ strandZ o u := strandZ_nonneg_of_nonneg o hu.1
  have hz1 : strandZ o u ≤ paramZ n := strandZ_le_paramZ o hu
  have hz2p : 0 < z2Off := z2Off_pos
  have hux : (4 : ℝ) / 5 < unwoundX o u := by
    cases o
    · exact (unwound_bounds u).2.2.2.2.2
    · exact (unwound_bounds u).2.2.2.2.1
  rcases hcs with rfl | rfl
  · have hrot : rotUnwind n (reflectY (strandPos o 1 u)) =
        mkPt (unwoundX o u) (unwoundY o u) (strandZ o u) := by
      have hθ : -min (paramZ n + z2Off) (max 0 (strandZ o u)) * cAlpha = -(strandZ o u * cAlpha) := by
        rw [max_eq_right hz0, min_eq_right (by linarith)]; ring
      ext i; fin_cases i
      · change Real.cos (-min (paramZ n + z2Off) (max 0 (strandZ o u)) * cAlpha) * strandX o 1 u -
            Real.sin (-min (paramZ n + z2Off) (max 0 (strandZ o u)) * cAlpha) * (-strandY o 1 u) = unwoundX o u
        rw [hθ, Real.cos_neg, Real.sin_neg]; unfold unwoundX; ring
      · change Real.sin (-min (paramZ n + z2Off) (max 0 (strandZ o u)) * cAlpha) * strandX o 1 u +
            Real.cos (-min (paramZ n + z2Off) (max 0 (strandZ o u)) * cAlpha) * (-strandY o 1 u) = unwoundY o u
        rw [hθ, Real.cos_neg, Real.sin_neg]; unfold unwoundY; ring
      · rfl
    unfold preBodyMap; rw [hrot]
    have hshz : shiftZ2 (mkPt (unwoundX o u) (unwoundY o u) (strandZ o u)) =
        mkPt (unwoundX o u) (unwoundY o u) (strandZ o u) := by
      ext i; fin_cases i <;> [rfl; rfl; skip]
      change strandZ o u - min 1 (max 0 (-2 * unwoundX o u)) * z2Off = strandZ o u
      rw [max_eq_left (by linarith), min_eq_right zero_le_one]; ring
    rw [hshz]
    ext i; fin_cases i <;> [ (simp [phiShear]); (simp [phiShear]); skip ]
    change strandZ o u + (11 : ℝ) / 25 * min 1 (max (-1) (2 * unwoundX o u)) * unwoundY o u = shearZ o u
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]; unfold shearZ; ring
  · have hrot : rotUnwind n (reflectY (strandPos o (-1) u)) =
        mkPt (-unwoundX o u) (-unwoundY o u) (strandZ o u + z2Off) := by
      have hsp := screwPi_strandPos_one o u
      have hx2 : (reflectY (strandPos o (-1) u)) 0 =
          -(strandX o 1 u * Real.cos capDelta + strandY o 1 u * Real.sin capDelta) := by
        rw [← hsp]; simp [reflectY, screwPi, strandPos, capDelta]
      have hy2 : (reflectY (strandPos o (-1) u)) 1 =
          -(strandX o 1 u * Real.sin capDelta - strandY o 1 u * Real.cos capDelta) := by
        rw [← hsp]; simp [reflectY, screwPi, strandPos, capDelta]
      have hz2 : (reflectY (strandPos o (-1) u)) 2 = strandZ o u + z2Off := by
        rw [← hsp]; simp [reflectY, screwPi, strandPos, strandZOf]
      have hθ : -min (paramZ n + z2Off) (max 0 (strandZ o u + z2Off)) * cAlpha =
          -(strandZ o u * cAlpha + capDelta) := by
        rw [max_eq_right (by linarith), min_eq_right (by linarith), neg_mul, add_mul, z2Off_mul_cAlpha]
      have hcs := Real.cos_sq_add_sin_sq capDelta
      ext i; fin_cases i
      · change Real.cos (-min (paramZ n + z2Off) (max 0 ((reflectY (strandPos o (-1) u)) 2)) * cAlpha) *
            (reflectY (strandPos o (-1) u)) 0 -
            Real.sin (-min (paramZ n + z2Off) (max 0 ((reflectY (strandPos o (-1) u)) 2)) * cAlpha) *
            (reflectY (strandPos o (-1) u)) 1 = -unwoundX o u
        rw [hz2, hθ, hx2, hy2, Real.cos_neg, Real.sin_neg, Real.cos_add, Real.sin_add]
        unfold unwoundX
        linear_combination -(strandX o 1 u * Real.cos (strandZ o u * cAlpha) -
          strandY o 1 u * Real.sin (strandZ o u * cAlpha)) * hcs
      · change Real.sin (-min (paramZ n + z2Off) (max 0 ((reflectY (strandPos o (-1) u)) 2)) * cAlpha) *
            (reflectY (strandPos o (-1) u)) 0 +
            Real.cos (-min (paramZ n + z2Off) (max 0 ((reflectY (strandPos o (-1) u)) 2)) * cAlpha) *
            (reflectY (strandPos o (-1) u)) 1 = -unwoundY o u
        rw [hz2, hθ, hx2, hy2, Real.cos_neg, Real.sin_neg, Real.cos_add, Real.sin_add]
        unfold unwoundY
        linear_combination (strandX o 1 u * Real.sin (strandZ o u * cAlpha) +
          strandY o 1 u * Real.cos (strandZ o u * cAlpha)) * hcs
      · exact hz2
    unfold preBodyMap; rw [hrot]
    have hshz : shiftZ2 (mkPt (-unwoundX o u) (-unwoundY o u) (strandZ o u + z2Off)) =
        mkPt (-unwoundX o u) (-unwoundY o u) (strandZ o u) := by
      ext i; fin_cases i <;> [rfl; rfl; skip]
      change (strandZ o u + z2Off) - min 1 (max 0 (-2 * (-unwoundX o u))) * z2Off = strandZ o u
      rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring
    rw [hshz]
    ext i; fin_cases i <;> [ (simp [phiShear]); (simp [phiShear]); skip ]
    change strandZ o u + (11 : ℝ) / 25 * min 1 (max (-1) (2 * (-unwoundX o u))) * (-unwoundY o u) = shearZ o u
    rw [max_eq_left (by linarith), min_eq_right (by norm_num)]; unfold shearZ; ring

lemma body_step1_unwind (n : ℕ) (_hn : 1 ≤ n) :
    AmbientIsotopic (reflectY '' (rawBodySet n ∪ rawTop1Set n ∪ rawTop2Set n ∪ rawBotInSet ∪ rawBotOutSet))
      (bodyStep1Set n ∪ capsPre n) := by
  let θ : ℝ → ℝ := fun z => -min (paramZ n + z2Off) (max 0 z) * cAlpha
  have hθc : Continuous θ := ((continuous_const.min (continuous_const.max continuous_id)).neg).mul continuous_const
  have h1 := ambientIsotopic_rotZ hθc (reflectY '' (rawBodySet n ∪ rawTop1Set n ∪ rawTop2Set n ∪ rawBotInSet ∪ rawBotOutSet))
  have h2 := ambientIsotopic_shiftZ
    (g := fun x _ => -(min 1 (max 0 (-2 * x)) * z2Off))
    (((continuous_const.min (continuous_const.max ((continuous_const.mul continuous_fst)))).mul continuous_const).neg)
    (rotUnwind n '' (reflectY '' (rawBodySet n ∪ rawTop1Set n ∪ rawTop2Set n ∪ rawBotInSet ∪ rawBotOutSet)))
  have h3 := ambientIsotopic_shiftZ
    (g := fun x y => (11 : ℝ) / 25 * min 1 (max (-1) (2 * x)) * y)
    (((continuous_const.mul (continuous_const.min (continuous_const.max (continuous_const.mul continuous_fst)))).mul continuous_snd))
    (shiftZ2 '' (rotUnwind n '' (reflectY '' (rawBodySet n ∪ rawTop1Set n ∪ rawTop2Set n ∪ rawBotInSet ∪ rawBotOutSet))))
  have hsh2_eq : (fun p : R3 => mkPt (p 0) (p 1) (p 2 + -(min 1 (max 0 (-2 * p 0)) * z2Off))) = shiftZ2 := by
    ext p i; fin_cases i <;> simp [shiftZ2, sub_eq_add_neg]
  have hsh3_eq : (fun p : R3 => mkPt (p 0) (p 1) (p 2 + (11 : ℝ) / 25 * min 1 (max (-1) (2 * p 0)) * p 1)) = phiShear := by
    ext p i; fin_cases i <;> rfl
  rw [hsh2_eq] at h2
  rw [hsh3_eq] at h3
  have htot := ambientIsotopic_trans h1 (ambientIsotopic_trans h2 h3)
  have hcomp : phiShear '' (shiftZ2 '' (rotUnwind n '' (reflectY '' (rawBodySet n ∪ rawTop1Set n ∪ rawTop2Set n ∪ rawBotInSet ∪ rawBotOutSet)))) =
      preBodyMap n '' (reflectY '' (rawBodySet n ∪ rawTop1Set n ∪ rawTop2Set n ∪ rawBotInSet ∪ rawBotOutSet)) := by
    rw [← Set.image_comp, ← Set.image_comp]; rfl
  rw [hcomp] at htot
  have hset_eq : preBodyMap n '' (reflectY '' (rawBodySet n ∪ rawTop1Set n ∪ rawTop2Set n ∪ rawBotInSet ∪ rawBotOutSet)) =
      bodyStep1Set n ∪ capsPre n := by
    have hU : rawBodySet n ∪ rawTop1Set n ∪ rawTop2Set n ∪ rawBotInSet ∪ rawBotOutSet =
        rawBodySet n ∪ (rawTop1Set n ∪ rawTop2Set n ∪ rawBotInSet ∪ rawBotOutSet) := by ext x; simp only [Set.mem_union]; tauto
    rw [hU, Set.image_union, Set.image_union]
    have hstr : ∀ (o : Bool) (cs : Int) (hcs : cs = 1 ∨ cs = -1),
        preBodyMap n '' (reflectY '' (strandPos o cs '' Set.Icc 0 (paramU n))) =
        {q | ∃ u ∈ Set.Icc 0 (paramU n), q = mkPt ((cs : ℝ) * unwoundX o u) ((cs : ℝ) * unwoundY o u) (shearZ o u)} := by
      intro o cs hcs; ext q; constructor
      · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩; exact ⟨u, hu, preBodyMap_strand o cs hcs hu⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨reflectY (strandPos o cs u), ⟨strandPos o cs u, ⟨u, hu, rfl⟩, rfl⟩, preBodyMap_strand o cs hcs hu⟩
    change preBodyMap n '' (reflectY '' rawBodySet n) ∪ capsPre n = _
    congr 1; unfold rawBodySet bodyStep1Set; simp only [Set.image_union]
    rw [hstr true 1 (Or.inl rfl), hstr false 1 (Or.inl rfl), hstr true (-1) (Or.inr rfl), hstr false (-1) (Or.inr rfl)]
    congr 1; congr 1; congr 1
    · ext q; simp
    · ext q; simp
    · ext q; push_cast; simp
    · ext q; push_cast; simp
  rwa [hset_eq] at htot

private lemma capsPre_aux_cert :
    ((evCap0 true).px.hi < 5 * SCALE) ∧ ((evCap0 false).px.hi < 3 * SCALE) ∧
    (5 * SCALE < (fmul lam_iv_lit h_iv_lit).lo) ∧
    (5 * capSinDelta_iv.hi < SCALE) ∧ (9 * SCALE < 10 * capCosDelta_iv.lo) ∧
    (-(6 : Int) * SCALE < (capY2Bot_iv true).lo) ∧ ((capY2Bot_iv true).hi < 6 * SCALE) ∧
    (-SCALE < (capY2Bot_iv false).lo) ∧ ((capY2Bot_iv false).hi < SCALE) ∧
    (-(6 : Int) * SCALE < (capY2Top_iv true).lo) ∧ ((capY2Top_iv true).hi < 6 * SCALE) ∧
    (-(3 : Int) * SCALE < 2 * (capY2Top_iv false).lo) ∧ (2 * (capY2Top_iv false).hi < 3 * SCALE) ∧
    (-(6 : Int) * SCALE < (capX2Top_iv true).lo) ∧ ((capX2Top_iv true).hi < 6 * SCALE) ∧
    (-(3 : Int) * SCALE < (capX2Top_iv false).lo) ∧ ((capX2Top_iv false).hi < 3 * SCALE) := by
  decide +kernel

private lemma fillet_shear_le {a : ℝ} (ha : (14 : ℝ) / 25 ≤ a) {o : Bool} {φ : ℝ}
    (hφ : φ ∈ Set.Icc 0 (capΘ o)) :
    (11 : ℝ) / 25 * (capSgnPy o * (Real.cos φ - capCz o)) ≤ a * (Real.sin (capΘ o) - Real.sin φ) := by
  have hθ0 := capΘ_pos o; have hθ1 := capΘ_lt_pi_half o
  have hsn : Real.sin φ ≤ Real.sin (capΘ o) :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩
      ⟨by linarith [Real.pi_pos], hθ1.le⟩ hφ.2
  have hcz : capCz o = Real.cos (capΘ o) :=
    (Real.cos_arccos (by linarith [capCz_pos o]) (by linarith [capCz_lt_one o])).symm
  have hcs : Real.cos (capΘ o) ≤ Real.cos φ :=
    Real.strictAntiOn_cos.antitoneOn ⟨hφ.1, by linarith [hφ.2, Real.pi_pos]⟩ ⟨hθ0.le, by linarith [Real.pi_pos]⟩ hφ.2
  cases o
  · simp only [capSgnPy, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
    rw [hcz]; nlinarith
  · simp only [capSgnPy, ↓reduceIte, one_mul]
    have hcz17 : (17 : ℝ) / 25 < capCz true := by
      have hdec : 17 * SCALE < 25 * (capCz_iv true).lo := by decide
      have hr : (17 : ℝ) * scaleR < 25 * ((capCz_iv true).lo : ℝ) := by unfold scaleR; exact_mod_cast hdec
      have hdiv : (17 : ℝ) / 25 < ((capCz_iv true).lo : ℝ) / scaleR := by
        rw [div_lt_div_iff₀ (by norm_num) scaleR_pos]; linarith
      exact hdiv.trans_le (mem_capCz true).1
    have hg : MonotoneOn (fun t : ℝ => a * Real.sin t + (11 : ℝ) / 25 * Real.cos t) (Set.Icc 0 (capΘ true)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        ((continuous_const.mul Real.continuous_sin).add (continuous_const.mul Real.continuous_cos)).continuousOn
        (fun t _ => ((Real.hasDerivAt_sin t).const_mul a |>.add ((Real.hasDerivAt_cos t).const_mul ((11 : ℝ) / 25))).differentiableAt.differentiableWithinAt)
        fun t ht => by
          rw [interior_Icc] at ht
          have hd : HasDerivAt (fun x : ℝ => a * Real.sin x + (11 : ℝ) / 25 * Real.cos x)
              (a * Real.cos t - (11 : ℝ) / 25 * Real.sin t) t := by
            convert ((Real.hasDerivAt_sin t).const_mul a).add ((Real.hasDerivAt_cos t).const_mul ((11 : ℝ) / 25)) using 1; ring
          rw [hd.deriv]
          have hct_ge : capCz true ≤ Real.cos t := hcz ▸
            Real.strictAntiOn_cos.antitoneOn ⟨ht.1.le, by linarith [ht.2, Real.pi_pos]⟩
              ⟨hθ0.le, by linarith [Real.pi_pos]⟩ ht.2.le
          have hst_nn := Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2, Real.pi_pos])
          have hst_lt : Real.sin t < (19 : ℝ) / 25 := by nlinarith [Real.sin_sq_add_cos_sq t]
          nlinarith
    have hle := hg hφ ⟨hθ0.le, le_rfl⟩ hφ.2
    rw [hcz]; linarith

private lemma cap_rot_sin_le {α : ℝ} (h0 : 0 ≤ α) : Real.sin α ≤ α := by
  exact Real.sin_le h0

private lemma capsPre_scalar_aux :
    capX true < 5 ∧ capX false < 3 ∧ (5 : ℝ) < clam * ch ∧
    0 < cAlpha ∧ cAlpha < (1 : ℝ) / 5 ∧
    Real.sin capDelta < (1 : ℝ) / 5 ∧ (9 : ℝ) / 10 < Real.cos capDelta ∧
    0 < capDelta ∧ capDelta < Real.pi / 2 ∧
    |capY2Bot true| < 6 ∧ |capY2Bot false| < 1 ∧
    |capY2Top true| < 6 ∧ |capY2Top false| < (3 : ℝ) / 2 ∧
    |capX2Top true| < 6 ∧ |capX2Top false| < 3 := by
  have hc := capsPre_aux_cert
  have hS := scaleR_pos
  have hlt_iv : ∀ {x : ℝ} {I : Iv} {k : Int}, I.Mem x → I.hi < k * SCALE → x < (k : ℝ) := fun {x I k} hm hhi =>
    hm.2.trans_lt ((div_lt_iff₀ hS).mpr (by unfold scaleR; exact_mod_cast hhi))
  have hgt_iv : ∀ {x : ℝ} {I : Iv} {k : Int}, I.Mem x → k * SCALE < I.lo → (k : ℝ) < x := fun {x I k} hm hlo =>
    ((lt_div_iff₀ hS).mpr (by unfold scaleR; exact_mod_cast hlo)).trans_le hm.1
  have hXo5 : capX true < 5 := by simpa using hlt_iv (mem_capX true) hc.1
  have hXi3 : capX false < 3 := by simpa using hlt_iv (mem_capX false) hc.2.1
  have hlamh5 : (5 : ℝ) < clam * ch := by
    have hm : (fmul lam_iv_lit h_iv_lit).Mem (clam * ch) := by
      rw [fmul_eq]; exact Iv.mem_mul (by rw [scalar_iv_lit_eq.2.1]; exact mem_lam_iv)
        (by rw [scalar_iv_lit_eq.2.2.1]; exact mem_h_iv)
    simpa using hgt_iv hm hc.2.2.1
  have hcA_pos : 0 < cAlpha := by unfold cAlpha; positivity
  have hcA_lt : cAlpha < (1 : ℝ) / 5 := by unfold cAlpha; rw [one_div, inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
  have hsinD_lt : Real.sin capDelta < (1 : ℝ) / 5 := by
    have h1 : (capSinDelta_iv.hi : ℝ) * 5 < scaleR := by unfold scaleR; exact_mod_cast (by linarith [hc.2.2.2.1] : capSinDelta_iv.hi * 5 < SCALE)
    exact mem_capCosSinDelta.2.2.trans_lt ((div_lt_div_iff₀ hS (by norm_num)).mpr (by linarith))
  have hcosD_gt : (9 : ℝ) / 10 < Real.cos capDelta := by
    have h1 : 9 * scaleR < 10 * (capCosDelta_iv.lo : ℝ) := by unfold scaleR; exact_mod_cast hc.2.2.2.2.1
    exact ((div_lt_div_iff₀ (by norm_num) hS).mpr (by linarith)).trans_le mem_capCosSinDelta.1.1
  have hΔ_pos : 0 < capDelta := by unfold capDelta cinvN paramQ paramP; positivity
  have hΔ_lt : capDelta < Real.pi / 2 := by unfold capDelta cinvN paramQ paramP; push_cast; linarith [Real.pi_pos]
  have hY2Bo : |capY2Bot true| < 6 := abs_lt.mpr ⟨by simpa using hgt_iv (mem_capY2Bot true) hc.2.2.2.2.2.1,
    by simpa using hlt_iv (mem_capY2Bot true) hc.2.2.2.2.2.2.1⟩
  have hY2Bi : |capY2Bot false| < 1 := abs_lt.mpr ⟨by simpa using hgt_iv (k := -1) (mem_capY2Bot false) (by simpa using hc.2.2.2.2.2.2.2.1),
    by simpa using hlt_iv (k := 1) (mem_capY2Bot false) (by simpa using hc.2.2.2.2.2.2.2.2.1)⟩
  have hY2To : |capY2Top true| < 6 := abs_lt.mpr ⟨by simpa using hgt_iv (mem_capY2Top true) hc.2.2.2.2.2.2.2.2.2.1,
    by simpa using hlt_iv (mem_capY2Top true) hc.2.2.2.2.2.2.2.2.2.2.1⟩
  have hY2Ti : |capY2Top false| < (3 : ℝ) / 2 := by
    have hlo : -(3 : ℝ) * scaleR < 2 * ((capY2Top_iv false).lo : ℝ) := by unfold scaleR; exact_mod_cast hc.2.2.2.2.2.2.2.2.2.2.2.1
    have hhi : 2 * ((capY2Top_iv false).hi : ℝ) < 3 * scaleR := by unfold scaleR; exact_mod_cast hc.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hm := mem_capY2Top false
    have h1 : -((3 : ℝ) / 2) < ((capY2Top_iv false).lo : ℝ) / scaleR := by
      rw [show -((3 : ℝ) / 2) = (-3 : ℝ) / 2 by ring, div_lt_div_iff₀ (by norm_num) hS]; linarith
    have h2 : ((capY2Top_iv false).hi : ℝ) / scaleR < (3 : ℝ) / 2 := by
      rw [div_lt_div_iff₀ hS (by norm_num)]; linarith
    exact abs_lt.mpr ⟨h1.trans_le hm.1, hm.2.trans_lt h2⟩
  have hX2To : |capX2Top true| < 6 := abs_lt.mpr ⟨by simpa using hgt_iv (mem_capX2Top true) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by simpa using hlt_iv (mem_capX2Top true) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hX2Ti : |capX2Top false| < 3 := abs_lt.mpr ⟨by simpa using hgt_iv (mem_capX2Top false) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by simpa using hlt_iv (mem_capX2Top false) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  exact ⟨hXo5, hXi3, hlamh5, hcA_pos, hcA_lt, hsinD_lt, hcosD_gt, hΔ_pos, hΔ_lt, hY2Bo, hY2Bi, hY2To, hY2Ti, hX2To, hX2Ti⟩

private lemma capsPre_fil_y (o : Bool) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (capΘ o)) :
    let y0 := capSgnPy o * capQ o * (capCz o - Real.cos φ)
    (o = true → -5 < y0 ∧ y0 ≤ 0) ∧ (o = false → 0 ≤ y0 ∧ y0 < 1) := by
  have hcz : capCz o = Real.cos (capΘ o) :=
    (Real.cos_arccos (by linarith [capCz_pos o]) (by linarith [capCz_lt_one o])).symm
  have hcs : capCz o ≤ Real.cos φ := hcz ▸
    Real.strictAntiOn_cos.antitoneOn ⟨hφ.1, by linarith [hφ.2, capΘ_lt_pi_half o, Real.pi_pos]⟩
      ⟨(capΘ_pos o).le, by linarith [capΘ_lt_pi_half o, Real.pi_pos]⟩ hφ.2
  have h1 : Real.cos φ ≤ 1 := Real.cos_le_one φ
  cases o
  · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    change 0 ≤ (-1) * capQ false * (capCz false - Real.cos φ) ∧ (-1) * capQ false * (capCz false - Real.cos φ) < 1
    have hcapY : capY false = -capQ false * (1 - capCz false) := by unfold capY capSgnPy; simp
    have hq := capQ_pos false
    exact ⟨by nlinarith, by linarith [capY_in_gt_neg_one, hcapY, mul_le_mul_of_nonneg_left (show Real.cos φ - capCz false ≤ 1 - capCz false by linarith) hq.le]⟩
  · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    change -5 < 1 * capQ true * (capCz true - Real.cos φ) ∧ 1 * capQ true * (capCz true - Real.cos φ) ≤ 0
    have hcapY : capY true = capQ true * (1 - capCz true) := by unfold capY capSgnPy; simp
    have hq := capQ_pos true
    exact ⟨by linarith [capY_out_lt_five, hcapY, mul_le_mul_of_nonneg_left (show Real.cos φ - capCz true ≤ 1 - capCz true by linarith) hq.le], by nlinarith⟩

private lemma capsPre_cos_ge_D {α : ℝ} (h0 : 0 ≤ α) (hle : α ≤ capDelta) :
    (9 : ℝ) / 10 < Real.cos α ∧ 0 ≤ Real.sin α ∧ Real.sin α < (1 : ℝ) / 5 := by
  obtain ⟨_, _, _, _, _, hsinD_lt, hcosD_gt, hΔ_pos, hΔ_lt, _⟩ := capsPre_scalar_aux
  have hcos : Real.cos capDelta ≤ Real.cos α :=
    Real.strictAntiOn_cos.antitoneOn ⟨h0, by linarith [Real.pi_pos]⟩ ⟨hΔ_pos.le, by linarith [Real.pi_pos]⟩ hle
  have hsin_le : Real.sin α ≤ Real.sin capDelta :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by linarith [Real.pi_pos], hΔ_lt.le⟩ hle
  exact ⟨by linarith, Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]), by linarith⟩

private lemma capsPre_bf_ok (n : ℕ) (o : Bool) (cs : Int) (hcs : cs = 1 ∨ cs = -1)
    {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (capΘ o)) :
    preBodyMap n (reflectY (bfPos o cs φ)) 2 ≤ 0 := by
  obtain ⟨hXo5, hXi3, hlamh5, hcA_pos, hcA_lt, _⟩ := capsPre_scalar_aux
  have hZnn : 0 ≤ paramZ n := by unfold paramZ; have := hlamh5; positivity
  have hX_bd : 2 < capX o ∧ capX o < 5 := by cases o <;> [exact ⟨capX_in_gt_two, by linarith⟩; exact ⟨by linarith [capX_out_gt_four], hXo5⟩]
  set x0 := capX o; set y0 := capSgnPy o * capQ o * (capCz o - Real.cos φ)
  set d := capQ o * (Real.sin (capΘ o) - Real.sin φ)
  have hd_nn : 0 ≤ d := mul_nonneg (capQ_pos o).le (sub_nonneg.mpr
    (Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, capΘ_lt_pi_half o]⟩
      ⟨by linarith [capΘ_pos o, Real.pi_pos], (capΘ_lt_pi_half o).le⟩ hφ.2))
  have hyb := capsPre_fil_y o hφ
  rcases hcs with rfl | rfl
  · have hrot : rotUnwind n (reflectY (bfPos o 1 φ)) = mkPt x0 (-y0) (-d) := by
      have hθ : -min (paramZ n + z2Off) (max 0 (-d)) * cAlpha = 0 := by
        rw [max_eq_left (by linarith), min_eq_right (by linarith [z2Off_pos])]; ring
      have hz2 : (reflectY (bfPos o 1 φ)) 2 = -d := by simp [reflectY, bfPos, bfPos1, d]
      have hx2 : (reflectY (bfPos o 1 φ)) 0 = x0 := by simp [reflectY, bfPos, bfPos1, x0]
      have hy2 : (reflectY (bfPos o 1 φ)) 1 = -y0 := by simp [reflectY, bfPos, bfPos1, y0]
      ext i; fin_cases i
      · change Real.cos (-min (paramZ n + z2Off) (max 0 ((reflectY (bfPos o 1 φ)) 2)) * cAlpha) * (reflectY (bfPos o 1 φ)) 0 -
            Real.sin (-min (paramZ n + z2Off) (max 0 ((reflectY (bfPos o 1 φ)) 2)) * cAlpha) * (reflectY (bfPos o 1 φ)) 1 = x0
        rw [hz2, hx2, hy2, hθ, Real.cos_zero, Real.sin_zero]; ring
      · change Real.sin (-min (paramZ n + z2Off) (max 0 ((reflectY (bfPos o 1 φ)) 2)) * cAlpha) * (reflectY (bfPos o 1 φ)) 0 +
            Real.cos (-min (paramZ n + z2Off) (max 0 ((reflectY (bfPos o 1 φ)) 2)) * cAlpha) * (reflectY (bfPos o 1 φ)) 1 = -y0
        rw [hz2, hx2, hy2, hθ, Real.cos_zero, Real.sin_zero]; ring
      · exact hz2
    unfold preBodyMap; rw [hrot]
    have hsh : shiftZ2 (mkPt x0 (-y0) (-d)) = mkPt x0 (-y0) (-d) := by
      ext i; fin_cases i <;> [rfl; rfl; skip]
      change -d - min 1 (max 0 (-2 * x0)) * z2Off = -d
      rw [max_eq_left (by linarith), min_eq_right zero_le_one]; ring
    rw [hsh]
    change -d + (11 : ℝ) / 25 * min 1 (max (-1) (2 * x0)) * (-y0) ≤ 0
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    have hfs := fillet_shear_le (a := 1) (by norm_num) hφ
    have hmul := mul_le_mul_of_nonneg_left hfs (capQ_pos o).le
    dsimp [d, y0]; linarith
  · set z := -d + z2Off
    set α := capDelta - min (paramZ n + z2Off) (max 0 z) * cAlpha
    have hα_bd : 0 ≤ α ∧ α ≤ capDelta ∧ α ≤ d * cAlpha := by
      dsimp [α, z]
      rcases le_total 0 (-d + z2Off) with hnn | hnp
      · rw [max_eq_right hnn, min_eq_right (by linarith), ← z2Off_mul_cAlpha]
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · rw [max_eq_left hnp, min_eq_right (by linarith [z2Off_pos]), zero_mul, sub_zero, ← z2Off_mul_cAlpha]
        exact ⟨by linarith [z2Off_mul_cAlpha], le_rfl, by nlinarith⟩
    have htr := capsPre_cos_ge_D hα_bd.1 hα_bd.2.1
    have hrot : rotUnwind n (reflectY (bfPos o (-1) φ)) = mkPt (-(x0 * Real.cos α + y0 * Real.sin α)) (-(x0 * Real.sin α - y0 * Real.cos α)) z := by
      have hθ : -min (paramZ n + z2Off) (max 0 z) * cAlpha = α - capDelta := by dsimp [α]; ring
      have hx2 : (reflectY (bfPos o (-1) φ)) 0 = -(x0 * Real.cos capDelta + y0 * Real.sin capDelta) := by
        simp [reflectY, bfPos, bfPos1, screwPi, x0, y0, capDelta]
      have hy2 : (reflectY (bfPos o (-1) φ)) 1 = -(x0 * Real.sin capDelta - y0 * Real.cos capDelta) := by
        simp [reflectY, bfPos, bfPos1, screwPi, x0, y0, capDelta]
      have hz2 : (reflectY (bfPos o (-1) φ)) 2 = z := by
        simp [reflectY, bfPos, bfPos1, screwPi, z, d]
      ext i; fin_cases i
      · change Real.cos (-min (paramZ n + z2Off) (max 0 ((reflectY (bfPos o (-1) φ)) 2)) * cAlpha) * (reflectY (bfPos o (-1) φ)) 0 -
            Real.sin (-min (paramZ n + z2Off) (max 0 ((reflectY (bfPos o (-1) φ)) 2)) * cAlpha) * (reflectY (bfPos o (-1) φ)) 1 =
            -(x0 * Real.cos α + y0 * Real.sin α)
        rw [hz2, hθ, hx2, hy2, Real.cos_sub α capDelta, Real.sin_sub α capDelta]
        have hcs := Real.cos_sq_add_sin_sq capDelta
        calc _ = -(x0 * Real.cos α + y0 * Real.sin α) * (Real.cos capDelta ^ 2 + Real.sin capDelta ^ 2) := by ring
          _ = _ := by rw [hcs, mul_one]
      · change Real.sin (-min (paramZ n + z2Off) (max 0 ((reflectY (bfPos o (-1) φ)) 2)) * cAlpha) * (reflectY (bfPos o (-1) φ)) 0 +
            Real.cos (-min (paramZ n + z2Off) (max 0 ((reflectY (bfPos o (-1) φ)) 2)) * cAlpha) * (reflectY (bfPos o (-1) φ)) 1 =
            -(x0 * Real.sin α - y0 * Real.cos α)
        rw [hz2, hθ, hx2, hy2, Real.cos_sub α capDelta, Real.sin_sub α capDelta]
        have hcs := Real.cos_sq_add_sin_sq capDelta
        calc _ = -(x0 * Real.sin α - y0 * Real.cos α) * (Real.cos capDelta ^ 2 + Real.sin capDelta ^ 2) := by ring
          _ = _ := by rw [hcs, mul_one]
      · exact hz2
    have hx1_lt : -(x0 * Real.cos α + y0 * Real.sin α) < -(1 : ℝ) / 2 := by
      cases o
      · have := hyb.2 rfl; nlinarith [hX_bd.1, htr.1, htr.2.1]
      · have := hyb.1 rfl; nlinarith [capX_out_gt_four, htr.1, htr.2.1, htr.2.2]
    unfold preBodyMap; rw [hrot]
    have hsh : shiftZ2 (mkPt (-(x0 * Real.cos α + y0 * Real.sin α)) (-(x0 * Real.sin α - y0 * Real.cos α)) z) =
        mkPt (-(x0 * Real.cos α + y0 * Real.sin α)) (-(x0 * Real.sin α - y0 * Real.cos α)) (-d) := by
      ext i; fin_cases i <;> [rfl; rfl; skip]
      change z - min 1 (max 0 (-2 * -(x0 * Real.cos α + y0 * Real.sin α))) * z2Off = -d
      rw [max_eq_right (by linarith), min_eq_left (by linarith)]; dsimp [z]; ring
    rw [hsh]
    change -d + (11 : ℝ) / 25 * min 1 (max (-1) (2 * -(x0 * Real.cos α + y0 * Real.sin α))) * (-(x0 * Real.sin α - y0 * Real.cos α)) ≤ 0
    rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
    have hsin_le : Real.sin α ≤ d * cAlpha := (cap_rot_sin_le hα_bd.1).trans hα_bd.2.2
    have hxc : x0 * cAlpha < 1 := by nlinarith only [hX_bd.1, hX_bd.2, hcA_lt, hcA_pos]
    have hterm1 : (11 : ℝ) / 25 * (x0 * Real.sin α) ≤ (11 : ℝ) / 25 * d := by nlinarith only [hX_bd.1, hsin_le, hxc, hd_nn]
    have hterm2 : -((11 : ℝ) / 25 * (y0 * Real.cos α)) ≤ (14 : ℝ) / 25 * d := by
      cases o
      · have hy2 := hyb.2 rfl; nlinarith only [hy2, htr.1, hd_nn]
      · have hy1 := hyb.1 rfl
        have hfs := mul_le_mul_of_nonneg_left (fillet_shear_le (a := 14 / 25) (by norm_num) hφ) (capQ_pos true).le
        have hcy : -y0 * Real.cos α ≤ -y0 := by nlinarith only [Real.cos_le_one α, hy1.2]
        dsimp [d, y0] at *; linarith
    linarith only [hterm1, hterm2]

private lemma capsPre_tf_ok (n : ℕ) (o : Bool) (cs : Int) (hcs : cs = 1 ∨ cs = -1)
    {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (capΘ o)) :
    paramZ n ≤ preBodyMap n (reflectY (tfPos n o cs φ)) 2 := by
  obtain ⟨hXo5, hXi3, hlamh5, hcA_pos, hcA_lt, _⟩ := capsPre_scalar_aux
  have hZnn : 0 ≤ paramZ n := by unfold paramZ; have := hlamh5; positivity
  have hX_bd : 2 < capX o ∧ capX o < 5 := by cases o <;> [exact ⟨capX_in_gt_two, by linarith⟩; exact ⟨by linarith [capX_out_gt_four], hXo5⟩]
  set x0 := capX o; set y0 := capSgnPy o * capQ o * (capCz o - Real.cos φ)
  set d := capQ o * (Real.sin (capΘ o) - Real.sin φ)
  have hd_nn : 0 ≤ d := mul_nonneg (capQ_pos o).le (sub_nonneg.mpr
    (Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, capΘ_lt_pi_half o]⟩
      ⟨by linarith [capΘ_pos o, Real.pi_pos], (capΘ_lt_pi_half o).le⟩ hφ.2))
  have hyb := capsPre_fil_y o hφ
  rcases hcs with rfl | rfl
  · set β := min z2Off d * cAlpha
    have hβ_bd : 0 ≤ β ∧ β ≤ capDelta ∧ β ≤ d * cAlpha := by
      dsimp [β]
      exact ⟨mul_nonneg (le_min z2Off_pos.le hd_nn) hcA_pos.le,
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hcA_pos.le).trans_eq z2Off_mul_cAlpha,
        mul_le_mul_of_nonneg_right (min_le_right _ _) hcA_pos.le⟩
    have htr := capsPre_cos_ge_D hβ_bd.1 hβ_bd.2.1
    have hrot : rotUnwind n (reflectY (tfPos n o 1 φ)) =
        mkPt (x0 * Real.cos β + y0 * Real.sin β) (-x0 * Real.sin β + y0 * Real.cos β) (paramZ n + d) := by
      have hz2 : (reflectY (tfPos n o 1 φ)) 2 = paramZ n + d := by
        simp [reflectY, tfPos, tfPos1, tauTop, bfPos1, d]
      set kZ : ℤ := -((paramQ * n : ℕ) : ℤ)
      have hkZ : (kZ : ℝ) = -((paramQ : ℝ) * (n : ℝ)) := by dsimp [kZ]; push_cast; ring
      have hθ : -min (paramZ n + z2Off) (max 0 (paramZ n + d)) * cAlpha = -β + (kZ : ℝ) * (2 * Real.pi) := by
        rw [max_eq_right (by linarith), show min (paramZ n + z2Off) (paramZ n + d) = paramZ n + min z2Off d by rw [min_add_add_left],
          neg_mul, add_mul, paramZ_mul_cAlpha, hkZ]; dsimp [β]; push_cast; ring
      have hx2 : (reflectY (tfPos n o 1 φ)) 0 = x0 := by simp [reflectY, tfPos, tfPos1, tauTop, bfPos1, x0]
      have hy2 : (reflectY (tfPos n o 1 φ)) 1 = y0 := by simp [reflectY, tfPos, tfPos1, tauTop, bfPos1, y0]
      ext i; fin_cases i
      · change Real.cos (-min (paramZ n + z2Off) (max 0 ((reflectY (tfPos n o 1 φ)) 2)) * cAlpha) * (reflectY (tfPos n o 1 φ)) 0 -
            Real.sin (-min (paramZ n + z2Off) (max 0 ((reflectY (tfPos n o 1 φ)) 2)) * cAlpha) * (reflectY (tfPos n o 1 φ)) 1 =
            x0 * Real.cos β + y0 * Real.sin β
        rw [hz2, hθ, hx2, hy2, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_neg, Real.sin_neg]; ring
      · change Real.sin (-min (paramZ n + z2Off) (max 0 ((reflectY (tfPos n o 1 φ)) 2)) * cAlpha) * (reflectY (tfPos n o 1 φ)) 0 +
            Real.cos (-min (paramZ n + z2Off) (max 0 ((reflectY (tfPos n o 1 φ)) 2)) * cAlpha) * (reflectY (tfPos n o 1 φ)) 1 =
            -x0 * Real.sin β + y0 * Real.cos β
        rw [hz2, hθ, hx2, hy2, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_neg, Real.sin_neg]; ring
      · exact hz2
    have hx1_gt : (1 : ℝ) / 2 < x0 * Real.cos β + y0 * Real.sin β := by
      cases o
      · have := hyb.2 rfl; nlinarith [hX_bd.1, htr.1, htr.2.1]
      · have := hyb.1 rfl; nlinarith [capX_out_gt_four, htr.1, htr.2.1, htr.2.2]
    unfold preBodyMap; rw [hrot]
    have hsh : shiftZ2 (mkPt (x0 * Real.cos β + y0 * Real.sin β) (-x0 * Real.sin β + y0 * Real.cos β) (paramZ n + d)) =
        mkPt (x0 * Real.cos β + y0 * Real.sin β) (-x0 * Real.sin β + y0 * Real.cos β) (paramZ n + d) := by
      ext i; fin_cases i <;> [rfl; rfl; skip]
      change paramZ n + d - min 1 (max 0 (-2 * (x0 * Real.cos β + y0 * Real.sin β))) * z2Off = paramZ n + d
      rw [max_eq_left (by linarith), min_eq_right zero_le_one]; ring
    rw [hsh]
    change paramZ n ≤ paramZ n + d + (11 : ℝ) / 25 * min 1 (max (-1) (2 * (x0 * Real.cos β + y0 * Real.sin β))) * (-x0 * Real.sin β + y0 * Real.cos β)
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    have hsin_le : Real.sin β ≤ d * cAlpha := (cap_rot_sin_le hβ_bd.1).trans hβ_bd.2.2
    have hxc : x0 * cAlpha < 1 := by nlinarith only [hX_bd.1, hX_bd.2, hcA_lt, hcA_pos]
    have hterm1 : (11 : ℝ) / 25 * (x0 * Real.sin β) ≤ (11 : ℝ) / 25 * d := by nlinarith only [hX_bd.1, hsin_le, hxc, hd_nn]
    have hterm2 : -((11 : ℝ) / 25 * (y0 * Real.cos β)) ≤ (14 : ℝ) / 25 * d := by
      cases o
      · have hy2 := hyb.2 rfl; nlinarith only [hy2, htr.1, hd_nn]
      · have hy1 := hyb.1 rfl
        have hfs := mul_le_mul_of_nonneg_left (fillet_shear_le (a := 14 / 25) (by norm_num) hφ) (capQ_pos true).le
        have hcy : -y0 * Real.cos β ≤ -y0 := by nlinarith only [Real.cos_le_one β, hy1.2]
        dsimp [d, y0] at *; linarith
    linarith only [hterm1, hterm2]
  · have hz2 : (reflectY (tfPos n o (-1) φ)) 2 = paramZ n + d + z2Off := by
      simp [reflectY, tfPos, tfPos1, tauTop, bfPos1, screwPi, d]
    have hrot : rotUnwind n (reflectY (tfPos n o (-1) φ)) = mkPt (-x0) (-y0) (paramZ n + d + z2Off) := by
      set kZ : ℤ := -((paramQ * n : ℕ) : ℤ)
      have hkZ : (kZ : ℝ) = -((paramQ : ℝ) * (n : ℝ)) := by dsimp [kZ]; push_cast; ring
      have hθ : -min (paramZ n + z2Off) (max 0 (paramZ n + d + z2Off)) * cAlpha =
          -capDelta + (kZ : ℝ) * (2 * Real.pi) := by
        rw [max_eq_right (by linarith [z2Off_pos]), min_eq_left (by linarith), neg_mul, add_mul,
          paramZ_mul_cAlpha, z2Off_mul_cAlpha, hkZ]; push_cast; ring
      have hx2 : (reflectY (tfPos n o (-1) φ)) 0 = -(x0 * Real.cos capDelta - y0 * Real.sin capDelta) := by
        simp [reflectY, tfPos, tfPos1, tauTop, bfPos1, screwPi, x0, y0, capDelta]; ring
      have hy2 : (reflectY (tfPos n o (-1) φ)) 1 = -(x0 * Real.sin capDelta + y0 * Real.cos capDelta) := by
        simp [reflectY, tfPos, tfPos1, tauTop, bfPos1, screwPi, x0, y0, capDelta]
      ext i; fin_cases i
      · change Real.cos (-min (paramZ n + z2Off) (max 0 ((reflectY (tfPos n o (-1) φ)) 2)) * cAlpha) * (reflectY (tfPos n o (-1) φ)) 0 -
            Real.sin (-min (paramZ n + z2Off) (max 0 ((reflectY (tfPos n o (-1) φ)) 2)) * cAlpha) * (reflectY (tfPos n o (-1) φ)) 1 = -x0
        rw [hz2, hθ, hx2, hy2, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_neg, Real.sin_neg]
        linear_combination -x0 * Real.cos_sq_add_sin_sq capDelta
      · change Real.sin (-min (paramZ n + z2Off) (max 0 ((reflectY (tfPos n o (-1) φ)) 2)) * cAlpha) * (reflectY (tfPos n o (-1) φ)) 0 +
            Real.cos (-min (paramZ n + z2Off) (max 0 ((reflectY (tfPos n o (-1) φ)) 2)) * cAlpha) * (reflectY (tfPos n o (-1) φ)) 1 = -y0
        rw [hz2, hθ, hx2, hy2, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_neg, Real.sin_neg]
        linear_combination -y0 * Real.cos_sq_add_sin_sq capDelta
      · exact hz2
    unfold preBodyMap; rw [hrot]
    have hsh : shiftZ2 (mkPt (-x0) (-y0) (paramZ n + d + z2Off)) = mkPt (-x0) (-y0) (paramZ n + d) := by
      ext i; fin_cases i <;> [rfl; rfl; skip]
      change paramZ n + d + z2Off - min 1 (max 0 (-2 * -x0)) * z2Off = paramZ n + d
      rw [max_eq_right (by linarith [hX_bd.1]), min_eq_left (by linarith [hX_bd.1])]; ring
    rw [hsh]
    change paramZ n ≤ paramZ n + d + (11 : ℝ) / 25 * min 1 (max (-1) (2 * -x0)) * (-y0)
    rw [max_eq_left (by linarith [hX_bd.1]), min_eq_right (by norm_num)]
    have hfs := mul_le_mul_of_nonneg_left (fillet_shear_le (a := 1) (by norm_num) hφ) (capQ_pos o).le
    dsimp [d, y0] at *; linarith

private lemma capsPre_neg_z_bot (n : ℕ) (p : R3) (hpz : p 2 ≤ 0) (hybd : (11 : ℝ) / 25 * |p 1| ≤ -p 2) :
    preBodyMap n (reflectY p) 2 ≤ 0 := by
  obtain ⟨_, _, hlamh5, _⟩ := capsPre_scalar_aux
  have hZnn : 0 ≤ paramZ n := by unfold paramZ; have := hlamh5; positivity
  have hθ : -min (paramZ n + z2Off) (max 0 (p 2)) * cAlpha = 0 := by
    rw [max_eq_left hpz, min_eq_right (by linarith [z2Off_pos])]; ring
  have hrot : rotUnwind n (reflectY p) = reflectY p := by
    ext i; fin_cases i
    · change Real.cos (-min (paramZ n + z2Off) (max 0 (p 2)) * cAlpha) * p 0 -
          Real.sin (-min (paramZ n + z2Off) (max 0 (p 2)) * cAlpha) * (-p 1) = p 0
      rw [hθ, Real.cos_zero, Real.sin_zero]; ring
    · change Real.sin (-min (paramZ n + z2Off) (max 0 (p 2)) * cAlpha) * p 0 +
          Real.cos (-min (paramZ n + z2Off) (max 0 (p 2)) * cAlpha) * (-p 1) = -p 1
      rw [hθ, Real.cos_zero, Real.sin_zero]; ring
    · rfl
  unfold preBodyMap; rw [hrot]
  change p 2 - min 1 (max 0 (-2 * p 0)) * z2Off + (11 : ℝ) / 25 * min 1 (max (-1) (2 * p 0)) * (-p 1) ≤ 0
  have hsh : 0 ≤ min (1 : ℝ) (max 0 (-2 * p 0)) * z2Off := mul_nonneg (le_min zero_le_one (le_max_left _ _)) z2Off_pos.le
  have hclamp : |min (1 : ℝ) (max (-1) (2 * p 0))| ≤ 1 := abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  have hph : (11 : ℝ) / 25 * min 1 (max (-1) (2 * p 0)) * (-p 1) ≤ (11 : ℝ) / 25 * |p 1| := by
    have h1 : |min (1 : ℝ) (max (-1) (2 * p 0)) * (-p 1)| ≤ |p 1| := by
      rw [abs_mul, abs_neg]; exact mul_le_of_le_one_left (abs_nonneg _) hclamp
    linarith [(abs_le.mp h1).2]
  linarith

private lemma capsPre_pos_z_top (n : ℕ) (p : R3)
    (hpz : paramZ n + z2Off + (11 : ℝ) / 25 * (|p 0| + |p 1|) ≤ p 2) :
    paramZ n ≤ preBodyMap n (reflectY p) 2 := by
  unfold preBodyMap phiShear shiftZ2 rotUnwind; dsimp only
  set θ := -min (paramZ n + z2Off) (max 0 (p 2)) * cAlpha
  set x1 := Real.cos θ * p 0 - Real.sin θ * (-p 1)
  set y1 := Real.sin θ * p 0 + Real.cos θ * (-p 1)
  change paramZ n ≤ p 2 - min 1 (max 0 (-2 * x1)) * z2Off + (11 : ℝ) / 25 * min 1 (max (-1) (2 * x1)) * y1
  have hsh : min (1 : ℝ) (max 0 (-2 * x1)) * z2Off ≤ z2Off := mul_le_of_le_one_left z2Off_pos.le (min_le_left _ _)
  have hclamp : |min (1 : ℝ) (max (-1) (2 * x1))| ≤ 1 := abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  have hy1 : |y1| ≤ |p 0| + |p 1| := by
    have h1 := abs_add_le (Real.sin θ * p 0) (Real.cos θ * (-p 1))
    rw [abs_mul, abs_mul, abs_neg] at h1
    nlinarith [Real.abs_sin_le_one θ, Real.abs_cos_le_one θ, abs_nonneg (p 0), abs_nonneg (p 1)]
  have hph : -((11 : ℝ) / 25 * (|p 0| + |p 1|)) ≤ (11 : ℝ) / 25 * min 1 (max (-1) (2 * x1)) * y1 := by
    have h1 : |min (1 : ℝ) (max (-1) (2 * x1)) * y1| ≤ |p 0| + |p 1| := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hclamp).trans hy1
    linarith [(abs_le.mp h1).1]
  linarith

private lemma capsPre_z_bounds_top (n : ℕ) :
    ∀ p ∈ rawTop1Set n ∪ rawTop2Set n, paramZ n ≤ preBodyMap n (reflectY p) 2 := by
  obtain ⟨hXo5, hXi3, hlamh5, _, _, hsinD_lt, hcosD_gt, _, _, _, _, hY2To, hY2Ti, hX2To, hX2Ti⟩ := capsPre_scalar_aux
  have hZnn : 0 ≤ paramZ n := by unfold paramZ; have := hlamh5; positivity
  intro p hp
  rcases hp with ht1 | ht2
  · rcases ht1 with ((((⟨φ, hφ, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨α, hα, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨φ, hφ, rfl⟩)
    · exact capsPre_tf_ok n true 1 (Or.inl rfl) hφ
    · apply capsPre_pos_z_top; change paramZ n + z2Off + (11 : ℝ) / 25 * (|capX true| + |capY true|) ≤ paramZ n + capZ true + s
      rw [abs_of_pos (by linarith [capX_out_gt_four]), abs_of_pos (by linarith [capY_out_gt_four])]
      linarith [hXo5, capY_out_lt_five, z2Off_lt_one, capZ_out_gt_ten, hs.1]
    · apply capsPre_pos_z_top
      have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2
      have habs_m : ∀ a b : ℝ, |(a + b) / 2 + Real.cos α * ((a - b) / 2)| ≤ max |a| |b| := fun a b => by
        rw [show (a + b) / 2 + Real.cos α * ((a - b) / 2) = ((1 + Real.cos α) / 2) * a + ((1 - Real.cos α) / 2) * b by ring]
        have hc1 := Real.neg_one_le_cos α; have hc2 := Real.cos_le_one α
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (1 + Real.cos α) / 2 by linarith),
            abs_of_nonneg (show 0 ≤ (1 - Real.cos α) / 2 by linarith)]
        nlinarith [le_max_left |a| |b|, le_max_right |a| |b|]
      have hx_le : |tsPos false n α 0| < 5 := (habs_m (capX true) (capX2Top false)).trans_lt
        (max_lt (by rw [abs_of_pos (by linarith [capX_out_gt_four])]; exact hXo5) (by linarith [hX2Ti]))
      have hy_le : |tsPos false n α 1| < 5 := (habs_m (capY true) (capY2Top false)).trans_lt
        (max_lt (by rw [abs_of_pos (by linarith [capY_out_gt_four])]; exact capY_out_lt_five) (by linarith [hY2Ti]))
      have hz_ge : paramZ n + capZstar ≤ tsPos false n α 2 := by
        change paramZ n + capZstar ≤ paramZ n + capZstar + (capNormUp false / 2) * Real.sin α
        nlinarith [capNormUp_pos false]
      linarith [capZstar_gt_thirteen, z2Off_lt_one]
    · apply capsPre_pos_z_top; change paramZ n + z2Off + (11 : ℝ) / 25 * (|capX2Top false| + |capY2Top false|) ≤ paramZ n + capZ false + z2Off + s
      linarith [hX2Ti, hY2Ti, capZ_in_gt_215, hs.1]
    · exact capsPre_tf_ok n false (-1) (Or.inr rfl) hφ
  · rcases ht2 with ((((⟨φ, hφ, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨α, hα, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨φ, hφ, rfl⟩)
    · exact capsPre_tf_ok n false 1 (Or.inl rfl) hφ
    · have hrot : rotUnwind n (reflectY (tvPos n false 1 s)) =
          mkPt (capX false * Real.cos capDelta - capY false * Real.sin capDelta)
               (-capX false * Real.sin capDelta - capY false * Real.cos capDelta) (paramZ n + capZ false + s) := by
        have hz2 : (reflectY (tvPos n false 1 s)) 2 = paramZ n + capZ false + s := by simp [reflectY, tvPos]
        set kZ : ℤ := -((paramQ * n : ℕ) : ℤ)
        have hkZ : (kZ : ℝ) = -((paramQ : ℝ) * (n : ℝ)) := by dsimp [kZ]; push_cast; ring
        have hθ : -min (paramZ n + z2Off) (max 0 (paramZ n + capZ false + s)) * cAlpha =
            -capDelta + (kZ : ℝ) * (2 * Real.pi) := by
          rw [max_eq_right (by linarith [capZ_in_gt_two, hs.1]), min_eq_left (by linarith [capZ_in_gt_two, z2Off_lt_one, hs.1]),
            neg_mul, add_mul, paramZ_mul_cAlpha, z2Off_mul_cAlpha, hkZ]; push_cast; ring
        ext i; fin_cases i
        · change Real.cos (-min (paramZ n + z2Off) (max 0 ((reflectY (tvPos n false 1 s)) 2)) * cAlpha) * capX false -
              Real.sin (-min (paramZ n + z2Off) (max 0 ((reflectY (tvPos n false 1 s)) 2)) * cAlpha) * (-capY false) =
              capX false * Real.cos capDelta - capY false * Real.sin capDelta
          rw [hz2, hθ, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_neg, Real.sin_neg]; ring
        · change Real.sin (-min (paramZ n + z2Off) (max 0 ((reflectY (tvPos n false 1 s)) 2)) * cAlpha) * capX false +
              Real.cos (-min (paramZ n + z2Off) (max 0 ((reflectY (tvPos n false 1 s)) 2)) * cAlpha) * (-capY false) =
              -capX false * Real.sin capDelta - capY false * Real.cos capDelta
          rw [hz2, hθ, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_neg, Real.sin_neg]; ring
        · exact hz2
      have hx1 : (1 : ℝ) / 2 < capX false * Real.cos capDelta - capY false * Real.sin capDelta := by
        nlinarith [capX_in_gt_two, hcosD_gt, capY_in_neg, sin_capDelta_pos]
      unfold preBodyMap; rw [hrot]
      have hsh : shiftZ2 (mkPt (capX false * Real.cos capDelta - capY false * Real.sin capDelta)
          (-capX false * Real.sin capDelta - capY false * Real.cos capDelta) (paramZ n + capZ false + s)) =
          mkPt (capX false * Real.cos capDelta - capY false * Real.sin capDelta)
          (-capX false * Real.sin capDelta - capY false * Real.cos capDelta) (paramZ n + capZ false + s) := by
        ext i; fin_cases i <;> [rfl; rfl; skip]
        change paramZ n + capZ false + s - min 1 (max 0 (-2 * (capX false * Real.cos capDelta - capY false * Real.sin capDelta))) * z2Off = paramZ n + capZ false + s
        rw [max_eq_left (by linarith), min_eq_right zero_le_one]; ring
      rw [hsh]
      change paramZ n ≤ paramZ n + capZ false + s + (11 : ℝ) / 25 * min 1 (max (-1) (2 * (capX false * Real.cos capDelta - capY false * Real.sin capDelta))) *
          (-capX false * Real.sin capDelta - capY false * Real.cos capDelta)
      rw [max_eq_right (by linarith), min_eq_left (by linarith)]
      nlinarith only [hXi3, capX_in_gt_two, hsinD_lt, sin_capDelta_pos, capY_in_neg, cos_capDelta_pos, capZ_in_gt_two, hs.1]
    · apply capsPre_pos_z_top
      have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2
      have habs_m : ∀ a b : ℝ, |(a + b) / 2 + Real.cos α * ((a - b) / 2)| ≤ max |a| |b| := fun a b => by
        rw [show (a + b) / 2 + Real.cos α * ((a - b) / 2) = ((1 + Real.cos α) / 2) * a + ((1 - Real.cos α) / 2) * b by ring]
        have hc1 := Real.neg_one_le_cos α; have hc2 := Real.cos_le_one α
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (1 + Real.cos α) / 2 by linarith),
            abs_of_nonneg (show 0 ≤ (1 - Real.cos α) / 2 by linarith)]
        nlinarith [le_max_left |a| |b|, le_max_right |a| |b|]
      have hx_le : |tsPos true n α 0| < 6 := (habs_m (capX2Top true) (capX false)).trans_lt
        (max_lt hX2To (by rw [abs_of_pos (by linarith [capX_in_gt_two])]; linarith))
      have hy_le : |tsPos true n α 1| < 6 := (habs_m (capY2Top true) (capY false)).trans_lt
        (max_lt hY2To (by rw [abs_of_neg capY_in_neg]; linarith [capY_in_gt_neg_one]))
      have hz_ge : paramZ n + capZstar ≤ tsPos true n α 2 := by
        change paramZ n + capZstar ≤ paramZ n + capZstar + (capNormUp true / 2) * Real.sin α
        nlinarith [capNormUp_pos true]
      linarith [capZstar_gt_thirteen, z2Off_lt_one]
    · apply capsPre_pos_z_top; change paramZ n + z2Off + (11 : ℝ) / 25 * (|capX2Top true| + |capY2Top true|) ≤ paramZ n + capZ true + z2Off + s
      linarith [hX2To, hY2To, capZ_out_gt_ten, hs.1]
    · exact capsPre_tf_ok n true (-1) (Or.inr rfl) hφ

private lemma capsPre_z_bounds_bot (n : ℕ) :
    ∀ p ∈ rawBotInSet ∪ rawBotOutSet, preBodyMap n (reflectY p) 2 ≤ 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hY2Bo, hY2Bi, _⟩ := capsPre_scalar_aux
  intro p hp
  rcases hp with hbi | hbo
  · rcases hbi with (((⟨φ, hφ, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨α, hα, rfl⟩) | ⟨φ, hφ, rfl⟩)
    · exact capsPre_bf_ok n false (-1) (Or.inr rfl) hφ
    · apply capsPre_neg_z_bot
      · change -capZ false + z2Off - s ≤ 0; linarith [capZ_in_gt_two, z2Off_lt_one, hs.1]
      · change (11 : ℝ) / 25 * |capY2Bot false| ≤ -(-capZ false + z2Off - s); linarith [hY2Bi, capZ_in_gt_two, z2Off_lt_one, hs.1]
    · apply capsPre_neg_z_bot
      · change -capZ false - capD false * Real.sin α ≤ 0
        nlinarith [capZ_in_gt_two, capD_pos false, Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2]
      · have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2
        have hy_le : |bsPos false α 1| < 1 := by
          change |(capY2Bot false + -capY false) / 2 + Real.cos α * ((capY2Bot false - -capY false) / 2)| < 1
          rw [show (capY2Bot false + -capY false) / 2 + Real.cos α * ((capY2Bot false - -capY false) / 2) =
              ((1 + Real.cos α) / 2) * capY2Bot false + ((1 - Real.cos α) / 2) * (-capY false) by ring]
          have hc1 := Real.neg_one_le_cos α; have hc2 := Real.cos_le_one α
          refine (abs_add_le _ _).trans_lt ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (1 + Real.cos α) / 2 by linarith),
              abs_of_nonneg (show 0 ≤ (1 - Real.cos α) / 2 by linarith), abs_neg, abs_of_neg capY_in_neg]
          have hmax : max |capY2Bot false| (-capY false) < 1 := max_lt hY2Bi (by linarith [capY_in_gt_neg_one])
          nlinarith [le_max_left |capY2Bot false| (-capY false), le_max_right |capY2Bot false| (-capY false)]
        change (11 : ℝ) / 25 * |bsPos false α 1| ≤ -(-capZ false - capD false * Real.sin α)
        nlinarith [hy_le, capZ_in_gt_two, capD_pos false]
    · exact capsPre_bf_ok n false 1 (Or.inl rfl) hφ
  · rcases hbo with (((⟨φ, hφ, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨α, hα, rfl⟩) | ⟨φ, hφ, rfl⟩)
    · exact capsPre_bf_ok n true (-1) (Or.inr rfl) hφ
    · apply capsPre_neg_z_bot
      · change -capZ true + z2Off - s ≤ 0; linarith [capZ_out_gt_ten, z2Off_lt_one, hs.1]
      · change (11 : ℝ) / 25 * |capY2Bot true| ≤ -(-capZ true + z2Off - s); linarith [hY2Bo, capZ_out_gt_ten, z2Off_lt_one, hs.1]
    · apply capsPre_neg_z_bot
      · change -capZ true - capD true * Real.sin α ≤ 0
        nlinarith [capZ_out_gt_ten, capD_pos true, Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2]
      · have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2
        have hy_le : |bsPos true α 1| < 6 := by
          change |(capY2Bot true + -capY true) / 2 + Real.cos α * ((capY2Bot true - -capY true) / 2)| < 6
          rw [show (capY2Bot true + -capY true) / 2 + Real.cos α * ((capY2Bot true - -capY true) / 2) =
              ((1 + Real.cos α) / 2) * capY2Bot true + ((1 - Real.cos α) / 2) * (-capY true) by ring]
          have hc1 := Real.neg_one_le_cos α; have hc2 := Real.cos_le_one α
          refine (abs_add_le _ _).trans_lt ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (1 + Real.cos α) / 2 by linarith),
              abs_of_nonneg (show 0 ≤ (1 - Real.cos α) / 2 by linarith), abs_neg,
              abs_of_pos (show 0 < capY true by linarith [capY_out_gt_four])]
          have hmax : max |capY2Bot true| (capY true) < 6 := max_lt hY2Bo (by linarith [capY_out_lt_five])
          nlinarith [le_max_left |capY2Bot true| (capY true), le_max_right |capY2Bot true| (capY true)]
        change (11 : ℝ) / 25 * |bsPos true α 1| ≤ -(-capZ true - capD true * Real.sin α)
        nlinarith [hy_le, capZ_out_gt_ten, capD_pos true]
    · exact capsPre_bf_ok n true 1 (Or.inl rfl) hφ

lemma capsPre_z_bounds (n : ℕ) :
    (∀ p ∈ rawTop1Set n ∪ rawTop2Set n, paramZ n ≤ preBodyMap n (reflectY p) 2) ∧
    (∀ p ∈ rawBotInSet ∪ rawBotOutSet, preBodyMap n (reflectY p) 2 ≤ 0) :=
  ⟨capsPre_z_bounds_top n, capsPre_z_bounds_bot n⟩

lemma capsPre_z_out (n : ℕ) :
    ∀ p ∈ capsPre n, p 2 ≤ 0 ∨ paramZ n ≤ p 2 := by
  have hb := capsPre_z_bounds n
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  rcases hp with (((ht1 | ht2) | hbi) | hbo)
  · exact Or.inr (hb.1 p (Or.inl ht1))
  · exact Or.inr (hb.1 p (Or.inr ht2))
  · exact Or.inl (hb.2 p (Or.inl hbi))
  · exact Or.inl (hb.2 p (Or.inr hbo))

lemma rawTop_z_nonneg (p : R3) (hp : p ∈ rawTop1Set 0 ∪ rawTop2Set 0) : 0 ≤ p 2 := by
  have hpz0 : paramZ 0 = 0 := by unfold paramZ; simp
  have htf_nn : ∀ (o : Bool) (φ : ℝ), φ ∈ Set.Icc 0 (capΘ o) → 0 ≤ capQ o * (Real.sin (capΘ o) - Real.sin φ) := fun o φ hφ =>
    mul_nonneg (capQ_pos o).le (sub_nonneg.mpr
      (Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, capΘ_lt_pi_half o]⟩
        ⟨by linarith [capΘ_pos o, Real.pi_pos], (capΘ_lt_pi_half o).le⟩ hφ.2))
  rcases hp with ht1 | ht2
  · rcases ht1 with ((((⟨φ, hφ, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨α, hα, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨φ, hφ, rfl⟩)
    · simp [tfPos, tfPos1, tauTop, bfPos1, hpz0]; linarith [htf_nn true φ hφ]
    · simp [tvPos, hpz0]; linarith [capZ_out_gt_ten, hs.1]
    · simp [tsPos, hpz0]
      nlinarith [capZstar_gt_thirteen, capNormUp_pos false, Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2]
    · simp [tvPos, hpz0]; linarith [capZ_in_gt_two, z2Off_pos, hs.1]
    · simp [tfPos, tfPos1, tauTop, bfPos1, screwPi, hpz0]; linarith [htf_nn false φ hφ, z2Off_pos]
  · rcases ht2 with ((((⟨φ, hφ, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨α, hα, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨φ, hφ, rfl⟩)
    · simp [tfPos, tfPos1, tauTop, bfPos1, hpz0]; linarith [htf_nn false φ hφ]
    · simp [tvPos, hpz0]; linarith [capZ_in_gt_two, hs.1]
    · simp [tsPos, hpz0]
      nlinarith [capZstar_gt_thirteen, capNormUp_pos true, Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2]
    · simp [tvPos, hpz0]; linarith [capZ_out_gt_ten, z2Off_pos, hs.1]
    · simp [tfPos, tfPos1, tauTop, bfPos1, screwPi, hpz0]; linarith [htf_nn true φ hφ, z2Off_pos]

lemma rawBot_z_le_z2Off (p : R3) (hp : p ∈ rawBotInSet ∪ rawBotOutSet) : p 2 ≤ z2Off := by
  have hbf_np : ∀ (o : Bool) (φ : ℝ), φ ∈ Set.Icc 0 (capΘ o) → -capQ o * (Real.sin (capΘ o) - Real.sin φ) ≤ 0 := fun o φ hφ => by
    have := mul_nonneg (capQ_pos o).le (sub_nonneg.mpr
      (Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, capΘ_lt_pi_half o]⟩
        ⟨by linarith [capΘ_pos o, Real.pi_pos], (capΘ_lt_pi_half o).le⟩ hφ.2))
    linarith
  rcases hp with hbi | hbo
  · rcases hbi with (((⟨φ, hφ, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨α, hα, rfl⟩) | ⟨φ, hφ, rfl⟩)
    · simp [bfPos, bfPos1, screwPi]; linarith [hbf_np false φ hφ]
    · simp [brPos]; linarith [capZ_in_gt_two, hs.1]
    · simp [bsPos]
      nlinarith [capZ_in_gt_two, capD_pos false, Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2, z2Off_pos]
    · simp [bfPos, bfPos1]; linarith [hbf_np false φ hφ, z2Off_pos]
  · rcases hbo with (((⟨φ, hφ, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨α, hα, rfl⟩) | ⟨φ, hφ, rfl⟩)
    · simp [bfPos, bfPos1, screwPi]; linarith [hbf_np true φ hφ]
    · simp [brPos]; linarith [capZ_out_gt_ten, hs.1]
    · simp [bsPos]
      nlinarith [capZ_out_gt_ten, capD_pos true, Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2, z2Off_pos]
    · simp [bfPos, bfPos1]; linarith [hbf_np true φ hφ, z2Off_pos]

end TightKnotC22b
