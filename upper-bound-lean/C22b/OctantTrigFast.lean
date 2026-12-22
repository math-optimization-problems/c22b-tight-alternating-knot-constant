module

public import C22b.OctantTrig
import C22b.HarmTableData3
import C22b.HarmTableSegOut
import C22b.HarmTableSegIn

@[expose] public section

open Real

namespace TightKnotC22b

private lemma nonneg_of_deriv_nonneg_zero (f f' : ℝ → ℝ) (hf0 : f 0 = 0)
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x) (hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hd y).deriv]; exact hpos y (le_of_lt (by simpa [interior_Ici] using hy)))
  have h := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  linarith

private lemma sin_le_id_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x - Real.sin x :=
  nonneg_of_deriv_nonneg_zero (fun t => t - Real.sin t) (fun t => 1 - Real.cos t) (by simp)
    (fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
    (fun t _ => by linarith [Real.cos_le_one t]) x hx

private lemma cos_ge_tay2_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.cos x - (1 - x ^ 2 / 2) :=
  nonneg_of_deriv_nonneg_zero (fun t => Real.cos t - (1 - t ^ 2 / 2)) (fun t => t - Real.sin t) (by simp)
    (fun t => by
      convert (Real.hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)) using 1
      ring)
    (fun t ht => sin_le_id_nonneg ht) x hx

private lemma sin_ge_tay3_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sin x - (x - x ^ 3 / 6) :=
  nonneg_of_deriv_nonneg_zero (fun t => Real.sin t - (t - t ^ 3 / 6)) (fun t => Real.cos t - (1 - t ^ 2 / 2)) (by simp)
    (fun t => by
      have h := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6))
      convert h using 1; norm_num; ring)
    (fun t ht => cos_ge_tay2_nonneg ht) x hx

private lemma cos_le_tay4_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x :=
  nonneg_of_deriv_nonneg_zero (fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (fun t => Real.sin t - (t - t ^ 3 / 6)) (by simp)
    (fun t => by
      have h := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
      convert h using 1; norm_num; ring)
    (fun t ht => sin_ge_tay3_nonneg ht) x hx

private lemma sin_le_tay5_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x :=
  nonneg_of_deriv_nonneg_zero (fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) (by simp)
    (fun t => by
      have h := (((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)
      convert h using 1; norm_num; ring)
    (fun t ht => cos_le_tay4_nonneg ht) x hx

private lemma cos_tay2_bounds (x : ℝ) :
    1 - x ^ 2 / 2 ≤ Real.cos x ∧ Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  rcases le_total 0 x with hx | hx
  · exact ⟨by linarith [cos_ge_tay2_nonneg hx], by linarith [cos_le_tay4_nonneg hx]⟩
  · have hnx : 0 ≤ -x := by linarith
    have h1 := cos_ge_tay2_nonneg hnx
    have h2 := cos_le_tay4_nonneg hnx
    rw [Real.cos_neg] at h1 h2
    exact ⟨by linarith [show (-x) ^ 2 = x ^ 2 by ring],
           by linarith [show (-x) ^ 2 = x ^ 2 by ring, show (-x) ^ 4 = x ^ 4 by ring]⟩

private lemma sin_tay3_bounds (x : ℝ) :
    x * (1 - x ^ 2 / 6) - |x| ^ 5 / 120 ≤ Real.sin x ∧
    Real.sin x ≤ x * (1 - x ^ 2 / 6) + |x| ^ 5 / 120 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have h1 := sin_ge_tay3_nonneg hx
    have h2 := sin_le_tay5_nonneg hx
    have h5 : 0 ≤ x ^ 5 / 120 := by positivity
    exact ⟨by linarith [show x * (1 - x ^ 2 / 6) = x - x ^ 3 / 6 by ring],
           by linarith [show x * (1 - x ^ 2 / 6) = x - x ^ 3 / 6 by ring]⟩
  · rw [abs_of_nonpos hx]
    have hnx : 0 ≤ -x := by linarith
    have h1 := sin_ge_tay3_nonneg hnx
    have h2 := sin_le_tay5_nonneg hnx
    have h5 : 0 ≤ (-x) ^ 5 / 120 := by positivity
    rw [Real.sin_neg] at h1 h2
    exact ⟨by linarith [show (-x) - (-x) ^ 3 / 6 = -(x * (1 - x ^ 2 / 6)) by ring],
           by linarith [show (-x) - (-x) ^ 3 / 6 = -(x * (1 - x ^ 2 / 6)) by ring]⟩

private lemma le_cdivNat_real (n : Int) (q : Nat) (hq : 0 < q) :
    (n : ℝ) / (q : ℝ) ≤ ((Int.ediv (Int.add n (Int.ofNat (q - 1))) (Int.ofNat q) : Int) : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [div_le_iff₀ hqR]
  have hqI : (0 : Int) < (q : Int) := by exact_mod_cast hq
  have hmod := Int.mul_ediv_add_emod (n + ((q - 1 : Nat) : Int)) (q : Int)
  have hlt : (n + ((q - 1 : Nat) : Int)) % (q : Int) < (q : Int) := Int.emod_lt_of_pos _ hqI
  have hle : n ≤ ((n + ((q - 1 : Nat) : Int)) / (q : Int)) * (q : Int) := by
    have : ((q - 1 : Nat) : Int) = (q : Int) - 1 := by omega
    nlinarith
  have hle' : n ≤ Int.ediv (Int.add n (Int.ofNat (q - 1))) (Int.ofNat q) * (q : Int) := hle
  exact_mod_cast hle'

private lemma ediv_nat_le_real (n : Int) (q : Nat) (hq : 0 < q) :
    ((Int.ediv n (Int.ofNat q) : Int) : ℝ) ≤ (n : ℝ) / (q : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [le_div_iff₀ hqR]
  have hqI : (0 : Int) < (q : Int) := by exact_mod_cast hq
  have hmod := Int.mul_ediv_add_emod n (q : Int)
  have hnn : 0 ≤ n % (q : Int) := Int.emod_nonneg n (by omega)
  have hle : (n / (q : Int)) * (q : Int) ≤ n := by nlinarith
  have hle' : Int.ediv n (Int.ofNat q) * (q : Int) ≤ n := hle
  exact_mod_cast hle'

def halfStepLoLit : Int := 1727100148306

def fcosSinTab (A : Iv) : Iv × Iv :=
  match A with
  | ⟨alo, ahi⟩ =>
    let mid := Int.ediv (Int.add alo ahi) 2
    if ile 0 mid then
      let m : Nat := (Int.ediv (Int.add mid 863550074153) halfStepLoLit).toNat
      match fsub ⟨alo, ahi⟩ (fscale (Int.ofNat m) halfStepIv) with
      | ⟨dlo, dhi⟩ =>
        let dAbs := imax (Int.neg dlo) dhi
        if ile dAbs 17592186044416 then
          match fsq ⟨dlo, dhi⟩ with
          | ⟨d2lo, d2hi⟩ =>
            let d4hi := cdivScale (Int.mul d2hi d2hi)
            let errC := Int.ediv (Int.add d4hi 23) 24
            let cD : Iv := fclampUnit ⟨Int.sub SCALE (Int.ediv (Int.add d2hi 1) 2),
                                       Int.add (Int.sub SCALE (Int.ediv d2lo 2)) errC⟩
            let fSin : Iv := ⟨Int.sub SCALE (Int.ediv (Int.add d2hi 5) 6),
                              Int.sub SCALE (Int.ediv d2lo 6)⟩
            let d5hi := cdivScale (Int.mul d4hi dAbs)
            let errS := Int.ediv (Int.add d5hi 119) 120
            match fmul ⟨dlo, dhi⟩ fSin with
            | ⟨slo, shi⟩ =>
              let sD : Iv := fclampUnit ⟨Int.sub slo errS, Int.add shi errS⟩
              match gridCosSinWith octantTab m with
              | (c0, s0) =>
                (fclampUnit (fsub (fmul c0 cD) (fmul s0 sD)),
                 fclampUnit (fadd (fmul s0 cD) (fmul c0 sD)))
        else fcosSinIv ⟨alo, ahi⟩
    else fcosSinIv ⟨alo, ahi⟩

lemma mem_fcosSinTab {x : ℝ} {A : Iv} (hA : A.Mem x) :
    (fcosSinTab A).1.Mem (Real.cos x) ∧ (fcosSinTab A).2.Mem (Real.sin x) := by
  have hS : 0 < scaleR := scaleR_pos
  cases A with | mk alo ahi =>
  unfold fcosSinTab
  dsimp only
  split_ifs with hmid hdabs
  · set m : Nat := (Int.ediv (Int.add (Int.ediv (Int.add alo ahi) 2) 863550074153) halfStepLoLit).toNat
    have hhs : halfStepIv.Mem (Real.pi / 512) := by
      unfold halfStepIv; rw [fdivNat_eq]; exact Iv.mem_divNat mem_piIv (by norm_num)
    have hsc : (fscale (Int.ofNat m) halfStepIv).Mem ((m : ℝ) * (Real.pi / 512)) := by
      rw [fscale_eq]
      simpa [Int.ofNat_eq_natCast, Int.cast_natCast] using Iv.mem_scaleInt (Int.ofNat m) hhs
    have hD_mem : (fsub ⟨alo, ahi⟩ (fscale (Int.ofNat m) halfStepIv)).Mem (x - (m : ℝ) * (Real.pi / 512)) := by
      rw [fsub_eq]; exact Iv.mem_sub hA hsc
    cases hD : fsub ⟨alo, ahi⟩ (fscale (Int.ofNat m) halfStepIv) with | mk dlo dhi =>
    rw [hD] at hD_mem hdabs
    dsimp only
    set δ : ℝ := x - (m : ℝ) * (Real.pi / 512)
    have hδ_sq_mem : (fsq ⟨dlo, dhi⟩).Mem (δ * δ) := by rw [fsq_eq]; exact Iv.mem_sq hD_mem
    cases hD2 : fsq ⟨dlo, dhi⟩ with | mk d2lo d2hi =>
    rw [hD2] at hδ_sq_mem
    dsimp only
    have hd2_eq : δ ^ 2 = δ * δ := sq δ
    have hd2lo_le : (d2lo : ℝ) / scaleR ≤ δ ^ 2 := by rw [hd2_eq]; exact hδ_sq_mem.1
    have hd2hi_ge : δ ^ 2 ≤ (d2hi : ℝ) / scaleR := by rw [hd2_eq]; exact hδ_sq_mem.2
    have hd2hi_nn : 0 ≤ (d2hi : ℝ) / scaleR := le_trans (sq_nonneg δ) hd2hi_ge
    have hdAbs_ge : |δ| ≤ ((imax (Int.neg dlo) dhi : Int) : ℝ) / scaleR := by
      rw [imax_eq, abs_le]
      change -(((max (-dlo) dhi : Int) : ℝ) / scaleR) ≤ δ ∧ δ ≤ ((max (-dlo) dhi : Int) : ℝ) / scaleR
      have h1 : (-(dlo : ℝ)) / scaleR ≤ ((max (-dlo) dhi : Int) : ℝ) / scaleR := by
        apply div_le_div_of_nonneg_right _ hS.le
        have : -dlo ≤ max (-dlo) dhi := le_max_left _ _
        exact_mod_cast this
      have h2 : (dhi : ℝ) / scaleR ≤ ((max (-dlo) dhi : Int) : ℝ) / scaleR := by
        apply div_le_div_of_nonneg_right _ hS.le
        have : dhi ≤ max (-dlo) dhi := le_max_right _ _
        exact_mod_cast this
      have hlo := hD_mem.1; have hhi := hD_mem.2
      constructor
      · linarith [show (-(dlo : ℝ)) / scaleR = -((dlo : ℝ) / scaleR) by ring]
      · linarith
    have hd4hi_ge : δ ^ 4 ≤ ((cdivScale (Int.mul d2hi d2hi) : Int) : ℝ) / scaleR := by
      have hsq4 : δ ^ 4 = (δ ^ 2) * (δ ^ 2) := by ring
      have h1 : δ ^ 4 ≤ ((d2hi : ℝ) / scaleR) * ((d2hi : ℝ) / scaleR) := by
        rw [hsq4]; exact mul_le_mul hd2hi_ge hd2hi_ge (sq_nonneg δ) hd2hi_nn
      have h2 : ((d2hi : ℝ) / scaleR) * ((d2hi : ℝ) / scaleR) = (((Int.mul d2hi d2hi : Int) : ℝ) / scaleR) / scaleR := by
        change ((d2hi : ℝ) / scaleR) * ((d2hi : ℝ) / scaleR) = (((d2hi * d2hi : Int) : ℝ) / scaleR) / scaleR
        push_cast; ring
      have h3 := le_cdivScale (Int.mul d2hi d2hi)
      exact h1.trans (h2 ▸ div_le_div_of_nonneg_right h3 hS.le)
    have herrC_ge : δ ^ 4 / 24 ≤ ((Int.ediv (Int.add (cdivScale (Int.mul d2hi d2hi)) 23) 24 : Int) : ℝ) / scaleR := by
      have h1 : δ ^ 4 / 24 ≤ (((cdivScale (Int.mul d2hi d2hi) : Int) : ℝ) / 24) / scaleR := by
        have := div_le_div_of_nonneg_right hd4hi_ge (by norm_num : (0 : ℝ) ≤ 24)
        linarith [show ((cdivScale (Int.mul d2hi d2hi) : Int) : ℝ) / scaleR / 24 =
                       ((cdivScale (Int.mul d2hi d2hi) : Int) : ℝ) / 24 / scaleR by ring]
      have h2 := le_cdivNat_real (cdivScale (Int.mul d2hi d2hi)) 24 (by omega)
      exact h1.trans (div_le_div_of_nonneg_right (by simpa using h2) hS.le)
    have hcD_raw : (⟨Int.sub SCALE (Int.ediv (Int.add d2hi 1) 2),
                     Int.add (Int.sub SCALE (Int.ediv d2lo 2)) (Int.ediv (Int.add (cdivScale (Int.mul d2hi d2hi)) 23) 24)⟩ : Iv).Mem (Real.cos δ) := by
      obtain ⟨hc_lo, hc_hi⟩ := cos_tay2_bounds δ
      have hscale1 : (SCALE : ℝ) / scaleR = 1 := by unfold scaleR; exact div_self (ne_of_gt hS)
      have h2hi : (d2hi : ℝ) / 2 ≤ ((Int.ediv (Int.add d2hi 1) 2 : Int) : ℝ) := by
        simpa using le_cdivNat_real d2hi 2 (by omega)
      have h2lo : ((Int.ediv d2lo 2 : Int) : ℝ) ≤ (d2lo : ℝ) / 2 := by
        simpa using ediv_nat_le_real d2lo 2 (by omega)
      constructor
      · change ((SCALE - Int.ediv (Int.add d2hi 1) 2 : Int) : ℝ) / scaleR ≤ Real.cos δ
        rw [Int.cast_sub, sub_div, hscale1]
        have hstep : δ ^ 2 / 2 ≤ ((Int.ediv (Int.add d2hi 1) 2 : Int) : ℝ) / scaleR := by
          have := div_le_div_of_nonneg_right hd2hi_ge (by norm_num : (0 : ℝ) ≤ 2)
          have h3 := div_le_div_of_nonneg_right h2hi hS.le
          linarith [show (d2hi : ℝ) / scaleR / 2 = (d2hi : ℝ) / 2 / scaleR by ring]
        linarith
      · change Real.cos δ ≤ (((SCALE - Int.ediv d2lo 2) + Int.ediv (Int.add (cdivScale (Int.mul d2hi d2hi)) 23) 24 : Int) : ℝ) / scaleR
        rw [Int.cast_add, Int.cast_sub, add_div, sub_div, hscale1]
        have hstep : ((Int.ediv d2lo 2 : Int) : ℝ) / scaleR ≤ δ ^ 2 / 2 := by
          have := div_le_div_of_nonneg_right hd2lo_le (by norm_num : (0 : ℝ) ≤ 2)
          have h3 := div_le_div_of_nonneg_right h2lo hS.le
          linarith [show (d2lo : ℝ) / scaleR / 2 = (d2lo : ℝ) / 2 / scaleR by ring]
        linarith
    have hcD_mem : (fclampUnit ⟨Int.sub SCALE (Int.ediv (Int.add d2hi 1) 2),
                    Int.add (Int.sub SCALE (Int.ediv d2lo 2)) (Int.ediv (Int.add (cdivScale (Int.mul d2hi d2hi)) 23) 24)⟩).Mem (Real.cos δ) := by
      rw [fclampUnit_eq]; exact Iv.mem_clampUnit hcD_raw (Real.neg_one_le_cos δ) (Real.cos_le_one δ)
    have hfSin_mem : (⟨Int.sub SCALE (Int.ediv (Int.add d2hi 5) 6),
                       Int.sub SCALE (Int.ediv d2lo 6)⟩ : Iv).Mem (1 - δ ^ 2 / 6) := by
      have hscale1 : (SCALE : ℝ) / scaleR = 1 := by unfold scaleR; exact div_self (ne_of_gt hS)
      have h6hi : (d2hi : ℝ) / 6 ≤ ((Int.ediv (Int.add d2hi 5) 6 : Int) : ℝ) := by
        simpa using le_cdivNat_real d2hi 6 (by omega)
      have h6lo : ((Int.ediv d2lo 6 : Int) : ℝ) ≤ (d2lo : ℝ) / 6 := by
        simpa using ediv_nat_le_real d2lo 6 (by omega)
      constructor
      · change ((SCALE - Int.ediv (Int.add d2hi 5) 6 : Int) : ℝ) / scaleR ≤ 1 - δ ^ 2 / 6
        rw [Int.cast_sub, sub_div, hscale1]
        have := div_le_div_of_nonneg_right hd2hi_ge (by norm_num : (0 : ℝ) ≤ 6)
        have h3 := div_le_div_of_nonneg_right h6hi hS.le
        linarith [show (d2hi : ℝ) / scaleR / 6 = (d2hi : ℝ) / 6 / scaleR by ring]
      · change 1 - δ ^ 2 / 6 ≤ ((SCALE - Int.ediv d2lo 6 : Int) : ℝ) / scaleR
        rw [Int.cast_sub, sub_div, hscale1]
        have := div_le_div_of_nonneg_right hd2lo_le (by norm_num : (0 : ℝ) ≤ 6)
        have h3 := div_le_div_of_nonneg_right h6lo hS.le
        linarith [show (d2lo : ℝ) / scaleR / 6 = (d2lo : ℝ) / 6 / scaleR by ring]
    have hd5hi_ge : |δ| ^ 5 ≤ ((cdivScale (Int.mul (cdivScale (Int.mul d2hi d2hi)) (imax (Int.neg dlo) dhi)) : Int) : ℝ) / scaleR := by
      have h5eq : |δ| ^ 5 = δ ^ 4 * |δ| := by
        have hsqa : |δ| ^ 2 = δ ^ 2 := sq_abs δ
        calc |δ| ^ 5 = (|δ| ^ 2) ^ 2 * |δ| := by ring
          _ = (δ ^ 2) ^ 2 * |δ| := by rw [hsqa]
          _ = δ ^ 4 * |δ| := by ring
      have hd4_nn : 0 ≤ ((cdivScale (Int.mul d2hi d2hi) : Int) : ℝ) / scaleR :=
        le_trans (by positivity) hd4hi_ge
      have h1 : |δ| ^ 5 ≤ (((cdivScale (Int.mul d2hi d2hi) : Int) : ℝ) / scaleR) *
          (((imax (Int.neg dlo) dhi : Int) : ℝ) / scaleR) := by
        rw [h5eq]; exact mul_le_mul hd4hi_ge hdAbs_ge (abs_nonneg δ) hd4_nn
      have h2 : (((cdivScale (Int.mul d2hi d2hi) : Int) : ℝ) / scaleR) * (((imax (Int.neg dlo) dhi : Int) : ℝ) / scaleR) =
          (((Int.mul (cdivScale (Int.mul d2hi d2hi)) (imax (Int.neg dlo) dhi) : Int) : ℝ) / scaleR) / scaleR := by
        change (((cdivScale (Int.mul d2hi d2hi) : Int) : ℝ) / scaleR) * (((imax (Int.neg dlo) dhi : Int) : ℝ) / scaleR) =
          ((((cdivScale (Int.mul d2hi d2hi)) * (imax (Int.neg dlo) dhi) : Int) : ℝ) / scaleR) / scaleR
        push_cast; ring
      have h3 := le_cdivScale (Int.mul (cdivScale (Int.mul d2hi d2hi)) (imax (Int.neg dlo) dhi))
      exact h1.trans (h2 ▸ div_le_div_of_nonneg_right h3 hS.le)
    have herrS_ge : |δ| ^ 5 / 120 ≤ ((Int.ediv (Int.add (cdivScale (Int.mul (cdivScale (Int.mul d2hi d2hi)) (imax (Int.neg dlo) dhi))) 119) 120 : Int) : ℝ) / scaleR := by
      have h1 : |δ| ^ 5 / 120 ≤ (((cdivScale (Int.mul (cdivScale (Int.mul d2hi d2hi)) (imax (Int.neg dlo) dhi)) : Int) : ℝ) / 120) / scaleR := by
        have := div_le_div_of_nonneg_right hd5hi_ge (by norm_num : (0 : ℝ) ≤ 120)
        linarith [show ((cdivScale (Int.mul (cdivScale (Int.mul d2hi d2hi)) (imax (Int.neg dlo) dhi)) : Int) : ℝ) / scaleR / 120 =
                       ((cdivScale (Int.mul (cdivScale (Int.mul d2hi d2hi)) (imax (Int.neg dlo) dhi)) : Int) : ℝ) / 120 / scaleR by ring]
      have h2 := le_cdivNat_real (cdivScale (Int.mul (cdivScale (Int.mul d2hi d2hi)) (imax (Int.neg dlo) dhi))) 120 (by omega)
      exact h1.trans (div_le_div_of_nonneg_right (by simpa using h2) hS.le)
    have hmul_s := Iv.mem_mul hD_mem hfSin_mem
    rw [← fmul_eq] at hmul_s
    cases hmS : fmul ⟨dlo, dhi⟩ ⟨Int.sub SCALE (Int.ediv (Int.add d2hi 5) 6), Int.sub SCALE (Int.ediv d2lo 6)⟩ with
    | mk slo shi =>
    rw [hmS] at hmul_s
    dsimp only
    have hsD_raw : (⟨Int.sub slo (Int.ediv (Int.add (cdivScale (Int.mul (cdivScale (Int.mul d2hi d2hi)) (imax (Int.neg dlo) dhi))) 119) 120),
                     Int.add shi (Int.ediv (Int.add (cdivScale (Int.mul (cdivScale (Int.mul d2hi d2hi)) (imax (Int.neg dlo) dhi))) 119) 120)⟩ : Iv).Mem (Real.sin δ) := by
      obtain ⟨hs_lo, hs_hi⟩ := sin_tay3_bounds δ
      constructor
      · change ((slo - _ : Int) : ℝ) / scaleR ≤ Real.sin δ
        rw [Int.cast_sub, sub_div]; linarith [hmul_s.1]
      · change Real.sin δ ≤ ((shi + _ : Int) : ℝ) / scaleR
        rw [Int.cast_add, add_div]; linarith [hmul_s.2]
    have hsD_mem : (fclampUnit ⟨Int.sub slo (Int.ediv (Int.add (cdivScale (Int.mul (cdivScale (Int.mul d2hi d2hi)) (imax (Int.neg dlo) dhi))) 119) 120),
                                Int.add shi (Int.ediv (Int.add (cdivScale (Int.mul (cdivScale (Int.mul d2hi d2hi)) (imax (Int.neg dlo) dhi))) 119) 120)⟩).Mem (Real.sin δ) := by
      rw [fclampUnit_eq]; exact Iv.mem_clampUnit hsD_raw (Real.neg_one_le_sin δ) (Real.sin_le_one δ)
    have hg0 := mem_gridCosSinWith mem_octantTab m
    cases hg : gridCosSinWith octantTab m with | mk c0 s0 =>
    rw [hg] at hg0; dsimp only at hg0 ⊢
    have hx_eq : x = (m : ℝ) * (Real.pi / 512) + δ := by dsimp only [δ]; ring
    constructor
    · rw [fclampUnit_eq]
      refine Iv.mem_clampUnit ?_ (Real.neg_one_le_cos x) (Real.cos_le_one x)
      rw [hx_eq, Real.cos_add, fsub_eq, fmul_eq, fmul_eq]
      exact Iv.mem_sub (Iv.mem_mul hg0.1 hcD_mem) (Iv.mem_mul hg0.2 hsD_mem)
    · rw [fclampUnit_eq]
      refine Iv.mem_clampUnit ?_ (Real.neg_one_le_sin x) (Real.sin_le_one x)
      rw [hx_eq, Real.sin_add, fadd_eq, fmul_eq, fmul_eq]
      exact Iv.mem_add (Iv.mem_mul hg0.2 hcD_mem) (Iv.mem_mul hg0.1 hsD_mem)
  · rw [fcosSinIv_eq]; exact mem_cosSinIv hA
  · rw [fcosSinIv_eq]; exact mem_cosSinIv hA

end TightKnotC22b
