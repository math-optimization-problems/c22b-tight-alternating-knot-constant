module

public import C22b.HarmTableCoreA
import C22b.IsotopyCircMap

@[expose] public section

open Real MeasureTheory Finset

namespace TightKnotC22b

private noncomputable def ht_fourierCosDeriv3 (as : List Int) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range as.length,
    (((k + 1 : ℕ) : ℝ) ^ 3) * (((as.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.sin (((k + 1 : ℕ) : ℝ) * u)

private noncomputable def ht_fourierSinDeriv3 (bs : List Int) (u : ℝ) : ℝ :=
  -∑ k ∈ Finset.range bs.length,
    (((k + 1 : ℕ) : ℝ) ^ 3) * (((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * u)

private lemma ht_hasDerivAt_fourierCosDeriv2 (as : List Int) (u : ℝ) :
    HasDerivAt (fourierCosDeriv2 as) (ht_fourierCosDeriv3 as u) u := by
  unfold fourierCosDeriv2 ht_fourierCosDeriv3
  have hsum : HasDerivAt
      (∑ k ∈ Finset.range as.length, fun x : ℝ =>
        (((k + 1 : ℕ) : ℝ) ^ 2) * (((as.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * x))
      (∑ k ∈ Finset.range as.length,
        -(((k + 1 : ℕ) : ℝ) ^ 3) * (((as.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.sin (((k + 1 : ℕ) : ℝ) * u)) u := by
    apply HasDerivAt.sum; intro k _
    have h1 : HasDerivAt (fun x : ℝ => ((k + 1 : ℕ) : ℝ) * x) ((k + 1 : ℕ) : ℝ) u := by
      simpa using (hasDerivAt_id u).const_mul ((k + 1 : ℕ) : ℝ)
    have h2 := h1.cos.const_mul ((((k + 1 : ℕ) : ℝ) ^ 2) * (((as.getD k 0 : Int) : ℝ) / (D11 : ℝ)))
    convert h2 using 1; ring
  have hfn : (∑ k ∈ Finset.range as.length, fun x : ℝ =>
      (((k + 1 : ℕ) : ℝ) ^ 2) * (((as.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * x)) =
      fun x => ∑ k ∈ Finset.range as.length,
        (((k + 1 : ℕ) : ℝ) ^ 2) * (((as.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * x) := by
    ext x; simp
  rw [hfn] at hsum
  convert hsum.neg using 1
  rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro k _; ring

private lemma ht_hasDerivAt_fourierSinDeriv2 (bs : List Int) (u : ℝ) :
    HasDerivAt (fourierSinDeriv2 bs) (ht_fourierSinDeriv3 bs u) u := by
  unfold fourierSinDeriv2 ht_fourierSinDeriv3
  have hsum : HasDerivAt
      (∑ k ∈ Finset.range bs.length, fun x : ℝ =>
        (((k + 1 : ℕ) : ℝ) ^ 2) * (((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.sin (((k + 1 : ℕ) : ℝ) * x))
      (∑ k ∈ Finset.range bs.length,
        (((k + 1 : ℕ) : ℝ) ^ 3) * (((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * u)) u := by
    apply HasDerivAt.sum; intro k _
    have h1 : HasDerivAt (fun x : ℝ => ((k + 1 : ℕ) : ℝ) * x) ((k + 1 : ℕ) : ℝ) u := by
      simpa using (hasDerivAt_id u).const_mul ((k + 1 : ℕ) : ℝ)
    have h2 := h1.sin.const_mul ((((k + 1 : ℕ) : ℝ) ^ 2) * (((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ)))
    convert h2 using 1; ring
  have hfn : (∑ k ∈ Finset.range bs.length, fun x : ℝ =>
      (((k + 1 : ℕ) : ℝ) ^ 2) * (((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.sin (((k + 1 : ℕ) : ℝ) * x)) =
      fun x => ∑ k ∈ Finset.range bs.length,
        (((k + 1 : ℕ) : ℝ) ^ 2) * (((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.sin (((k + 1 : ℕ) : ℝ) * x) := by
    ext x; simp
  rw [hfn] at hsum
  exact hsum.neg

private lemma continuous_sum_range' {f : ℕ → ℝ → ℝ} (hf : ∀ j, Continuous (f j)) (n : ℕ) :
    Continuous (fun u => ∑ j ∈ Finset.range n, f j u) := by
  induction n with
  | zero => simp [continuous_const]
  | succ k ih => simp only [Finset.sum_range_succ]; exact ih.add (hf k)

private lemma ht_continuous_fourierCosDeriv3 (as : List Int) : Continuous (ht_fourierCosDeriv3 as) := by
  unfold ht_fourierCosDeriv3
  exact continuous_sum_range' (fun j =>
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))) _

private lemma ht_continuous_fourierSinDeriv3 (bs : List Int) : Continuous (ht_fourierSinDeriv3 bs) := by
  unfold ht_fourierSinDeriv3
  exact (continuous_sum_range' (fun j =>
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))) _).neg

private def ht_listCubedAbsSum : ℕ → List Int → Int
  | _, [] => 0
  | k, x :: xs => (k : Int) ^ 3 * (x.natAbs : Int) + ht_listCubedAbsSum (k + 1) xs

private lemma abs_fourier3_aux (u : ℝ) (trig : ℝ → ℝ) (htrig : ∀ x, |trig x| ≤ 1) :
    ∀ (k : ℕ) (cs : List Int),
      |∑ j ∈ Finset.range cs.length,
        (((k + j : ℕ) : ℝ) ^ 3) * (((cs.getD j 0 : Int) : ℝ) / (D11 : ℝ)) * trig (((k + j : ℕ) : ℝ) * u)| ≤
      (ht_listCubedAbsSum k cs : ℝ) / (D11 : ℝ)
  | _, [] => by simp [ht_listCubedAbsSum]
  | k, c :: cs => by
    have hD : (0 : ℝ) < (D11 : ℝ) := D11_pos
    rw [List.length_cons, Finset.sum_range_succ', add_comm]
    simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ, ht_listCubedAbsSum]
    have htail :
        ∑ j ∈ Finset.range cs.length, (((k + (j + 1) : ℕ) : ℝ) ^ 3) *
          (((cs.getD j 0 : Int) : ℝ) / (D11 : ℝ)) * trig (((k + (j + 1) : ℕ) : ℝ) * u) =
        ∑ j ∈ Finset.range cs.length, ((((k + 1) + j : ℕ) : ℝ) ^ 3) *
          (((cs.getD j 0 : Int) : ℝ) / (D11 : ℝ)) * trig ((((k + 1) + j : ℕ) : ℝ) * u) := by
      apply Finset.sum_congr rfl; intro j _
      rw [show k + (j + 1) = k + 1 + j by omega]
    rw [htail]
    have hhead : |((k : ℝ) ^ 3) * (((c : Int) : ℝ) / (D11 : ℝ)) * trig ((k : ℝ) * u)| ≤
        ((k : ℝ) ^ 3 * |((c : Int) : ℝ)|) / (D11 : ℝ) := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos hD, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3)]
      calc (k : ℝ) ^ 3 * (|((c : Int) : ℝ)| / (D11 : ℝ)) * |trig ((k : ℝ) * u)|
          ≤ (k : ℝ) ^ 3 * (|((c : Int) : ℝ)| / (D11 : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left (htrig _) (by positivity)
        _ = ((k : ℝ) ^ 3 * |((c : Int) : ℝ)|) / (D11 : ℝ) := by ring
    have hih := abs_fourier3_aux u trig htrig (k + 1) cs
    have hcast : (((k : Int) ^ 3 * (c.natAbs : Int) + ht_listCubedAbsSum (k + 1) cs : Int) : ℝ) / (D11 : ℝ) =
        ((k : ℝ) ^ 3 * |((c : Int) : ℝ)|) / (D11 : ℝ) + (ht_listCubedAbsSum (k + 1) cs : ℝ) / (D11 : ℝ) := by
      push_cast; rw [add_div]
    rw [hcast]
    exact (abs_add_le _ _).trans (add_le_add hhead hih)

private lemma ht_abs_fourierCosDeriv3_le (as : List Int) (u : ℝ) :
    |ht_fourierCosDeriv3 as u| ≤ (ht_listCubedAbsSum 1 as : ℝ) / (D11 : ℝ) := by
  have heq : ht_fourierCosDeriv3 as u =
      ∑ j ∈ Finset.range as.length,
        (((1 + j : ℕ) : ℝ) ^ 3) * (((as.getD j 0 : Int) : ℝ) / (D11 : ℝ)) * Real.sin (((1 + j : ℕ) : ℝ) * u) := by
    unfold ht_fourierCosDeriv3; apply Finset.sum_congr rfl; intro j _
    rw [show ((1 + j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
  rw [heq]; exact abs_fourier3_aux u Real.sin Real.abs_sin_le_one 1 as

private lemma ht_abs_fourierSinDeriv3_le (bs : List Int) (u : ℝ) :
    |ht_fourierSinDeriv3 bs u| ≤ (ht_listCubedAbsSum 1 bs : ℝ) / (D11 : ℝ) := by
  have heq : |ht_fourierSinDeriv3 bs u| =
      |∑ j ∈ Finset.range bs.length,
        (((1 + j : ℕ) : ℝ) ^ 3) * (((bs.getD j 0 : Int) : ℝ) / (D11 : ℝ)) * Real.cos (((1 + j : ℕ) : ℝ) * u)| := by
    unfold ht_fourierSinDeriv3; rw [abs_neg]; congr 1
    apply Finset.sum_congr rfl; intro j _
    rw [show ((1 + j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
  rw [heq]; exact abs_fourier3_aux u Real.cos Real.abs_cos_le_one 1 bs

def m3A_lit (isOuter : Bool) : Int := if isOuter then 1068575122699377 else 235156836816096
def m3B_lit (isOuter : Bool) : Int := if isOuter then 955512599632329 else 197243261718911
def m3T_lit (isOuter : Bool) : Int := if isOuter then 1235995822081721 else 209662593744816

private lemma m3_lit_ge (isOuter : Bool) :
    (ht_listCubedAbsSum 1 (strandAs isOuter) : ℝ) / (D11 : ℝ) ≤ (m3A_lit isOuter : ℝ) / scaleR ∧
    (ht_listCubedAbsSum 1 (strandBs isOuter) : ℝ) / (D11 : ℝ) ≤ (m3B_lit isOuter : ℝ) / scaleR ∧
    (ht_listCubedAbsSum 1 (strandTs isOuter) : ℝ) / (D11 : ℝ) ≤ (m3T_lit isOuter : ℝ) / scaleR := by
  have hD : (0 : ℝ) < (D11 : ℝ) := D11_pos
  have hS : (0 : ℝ) < scaleR := scaleR_pos
  have hchk :
      ht_listCubedAbsSum 1 (strandAs isOuter) * SCALE ≤ m3A_lit isOuter * (D11 : Int) ∧
      ht_listCubedAbsSum 1 (strandBs isOuter) * SCALE ≤ m3B_lit isOuter * (D11 : Int) ∧
      ht_listCubedAbsSum 1 (strandTs isOuter) * SCALE ≤ m3T_lit isOuter * (D11 : Int) := by
    cases isOuter <;> decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hD hS]; unfold scaleR; exact_mod_cast hchk.1
  · rw [div_le_div_iff₀ hD hS]; unfold scaleR; exact_mod_cast hchk.2.1
  · rw [div_le_div_iff₀ hD hS]; unfold scaleR; exact_mod_cast hchk.2.2

private lemma ftc_abs_le {g g' b : ℝ → ℝ} {B : ℝ}
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Set.Icc 0 1))
    (hb_cont : ContinuousOn b (Set.Icc 0 1))
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g' t| ≤ b t)
    (hint : ∫ t in (0 : ℝ)..1, b t = B) :
    |g 1 - g 0| ≤ B := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hg t (by rwa [Set.uIcc_of_le zero_le_one] at ht))
    (hg'_cont.intervalIntegrable_of_Icc zero_le_one)
  have hhi : ∫ t in (0 : ℝ)..1, g' t ≤ B := by
    rw [← hint]
    exact intervalIntegral.integral_mono_on zero_le_one
      (hg'_cont.intervalIntegrable_of_Icc zero_le_one)
      (hb_cont.intervalIntegrable_of_Icc zero_le_one)
      (fun t ht => (abs_le.mp (hbound t ht)).2)
  have hlo : -B ≤ ∫ t in (0 : ℝ)..1, g' t := by
    have hneg : ∫ t in (0 : ℝ)..1, (-b t) = -B := by
      rw [intervalIntegral.integral_neg, hint]
    rw [← hneg]
    exact intervalIntegral.integral_mono_on zero_le_one
      (hb_cont.neg.intervalIntegrable_of_Icc zero_le_one)
      (hg'_cont.intervalIntegrable_of_Icc zero_le_one)
      (fun t ht => (abs_le.mp (hbound t ht)).1)
  rw [← hftc]; exact abs_le.mpr ⟨hlo, hhi⟩

private lemma int_01_const (K : ℝ) : ∫ _t in (0 : ℝ)..1, K = K := by simp

private lemma int_01_lin (K : ℝ) : ∫ t in (0 : ℝ)..1, K * t = K / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => K * t ^ 2 / 2) (f' := fun t : ℝ => K * t) (a := 0) (b := 1)
    (fun t _ => by
      have hd := ((hasDerivAt_pow 2 t).const_mul K).div_const 2
      have hderiv : K * (2 * t) / 2 = K * t := by ring
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, hderiv] using hd)
    ((continuous_const.mul continuous_id).continuousOn.intervalIntegrable_of_Icc zero_le_one)
  rw [h]; ring

private lemma int_01_sq (K : ℝ) : ∫ t in (0 : ℝ)..1, K * t ^ 2 / 2 = K / 6 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => K * t ^ 3 / 6) (f' := fun t : ℝ => K * t ^ 2 / 2) (a := 0) (b := 1)
    (fun t _ => by
      have hd := ((hasDerivAt_pow 3 t).const_mul K).div_const 6
      have hderiv : K * (3 * t ^ 2) / 6 = K * t ^ 2 / 2 := by ring
      simpa only [Nat.cast_ofNat, Nat.reduceSub, hderiv] using hd)
    (((continuous_const.mul (continuous_id.pow 2)).div_const 2).continuousOn.intervalIntegrable_of_Icc zero_le_one)
  rw [h]; ring

lemma taylor2_bounds {f f' f'' f''' : ℝ → ℝ} {M : ℝ}
    (h1 : ∀ x, HasDerivAt f (f' x) x)
    (h2 : ∀ x, HasDerivAt f' (f'' x) x)
    (h3 : ∀ x, HasDerivAt f'' (f''' x) x)
    (hc3 : Continuous f''')
    (hM : ∀ x, |f''' x| ≤ M)
    (c u : ℝ) :
    let d := u - c
    |f'' u - f'' c| ≤ M * |d| ∧
    |f' u - (f' c + f'' c * d)| ≤ M * (d * d) / 2 ∧
    |f u - (f c + f' c * d + f'' c / 2 * (d * d))| ≤ M * (|d| * |d| * |d|) / 6 := by
  intro d
  have hc2 : Continuous f'' := continuous_iff_continuousAt.mpr fun x => (h3 x).continuousAt
  have hc1 : Continuous f' := continuous_iff_continuousAt.mpr fun x => (h2 x).continuousAt
  have hseg : ∀ (c0 d0 : ℝ), |f'' (c0 + d0) - f'' c0| ≤ M * |d0| := by
    intro c0 d0
    have hftc := ftc_abs_le
      (g := fun t => f'' (c0 + t * d0))
      (g' := fun t => f''' (c0 + t * d0) * d0)
      (b := fun _ => M * |d0|) (B := M * |d0|)
      (fun t _ => by
        have ht : HasDerivAt (fun s => c0 + s * d0) d0 t := by
          simpa using ((hasDerivAt_id t).mul_const d0).const_add c0
        exact (h3 (c0 + t * d0)).comp t ht)
      ((hc3.comp (continuous_const.add (continuous_id.mul continuous_const))).mul continuous_const).continuousOn
      continuousOn_const
      (fun t _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _))
      (int_01_const _)
    simpa using hftc
  have hdd : |f'' u - f'' c| ≤ M * |d| := by
    simpa [d, add_sub_cancel] using hseg c d
  have hseg1 : ∀ (d0 : ℝ), |f' (c + d0) - (f' c + f'' c * d0)| ≤ M * (d0 * d0) / 2 := by
    intro d0
    have hftc := ftc_abs_le
      (g := fun t => f' (c + t * d0) - f' c - f'' c * (t * d0))
      (g' := fun t => (f'' (c + t * d0) - f'' c) * d0)
      (b := fun t => (M * (d0 * d0)) * t) (B := M * (d0 * d0) / 2)
      (fun t _ => by
        have ht : HasDerivAt (fun s => c + s * d0) d0 t := by
          simpa using ((hasDerivAt_id t).mul_const d0).const_add c
        have ha := ((h2 (c + t * d0)).comp t ht).sub (hasDerivAt_const t (f' c))
        have hb := ((hasDerivAt_id t).mul_const d0).const_mul (f'' c)
        have hfn : (fun s => f' (c + s * d0) - f' c - f'' c * (s * d0)) =
            ((f' ∘ fun s => c + s * d0) - fun _ => f' c) - fun y => f'' c * (id y * d0) := by
          ext s; simp [Function.comp]
        rw [hfn]; convert ha.sub hb using 1; ring)
      (((hc2.comp (continuous_const.add (continuous_id.mul continuous_const))).sub continuous_const).mul continuous_const).continuousOn
      (continuous_const.mul continuous_id).continuousOn
      (fun t ht => by
        rw [abs_mul]
        have h1' := hseg c (t * d0)
        rw [abs_mul, abs_of_nonneg ht.1] at h1'
        have h2' := mul_le_mul_of_nonneg_right h1' (abs_nonneg d0)
        have hsq : |d0| * |d0| = d0 * d0 := abs_mul_abs_self d0
        have h3' : M * (t * |d0|) * |d0| = M * (d0 * d0) * t := by
          calc M * (t * |d0|) * |d0| = M * (|d0| * |d0|) * t := by ring
            _ = M * (d0 * d0) * t := by rw [hsq]
        linarith)
      (int_01_lin _)
    have h0 : f' (c + 0 * d0) - f' c - f'' c * (0 * d0) = 0 := by ring
    have h1' : f' (c + 1 * d0) - f' c - f'' c * (1 * d0) = f' (c + d0) - (f' c + f'' c * d0) := by ring
    simpa only [h0, h1', sub_zero] using hftc
  have hd1 : |f' u - (f' c + f'' c * d)| ≤ M * (d * d) / 2 := by
    simpa [d, add_sub_cancel] using hseg1 d
  have hd0 : |f u - (f c + f' c * d + f'' c / 2 * (d * d))| ≤ M * (|d| * |d| * |d|) / 6 := by
    have hftc := ftc_abs_le
      (g := fun t => f (c + t * d) - f c - f' c * (t * d) - f'' c / 2 * ((t * d) * (t * d)))
      (g' := fun t => (f' (c + t * d) - (f' c + f'' c * (t * d))) * d)
      (b := fun t => (M * (|d| * |d| * |d|)) * t ^ 2 / 2) (B := M * (|d| * |d| * |d|) / 6)
      (fun t _ => by
        have ht : HasDerivAt (fun s => c + s * d) d t := by
          simpa using ((hasDerivAt_id t).mul_const d).const_add c
        have ha := ((h1 (c + t * d)).comp t ht).sub (hasDerivAt_const t (f c))
        have hb := ((hasDerivAt_id t).mul_const d).const_mul (f' c)
        have hc' := ((hasDerivAt_pow 2 t).mul_const (d * d)).const_mul (f'' c / 2)
        have hfn : (fun s => f (c + s * d) - f c - f' c * (s * d) - f'' c / 2 * ((s * d) * (s * d))) =
            (((f ∘ fun s => c + s * d) - fun _ => f c) - fun y => f' c * (id y * d)) -
            fun y => f'' c / 2 * (y ^ 2 * (d * d)) := by
          ext s; simp only [Function.comp, Pi.sub_apply, id_eq]; ring
        have hderiv : f' (c + t * d) * d - 0 - f' c * (1 * d) - f'' c / 2 * (((2 : ℕ) : ℝ) * t ^ (2 - 1) * (d * d)) =
            (f' (c + t * d) - (f' c + f'' c * (t * d))) * d := by push_cast; ring
        rw [hfn, ← hderiv]; exact (ha.sub hb).sub hc')
      (((hc1.comp (continuous_const.add (continuous_id.mul continuous_const))).sub
        (continuous_const.add (continuous_const.mul (continuous_id.mul continuous_const)))).mul continuous_const).continuousOn
      ((continuous_const.mul (continuous_id.pow 2)).div_const 2).continuousOn
      (fun t _ => by
        rw [abs_mul]
        have h1' := hseg1 (t * d)
        have h2' := mul_le_mul_of_nonneg_right h1' (abs_nonneg d)
        have hsq : d * d = |d| * |d| := (abs_mul_abs_self d).symm
        have h3' : M * (t * d * (t * d)) / 2 * |d| = M * (|d| * |d| * |d|) * t ^ 2 / 2 := by
          rw [show t * d * (t * d) = (d * d) * t ^ 2 by ring, hsq]; ring
        linarith)
      (int_01_sq _)
    have h0 : f (c + 0 * d) - f c - f' c * (0 * d) - f'' c / 2 * ((0 * d) * (0 * d)) = 0 := by ring
    have h1' : f (c + 1 * d) - f c - f' c * (1 * d) - f'' c / 2 * ((1 * d) * (1 * d)) =
        f u - (f c + f' c * d + f'' c / 2 * (d * d)) := by
      have hcu : c + 1 * d = u := by dsimp only [d]; ring
      rw [hcu]; ring
    simpa only [h0, h1', sub_zero] using hftc
  exact ⟨hdd, hd1, hd0⟩

@[inline] def widenIv (A : Iv) (e : Int) : Iv :=
  match A with
  | ⟨alo, ahi⟩ =>
    forceInt (Int.sub alo e) fun lo =>
    forceInt (Int.add ahi e) fun hi => ⟨lo, hi⟩

lemma mem_widenIv {x y : ℝ} {A : Iv} {e : Int}
    (hA : A.Mem y) (hdiff : |x - y| ≤ (e : ℝ) / scaleR) :
    (widenIv A e).Mem x := by
  rcases A with ⟨alo, ahi⟩
  unfold widenIv Iv.Mem at *; simp only [forceInt_eq]
  have habs := abs_le.mp hdiff
  change ((alo - e : Int) : ℝ) / scaleR ≤ x ∧ x ≤ ((ahi + e : Int) : ℝ) / scaleR
  push_cast; rw [sub_div, add_div]
  exact ⟨by linarith [hA.1, habs.1], by linarith [hA.2, habs.2]⟩

@[inline] def taylorComp (f0 f1 f2 du du2 : Iv) (m3 r1 r2h r3s : Int) : Iv × Iv × Iv :=
  forceInt (fmul ⟨0, m3⟩ ⟨0, r1⟩).hi fun e2 =>
  forceInt (fmul ⟨0, m3⟩ ⟨0, r2h⟩).hi fun e1 =>
  forceInt (fmul ⟨0, m3⟩ ⟨0, r3s⟩).hi fun e0 =>
  match fadd (fadd (widenIv f0 e0) (fmul f1 du)) (fmul (fdivNat f2 2) du2),
        fadd (widenIv f1 e1) (fmul f2 du),
        widenIv f2 e2 with
  | ⟨v1, v2⟩, ⟨d1, d2⟩, ⟨dd1, dd2⟩ => (⟨v1, v2⟩, ⟨d1, d2⟩, ⟨dd1, dd2⟩)

def evalHarmTaylorAt (isOuter : Bool) (pt : HarmAcc) (du : Iv) : HarmAcc :=
  match pt, du with
  | ⟨pA, pdA, pddA, pB, pdB, pddB, pT, pdT, pddT⟩, ⟨dlo, dhi⟩ =>
    let duv : Iv := ⟨dlo, dhi⟩
    match fsq duv with
    | ⟨du2a, du2b⟩ =>
      let du2 : Iv := ⟨du2a, du2b⟩
      forceInt (imax (Int.neg dlo) dhi) fun r1 =>
      match fsq ⟨0, r1⟩ with
      | ⟨r2a, r2b⟩ =>
        let r2 : Iv := ⟨r2a, r2b⟩
        forceInt (fdivNat r2 2).hi fun r2h =>
        forceInt (fdivNat (fmul r2 ⟨0, r1⟩) 6).hi fun r3s =>
        match taylorComp pA pdA pddA duv du2 (m3A_lit isOuter) r1 r2h r3s,
              taylorComp pB pdB pddB duv du2 (m3B_lit isOuter) r1 r2h r3s,
              taylorComp pT pdT pddT duv du2 (m3T_lit isOuter) r1 r2h r3s with
        | (vA, dA, ddA), (vB, dB, ddB), (vT, dT, ddT) =>
          ⟨vA, dA, ddA, vB, dB, ddB, vT, dT, ddT⟩

private lemma mem_taylorComp {f f' f'' f''' : ℝ → ℝ} {c u : ℝ}
    {f0 f1 f2 du : Iv} {m3 : Int}
    (h1 : ∀ x, HasDerivAt f (f' x) x)
    (h2 : ∀ x, HasDerivAt f' (f'' x) x)
    (h3 : ∀ x, HasDerivAt f'' (f''' x) x)
    (hc3 : Continuous f''')
    (hM : ∀ x, |f''' x| ≤ (m3 : ℝ) / scaleR)
    (hf0 : f0.Mem (f c)) (hf1 : f1.Mem (f' c)) (hf2 : f2.Mem (f'' c))
    (hdu : du.Mem (u - c)) :
    let r1 := imax (Int.neg du.lo) du.hi
    let r2 := fsq ⟨0, r1⟩
    let res := taylorComp f0 f1 f2 du (fsq du) m3 r1 (fdivNat r2 2).hi (fdivNat (fmul r2 ⟨0, r1⟩) 6).hi
    res.1.Mem (f u) ∧ res.2.1.Mem (f' u) ∧ res.2.2.Mem (f'' u) := by
  intro r1 r2 res
  have hS : 0 < scaleR := scaleR_pos
  have hr1_ge : |u - c| ≤ (r1 : ℝ) / scaleR := by
    have h1' : -((r1 : ℝ) / scaleR) ≤ (du.lo : ℝ) / scaleR := by
      rw [← neg_div]; apply div_le_div_of_nonneg_right _ hS.le
      have : -du.lo ≤ r1 := by dsimp only [r1]; rw [imax_eq]; exact le_max_left _ _
      have : -r1 ≤ du.lo := by omega
      exact_mod_cast this
    have h2' : (du.hi : ℝ) / scaleR ≤ (r1 : ℝ) / scaleR := by
      apply div_le_div_of_nonneg_right _ hS.le
      have : du.hi ≤ r1 := by dsimp only [r1]; rw [imax_eq]; exact le_max_right _ _
      exact_mod_cast this
    exact abs_le.mpr ⟨by linarith [hdu.1, h1'], by linarith [hdu.2, h2']⟩
  have hr1_mem : (⟨0, r1⟩ : Iv).Mem |u - c| := ⟨by simp [abs_nonneg], hr1_ge⟩
  have hM0 : (0 : ℝ) ≤ (m3 : ℝ) / scaleR := (abs_nonneg _).trans (hM 0)
  have hm3_mem : (⟨0, m3⟩ : Iv).Mem ((m3 : ℝ) / scaleR) := ⟨by simp [hM0], le_rfl⟩
  have hr2_mem : r2.Mem (|u - c| * |u - c|) := by
    dsimp only [r2]; rw [fsq_eq]; exact Iv.mem_sq hr1_mem
  have hr2h_mem : (⟨0, (fdivNat r2 2).hi⟩ : Iv).Mem ((u - c) * (u - c) / 2) := by
    have h := Iv.mem_divNat hr2_mem (by decide : 0 < 2)
    rw [← fdivNat_eq] at h
    have hsq : |u - c| * |u - c| = (u - c) * (u - c) := abs_mul_abs_self _
    rw [hsq] at h
    exact ⟨by simp [div_nonneg (mul_self_nonneg (u - c)) (by norm_num : (0 : ℝ) ≤ 2)], by simpa using h.2⟩
  have hr3s_mem : (⟨0, (fdivNat (fmul r2 ⟨0, r1⟩) 6).hi⟩ : Iv).Mem (|u - c| * |u - c| * |u - c| / 6) := by
    have h := Iv.mem_divNat (Iv.mem_mul hr2_mem hr1_mem) (by decide : 0 < 6)
    rw [← fmul_eq, ← fdivNat_eq] at h
    have h0 : ((0 : Int) : ℝ) / scaleR ≤ |u - c| * |u - c| * |u - c| / 6 := by
      simp only [Int.cast_zero, zero_div]
      exact div_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (by norm_num)
    exact ⟨h0, by simpa using h.2⟩
  have he2 : (fmul ⟨0, m3⟩ ⟨0, r1⟩).Mem ((m3 : ℝ) / scaleR * |u - c|) := by
    rw [fmul_eq]; exact Iv.mem_mul hm3_mem hr1_mem
  have he1 : (fmul ⟨0, m3⟩ ⟨0, (fdivNat r2 2).hi⟩).Mem ((m3 : ℝ) / scaleR * ((u - c) * (u - c) / 2)) := by
    rw [fmul_eq]; exact Iv.mem_mul hm3_mem hr2h_mem
  have he0 : (fmul ⟨0, m3⟩ ⟨0, (fdivNat (fmul r2 ⟨0, r1⟩) 6).hi⟩).Mem
      ((m3 : ℝ) / scaleR * (|u - c| * |u - c| * |u - c| / 6)) := by
    rw [fmul_eq]; exact Iv.mem_mul hm3_mem hr3s_mem
  have ht := taylor2_bounds h1 h2 h3 hc3 hM c u
  dsimp only [res, taylorComp]
  simp only [forceInt_eq]
  refine ⟨?_, ?_, ?_⟩
  · set e0 := (fmul ⟨0, m3⟩ ⟨0, (fdivNat (fmul r2 ⟨0, r1⟩) 6).hi⟩).hi
    have hrem : |(f u - (f' c * (u - c) + f'' c / 2 * ((u - c) * (u - c)))) - f c| ≤
        (e0 : ℝ) / scaleR := by
      have heq : (f u - (f' c * (u - c) + f'' c / 2 * ((u - c) * (u - c)))) - f c =
          f u - (f c + f' c * (u - c) + f'' c / 2 * ((u - c) * (u - c))) := by ring
      rw [heq]
      calc |f u - (f c + f' c * (u - c) + f'' c / 2 * ((u - c) * (u - c)))|
          ≤ (m3 : ℝ) / scaleR * (|u - c| * |u - c| * |u - c|) / 6 := ht.2.2
        _ = (m3 : ℝ) / scaleR * (|u - c| * |u - c| * |u - c| / 6) := by ring
        _ ≤ _ := he0.2
    have hw := mem_widenIv hf0 hrem
    have hdu2 : (fsq du).Mem ((u - c) * (u - c)) := by rw [fsq_eq]; exact Iv.mem_sq hdu
    have h2' : (fdivNat f2 2).Mem (f'' c / 2) := by
      rw [fdivNat_eq]; simpa using Iv.mem_divNat hf2 (by decide : 0 < 2)
    have htot : (fadd (fadd (widenIv f0 e0) (fmul f1 du)) (fmul (fdivNat f2 2) (fsq du))).Mem
        ((f u - (f' c * (u - c) + f'' c / 2 * ((u - c) * (u - c)))) + f' c * (u - c) + f'' c / 2 * ((u - c) * (u - c))) := by
      rw [fadd_eq, fadd_eq, fmul_eq, fmul_eq]
      exact Iv.mem_add (Iv.mem_add hw (Iv.mem_mul hf1 hdu)) (Iv.mem_mul h2' hdu2)
    have hcancel : (f u - (f' c * (u - c) + f'' c / 2 * ((u - c) * (u - c)))) + f' c * (u - c) +
        f'' c / 2 * ((u - c) * (u - c)) = f u := by ring
    exact hcancel ▸ htot
  · set e1 := (fmul ⟨0, m3⟩ ⟨0, (fdivNat r2 2).hi⟩).hi
    have hrem : |(f' u - f'' c * (u - c)) - f' c| ≤ (e1 : ℝ) / scaleR := by
      have heq : (f' u - f'' c * (u - c)) - f' c = f' u - (f' c + f'' c * (u - c)) := by ring
      rw [heq]
      calc |f' u - (f' c + f'' c * (u - c))|
          ≤ (m3 : ℝ) / scaleR * ((u - c) * (u - c)) / 2 := ht.2.1
        _ = (m3 : ℝ) / scaleR * ((u - c) * (u - c) / 2) := by ring
        _ ≤ _ := he1.2
    have hw := mem_widenIv hf1 hrem
    have htot : (fadd (widenIv f1 e1) (fmul f2 du)).Mem ((f' u - f'' c * (u - c)) + f'' c * (u - c)) := by
      rw [fadd_eq, fmul_eq]; exact Iv.mem_add hw (Iv.mem_mul hf2 hdu)
    have hcancel : (f' u - f'' c * (u - c)) + f'' c * (u - c) = f' u := by ring
    exact hcancel ▸ htot
  · exact mem_widenIv hf2 (ht.1.trans he2.2)

lemma mem_evalHarmTaylorAt {isOuter : Bool} {c u : ℝ} {pt : HarmAcc} {du : Iv}
    (hpt : HarmMem isOuter c pt) (hdu : du.Mem (u - c)) :
    HarmMem isOuter u (evalHarmTaylorAt isOuter pt du) := by
  rcases pt with ⟨pA, pdA, pddA, pB, pdB, pddB, pT, pdT, pddT⟩
  rcases du with ⟨dlo, dhi⟩
  have hm3 := m3_lit_ge isOuter
  have hA := mem_taylorComp (hasDerivAt_fourierCos (strandA0 isOuter) (strandAs isOuter))
    (hasDerivAt_fourierCosDeriv (strandAs isOuter)) (ht_hasDerivAt_fourierCosDeriv2 (strandAs isOuter))
    (ht_continuous_fourierCosDeriv3 (strandAs isOuter))
    (fun x => (ht_abs_fourierCosDeriv3_le _ x).trans hm3.1)
    hpt.1 hpt.2.1 hpt.2.2.1 hdu
  have hB := mem_taylorComp (hasDerivAt_fourierSin (strandBs isOuter))
    (hasDerivAt_fourierSinDeriv (strandBs isOuter)) (ht_hasDerivAt_fourierSinDeriv2 (strandBs isOuter))
    (ht_continuous_fourierSinDeriv3 (strandBs isOuter))
    (fun x => (ht_abs_fourierSinDeriv3_le _ x).trans hm3.2.1)
    hpt.2.2.2.1 hpt.2.2.2.2.1 hpt.2.2.2.2.2.1 hdu
  have hT := mem_taylorComp (hasDerivAt_fourierSin (strandTs isOuter))
    (hasDerivAt_fourierSinDeriv (strandTs isOuter)) (ht_hasDerivAt_fourierSinDeriv2 (strandTs isOuter))
    (ht_continuous_fourierSinDeriv3 (strandTs isOuter))
    (fun x => (ht_abs_fourierSinDeriv3_le _ x).trans hm3.2.2)
    hpt.2.2.2.2.2.2.1 hpt.2.2.2.2.2.2.2.1 hpt.2.2.2.2.2.2.2.2 hdu
  unfold evalHarmTaylorAt; simp only [forceInt_eq]
  exact ⟨hA.1, hA.2.1, hA.2.2, hB.1, hB.2.1, hB.2.2, hT.1, hT.2.1, hT.2.2⟩

def checkPtRangeGrid (oct : Nat → Iv × Iv) (isOuter : Bool) (fn : Nat → HarmAcc) : Nat → Nat → Bool
  | _, 0 => true
  | j, n + 1 => harmSub (evalHarmGrid oct isOuter j) (fn j) && checkPtRangeGrid oct isOuter fn (j + 1) n

lemma checkPtRangeGrid_sound {oct : Nat → Iv × Iv}
    (hoct : ∀ r ≤ 128, (oct r).1.Mem (Real.cos ((r : ℝ) * (Real.pi / 512))) ∧
                       (oct r).2.Mem (Real.sin ((r : ℝ) * (Real.pi / 512))))
    {isOuter : Bool} {fn : Nat → HarmAcc} :
    ∀ {lo n : Nat}, checkPtRangeGrid oct isOuter fn lo n = true →
      ∀ j, lo ≤ j → j < lo + n → HarmMem isOuter (((2 * j + 1 : ℕ) : ℝ) * Real.pi / 512) (fn j)
  | _, 0, _, _, h1, h2 => by omega
  | lo, n + 1, h, j, h1, h2 => by
    unfold checkPtRangeGrid at h; simp only [Bool.and_eq_true] at h
    by_cases hj : j = lo
    · subst hj
      exact HarmMem.of_sub h.1 (mem_evalHarmGrid hoct isOuter j)
    · exact checkPtRangeGrid_sound hoct h.2 j (by omega) (by omega)

def binTaylor (isOuter : Bool) (pt : HarmAcc) : HarmAcc :=
  evalHarmTaylorAt isOuter pt ⟨Int.neg halfStepHi, halfStepHi⟩

lemma binTaylor_mem {isOuter : Bool} {j : Nat} {pt : HarmAcc} {u : ℝ}
    (hpt : HarmMem isOuter (((2 * j + 1 : ℕ) : ℝ) * Real.pi / 512) pt)
    (hu_lo : (j : ℝ) * (2 * Real.pi / 512) ≤ u)
    (hu_hi : u ≤ ((j + 1 : ℕ) : ℝ) * (2 * Real.pi / 512)) :
    HarmMem isOuter u (binTaylor isOuter pt) := by
  have hhalf : Real.pi / 512 ≤ (halfStepHi : ℝ) / scaleR := mem_halfStepIv.2
  have hdu : (⟨Int.neg halfStepHi, halfStepHi⟩ : Iv).Mem (u - ((2 * j + 1 : ℕ) : ℝ) * Real.pi / 512) := by
    unfold Iv.Mem; dsimp only
    have hneg : ((Int.neg halfStepHi : Int) : ℝ) / scaleR = -((halfStepHi : ℝ) / scaleR) := by
      change ((-halfStepHi : Int) : ℝ) / scaleR = _; push_cast; ring
    rw [hneg]
    have hlo' : ((j : ℝ) * (2 * Real.pi / 512)) - ((2 * j + 1 : ℕ) : ℝ) * Real.pi / 512 = -(Real.pi / 512) := by
      push_cast; ring
    have hhi' : (((j + 1 : ℕ) : ℝ) * (2 * Real.pi / 512)) - ((2 * j + 1 : ℕ) : ℝ) * Real.pi / 512 = Real.pi / 512 := by
      push_cast; ring
    exact ⟨by linarith, by linarith⟩
  exact mem_evalHarmTaylorAt hpt hdu

def checkSegLeaves (isOuter : Bool) (ptFn segFn : Nat → HarmAcc) : Nat → Nat → Bool
  | _, 0 => true
  | j, n + 1 => harmSub (binTaylor isOuter (ptFn j)) (segFn (512 + j)) && checkSegLeaves isOuter ptFn segFn (j + 1) n

lemma checkSegLeaves_sound {isOuter : Bool} {ptFn segFn : Nat → HarmAcc} :
    ∀ {lo n : Nat}, checkSegLeaves isOuter ptFn segFn lo n = true →
      ∀ j, lo ≤ j → j < lo + n → harmSub (binTaylor isOuter (ptFn j)) (segFn (512 + j)) = true
  | _, 0, _, _, h1, h2 => by omega
  | lo, n + 1, h, j, h1, h2 => by
    unfold checkSegLeaves at h; simp only [Bool.and_eq_true] at h
    by_cases hj : j = lo
    · subst hj; exact h.1
    · exact checkSegLeaves_sound h.2 j (by omega) (by omega)

def checkSegInternal (segFn : Nat → HarmAcc) : Nat → Nat → Bool
  | _, 0 => true
  | i, n + 1 => harmSub (harmHull (segFn (2 * i)) (segFn (2 * i + 1))) (segFn i) && checkSegInternal segFn (i + 1) n

lemma checkSegInternal_sound {segFn : Nat → HarmAcc} :
    ∀ {lo n : Nat}, checkSegInternal segFn lo n = true →
      ∀ i, lo ≤ i → i < lo + n → harmSub (harmHull (segFn (2 * i)) (segFn (2 * i + 1))) (segFn i) = true
  | _, 0, _, _, h1, h2 => by omega
  | lo, n + 1, h, i, h1, h2 => by
    unfold checkSegInternal at h; simp only [Bool.and_eq_true] at h
    by_cases hi : i = lo
    · subst hi; exact h.1
    · exact checkSegInternal_sound h.2 i (by omega) (by omega)

end TightKnotC22b
