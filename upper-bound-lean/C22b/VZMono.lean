module

public import C22b.VzGridData
public import C22b.SuperhelixLenBase
import C22b.SuperhelixDistOI2B3


@[expose] public section

open Real MeasureTheory Finset

namespace TightKnotC22b


def listSumCubeAbs (xs : List Int) : Int :=
  (List.range xs.length).foldl (fun acc k =>
    let m : Int := (k + 1 : ℕ)
    acc + m * m * m * ((xs.getD k 0).natAbs : Int)) 0

private lemma foldl_range_add {f : ℕ → Int} (n : ℕ) (init : Int) :
    (List.range n).foldl (fun acc k => acc + f k) init =
      init + ∑ k ∈ Finset.range n, f k := by
  induction n generalizing init with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ]
    omega

noncomputable def fourierSinDeriv3 (bs : List Int) (u : ℝ) : ℝ :=
  -∑ k ∈ Finset.range bs.length,
    (((k + 1 : ℕ) : ℝ) ^ 3) * (((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ)) *
      Real.cos (((k + 1 : ℕ) : ℝ) * u)

private lemma hasDerivAt_fourierSinDeriv2 (bs : List Int) (u : ℝ) :
    HasDerivAt (fourierSinDeriv2 bs) (fourierSinDeriv3 bs u) u := by
  unfold fourierSinDeriv2 fourierSinDeriv3
  have hsum : HasDerivAt
      (∑ k ∈ Finset.range bs.length, fun x : ℝ =>
        (((k + 1 : ℕ) : ℝ) ^ 2) * (((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ)) *
          Real.sin (((k + 1 : ℕ) : ℝ) * x))
      (∑ k ∈ Finset.range bs.length,
        (((k + 1 : ℕ) : ℝ) ^ 3) * (((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ)) *
          Real.cos (((k + 1 : ℕ) : ℝ) * u)) u := by
    apply HasDerivAt.sum; intro k _
    have h1 : HasDerivAt (fun x : ℝ => ((k + 1 : ℕ) : ℝ) * x) ((k + 1 : ℕ) : ℝ) u := by
      simpa using (hasDerivAt_id u).const_mul ((k + 1 : ℕ) : ℝ)
    have h2 := h1.sin.const_mul ((((k + 1 : ℕ) : ℝ) ^ 2) * (((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ)))
    convert h2 using 1; ring
  have hfn : (fun x => -∑ k ∈ Finset.range bs.length,
      (((k + 1 : ℕ) : ℝ) ^ 2) * (((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ)) *
        Real.sin (((k + 1 : ℕ) : ℝ) * x)) =
      fun x => -(∑ k ∈ Finset.range bs.length, fun y : ℝ =>
        (((k + 1 : ℕ) : ℝ) ^ 2) * (((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ)) *
          Real.sin (((k + 1 : ℕ) : ℝ) * y)) x := by ext x; simp
  rw [hfn]; exact hsum.neg

private lemma abs_fourierSinDeriv3_le (bs : List Int) (u : ℝ) :
    |fourierSinDeriv3 bs u| ≤ (listSumCubeAbs bs : ℝ) / (D11 : ℝ) := by
  have hD : (0 : ℝ) < (D11 : ℝ) := by unfold D11; positivity
  unfold fourierSinDeriv3
  rw [abs_neg]
  have h1 := Finset.abs_sum_le_sum_abs (f := fun k =>
    (((k + 1 : ℕ) : ℝ) ^ 3) * (((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ)) *
      Real.cos (((k + 1 : ℕ) : ℝ) * u)) (Finset.range bs.length)
  have h2 : ∑ k ∈ Finset.range bs.length,
      |(((k + 1 : ℕ) : ℝ) ^ 3) * (((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ)) *
        Real.cos (((k + 1 : ℕ) : ℝ) * u)| ≤
      ∑ k ∈ Finset.range bs.length,
        ((((k + 1 : ℕ) : Int) * ((k + 1 : ℕ) : Int) * ((k + 1 : ℕ) : Int) *
          ((bs.getD k 0).natAbs : Int) : Int) : ℝ) / (D11 : ℝ) := by
    apply Finset.sum_le_sum; intro k _
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hD, abs_of_nonneg (by positivity)]
    have habs : |((bs.getD k 0 : Int) : ℝ)| = (((bs.getD k 0).natAbs : Int) : ℝ) := by
      simp
    rw [habs]
    have hc : (((k + 1 : ℕ) : ℝ) ^ 3 * ((((bs.getD k 0).natAbs : Int) : ℝ) / (D11 : ℝ))) *
          |Real.cos (((k + 1 : ℕ) : ℝ) * u)| ≤
        ((k + 1 : ℕ) : ℝ) ^ 3 * ((((bs.getD k 0).natAbs : Int) : ℝ) / (D11 : ℝ)) :=
      mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    convert hc using 1; push_cast; ring
  have hsum : ∑ k ∈ Finset.range bs.length,
      ((((k + 1 : ℕ) : Int) * ((k + 1 : ℕ) : Int) * ((k + 1 : ℕ) : Int) *
        ((bs.getD k 0).natAbs : Int) : Int) : ℝ) / (D11 : ℝ) =
      (listSumCubeAbs bs : ℝ) / (D11 : ℝ) := by
    rw [← Finset.sum_div]; congr 1
    have hf := foldl_range_add (f := fun k =>
      ((k + 1 : ℕ) : Int) * ((k + 1 : ℕ) : Int) * ((k + 1 : ℕ) : Int) *
        ((bs.getD k 0).natAbs : Int)) bs.length 0
    simp only [zero_add] at hf
    unfold listSumCubeAbs; rw [hf]; push_cast; rfl
  exact h1.trans (h2.trans_eq hsum)

noncomputable def strandJZ (o : Bool) (u : ℝ) : ℝ :=
  clam * (cRs * fourierSinDeriv3 (strandBs o) u + chs * fourierSinDeriv3 (strandTs o) u)

private lemma hasDerivAt_strandAZ (o : Bool) (u : ℝ) :
    HasDerivAt (strandAZ o) (strandJZ o u) u := by
  unfold strandAZ strandJZ
  exact (((hasDerivAt_fourierSinDeriv2 (strandBs o) u).const_mul cRs).add
    ((hasDerivAt_fourierSinDeriv2 (strandTs o) u).const_mul chs)).const_mul clam

private lemma continuous_strandJZ (o : Bool) : Continuous (strandJZ o) := by
  have hc_sum : ∀ (n : ℕ) (f : ℕ → ℝ → ℝ), (∀ k, Continuous (f k)) →
      Continuous (fun u => ∑ k ∈ Finset.range n, f k u) := by
    intro n f hf
    induction n with
    | zero => simpa using continuous_const
    | succ m ih =>
      have : (fun u => ∑ k ∈ Finset.range (m + 1), f k u) =
          fun u => (∑ k ∈ Finset.range m, f k u) + f m u := by
        ext u; exact Finset.sum_range_succ (fun k => f k u) m
      rw [this]; exact ih.add (hf m)
  have hc3 : ∀ bs : List Int, Continuous (fourierSinDeriv3 bs) := by
    intro bs; unfold fourierSinDeriv3
    exact (hc_sum bs.length _ fun k =>
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).neg
  unfold strandJZ
  exact continuous_const.mul ((continuous_const.mul (hc3 _)).add (continuous_const.mul (hc3 _)))

private lemma taylor2_point_lb {f f' f'' : ℝ → ℝ} {M : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf''_cont : Continuous f'') (hM : ∀ x, |f'' x| ≤ M) (m x : ℝ) :
    f m - |f' m| * |x - m| - (M / 2) * (x - m) ^ 2 ≤ f x := by
  have hM0 : 0 ≤ M := (abs_nonneg (f'' 0)).trans (hM 0)
  let g : ℝ → ℝ := fun t => f (m + t * (x - m))
  let g' : ℝ → ℝ := fun t => (x - m) * f' (m + t * (x - m))
  have hg : ∀ t, HasDerivAt g (g' t) t := by
    intro t
    have hlin : HasDerivAt (fun s => m + s * (x - m)) (x - m) t := by
      simpa [one_mul] using ((hasDerivAt_id t).mul_const (x - m)).const_add m
    have hc := (hf (m + t * (x - m))).comp t hlin
    have hval : f' (m + t * (x - m)) * (x - m) = g' t := by dsimp only [g']; ring
    rwa [hval] at hc
  have hg'_cont : Continuous g' :=
    continuous_const.mul ((continuous_iff_continuousAt.mpr fun s => (hf' s).continuousAt).comp
      (continuous_const.add (continuous_id.mul continuous_const)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t)
    (hg'_cont.intervalIntegrable 0 1)
  have hdiff_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      -|f' m| * |x - m| - M * (x - m) ^ 2 * t ≤ g' t := by
    intro t ht
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hf' s) (hf''_cont.intervalIntegrable m (m + t * (x - m)))
    have habs_f' : |f' (m + t * (x - m)) - f' m| ≤ M * (t * |x - m|) := by
      rw [← hftc2]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
        (a := m) (b := m + t * (x - m)) (f := f'') (fun s _ => by simpa [Real.norm_eq_abs] using hM s)
      simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1, mul_comm, mul_left_comm] using h1
    have h1 : -|f' m| * |x - m| ≤ (x - m) * f' m := by
      have := neg_abs_le ((x - m) * f' m); rw [abs_mul] at this; linarith
    have h2 : -M * (x - m) ^ 2 * t ≤ (x - m) * (f' (m + t * (x - m)) - f' m) := by
      have hprod : |(x - m) * (f' (m + t * (x - m)) - f' m)| ≤ M * (x - m) ^ 2 * t := by
        rw [abs_mul]
        calc |x - m| * |f' (m + t * (x - m)) - f' m|
            ≤ |x - m| * (M * (t * |x - m|)) := mul_le_mul_of_nonneg_left habs_f' (abs_nonneg _)
          _ = M * (|x - m| ^ 2) * t := by ring
          _ = M * (x - m) ^ 2 * t := by rw [sq_abs]
      linarith [(abs_le.mp hprod).1]
    dsimp only [g']; linarith
  have hint := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
    (hg'_cont.intervalIntegrable 0 1) hdiff_bound
  have hlhs : ∫ t in (0 : ℝ)..1, (-|f' m| * |x - m| - M * (x - m) ^ 2 * t) =
      -|f' m| * |x - m| - (M / 2) * (x - m) ^ 2 := by
    have hsub : ∫ t in (0 : ℝ)..1, (-|f' m| * |x - m| - M * (x - m) ^ 2 * t) =
        (∫ _t in (0 : ℝ)..1, (-|f' m| * |x - m|)) - (∫ t in (0 : ℝ)..1, (M * (x - m) ^ 2) * t) :=
      intervalIntegral.integral_sub (μ := volume) intervalIntegrable_const
        ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
    rw [hsub, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
      intervalIntegral.integral_const_mul, integral_id]
    ring
  have hg1 : g 1 = f x := by dsimp only [g]; ring_nf
  have hg0 : g 0 = f m := by dsimp only [g]; ring_nf
  dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq] at hint
  linarith


def ilt (a b : Int) : Bool := ile (a + 1) b

lemma ilt_eq_true_iff (a b : Int) : ilt a b = true ↔ a < b := by
  unfold ilt; rw [ile_eq_true_iff]; omega

def evalBTFast (k : ℕ) : List (Iv × Iv) → List Iv → List Iv → Iv → Iv → Iv → Iv → Iv × Iv × Iv × Iv
  | (c, s) :: cs, b :: bs, t :: ts, dB, ddB, dT, ddT =>
    let kI : Int := (k : Int)
    let k2 : Int := kI * kI
    let dB' := fadd dB (fscale kI (fmul b c))
    let ddB' := fsub ddB (fscale k2 (fmul b s))
    let dT' := fadd dT (fscale kI (fmul t c))
    let ddT' := fsub ddT (fscale k2 (fmul t s))
    evalBTFast (k + 1) cs bs ts dB' ddB' dT' ddT'
  | _, _, _, dB, ddB, dT, ddT => (dB, ddB, dT, ddT)

private lemma mem_evalBTFast (k : ℕ) (cs : List (Iv × Iv)) (bs ts : List Int)
    (dB ddB dT ddT : Iv) (vdB vddB vdT vddT u : ℝ)
    (hcs_len : cs.length = bs.length) (hts_len : bs.length = ts.length)
    (hcs_m : ∀ j < cs.length,
      (cs.getD j (⟨0, 0⟩, ⟨0, 0⟩)).1.Mem (Real.cos (((k + j : ℕ) : ℝ) * u)) ∧
      (cs.getD j (⟨0, 0⟩, ⟨0, 0⟩)).2.Mem (Real.sin (((k + j : ℕ) : ℝ) * u)))
    (hdB : dB.Mem vdB) (hddB : ddB.Mem vddB) (hdT : dT.Mem vdT) (hddT : ddT.Mem vddT) :
    let r := evalBTFast k cs (bs.map fun p => Iv.ofRat p D11) (ts.map fun p => Iv.ofRat p D11) dB ddB dT ddT
    r.1.Mem (vdB + ∑ j ∈ Finset.range bs.length, ((k + j : ℕ) : ℝ) * ((bs.getD j 0 : ℝ) / (D11 : ℝ)) * Real.cos (((k + j : ℕ) : ℝ) * u)) ∧
    r.2.1.Mem (vddB - ∑ j ∈ Finset.range bs.length, ((k + j : ℕ) : ℝ) ^ 2 * ((bs.getD j 0 : ℝ) / (D11 : ℝ)) * Real.sin (((k + j : ℕ) : ℝ) * u)) ∧
    r.2.2.1.Mem (vdT + ∑ j ∈ Finset.range ts.length, ((k + j : ℕ) : ℝ) * ((ts.getD j 0 : ℝ) / (D11 : ℝ)) * Real.cos (((k + j : ℕ) : ℝ) * u)) ∧
    r.2.2.2.Mem (vddT - ∑ j ∈ Finset.range ts.length, ((k + j : ℕ) : ℝ) ^ 2 * ((ts.getD j 0 : ℝ) / (D11 : ℝ)) * Real.sin (((k + j : ℕ) : ℝ) * u)) := by
  have hD : 0 < D11 := by decide +kernel
  induction bs generalizing k cs ts dB ddB dT ddT vdB vddB vdT vddT with
  | nil =>
    cases cs <;> cases ts <;> simp_all [evalBTFast]
  | cons b0 bs ih =>
    cases cs with
    | nil => simp at hcs_len
    | cons p0 cs =>
      cases ts with
      | nil => simp at hts_len
      | cons t0 ts =>
        rcases p0 with ⟨c0, s0⟩
        have hlen1 : cs.length = bs.length := by simpa using hcs_len
        have hlen2 : bs.length = ts.length := by simpa using hts_len
        have hp0 := hcs_m 0 (by simp)
        rw [Nat.add_zero] at hp0
        have hb0 : (Iv.ofRat b0 D11).Mem ((b0 : ℝ) / (D11 : ℝ)) := Iv.mem_ofRat b0 hD
        have ht0 : (Iv.ofRat t0 D11).Mem ((t0 : ℝ) / (D11 : ℝ)) := Iv.mem_ofRat t0 hD
        have hdB' : (fadd dB (fscale (k : Int) (fmul (Iv.ofRat b0 D11) c0))).Mem
            (vdB + (k : ℝ) * ((b0 : ℝ) / (D11 : ℝ)) * Real.cos ((k : ℝ) * u)) := by
          rw [fadd_eq, fscale_eq, fmul_eq]
          simpa [mul_assoc] using Iv.mem_add hdB (Iv.mem_scaleInt (k : Int) (Iv.mem_mul hb0 hp0.1))
        have hddB' : (fsub ddB (fscale ((k : Int) * (k : Int)) (fmul (Iv.ofRat b0 D11) s0))).Mem
            (vddB - (k : ℝ) ^ 2 * ((b0 : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u)) := by
          rw [fsub_eq, fscale_eq, fmul_eq]
          have hm := Iv.mem_sub hddB (Iv.mem_scaleInt ((k : Int) * (k : Int)) (Iv.mem_mul hb0 hp0.2))
          have hv : vddB - (((k : Int) * (k : Int) : Int) : ℝ) * (((b0 : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u)) =
              vddB - (k : ℝ) ^ 2 * ((b0 : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u) := by push_cast; ring
          exact hv ▸ hm
        have hdT' : (fadd dT (fscale (k : Int) (fmul (Iv.ofRat t0 D11) c0))).Mem
            (vdT + (k : ℝ) * ((t0 : ℝ) / (D11 : ℝ)) * Real.cos ((k : ℝ) * u)) := by
          rw [fadd_eq, fscale_eq, fmul_eq]
          simpa [mul_assoc] using Iv.mem_add hdT (Iv.mem_scaleInt (k : Int) (Iv.mem_mul ht0 hp0.1))
        have hddT' : (fsub ddT (fscale ((k : Int) * (k : Int)) (fmul (Iv.ofRat t0 D11) s0))).Mem
            (vddT - (k : ℝ) ^ 2 * ((t0 : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u)) := by
          rw [fsub_eq, fscale_eq, fmul_eq]
          have hm := Iv.mem_sub hddT (Iv.mem_scaleInt ((k : Int) * (k : Int)) (Iv.mem_mul ht0 hp0.2))
          have hv : vddT - (((k : Int) * (k : Int) : Int) : ℝ) * (((t0 : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u)) =
              vddT - (k : ℝ) ^ 2 * ((t0 : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u) := by push_cast; ring
          exact hv ▸ hm
        have hcs_m' : ∀ j < cs.length,
            (cs.getD j (⟨0, 0⟩, ⟨0, 0⟩)).1.Mem (Real.cos (((k + 1 + j : ℕ) : ℝ) * u)) ∧
            (cs.getD j (⟨0, 0⟩, ⟨0, 0⟩)).2.Mem (Real.sin (((k + 1 + j : ℕ) : ℝ) * u)) := by
          intro j hj
          have h := hcs_m (j + 1) (by simp; omega)
          simpa [List.getD_cons_succ, show k + (j + 1) = k + 1 + j by omega] using h
        have hih := ih (k + 1) cs ts _ _ _ _ _ _ _ _ hlen1 hlen2 hcs_m' hdB' hddB' hdT' hddT'
        have hshift : ∀ (l : List Int) (x0 : Int) (f : ℕ → Int → ℝ),
            ∑ j ∈ Finset.range (l.length + 1), f (k + j) ((x0 :: l).getD j 0) =
              f k x0 + ∑ j ∈ Finset.range l.length, f (k + 1 + j) (l.getD j 0) := by
          intro l x0 f; rw [Finset.sum_range_succ', add_comm]
          congr 1
          apply Finset.sum_congr rfl; intro j _
          rw [List.getD_cons_succ, show k + (j + 1) = k + 1 + j by omega]
        simp only [List.map_cons, evalBTFast, List.length_cons]
        rcases hih with ⟨i1, i2, i3, i4⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · have he : vdB + ∑ j ∈ Finset.range (bs.length + 1), ((k + j : ℕ) : ℝ) * (((b0 :: bs).getD j 0 : ℝ) / (D11 : ℝ)) * Real.cos (((k + j : ℕ) : ℝ) * u) =
              vdB + (k : ℝ) * ((b0 : ℝ) / (D11 : ℝ)) * Real.cos ((k : ℝ) * u) + ∑ j ∈ Finset.range bs.length, ((k + 1 + j : ℕ) : ℝ) * ((bs.getD j 0 : ℝ) / (D11 : ℝ)) * Real.cos (((k + 1 + j : ℕ) : ℝ) * u) := by
            rw [hshift bs b0 (fun m c => (m : ℝ) * ((c : ℝ) / (D11 : ℝ)) * Real.cos ((m : ℝ) * u))]; ring
          exact he.symm ▸ i1
        · have he : vddB - ∑ j ∈ Finset.range (bs.length + 1), ((k + j : ℕ) : ℝ) ^ 2 * (((b0 :: bs).getD j 0 : ℝ) / (D11 : ℝ)) * Real.sin (((k + j : ℕ) : ℝ) * u) =
              vddB - (k : ℝ) ^ 2 * ((b0 : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u) - ∑ j ∈ Finset.range bs.length, ((k + 1 + j : ℕ) : ℝ) ^ 2 * ((bs.getD j 0 : ℝ) / (D11 : ℝ)) * Real.sin (((k + 1 + j : ℕ) : ℝ) * u) := by
            rw [hshift bs b0 (fun m c => ((m : ℝ) ^ 2) * ((c : ℝ) / (D11 : ℝ)) * Real.sin ((m : ℝ) * u))]; ring
          exact he.symm ▸ i2
        · have he : vdT + ∑ j ∈ Finset.range (ts.length + 1), ((k + j : ℕ) : ℝ) * (((t0 :: ts).getD j 0 : ℝ) / (D11 : ℝ)) * Real.cos (((k + j : ℕ) : ℝ) * u) =
              vdT + (k : ℝ) * ((t0 : ℝ) / (D11 : ℝ)) * Real.cos ((k : ℝ) * u) + ∑ j ∈ Finset.range ts.length, ((k + 1 + j : ℕ) : ℝ) * ((ts.getD j 0 : ℝ) / (D11 : ℝ)) * Real.cos (((k + 1 + j : ℕ) : ℝ) * u) := by
            rw [hshift ts t0 (fun m c => (m : ℝ) * ((c : ℝ) / (D11 : ℝ)) * Real.cos ((m : ℝ) * u))]; ring
          exact he.symm ▸ i3
        · have he : vddT - ∑ j ∈ Finset.range (ts.length + 1), ((k + j : ℕ) : ℝ) ^ 2 * (((t0 :: ts).getD j 0 : ℝ) / (D11 : ℝ)) * Real.sin (((k + j : ℕ) : ℝ) * u) =
              vddT - (k : ℝ) ^ 2 * ((t0 : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u) - ∑ j ∈ Finset.range ts.length, ((k + 1 + j : ℕ) : ℝ) ^ 2 * ((ts.getD j 0 : ℝ) / (D11 : ℝ)) * Real.sin (((k + 1 + j : ℕ) : ℝ) * u) := by
            rw [hshift ts t0 (fun m c => ((m : ℝ) ^ 2) * ((c : ℝ) / (D11 : ℝ)) * Real.sin ((m : ℝ) * u))]; ring
          exact he.symm ▸ i4

def evalVzAzExact (U : Iv) : Iv × Iv :=
  let z0 : Iv := ⟨0, 0⟩
  match evalBTFast 1 (evalCosSin24 U) bOutIvLit tOutIvLit z0 z0 z0 z0 with
  | (hdB, hddB, hdT, hddT) =>
    let vz := fmul lam_iv_lit (fadd (fadd (fmul h_iv_lit invN_iv_lit)
      (fmul Rs_iv_lit hdB)) (fmul hs_iv_lit hdT))
    let az := fmul lam_iv_lit (fadd (fmul Rs_iv_lit hddB) (fmul hs_iv_lit hddT))
    (vz, az)

private lemma mem_evalVzAzExact {u : ℝ} {U : Iv} (hU : U.Mem u) :
    (evalVzAzExact U).1.Mem (strandVZ true u) ∧ (evalVzAzExact U).2.Mem (strandAZ true u) := by
  have hcs24 := mem_evalCosSin24 hU
  have hlenB : (strandBs true).length = 24 := by decide +kernel
  have hlenBT : (strandBs true).length = (strandTs true).length := by decide +kernel
  have hz0 : (⟨0, 0⟩ : Iv).Mem (0 : ℝ) := ⟨by simp, by simp⟩
  have hcs_m : ∀ j < (evalCosSin24 U).length,
      ((evalCosSin24 U).getD j (⟨0, 0⟩, ⟨0, 0⟩)).1.Mem (Real.cos (((1 + j : ℕ) : ℝ) * u)) ∧
      ((evalCosSin24 U).getD j (⟨0, 0⟩, ⟨0, 0⟩)).2.Mem (Real.sin (((1 + j : ℕ) : ℝ) * u)) := by
    intro j hj; rw [hcs24.1] at hj
    have h := hcs24.2 j hj
    rwa [show ((1 + j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
  have hbt := mem_evalBTFast 1 (evalCosSin24 U) (strandBs true) (strandTs true)
    ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ 0 0 0 0 u (hcs24.1.trans hlenB.symm) hlenBT hcs_m hz0 hz0 hz0 hz0
  have hlam : lam_iv_lit.Mem clam := by rw [scalar_iv_lit_eq.2.1]; exact mem_lam_iv
  have hhi : h_iv_lit.Mem ch := by rw [scalar_iv_lit_eq.2.2.1]; exact mem_h_iv
  have hhs : hs_iv_lit.Mem chs := by rw [scalar_iv_lit_eq.2.2.2.1]; exact mem_hs_iv
  have hRs : Rs_iv_lit.Mem cRs := by rw [scalar_iv_lit_eq.2.2.2.2.1]; exact mem_Rs_iv
  have hinv : invN_iv_lit.Mem cinvN := by rw [scalar_iv_lit_eq.2.2.2.2.2.1]; exact mem_invN_iv
  unfold evalVzAzExact
  rw [list_iv_lit_eq.2.1, list_iv_lit_eq.2.2.1]
  dsimp only [bOutIv, tOutIv]
  simp only [strandBs, strandTs, ↓reduceIte] at hbt
  cases hE : evalBTFast 1 (evalCosSin24 U) (bOutNums.map fun p => Iv.ofRat p D11)
      (tOutNums.map fun p => Iv.ofRat p D11) ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ with
  | mk hdB rest =>
  rcases rest with ⟨hddB, hdT, hddT⟩
  rw [hE] at hbt; dsimp only at hbt ⊢
  rw [fmul_eq, fmul_eq, fmul_eq, fmul_eq, fmul_eq, fmul_eq, fmul_eq,
    fadd_eq, fadd_eq, fadd_eq]
  have hadd1 : ∀ (l : List Int), (0 : ℝ) + ∑ j ∈ Finset.range l.length, ((1 + j : ℕ) : ℝ) * ((l.getD j 0 : ℝ) / (D11 : ℝ)) * Real.cos (((1 + j : ℕ) : ℝ) * u) = fourierSinDeriv l u := by
    intro l; rw [zero_add]; unfold fourierSinDeriv
    apply Finset.sum_congr rfl; intro j _; rw [show 1 + j = j + 1 by omega]
  have hsub2 : ∀ (l : List Int), (0 : ℝ) - ∑ j ∈ Finset.range l.length, ((1 + j : ℕ) : ℝ) ^ 2 * ((l.getD j 0 : ℝ) / (D11 : ℝ)) * Real.sin (((1 + j : ℕ) : ℝ) * u) = fourierSinDeriv2 l u := by
    intro l; rw [zero_sub]; unfold fourierSinDeriv2; congr 1
    apply Finset.sum_congr rfl; intro j _; rw [show 1 + j = j + 1 by omega]
  rw [hadd1, hsub2, hadd1, hsub2] at hbt
  unfold strandVZ strandAZ; dsimp only [strandBs, strandTs]
  exact ⟨Iv.mem_mul hlam (Iv.mem_add (Iv.mem_add (Iv.mem_mul hhi hinv) (Iv.mem_mul hRs hbt.1)) (Iv.mem_mul hhs hbt.2.2.1)),
         Iv.mem_mul hlam (Iv.mem_add (Iv.mem_mul hRs hbt.2.1) (Iv.mem_mul hhs hbt.2.2.2))⟩


def evalVzAz (U : Iv) : Iv × Iv :=
  match evalHarmTable true U with
  | ⟨_, _, _, _, hdB, hddB, _, hdT, hddT⟩ =>
    let vz := fmulSign lam_iv_lit (fadd (fadd (fmulSign h_iv_lit invN_iv_lit)
      (fmulSign Rs_iv_lit hdB)) (fmulSign hs_iv_lit hdT))
    let az := fmulSign lam_iv_lit (fadd (fmulSign Rs_iv_lit hddB) (fmulSign hs_iv_lit hddT))
    (vz, az)

private lemma mem_evalVzAz {u : ℝ} {U : Iv} (hU : U.Mem u) :
    (evalVzAz U).1.Mem (strandVZ true u) ∧ (evalVzAz U).2.Mem (strandAZ true u) := by
  have hharm := mem_evalHarmTable true hU
  have hlam : lam_iv_lit.Mem clam := by rw [scalar_iv_lit_eq.2.1]; exact mem_lam_iv
  have hhi : h_iv_lit.Mem ch := by rw [scalar_iv_lit_eq.2.2.1]; exact mem_h_iv
  have hhs : hs_iv_lit.Mem chs := by rw [scalar_iv_lit_eq.2.2.2.1]; exact mem_hs_iv
  have hRs : Rs_iv_lit.Mem cRs := by rw [scalar_iv_lit_eq.2.2.2.2.1]; exact mem_Rs_iv
  have hinv : invN_iv_lit.Mem cinvN := by rw [scalar_iv_lit_eq.2.2.2.2.2.1]; exact mem_invN_iv
  unfold evalVzAz
  rcases hharm with ⟨_, _, _, _, hdB', hddB', _, hdT', hddT'⟩
  cases hE : evalHarmTable true U with | mk hA hdA hddA hB hdB hddB hT hdT hddT =>
  rw [hE] at hdB' hddB' hdT' hddT'; dsimp only at hdB' hddB' hdT' hddT' ⊢
  unfold strandVZ strandAZ
  refine ⟨mem_fmulSign hlam ?_, mem_fmulSign hlam ?_⟩
  · rw [fadd_eq, fadd_eq]
    exact Iv.mem_add (Iv.mem_add (mem_fmulSign hhi hinv) (mem_fmulSign hRs hdB')) (mem_fmulSign hhs hdT')
  · rw [fadd_eq]
    exact Iv.mem_add (mem_fmulSign hRs hddB') (mem_fmulSign hhs hddT')

def checkVzLeafWith (ev : Iv → Iv × Iv) (lo hi : Int) : Bool :=
  let m := (lo + hi) / 2
  let du := imax (m - lo) (hi - m)
  let (vzIv, azIv) := ev ⟨m, m⟩
  let absAz := imax (-azIv.lo) azIv.hi
  let duIv : Iv := ⟨0, du⟩
  let err := fadd (fmul ⟨0, absAz⟩ duIv) (fdivNat (fscale 6 (fsq duIv)) 2)
  ilt 0 (fsub vzIv err).lo

def checkVzLeaf (lo hi : Int) : Bool :=
  checkVzLeafWith evalVzAz lo hi || checkVzLeafWith evalVzAzExact lo hi



def pi2Step32 : Int := (2 * piIv.hi + 31) / 32

def checkVzIn32 : Bool :=
  (List.range 32).all fun k =>
    let u0 : Int := (k : Int) * pi2Step32
    let u1 : Int := ((k + 1 : ℕ) : Int) * pi2Step32
    ilt 0 (fevalStrandFast false 1 ⟨u0, u1⟩).vz.lo

def jBoundOutIv : Iv :=
  fmul lam_iv_lit (fadd
    (fmul Rs_iv_lit (Iv.ofRat (listSumCubeAbs (strandBs true)) D11))
    (fmul hs_iv_lit (Iv.ofRat (listSumCubeAbs (strandTs true)) D11)))

def cCenterIv : Iv := fmul lam_iv_lit R_iv_lit
def cAlphaIv : Iv := fdivPos ⟨SCALE, SCALE⟩ (fmul lam_iv_lit h_iv_lit)

def checkUnwound32 : Bool :=
  (List.range 32).all fun k =>
    let u0 : Int := (k : Int) * pi2Step32
    let u1 : Int := ((k + 1 : ℕ) : Int) * pi2Step32
    let U : Iv := ⟨u0, u1⟩
    let ei := fevalStrandFast false 1 U
    let eo := fevalStrandFast true 1 U
    let csi := fcosSinIv (fmul ei.pz cAlphaIv)
    let cso := fcosSinIv (fmul eo.pz cAlphaIv)
    let csu := fcosSinIv U
    let xi := fsub (fmul ei.px csi.1) (fmul ei.py csi.2)
    let yi := fsub (fneg (fmul ei.px csi.2)) (fmul ei.py csi.1)
    let xo := fsub (fmul eo.px cso.1) (fmul eo.py cso.2)
    let yo := fsub (fneg (fmul eo.px cso.2)) (fmul eo.py cso.1)
    let rin2 := fadd (fsq (fsub xi cCenterIv)) (fsq yi)
    let rout2 := fadd (fsq (fsub xo cCenterIv)) (fsq yo)
    let dotv := fadd (fmul (fneg (fsub xo cCenterIv)) csu.1) (fmul yo csu.2)
    ilt (rin2.hi * 25) SCALE &&
    ilt (5 * SCALE) (rout2.lo * 2) &&
    ilt (rout2.hi * 2) (11 * SCALE) &&
    ilt SCALE dotv.lo &&
    ilt (4 * SCALE) (xo.lo * 5)

@[inline] def forceStrand {α : Type} (s : StrandIv) (k : StrandIv → α) : α :=
  match s with
  | ⟨a, b, c, d, e, f, g, h, i, j⟩ => k ⟨a, b, c, d, e, f, g, h, i, j⟩

private lemma forceStrand_eq {α : Type} (s : StrandIv) (k : StrandIv → α) : forceStrand s k = k s := by
  cases s; rfl

@[inline] def forceIvPair {α : Type} (p : Iv × Iv) (k : Iv → Iv → α) : α :=
  match p with
  | (a, b) => k a b

private lemma forceIvPair_eq {α : Type} (p : Iv × Iv) (k : Iv → Iv → α) : forceIvPair p k = k p.1 p.2 := by
  cases p; rfl

def checkUnwound32Strict : Bool :=
  (List.range 32).all fun k =>
    forceInt ((k : Int) * pi2Step32) fun u0 =>
    forceInt (((k + 1 : ℕ) : Int) * pi2Step32) fun u1 =>
    let U : Iv := ⟨u0, u1⟩
    forceStrand (fevalStrandFast false 1 U) fun ei =>
    forceStrand (fevalStrandFast true 1 U) fun eo =>
    forceIvPair (fcosSinIv U) fun csu1 csu2 =>
    forceIvPair (fcosSinIv (fmul ei.pz cAlphaIv)) fun csi1 csi2 =>
    forceIvPair (fcosSinIv (fmul eo.pz cAlphaIv)) fun cso1 cso2 =>
    forceIv (fsub (fmul ei.px csi1) (fmul ei.py csi2)) fun xi =>
    forceIv (fsub (fneg (fmul ei.px csi2)) (fmul ei.py csi1)) fun yi =>
    forceIv (fsub (fmul eo.px cso1) (fmul eo.py cso2)) fun xo =>
    forceIv (fsub (fneg (fmul eo.px cso2)) (fmul eo.py cso1)) fun yo =>
    forceIv (fsub xo cCenterIv) fun xoc =>
    forceIv (fadd (fsq (fsub xi cCenterIv)) (fsq yi)) fun rin2 =>
    forceIv (fadd (fsq xoc) (fsq yo)) fun rout2 =>
    forceIv (fadd (fmul (fneg xoc) csu1) (fmul yo csu2)) fun dotv =>
      ilt (rin2.hi * 25) SCALE &&
      ilt (5 * SCALE) (rout2.lo * 2) &&
      ilt (rout2.hi * 2) (11 * SCALE) &&
      ilt SCALE dotv.lo &&
      ilt (4 * SCALE) (xo.lo * 5)

private lemma checkUnwound32Strict_eq : checkUnwound32Strict = checkUnwound32 := by
  unfold checkUnwound32Strict checkUnwound32
  refine congrArg (List.all (List.range 32)) (funext fun k => ?_)
  simp only [forceInt_eq, forceStrand_eq, forceIvPair_eq, forceIv_eq]

private lemma vz_page_0_decide : checkChain1D checkVzLeaf 0 37996394175933 vzGridPage0 = true := by decide +kernel
private lemma vz_page_1_decide : checkChain1D checkVzLeaf 37996394175933 75992788351867 vzGridPage1 = true := by decide +kernel
private lemma vz_page_2_decide : checkChain1D checkVzLeaf 75992788351867 117443400180159 vzGridPage2 = true := by decide +kernel
private lemma vz_page_3_decide : checkChain1D checkVzLeaf 117443400180159 155439794356092 vzGridPage3 = true := by decide +kernel
private lemma vz_page_4_decide : checkChain1D checkVzLeaf 155439794356092 193436188532027 vzGridPage4 = true := by decide +kernel
private lemma vz_page_5_decide : checkChain1D checkVzLeaf 193436188532027 234886800360319 vzGridPage5 = true := by decide +kernel
private lemma vz_page_6_decide : checkChain1D checkVzLeaf 234886800360319 272883194536253 vzGridPage6 = true := by decide +kernel
private lemma vz_page_7_decide : checkChain1D checkVzLeaf 272883194536253 884279719003556 vzGridPage7 = true := by decide +kernel

private lemma vz_in_decide : checkVzIn32 = true := by decide +kernel
private lemma jbound_decide : jBoundOutIv.hi < 6 * SCALE := by decide +kernel
private lemma unwound_decide : checkUnwound32 = true := by rw [← checkUnwound32Strict_eq]; decide +kernel
private lemma scalars_pos_decide :
    0 < (fmul lam_iv_lit h_iv_lit).lo ∧ 0 < lam_iv_lit.lo ∧ 0 < Rs_iv_lit.lo ∧ 0 < hs_iv_lit.lo := by
  decide

lemma vz_unwound_decide :
    True ∧
    checkVzIn32 = true ∧
    (jBoundOutIv.hi < 6 * SCALE) ∧
    checkUnwound32 = true ∧
    (0 < (fmul lam_iv_lit h_iv_lit).lo) ∧
    (0 < lam_iv_lit.lo ∧ 0 < Rs_iv_lit.lo ∧ 0 < hs_iv_lit.lo) :=
  ⟨trivial, vz_in_decide, jbound_decide, unwound_decide,
   scalars_pos_decide.1, scalars_pos_decide.2⟩


private lemma abs_strandJZ_out_le (u : ℝ) : |strandJZ true u| ≤ 6 := by
  have hS : 0 < scaleR := scaleR_pos
  have hlam : lam_iv_lit.Mem clam := by rw [scalar_iv_lit_eq.2.1]; exact mem_lam_iv
  have hRs : Rs_iv_lit.Mem cRs := by rw [scalar_iv_lit_eq.2.2.2.2.1]; exact mem_Rs_iv
  have hhs : hs_iv_lit.Mem chs := by rw [scalar_iv_lit_eq.2.2.2.1]; exact mem_hs_iv
  have hlam0 : 0 < clam := (div_pos (by exact_mod_cast vz_unwound_decide.2.2.2.2.2.1) hS).trans_le hlam.1
  have hRs0 : 0 < cRs := (div_pos (by exact_mod_cast vz_unwound_decide.2.2.2.2.2.2.1) hS).trans_le hRs.1
  have hhs0 : 0 < chs := (div_pos (by exact_mod_cast vz_unwound_decide.2.2.2.2.2.2.2) hS).trans_le hhs.1
  have hjm : jBoundOutIv.Mem (clam * (cRs * ((listSumCubeAbs (strandBs true) : ℝ) / (D11 : ℝ)) +
      chs * ((listSumCubeAbs (strandTs true) : ℝ) / (D11 : ℝ)))) := by
    unfold jBoundOutIv; rw [fmul_eq, fadd_eq, fmul_eq, fmul_eq]
    exact Iv.mem_mul hlam (Iv.mem_add
      (Iv.mem_mul hRs (Iv.mem_ofRat _ (by decide)))
      (Iv.mem_mul hhs (Iv.mem_ofRat _ (by decide))))
  have h5 : (jBoundOutIv.hi : ℝ) / scaleR < 6 := by
    rw [div_lt_iff₀ hS]; unfold scaleR; exact_mod_cast vz_unwound_decide.2.2.1
  have htri : |strandJZ true u| ≤
      clam * (cRs * |fourierSinDeriv3 (strandBs true) u| +
        chs * |fourierSinDeriv3 (strandTs true) u|) := by
    unfold strandJZ
    rw [abs_mul, abs_of_pos hlam0]
    have hadd := abs_add_le (cRs * fourierSinDeriv3 (strandBs true) u)
      (chs * fourierSinDeriv3 (strandTs true) u)
    rw [abs_mul, abs_mul, abs_of_pos hRs0, abs_of_pos hhs0] at hadd
    exact mul_le_mul_of_nonneg_left hadd hlam0.le
  have hB := abs_fourierSinDeriv3_le (strandBs true) u
  have hT := abs_fourierSinDeriv3_le (strandTs true) u
  have hstep : clam * (cRs * |fourierSinDeriv3 (strandBs true) u| +
      chs * |fourierSinDeriv3 (strandTs true) u|) ≤
      clam * (cRs * ((listSumCubeAbs (strandBs true) : ℝ) / (D11 : ℝ)) +
        chs * ((listSumCubeAbs (strandTs true) : ℝ) / (D11 : ℝ))) :=
    mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hB hRs0.le) (mul_le_mul_of_nonneg_left hT hhs0.le)) hlam0.le
  linarith [hjm.2]

private lemma strandVZ_out_pos_of_leaf_with {ev : Iv → Iv × Iv}
    (hev_m : ∀ {x : ℝ} {U : Iv}, U.Mem x → (ev U).1.Mem (strandVZ true x) ∧ (ev U).2.Mem (strandAZ true x))
    {lo hi : Int} {u : ℝ}
    (hchk : checkVzLeafWith ev lo hi = true) (hu : (⟨lo, hi⟩ : Iv).Mem u) :
    0 < strandVZ true u := by
  unfold checkVzLeafWith at hchk
  dsimp only at hchk
  rw [ilt_eq_true_iff] at hchk
  have hS : 0 < scaleR := scaleR_pos
  have hord : lo ≤ hi := by
    exact Int.cast_le.mp ((div_le_div_iff_of_pos_right hS).mp (hu.1.trans hu.2))
  set m : Int := (lo + hi) / 2
  set du : Int := imax (m - lo) (hi - m)
  have hdu_eq : du = max (m - lo) (hi - m) := imax_eq _ _
  have hm_mem : (⟨m, m⟩ : Iv).Mem ((m : ℝ) / scaleR) := ⟨le_rfl, le_rfl⟩
  have hev := hev_m hm_mem
  have habs_du : |u - (m : ℝ) / scaleR| ≤ (du : ℝ) / scaleR := by
    have h1 : m - lo ≤ du := by rw [hdu_eq]; exact le_max_left _ _
    have h2 : hi - m ≤ du := by rw [hdu_eq]; exact le_max_right _ _
    rw [abs_le]
    have hlo : ((lo : ℝ) - (m : ℝ)) / scaleR ≤ u - (m : ℝ) / scaleR := by
      rw [sub_div]; linarith [hu.1]
    have hhi : u - (m : ℝ) / scaleR ≤ ((hi : ℝ) - (m : ℝ)) / scaleR := by
      rw [sub_div]; linarith [hu.2]
    have h1R : -((du : ℝ) / scaleR) ≤ ((lo : ℝ) - (m : ℝ)) / scaleR := by
      rw [← neg_div, div_le_div_iff_of_pos_right hS]
      have : (m : ℝ) - (lo : ℝ) ≤ (du : ℝ) := by exact_mod_cast h1
      linarith
    have h2R : ((hi : ℝ) - (m : ℝ)) / scaleR ≤ (du : ℝ) / scaleR := by
      rw [div_le_div_iff_of_pos_right hS]; exact_mod_cast h2
    exact ⟨h1R.trans hlo, hhi.trans h2R⟩
  have hdu_mem : (⟨0, du⟩ : Iv).Mem |u - (m : ℝ) / scaleR| :=
    ⟨by simp, habs_du⟩
  have haz_mem : (⟨0, imax (-(ev ⟨m, m⟩).2.lo) (ev ⟨m, m⟩).2.hi⟩ : Iv).Mem
      |strandAZ true ((m : ℝ) / scaleR)| := by
    refine ⟨by simp, ?_⟩
    dsimp only
    rw [imax_eq, abs_le]
    have h1 : -((ev ⟨m, m⟩).2.lo : ℝ) ≤ ((max (-(ev ⟨m, m⟩).2.lo) (ev ⟨m, m⟩).2.hi : Int) : ℝ) := by
      exact_mod_cast le_max_left (-(ev ⟨m, m⟩).2.lo) (ev ⟨m, m⟩).2.hi
    have h2 : ((ev ⟨m, m⟩).2.hi : ℝ) ≤ ((max (-(ev ⟨m, m⟩).2.lo) (ev ⟨m, m⟩).2.hi : Int) : ℝ) := by
      exact_mod_cast le_max_right (-(ev ⟨m, m⟩).2.lo) (ev ⟨m, m⟩).2.hi
    constructor
    · have : -(((max (-(ev ⟨m, m⟩).2.lo) (ev ⟨m, m⟩).2.hi : Int) : ℝ) / scaleR) ≤
          ((ev ⟨m, m⟩).2.lo : ℝ) / scaleR := by
        rw [← neg_div, div_le_div_iff_of_pos_right hS]; linarith
      exact this.trans hev.2.1
    · exact hev.2.2.trans ((div_le_div_iff_of_pos_right hS).mpr h2)
  have herr_mem : (fadd (fmul ⟨0, imax (-(ev ⟨m, m⟩).2.lo) (ev ⟨m, m⟩).2.hi⟩ ⟨0, du⟩)
      (fdivNat (fscale 6 (fsq ⟨0, du⟩)) 2)).Mem
      (|strandAZ true ((m : ℝ) / scaleR)| * |u - (m : ℝ) / scaleR| +
        (6 / 2 : ℝ) * (u - (m : ℝ) / scaleR) ^ 2) := by
    rw [fadd_eq, fmul_eq, fdivNat_eq, fscale_eq, fsq_eq]
    have hsq : ((⟨0, du⟩ : Iv).sq).Mem ((u - (m : ℝ) / scaleR) ^ 2) := by
      simpa [sq, sq_abs] using Iv.mem_sq hdu_mem
    have hq := Iv.mem_divNat (Iv.mem_scaleInt 6 hsq) (by decide : 0 < 2)
    convert Iv.mem_add (Iv.mem_mul haz_mem hdu_mem) hq using 1; push_cast; ring
  have hsub_mem : (fsub (ev ⟨m, m⟩).1
      (fadd (fmul ⟨0, imax (-(ev ⟨m, m⟩).2.lo) (ev ⟨m, m⟩).2.hi⟩ ⟨0, du⟩)
        (fdivNat (fscale 6 (fsq ⟨0, du⟩)) 2))).Mem
      (strandVZ true ((m : ℝ) / scaleR) -
        (|strandAZ true ((m : ℝ) / scaleR)| * |u - (m : ℝ) / scaleR| +
          (6 / 2 : ℝ) * (u - (m : ℝ) / scaleR) ^ 2)) := by
    rw [fsub_eq]; exact Iv.mem_sub hev.1 herr_mem
  have hpos_lb : 0 < strandVZ true ((m : ℝ) / scaleR) -
      (|strandAZ true ((m : ℝ) / scaleR)| * |u - (m : ℝ) / scaleR| +
        (6 / 2 : ℝ) * (u - (m : ℝ) / scaleR) ^ 2) :=
    (div_pos (by exact_mod_cast hchk) hS).trans_le hsub_mem.1
  have htay := taylor2_point_lb (hasDerivAt_strandVZ true) (hasDerivAt_strandAZ true)
    (continuous_strandJZ true) abs_strandJZ_out_le ((m : ℝ) / scaleR) u
  linarith


private lemma strandVZ_out_pos_of_leaf {lo hi : Int} {u : ℝ}
    (hchk : checkVzLeaf lo hi = true) (hu : (⟨lo, hi⟩ : Iv).Mem u) :
    0 < strandVZ true u := by
  unfold checkVzLeaf at hchk
  simp only [Bool.or_eq_true] at hchk
  rcases hchk with h1 | h2
  · exact strandVZ_out_pos_of_leaf_with mem_evalVzAz h1 hu
  · exact strandVZ_out_pos_of_leaf_with mem_evalVzAzExact h2 hu

private lemma strandVZ_out_pos_of_chain {lo hi : Int} {segs : List (Int × Int)}
    (hchk : checkChain1D checkVzLeaf lo hi segs = true) :
    ∀ u : ℝ, (⟨lo, hi⟩ : Iv).Mem u → 0 < strandVZ true u := fun _ hu => by
  obtain ⟨a, b, hP, hab⟩ := chain1D_sound segs lo hi hchk hu.1 hu.2
  exact strandVZ_out_pos_of_leaf hP hab

private lemma vz_page_0_pos : ∀ u : ℝ, (⟨0, 37996394175933⟩ : Iv).Mem u → 0 < strandVZ true u :=
  strandVZ_out_pos_of_chain vz_page_0_decide
private lemma vz_page_1_pos : ∀ u : ℝ, (⟨37996394175933, 75992788351867⟩ : Iv).Mem u → 0 < strandVZ true u :=
  strandVZ_out_pos_of_chain vz_page_1_decide
private lemma vz_page_2_pos : ∀ u : ℝ, (⟨75992788351867, 117443400180159⟩ : Iv).Mem u → 0 < strandVZ true u :=
  strandVZ_out_pos_of_chain vz_page_2_decide
private lemma vz_page_3_pos : ∀ u : ℝ, (⟨117443400180159, 155439794356092⟩ : Iv).Mem u → 0 < strandVZ true u :=
  strandVZ_out_pos_of_chain vz_page_3_decide
private lemma vz_page_4_pos : ∀ u : ℝ, (⟨155439794356092, 193436188532027⟩ : Iv).Mem u → 0 < strandVZ true u :=
  strandVZ_out_pos_of_chain vz_page_4_decide
private lemma vz_page_5_pos : ∀ u : ℝ, (⟨193436188532027, 234886800360319⟩ : Iv).Mem u → 0 < strandVZ true u :=
  strandVZ_out_pos_of_chain vz_page_5_decide
private lemma vz_page_6_pos : ∀ u : ℝ, (⟨234886800360319, 272883194536253⟩ : Iv).Mem u → 0 < strandVZ true u :=
  strandVZ_out_pos_of_chain vz_page_6_decide
private lemma vz_page_7_pos : ∀ u : ℝ, (⟨272883194536253, 884279719003556⟩ : Iv).Mem u → 0 < strandVZ true u :=
  strandVZ_out_pos_of_chain vz_page_7_decide
private lemma vz_join_1 : ∀ u : ℝ, (⟨0, 75992788351867⟩ : Iv).Mem u → 0 < strandVZ true u :=
  cover1D_join vz_page_0_pos vz_page_1_pos
private lemma vz_join_2 : ∀ u : ℝ, (⟨0, 117443400180159⟩ : Iv).Mem u → 0 < strandVZ true u :=
  cover1D_join vz_join_1 vz_page_2_pos
private lemma vz_join_3 : ∀ u : ℝ, (⟨0, 155439794356092⟩ : Iv).Mem u → 0 < strandVZ true u :=
  cover1D_join vz_join_2 vz_page_3_pos
private lemma vz_join_4 : ∀ u : ℝ, (⟨0, 193436188532027⟩ : Iv).Mem u → 0 < strandVZ true u :=
  cover1D_join vz_join_3 vz_page_4_pos
private lemma vz_join_5 : ∀ u : ℝ, (⟨0, 234886800360319⟩ : Iv).Mem u → 0 < strandVZ true u :=
  cover1D_join vz_join_4 vz_page_5_pos
private lemma vz_join_6 : ∀ u : ℝ, (⟨0, 272883194536253⟩ : Iv).Mem u → 0 < strandVZ true u :=
  cover1D_join vz_join_5 vz_page_6_pos
private lemma vz_join_7 : ∀ u : ℝ, (⟨0, 884279719003556⟩ : Iv).Mem u → 0 < strandVZ true u :=
  cover1D_join vz_join_6 vz_page_7_pos
private lemma strandVZ_out_half_pos {u : ℝ} (hu : (⟨0, piIv.hi⟩ : Iv).Mem u) :
    0 < strandVZ true u := vz_join_7 u hu

private lemma exists_shift_Icc_two_pi (u : ℝ) :
    ∃ k : Int, ∃ v : ℝ, u = v + (k : ℝ) * (2 * Real.pi) ∧ 0 ≤ v ∧ v ≤ 2 * Real.pi := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  set k : Int := Int.floor (u / (2 * Real.pi))
  refine ⟨k, u - (k : ℝ) * (2 * Real.pi), by ring, ?_, ?_⟩
  · have hle : (k : ℝ) ≤ u / (2 * Real.pi) := Int.floor_le _
    have := (le_div_iff₀ h2pi).mp hle; linarith
  · have hlt : u / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have := (div_lt_iff₀ h2pi).mp hlt; linarith

private lemma mem_box32 {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 2 * Real.pi) :
    ∃ k : ℕ, k < 32 ∧ (⟨(k : Int) * pi2Step32, ((k + 1 : ℕ) : Int) * pi2Step32⟩ : Iv).Mem v := by
  have hS : 0 < scaleR := scaleR_pos
  have hstep_pos : (0 : ℝ) < (pi2Step32 : ℝ) / scaleR :=
    div_pos (by unfold pi2Step32 piIv; norm_num) hS
  have hcov : 2 * Real.pi ≤ (32 : ℝ) * ((pi2Step32 : ℝ) / scaleR) := by
    have h1 : 2 * piIv.hi ≤ 32 * pi2Step32 := by unfold pi2Step32 piIv; decide
    have h2 : (2 : ℝ) * ((piIv.hi : ℝ) / scaleR) ≤ (32 : ℝ) * ((pi2Step32 : ℝ) / scaleR) := by
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hS]
      exact_mod_cast h1
    linarith [mem_piIv.2]
  by_cases htop : v = (32 : ℝ) * ((pi2Step32 : ℝ) / scaleR)
  · refine ⟨31, by omega, ?_⟩
    unfold Iv.Mem; dsimp only; push_cast
    rw [mul_div_assoc, mul_div_assoc, htop]; constructor <;> nlinarith
  · have hv_lt : v < (32 : ℝ) * ((pi2Step32 : ℝ) / scaleR) :=
      lt_of_le_of_ne (hv1.trans hcov) htop
    set k : ℕ := Nat.floor (v / ((pi2Step32 : ℝ) / scaleR))
    have hk_lt : k < 32 := by
      rw [Nat.floor_lt (div_nonneg hv0 hstep_pos.le)]
      exact (div_lt_iff₀ hstep_pos).mpr (by linarith)
    refine ⟨k, hk_lt, ?_⟩
    have hlo := (le_div_iff₀ hstep_pos).mp (Nat.floor_le (div_nonneg hv0 hstep_pos.le))
    have hhi := (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one (v / ((pi2Step32 : ℝ) / scaleR)))
    unfold Iv.Mem; dsimp only; push_cast
    rw [mul_div_assoc, mul_div_assoc]
    exact ⟨hlo, hhi.le⟩

lemma strandVZ_pos (o : Bool) (u : ℝ) : 0 < strandVZ o u := by
  rcases exists_shift_Icc_two_pi u with ⟨k, v, rfl, hv0, hv1⟩
  have hper : strandVZ o (v + (k : ℝ) * (2 * Real.pi)) = strandVZ o v := by
    unfold strandVZ; rw [fourierSinDeriv_add_int_two_pi, fourierSinDeriv_add_int_two_pi]
  rw [hper]
  cases o
  · rcases mem_box32 hv0 hv1 with ⟨j, hj, hmem⟩
    have hall := List.all_eq_true.mp vz_unwound_decide.2.1 j (List.mem_range.mpr hj)
    dsimp only at hall; rw [ilt_eq_true_iff] at hall
    exact (div_pos (by exact_mod_cast hall) scaleR_pos).trans_le (mem_fevalStrandFast false 1 hmem).2.2.2.2.2.1.1
  · have hsym : strandVZ true (2 * Real.pi - v) = strandVZ true v := by
      have hf : ∀ bs : List Int, fourierSinDeriv bs (2 * Real.pi - v) = fourierSinDeriv bs v := by
        intro bs; unfold fourierSinDeriv
        apply Finset.sum_congr rfl; intro j _
        congr 1
        have harg : ((j + 1 : ℕ) : ℝ) * (2 * Real.pi - v) =
            (-(((j + 1 : ℕ) : ℝ) * v)) + (((j + 1 : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
      unfold strandVZ; rw [hf, hf]
    by_cases hle : v ≤ Real.pi
    · have hv_mem : (⟨0, piIv.hi⟩ : Iv).Mem v := ⟨by simp [hv0], hle.trans mem_piIv.2⟩
      exact strandVZ_out_half_pos hv_mem
    · rw [← hsym]
      have hv_mem : (⟨0, piIv.hi⟩ : Iv).Mem (2 * Real.pi - v) :=
        ⟨by simp; linarith, (by linarith : 2 * Real.pi - v ≤ Real.pi).trans mem_piIv.2⟩
      exact strandVZ_out_half_pos hv_mem

lemma strictMono_strandZ (o : Bool) : StrictMono (strandZ o) :=
  strictMono_of_deriv_pos fun u => by
    rw [(hasDerivAt_strandZ o u).deriv]; exact strandVZ_pos o u


noncomputable def cCenter : ℝ := clam * cR
noncomputable def cAlpha : ℝ := 1 / (clam * ch)

noncomputable def unwoundX (o : Bool) (u : ℝ) : ℝ :=
  strandX o 1 u * Real.cos (strandZ o u * cAlpha) -
  strandY o 1 u * Real.sin (strandZ o u * cAlpha)

noncomputable def unwoundY (o : Bool) (u : ℝ) : ℝ :=
  -strandX o 1 u * Real.sin (strandZ o u * cAlpha) -
  strandY o 1 u * Real.cos (strandZ o u * cAlpha)

private lemma unwound_shift (o : Bool) (u : ℝ) (k : Int) :
    unwoundX o (u + (k : ℝ) * (2 * Real.pi)) = unwoundX o u ∧
    unwoundY o (u + (k : ℝ) * (2 * Real.pi)) = unwoundY o u := by
  have hS : 0 < scaleR := scaleR_pos
  have hlamh : clam * ch ≠ 0 := by
    have hm : (fmul lam_iv_lit h_iv_lit).Mem (clam * ch) := by
      rw [fmul_eq]
      exact Iv.mem_mul (by rw [scalar_iv_lit_eq.2.1]; exact mem_lam_iv)
        (by rw [scalar_iv_lit_eq.2.2.1]; exact mem_h_iv)
    exact ((div_pos (by exact_mod_cast vz_unwound_decide.2.2.2.2.1) hS).trans_le hm.1).ne'
  set δ : ℝ := (k : ℝ) * (2 * Real.pi) * cinvN
  have hR : strandRad o (u + (k : ℝ) * (2 * Real.pi)) = strandRad o u := strandRad_add_int_two_pi o u k
  have hT : strandTan o (u + (k : ℝ) * (2 * Real.pi)) = strandTan o u := by
    unfold strandTan; rw [fourierSin_add_int_two_pi, fourierSin_add_int_two_pi]
  have hxy : strandX o 1 (u + (k : ℝ) * (2 * Real.pi)) =
      strandX o 1 u * Real.cos δ + strandY o 1 u * Real.sin δ ∧
      strandY o 1 (u + (k : ℝ) * (2 * Real.pi)) =
      -strandX o 1 u * Real.sin δ + strandY o 1 u * Real.cos δ := by
    unfold strandX strandY; dsimp only
    rw [hR, hT, show (u + (k : ℝ) * (2 * Real.pi)) * cinvN = u * cinvN + δ by dsimp only [δ]; ring,
      Real.cos_add, Real.sin_add]
    push_cast; constructor <;> ring
  have hz : strandZ o (u + (k : ℝ) * (2 * Real.pi)) * cAlpha = strandZ o u * cAlpha + δ := by
    have hz1 : strandZ o (u + (k : ℝ) * (2 * Real.pi)) = strandZ o u + clam * ch * δ := by
      unfold strandZ; rw [fourierSin_add_int_two_pi, fourierSin_add_int_two_pi]
      dsimp only [δ]; ring
    rw [hz1, cAlpha, add_mul, show clam * ch * δ * (1 / (clam * ch)) = (clam * ch) * (1 / (clam * ch)) * δ by ring,
      mul_one_div_cancel hlamh, one_mul]
  unfold unwoundX unwoundY
  rw [hxy.1, hxy.2, hz, Real.cos_add, Real.sin_add]
  have hcs := Real.cos_sq_add_sin_sq δ
  constructor
  · linear_combination (strandX o 1 u * Real.cos (strandZ o u * cAlpha) -
      strandY o 1 u * Real.sin (strandZ o u * cAlpha)) * hcs
  · linear_combination (-strandX o 1 u * Real.sin (strandZ o u * cAlpha) -
      strandY o 1 u * Real.cos (strandZ o u * cAlpha)) * hcs

lemma unwound_bounds (u : ℝ) :
    (unwoundX false u - cCenter) ^ 2 + unwoundY false u ^ 2 < (1 : ℝ) / 25 ∧
    (5 : ℝ) / 2 < (unwoundX true u - cCenter) ^ 2 + unwoundY true u ^ 2 ∧
    (unwoundX true u - cCenter) ^ 2 + unwoundY true u ^ 2 < (11 : ℝ) / 2 ∧
    1 < -(unwoundX true u - cCenter) * Real.cos u + unwoundY true u * Real.sin u ∧
    (4 : ℝ) / 5 < unwoundX true u := by
  rcases exists_shift_Icc_two_pi u with ⟨k, v, rfl, hv0, hv1⟩
  have hpi := unwound_shift false v k
  have hpo := unwound_shift true v k
  rw [hpi.1, hpi.2, hpo.1, hpo.2, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  rcases mem_box32 hv0 hv1 with ⟨j, hj, hmem⟩
  set U : Iv := ⟨(j : Int) * pi2Step32, ((j + 1 : ℕ) : Int) * pi2Step32⟩
  have hall := List.all_eq_true.mp vz_unwound_decide.2.2.2.1 j (List.mem_range.mpr hj)
  dsimp only at hall
  simp only [Bool.and_eq_true, ilt_eq_true_iff] at hall
  rcases hall with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  have hS : 0 < scaleR := scaleR_pos
  have hc0 : cCenterIv.Mem cCenter := by
    unfold cCenterIv cCenter; rw [fmul_eq]
    exact Iv.mem_mul (by rw [scalar_iv_lit_eq.2.1]; exact mem_lam_iv)
      (by rw [scalar_iv_lit_eq.1]; exact mem_R_iv)
  have halp : cAlphaIv.Mem cAlpha := by
    unfold cAlphaIv cAlpha; rw [fdivPos_eq]
    have h1m : (⟨SCALE, SCALE⟩ : Iv).Mem 1 := by
      unfold Iv.Mem scaleR; constructor <;> rw [div_self (by unfold SCALE; positivity)]
    have h2m : (fmul lam_iv_lit h_iv_lit).Mem (clam * ch) := by
      rw [fmul_eq]
      exact Iv.mem_mul (by rw [scalar_iv_lit_eq.2.1]; exact mem_lam_iv)
        (by rw [scalar_iv_lit_eq.2.2.1]; exact mem_h_iv)
    exact Iv.mem_divPos h1m h2m vz_unwound_decide.2.2.2.2.1
  have hei := mem_fevalStrandFast false 1 hmem
  have heo := mem_fevalStrandFast true 1 hmem
  set ei := fevalStrandFast false 1 U
  set eo := fevalStrandFast true 1 U
  have hcsi_raw : (fcosSinIv (fmul ei.pz cAlphaIv)).1.Mem (Real.cos (strandZ false v * cAlpha)) ∧
      (fcosSinIv (fmul ei.pz cAlphaIv)).2.Mem (Real.sin (strandZ false v * cAlpha)) := by
    rw [fcosSinIv_eq]; exact mem_cosSinIv (by rw [fmul_eq]; exact Iv.mem_mul hei.2.2.1 halp)
  have hcso_raw : (fcosSinIv (fmul eo.pz cAlphaIv)).1.Mem (Real.cos (strandZ true v * cAlpha)) ∧
      (fcosSinIv (fmul eo.pz cAlphaIv)).2.Mem (Real.sin (strandZ true v * cAlpha)) := by
    rw [fcosSinIv_eq]; exact mem_cosSinIv (by rw [fmul_eq]; exact Iv.mem_mul heo.2.2.1 halp)
  have hcsu_raw : (fcosSinIv U).1.Mem (Real.cos v) ∧ (fcosSinIv U).2.Mem (Real.sin v) := by
    rw [fcosSinIv_eq]; exact mem_cosSinIv hmem
  set ci := (fcosSinIv (fmul ei.pz cAlphaIv)).1
  set si := (fcosSinIv (fmul ei.pz cAlphaIv)).2
  set co := (fcosSinIv (fmul eo.pz cAlphaIv)).1
  set so := (fcosSinIv (fmul eo.pz cAlphaIv)).2
  set cu := (fcosSinIv U).1
  set su := (fcosSinIv U).2
  set xi := fsub (fmul ei.px ci) (fmul ei.py si)
  set yi := fsub (fneg (fmul ei.px si)) (fmul ei.py ci)
  set xo := fsub (fmul eo.px co) (fmul eo.py so)
  set yo := fsub (fneg (fmul eo.px so)) (fmul eo.py co)
  set rin2 := fadd (fsq (fsub xi cCenterIv)) (fsq yi)
  set rout2 := fadd (fsq (fsub xo cCenterIv)) (fsq yo)
  set dotv := fadd (fmul (fneg (fsub xo cCenterIv)) cu) (fmul yo su)
  have hxi : xi.Mem (unwoundX false v) := by
    dsimp only [xi]; rw [fsub_eq, fmul_eq, fmul_eq]
    exact Iv.mem_sub (Iv.mem_mul hei.1 hcsi_raw.1) (Iv.mem_mul hei.2.1 hcsi_raw.2)
  have hyi : yi.Mem (unwoundY false v) := by
    dsimp only [yi]; rw [fsub_eq, fneg_eq, fmul_eq, fmul_eq]
    simpa [unwoundY, neg_mul] using Iv.mem_sub (Iv.mem_neg (Iv.mem_mul hei.1 hcsi_raw.2)) (Iv.mem_mul hei.2.1 hcsi_raw.1)
  have hxo : xo.Mem (unwoundX true v) := by
    dsimp only [xo]; rw [fsub_eq, fmul_eq, fmul_eq]
    exact Iv.mem_sub (Iv.mem_mul heo.1 hcso_raw.1) (Iv.mem_mul heo.2.1 hcso_raw.2)
  have hyo : yo.Mem (unwoundY true v) := by
    dsimp only [yo]; rw [fsub_eq, fneg_eq, fmul_eq, fmul_eq]
    simpa [unwoundY, neg_mul] using Iv.mem_sub (Iv.mem_neg (Iv.mem_mul heo.1 hcso_raw.2)) (Iv.mem_mul heo.2.1 hcso_raw.1)
  have hrin2 : rin2.Mem ((unwoundX false v - cCenter) ^ 2 + unwoundY false v ^ 2) := by
    dsimp only [rin2]; rw [fadd_eq, fsq_eq, fsq_eq, fsub_eq]
    simpa only [sq] using Iv.mem_add (Iv.mem_sq (Iv.mem_sub hxi hc0)) (Iv.mem_sq hyi)
  have hrout2 : rout2.Mem ((unwoundX true v - cCenter) ^ 2 + unwoundY true v ^ 2) := by
    dsimp only [rout2]; rw [fadd_eq, fsq_eq, fsq_eq, fsub_eq]
    simpa only [sq] using Iv.mem_add (Iv.mem_sq (Iv.mem_sub hxo hc0)) (Iv.mem_sq hyo)
  have hdot : dotv.Mem (-(unwoundX true v - cCenter) * Real.cos v + unwoundY true v * Real.sin v) := by
    dsimp only [dotv]; rw [fadd_eq, fmul_eq, fneg_eq, fsub_eq, fmul_eq]
    exact Iv.mem_add (Iv.mem_mul (Iv.mem_neg (Iv.mem_sub hxo hc0)) hcsu_raw.1) (Iv.mem_mul hyo hcsu_raw.2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1r : (rin2.hi : ℝ) * 25 < scaleR := by unfold scaleR; exact_mod_cast h1
    exact hrin2.2.trans_lt (by rw [div_lt_div_iff₀ hS (by norm_num)]; linarith)
  · have h2r : (5 : ℝ) * scaleR < (rout2.lo : ℝ) * 2 := by unfold scaleR; exact_mod_cast h2
    exact (by rw [div_lt_div_iff₀ (by norm_num) hS]; linarith : (5 : ℝ) / 2 < (rout2.lo : ℝ) / scaleR).trans_le hrout2.1
  · have h3r : (rout2.hi : ℝ) * 2 < 11 * scaleR := by unfold scaleR; exact_mod_cast h3
    exact hrout2.2.trans_lt (by rw [div_lt_div_iff₀ hS (by norm_num)]; linarith)
  · have h4r : scaleR < (dotv.lo : ℝ) := by unfold scaleR; exact_mod_cast h4
    exact ((one_lt_div hS).mpr h4r).trans_le hdot.1
  · have h5r : (4 : ℝ) * scaleR < (xo.lo : ℝ) * 5 := by unfold scaleR; exact_mod_cast h5
    exact (by rw [div_lt_div_iff₀ (by norm_num) hS]; linarith : (4 : ℝ) / 5 < (xo.lo : ℝ) / scaleR).trans_le hxo.1

end TightKnotC22b
