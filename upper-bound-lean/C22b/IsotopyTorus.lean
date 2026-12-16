module

public import C22b.IsotopyCircMap
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import C22b.OctantTrig


@[expose] public section

open Real

namespace TightKnotC22b

private lemma equivariant_int {φ : ℝ → ℝ} (hper : ∀ θ, φ (θ + 2 * Real.pi) = φ θ + 2 * Real.pi)
    (k : ℤ) (a : ℝ) : φ (a + (k : ℝ) * (2 * Real.pi)) = φ a + (k : ℝ) * (2 * Real.pi) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show a + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) = (a + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring,
      hper, ih]; push_cast; ring
  | pred n ih =>
    have h := hper (a + (((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)))
    rw [show a + (((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi = a + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      ih] at h; push_cast at h ⊢; linarith

noncomputable def polarWarp (φ : ℝ → ℝ) (q : R3) : R3 :=
  let r := Real.sqrt (q 0 ^ 2 + q 1 ^ 2)
  if r = 0 then q
  else let θ := Complex.arg ⟨q 0, q 1⟩; mkPt (r * Real.cos (φ θ)) (r * Real.sin (φ θ)) (q 2)

private lemma polar_decomp {q : R3} (hr0 : Real.sqrt (q 0 ^ 2 + q 1 ^ 2) ≠ 0) :
    let r := Real.sqrt (q 0 ^ 2 + q 1 ^ 2); let θ := Complex.arg ⟨q 0, q 1⟩
    0 < r ∧ q = mkPt (r * Real.cos θ) (r * Real.sin θ) (q 2) := by
  have hrp : 0 < Real.sqrt (q 0 ^ 2 + q 1 ^ 2) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
  have hzn : ‖(⟨q 0, q 1⟩ : ℂ)‖ = Real.sqrt (q 0 ^ 2 + q 1 ^ 2) := Complex.norm_eq_sqrt_sq_add_sq _
  have hne : (⟨q 0, q 1⟩ : ℂ) ≠ 0 := fun h => hr0 (by rw [← hzn, h, norm_zero])
  refine ⟨hrp, ?_⟩
  ext i; fin_cases i
  · change q 0 = Real.sqrt (q 0 ^ 2 + q 1 ^ 2) * Real.cos (Complex.arg ⟨q 0, q 1⟩)
    rw [Complex.cos_arg hne, hzn]; exact (mul_div_cancel₀ _ hrp.ne').symm
  · change q 1 = Real.sqrt (q 0 ^ 2 + q 1 ^ 2) * Real.sin (Complex.arg ⟨q 0, q 1⟩)
    rw [Complex.sin_arg, hzn]; exact (mul_div_cancel₀ _ hrp.ne').symm
  · rfl

lemma polarWarp_polar {φ : ℝ → ℝ} (hper : ∀ θ, φ (θ + 2 * Real.pi) = φ θ + 2 * Real.pi)
    {r θ z : ℝ} (hr : 0 < r) :
    polarWarp φ (mkPt (r * Real.cos θ) (r * Real.sin θ) z) = mkPt (r * Real.cos (φ θ)) (r * Real.sin (φ θ)) z := by
  have hrad : Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r := by
    rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) by ring,
      Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hr.le]
  have hcmplx : (⟨r * Real.cos θ, r * Real.sin θ⟩ : ℂ) = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have harg : ∃ k : ℤ, Complex.arg (⟨r * Real.cos θ, r * Real.sin θ⟩ : ℂ) = θ + (k : ℝ) * (2 * Real.pi) := by
    rw [hcmplx, Complex.arg_real_mul _ hr]
    have h2 : Complex.exp ((Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      simpa [Complex.norm_exp_ofReal_mul_I θ] using Complex.norm_mul_exp_arg_mul_I (Complex.exp ((θ : ℂ) * Complex.I))
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h2
    have hIm := congrArg Complex.im hk; simp [Complex.mul_im, Complex.mul_re] at hIm
    exact ⟨k, by linarith⟩
  obtain ⟨k, hk⟩ := harg
  unfold polarWarp; dsimp only
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hrad,
    hr.ne', ↓reduceIte, hk, equivariant_int hper k θ, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma continuous_polarWarp_family {α : Type*} [TopologicalSpace α]
    {Φ : α → ℝ → ℝ} (hΦc : Continuous (Function.uncurry Φ))
    (hper : ∀ a θ, Φ a (θ + 2 * Real.pi) = Φ a θ + 2 * Real.pi) :
    Continuous (fun p : α × R3 => polarWarp (Φ p.1) p.2) := by
  refine continuous_iff_continuousAt.mpr fun ⟨a₀, q₀⟩ => ?_
  by_cases hr0 : q₀ 0 = 0 ∧ q₀ 1 = 0
  · rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    have h0 : polarWarp (Φ a₀) q₀ = q₀ := by simp [polarWarp, hr0.1, hr0.2]
    have h1 := (isOpen_lt ((continuous_proj3 0).comp continuous_snd).abs continuous_const).mem_nhds
      (x := (a₀, q₀)) (show |q₀ 0| < ε / 4 by rw [hr0.1, abs_zero]; linarith)
    have h2 := (isOpen_lt ((continuous_proj3 1).comp continuous_snd).abs continuous_const).mem_nhds
      (x := (a₀, q₀)) (show |q₀ 1| < ε / 4 by rw [hr0.2, abs_zero]; linarith)
    have h3 := (isOpen_lt (((continuous_proj3 2).comp continuous_snd).sub continuous_const).abs continuous_const).mem_nhds
      (x := (a₀, q₀)) (show |q₀ 2 - q₀ 2| < ε / 4 by rw [sub_self, abs_zero]; linarith)
    filter_upwards [h1, h2, h3] with ⟨a, q⟩ hx hy hz
    dsimp only [Set.mem_ofPred_eq, Function.comp_def] at hx hy hz ⊢; rw [dist_eq_norm, h0]
    have hr_le : Real.sqrt (q 0 ^ 2 + q 1 ^ 2) ≤ |q 0| + |q 1| :=
      (Real.sqrt_le_sqrt (by rw [add_sq, sq_abs, sq_abs]; nlinarith [abs_nonneg (q 0), abs_nonneg (q 1)])).trans_eq
        (Real.sqrt_sq (by positivity))
    have hw : ∀ i : Fin 3, |polarWarp (Φ a) q i - q₀ i| < ε / 2 := fun i => by
      unfold polarWarp; dsimp only; split_ifs
      · fin_cases i
        · change |q 0 - q₀ 0| < ε / 2; rw [hr0.1, sub_zero]; linarith
        · change |q 1 - q₀ 1| < ε / 2; rw [hr0.2, sub_zero]; linarith
        · exact lt_trans hz (by linarith)
      · fin_cases i
        · change |Real.sqrt (q 0 ^ 2 + q 1 ^ 2) * Real.cos (Φ a (Complex.arg ⟨q 0, q 1⟩)) - q₀ 0| < ε / 2
          rw [hr0.1, sub_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          linarith [mul_le_of_le_one_right (Real.sqrt_nonneg (q 0 ^ 2 + q 1 ^ 2)) (Real.abs_cos_le_one (Φ a (Complex.arg ⟨q 0, q 1⟩)))]
        · change |Real.sqrt (q 0 ^ 2 + q 1 ^ 2) * Real.sin (Φ a (Complex.arg ⟨q 0, q 1⟩)) - q₀ 1| < ε / 2
          rw [hr0.2, sub_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          linarith [mul_le_of_le_one_right (Real.sqrt_nonneg (q 0 ^ 2 + q 1 ^ 2)) (Real.abs_sin_le_one (Φ a (Complex.arg ⟨q 0, q 1⟩)))]
        · exact lt_trans hz (by linarith)
    have hnorm2 : ‖polarWarp (Φ a) q - q₀‖ ^ 2 < ε ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_three]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [abs_lt.mp (hw 0), abs_lt.mp (hw 1), abs_lt.mp (hw 2)]
    nlinarith [norm_nonneg (polarWarp (Φ a) q - q₀)]
  · have hr_pos : 0 < Real.sqrt (q₀ 0 ^ 2 + q₀ 1 ^ 2) := Real.sqrt_pos.mpr (by
      by_contra hle; push Not at hle
      exact hr0 ⟨by nlinarith [sq_nonneg (q₀ 0), sq_nonneg (q₀ 1)], by nlinarith [sq_nonneg (q₀ 0), sq_nonneg (q₀ 1)]⟩)
    have hr_c : Continuous (fun p : α × R3 => Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2)) :=
      ((((continuous_proj3 0).comp continuous_snd).pow 2).add (((continuous_proj3 1).comp continuous_snd).pow 2)).sqrt
    have hmk : ∀ (ang : α × R3 → ℝ), ContinuousAt ang (a₀, q₀) →
        ContinuousAt (fun p : α × R3 => mkPt (Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) * Real.cos (Φ p.1 (ang p)))
          (Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) * Real.sin (Φ p.1 (ang p))) (p.2 2)) (a₀, q₀) := fun ang hang => by
      have hΦa := hΦc.continuousAt.comp (continuous_fst.continuousAt.prodMk hang)
      have hpi : ContinuousAt (fun p : α × R3 =>
          ![Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) * Real.cos (Φ p.1 (ang p)),
            Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) * Real.sin (Φ p.1 (ang p)), p.2 2]) (a₀, q₀) := by
        rw [continuousAt_pi]; intro i; fin_cases i
        · exact hr_c.continuousAt.mul (Real.continuous_cos.continuousAt.comp hΦa)
        · exact hr_c.continuousAt.mul (Real.continuous_sin.continuousAt.comp hΦa)
        · exact ((continuous_proj3 2).comp continuous_snd).continuousAt
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.continuousAt.comp hpi
    by_cases hbr : 0 < q₀ 0 ∨ q₀ 1 ≠ 0
    · have hcm : Continuous (fun p : α × R3 => (⟨p.2 0, p.2 1⟩ : ℂ)) :=
        Complex.equivRealProdCLM.symm.continuous.comp (((continuous_proj3 0).comp continuous_snd).prodMk ((continuous_proj3 1).comp continuous_snd))
      have hang : ContinuousAt (fun p : α × R3 => Complex.arg ⟨p.2 0, p.2 1⟩) (a₀, q₀) :=
        (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr hbr)).comp (f := fun p : α × R3 => (⟨p.2 0, p.2 1⟩ : ℂ)) hcm.continuousAt
      refine ContinuousAt.congr (hmk _ hang) ?_
      filter_upwards [(isOpen_lt continuous_const hr_c).mem_nhds (x := (a₀, q₀)) hr_pos] with p hp
      simp [polarWarp, (show Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) ≠ 0 from hp.ne')]
    · push Not at hbr
      have hx_neg : q₀ 0 < 0 := lt_of_le_of_ne hbr.1 fun h => hr0 ⟨h, hbr.2⟩
      have hcm : Continuous (fun p : α × R3 => (⟨-p.2 0, -p.2 1⟩ : ℂ)) :=
        Complex.equivRealProdCLM.symm.continuous.comp ((((continuous_proj3 0).comp continuous_snd).neg).prodMk (((continuous_proj3 1).comp continuous_snd).neg))
      have hang : ContinuousAt (fun p : α × R3 => Complex.arg ⟨-p.2 0, -p.2 1⟩ + Real.pi) (a₀, q₀) :=
        ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl (by dsimp; linarith)))).comp
          (f := fun p : α × R3 => (⟨-p.2 0, -p.2 1⟩ : ℂ)) hcm.continuousAt).add continuousAt_const
      refine ContinuousAt.congr (hmk _ hang) ?_
      filter_upwards [(isOpen_lt ((continuous_proj3 0).comp continuous_snd) continuous_const).mem_nhds hx_neg] with p hp
      change p.2 0 < 0 at hp
      have hrp : 0 < Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (p.2 1)])
      set z : ℂ := ⟨p.2 0, p.2 1⟩; set w : ℂ := ⟨-p.2 0, -p.2 1⟩
      have hzw : z = -w := by apply Complex.ext <;> simp [z, w]
      have hzn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by rw [Complex.norm_eq_sqrt_sq_add_sq]; exact hrp.ne')
      have hexp : Complex.exp ((Complex.arg z : ℂ) * Complex.I) = Complex.exp (((Complex.arg w + Real.pi : ℝ) : ℂ) * Complex.I) :=
        mul_left_cancel₀ hzn (by
          calc (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := Complex.norm_mul_exp_arg_mul_I z
            _ = -w := hzw
            _ = -((‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I)) := by rw [Complex.norm_mul_exp_arg_mul_I w]
            _ = (‖z‖ : ℂ) * Complex.exp (((Complex.arg w + Real.pi : ℝ) : ℂ) * Complex.I) := by
                rw [show ‖w‖ = ‖z‖ by rw [hzw, norm_neg], Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring)
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      have hIm := congrArg Complex.im hk; simp [Complex.mul_im, Complex.mul_re] at hIm
      have harg_eq : Complex.arg z = (Complex.arg w + Real.pi) + (k : ℝ) * (2 * Real.pi) := by linarith
      unfold polarWarp; dsimp only
      simp only [hrp.ne', ↓reduceIte]
      change mkPt _ _ _ = mkPt _ _ _
      have hz_eq : (⟨p.2 0, p.2 1⟩ : ℂ) = z := rfl
      rw [hz_eq, harg_eq, equivariant_int (hper p.1) k, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma polarWarp_comp_inv {φ ψ : ℝ → ℝ}
    (hφ : ∀ θ, φ (θ + 2 * Real.pi) = φ θ + 2 * Real.pi)
    (hψ : ∀ θ, ψ (θ + 2 * Real.pi) = ψ θ + 2 * Real.pi)
    (hinv : ∀ θ, ψ (φ θ) = θ) (q : R3) : polarWarp ψ (polarWarp φ q) = q := by
  by_cases hr0 : Real.sqrt (q 0 ^ 2 + q 1 ^ 2) = 0
  · simp [polarWarp, hr0]
  · obtain ⟨hrp, hq⟩ := polar_decomp hr0
    conv_lhs => rw [hq]
    rw [polarWarp_polar hφ hrp, polarWarp_polar hψ hrp, hinv, ← hq]

lemma ambientIsotopic_hCirc {p : ℕ} (hp : 1 ≤ p) (S : Set R3) :
    AmbientIsotopic S (polarWarp (gCirc p) '' S) := by
  let Φ : ℝ → ℝ → ℝ := fun s θ => (1 - s) * θ + s * gCirc p θ
  have hΦc : Continuous (Function.uncurry Φ) :=
    ((continuous_const.sub continuous_fst).mul continuous_snd).add (continuous_fst.mul ((continuous_gCirc p).comp continuous_snd))
  have hper : ∀ s θ, Φ s (θ + 2 * Real.pi) = Φ s θ + 2 * Real.pi := fun s θ => by dsimp [Φ]; rw [gCirc_add_two_pi]; ring
  refine ⟨fun s q => polarWarp (Φ s) q, continuous_polarWarp_family hΦc hper, fun q => ?_, fun s hs => ?_, by congr 1; ext q i; simp [Φ]⟩
  · by_cases hr0 : Real.sqrt (q 0 ^ 2 + q 1 ^ 2) = 0
    · simp [polarWarp, hr0]
    · obtain ⟨hrp, hq⟩ := polar_decomp hr0
      dsimp only; conv_lhs => rw [hq]
      rw [polarWarp_polar (hper 0) hrp]; simp [Φ, ← hq]
  · have hsm : StrictMono (Φ s) := fun a b hab => by
      rcases eq_or_lt_of_le hs.1 with rfl | hsp
      · simpa [Φ] using hab
      · have := strictMono_gCirc hp hab; dsimp [Φ]; nlinarith [hs.2]
    have hsurj : Function.Surjective (Φ s) := fun y => by
      have h2pi : 0 < 2 * Real.pi := by positivity
      set k : ℤ := ⌊(y - Φ s 0) / (2 * Real.pi)⌋
      have hlo : Φ s ((k : ℝ) * (2 * Real.pi)) ≤ y := by
        have hEq := equivariant_int (hper s) k 0; simp only [zero_add] at hEq
        rw [hEq]; linarith [(le_div_iff₀ h2pi).mp (Int.floor_le ((y - Φ s 0) / (2 * Real.pi)))]
      have hhi : y ≤ Φ s (((k + 1 : ℤ) : ℝ) * (2 * Real.pi)) := by
        have hEq := equivariant_int (hper s) (k + 1) 0; simp only [zero_add] at hEq
        have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((y - Φ s 0) / (2 * Real.pi)))
        rw [hEq]; push_cast; linarith
      obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by push_cast; linarith) (hΦc.comp (continuous_const.prodMk continuous_id)).continuousOn ⟨hlo, hhi⟩
      exact ⟨x, hx⟩
    obtain ⟨Ψ, hΨc, hΨl, hΨr⟩ := continuous_param_inv (f := fun _ : Unit => Φ s)
      (hΦc.comp (continuous_const.prodMk continuous_snd)) (fun _ => hsm) (fun _ => hsurj)
    have hΨper : ∀ u : Unit, ∀ φ, Ψ u (φ + 2 * Real.pi) = Ψ u φ + 2 * Real.pi := fun _ φ => hsm.injective (by rw [hΨr, hper, hΨr])
    exact ⟨polarWarp (Ψ ()), (continuous_polarWarp_family hΨc hΨper).comp (continuous_const.prodMk continuous_id),
      polarWarp_comp_inv (hper s) (hΨper ()) (hΨl ()), polarWarp_comp_inv (hΨper ()) (hper s) (hΨr ())⟩

end TightKnotC22b
