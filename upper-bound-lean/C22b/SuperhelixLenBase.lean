module

public import C22b.SuperhelixDef
import C22b.IsotopyTopModel


@[expose] public section

open Real MeasureTheory Finset

namespace TightKnotC22b


lemma fourierCosDeriv_add_int_two_pi (as : List Int) (u : ℝ) (k : Int) :
    fourierCosDeriv as (u + (k : ℝ) * (2 * Real.pi)) = fourierCosDeriv as u := by
  unfold fourierCosDeriv; congr 1
  apply Finset.sum_congr rfl; intro j _; congr 1
  have harg : ((j + 1 : ℕ) : ℝ) * (u + (k : ℝ) * (2 * Real.pi)) =
      ((j + 1 : ℕ) : ℝ) * u + (((j + 1 : Int) * k : Int) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [harg, Real.sin_add_int_mul_two_pi]

lemma fourierCosDeriv2_add_int_two_pi (as : List Int) (u : ℝ) (k : Int) :
    fourierCosDeriv2 as (u + (k : ℝ) * (2 * Real.pi)) = fourierCosDeriv2 as u := by
  unfold fourierCosDeriv2; congr 1
  apply Finset.sum_congr rfl; intro j _; congr 1
  have harg : ((j + 1 : ℕ) : ℝ) * (u + (k : ℝ) * (2 * Real.pi)) =
      ((j + 1 : ℕ) : ℝ) * u + (((j + 1 : Int) * k : Int) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [harg, Real.cos_add_int_mul_two_pi]

lemma fourierSinDeriv_add_int_two_pi (bs : List Int) (u : ℝ) (k : Int) :
    fourierSinDeriv bs (u + (k : ℝ) * (2 * Real.pi)) = fourierSinDeriv bs u := by
  unfold fourierSinDeriv
  apply Finset.sum_congr rfl; intro j _; congr 1
  have harg : ((j + 1 : ℕ) : ℝ) * (u + (k : ℝ) * (2 * Real.pi)) =
      ((j + 1 : ℕ) : ℝ) * u + (((j + 1 : Int) * k : Int) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [harg, Real.cos_add_int_mul_two_pi]

lemma fourierSinDeriv2_add_int_two_pi (bs : List Int) (u : ℝ) (k : Int) :
    fourierSinDeriv2 bs (u + (k : ℝ) * (2 * Real.pi)) = fourierSinDeriv2 bs u := by
  unfold fourierSinDeriv2; congr 1
  apply Finset.sum_congr rfl; intro j _; congr 1
  have harg : ((j + 1 : ℕ) : ℝ) * (u + (k : ℝ) * (2 * Real.pi)) =
      ((j + 1 : ℕ) : ℝ) * u + (((j + 1 : Int) * k : Int) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [harg, Real.sin_add_int_mul_two_pi]

lemma strandRad_add_int_two_pi (o : Bool) (u : ℝ) (k : Int) :
    strandRad o (u + (k : ℝ) * (2 * Real.pi)) = strandRad o u := by
  unfold strandRad; rw [fourierCos_add_int_two_pi]

lemma norm_strandVel_shift (o : Bool) (cs : Int) (u : ℝ) (k : Int) :
    ‖strandVel o cs (u + (k : ℝ) * (2 * Real.pi))‖ = ‖strandVel o cs u‖ := by
  have hsq : ‖strandVel o cs (u + (k : ℝ) * (2 * Real.pi))‖ ^ 2 = ‖strandVel o cs u‖ ^ 2 := by
    rw [norm_sq_R3, norm_sq_R3]
    simp only [strandVel, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    let δ : ℝ := (k : ℝ) * (2 * Real.pi) * cinvN
    have hR : strandRad o (u + (k : ℝ) * (2 * Real.pi)) = strandRad o u := strandRad_add_int_two_pi o u k
    have hR' : strandRad' o (u + (k : ℝ) * (2 * Real.pi)) = strandRad' o u := by
      unfold strandRad'; rw [fourierCosDeriv_add_int_two_pi]
    have hT : strandTan o (u + (k : ℝ) * (2 * Real.pi)) = strandTan o u := by
      unfold strandTan; rw [fourierSin_add_int_two_pi, fourierSin_add_int_two_pi]
    have hT' : strandTan' o (u + (k : ℝ) * (2 * Real.pi)) = strandTan' o u := by
      unfold strandTan'; rw [fourierSinDeriv_add_int_two_pi, fourierSinDeriv_add_int_two_pi]
    have hvz : strandVZ o (u + (k : ℝ) * (2 * Real.pi)) = strandVZ o u := by
      unfold strandVZ; rw [fourierSinDeriv_add_int_two_pi, fourierSinDeriv_add_int_two_pi]
    have hph : strandPhase cs (u + (k : ℝ) * (2 * Real.pi)) = strandPhase cs u + δ := by
      unfold strandPhase; dsimp only [δ]; split_ifs <;> ring
    have hxy : strandVX o cs (u + (k : ℝ) * (2 * Real.pi)) =
        strandVX o cs u * Real.cos δ + strandVY o cs u * Real.sin δ ∧
        strandVY o cs (u + (k : ℝ) * (2 * Real.pi)) =
        -strandVX o cs u * Real.sin δ + strandVY o cs u * Real.cos δ := by
      unfold strandVX strandVY; dsimp only
      rw [hR, hR', hT, hT', hph, Real.cos_add, Real.sin_add]
      constructor <;> ring
    rw [hxy.1, hxy.2, hvz]
    have hcs : Real.cos δ ^ 2 + Real.sin δ ^ 2 = 1 := Real.cos_sq_add_sin_sq δ
    linear_combination (strandVX o cs u ^ 2 + strandVY o cs u ^ 2) * hcs
  nlinarith [norm_nonneg (strandVel o cs (u + (k : ℝ) * (2 * Real.pi))), norm_nonneg (strandVel o cs u)]

private lemma cross3_rot_sq_eq (vx vy vz ax ay az c s : ℝ) (h1 : c ^ 2 + s ^ 2 = 1) :
    ((-vx * s + vy * c) * az - vz * (-ax * s + ay * c)) ^ 2 +
    (vz * (ax * c + ay * s) - (vx * c + vy * s) * az) ^ 2 +
    ((vx * c + vy * s) * (-ax * s + ay * c) - (-vx * s + vy * c) * (ax * c + ay * s)) ^ 2 =
    (vy * az - vz * ay) ^ 2 + (vz * ax - vx * az) ^ 2 + (vx * ay - vy * ax) ^ 2 := by
  set u1 := vy * az - vz * ay
  set u2 := vz * ax - vx * az
  set u3 := vx * ay - vy * ax
  have hc1 : (-vx * s + vy * c) * az - vz * (-ax * s + ay * c) = u1 * c + u2 * s := by dsimp only [u1, u2]; ring
  have hc2 : vz * (ax * c + ay * s) - (vx * c + vy * s) * az = -u1 * s + u2 * c := by dsimp only [u1, u2]; ring
  have hc3 : (vx * c + vy * s) * (-ax * s + ay * c) - (-vx * s + vy * c) * (ax * c + ay * s) =
      u3 * (c ^ 2 + s ^ 2) := by dsimp only [u3]; ring
  rw [hc1, hc2, hc3, h1, mul_one]
  calc (u1 * c + u2 * s) ^ 2 + (-u1 * s + u2 * c) ^ 2 + u3 ^ 2
      = (u1 ^ 2 + u2 ^ 2) * (c ^ 2 + s ^ 2) + u3 ^ 2 := by ring
    _ = u1 ^ 2 + u2 ^ 2 + u3 ^ 2 := by rw [h1, mul_one]

lemma norm_cross3_strandVel_Acc_shift (o : Bool) (cs : Int) (u : ℝ) (k : Int) :
    ‖cross3 (strandVel o cs (u + (k : ℝ) * (2 * Real.pi))) (strandAcc o cs (u + (k : ℝ) * (2 * Real.pi)))‖ =
      ‖cross3 (strandVel o cs u) (strandAcc o cs u)‖ := by
  have hsq : ‖cross3 (strandVel o cs (u + (k : ℝ) * (2 * Real.pi))) (strandAcc o cs (u + (k : ℝ) * (2 * Real.pi)))‖ ^ 2 =
      ‖cross3 (strandVel o cs u) (strandAcc o cs u)‖ ^ 2 := by
    rw [norm_sq_R3, norm_sq_R3]
    simp only [cross3, strandVel, strandAcc, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    let δ : ℝ := (k : ℝ) * (2 * Real.pi) * cinvN
    have hR : strandRad o (u + (k : ℝ) * (2 * Real.pi)) = strandRad o u := strandRad_add_int_two_pi o u k
    have hR' : strandRad' o (u + (k : ℝ) * (2 * Real.pi)) = strandRad' o u := by
      unfold strandRad'; rw [fourierCosDeriv_add_int_two_pi]
    have hR'' : strandRad'' o (u + (k : ℝ) * (2 * Real.pi)) = strandRad'' o u := by
      unfold strandRad''; rw [fourierCosDeriv2_add_int_two_pi]
    have hT : strandTan o (u + (k : ℝ) * (2 * Real.pi)) = strandTan o u := by
      unfold strandTan; rw [fourierSin_add_int_two_pi, fourierSin_add_int_two_pi]
    have hT' : strandTan' o (u + (k : ℝ) * (2 * Real.pi)) = strandTan' o u := by
      unfold strandTan'; rw [fourierSinDeriv_add_int_two_pi, fourierSinDeriv_add_int_two_pi]
    have hT'' : strandTan'' o (u + (k : ℝ) * (2 * Real.pi)) = strandTan'' o u := by
      unfold strandTan''; rw [fourierSinDeriv2_add_int_two_pi, fourierSinDeriv2_add_int_two_pi]
    have hvz : strandVZ o (u + (k : ℝ) * (2 * Real.pi)) = strandVZ o u := by
      unfold strandVZ; rw [fourierSinDeriv_add_int_two_pi, fourierSinDeriv_add_int_two_pi]
    have haz : strandAZ o (u + (k : ℝ) * (2 * Real.pi)) = strandAZ o u := by
      unfold strandAZ; rw [fourierSinDeriv2_add_int_two_pi, fourierSinDeriv2_add_int_two_pi]
    have hph : strandPhase cs (u + (k : ℝ) * (2 * Real.pi)) = strandPhase cs u + δ := by
      unfold strandPhase; dsimp only [δ]; split_ifs <;> ring
    have hvxy : strandVX o cs (u + (k : ℝ) * (2 * Real.pi)) =
        strandVX o cs u * Real.cos δ + strandVY o cs u * Real.sin δ ∧
        strandVY o cs (u + (k : ℝ) * (2 * Real.pi)) =
        -strandVX o cs u * Real.sin δ + strandVY o cs u * Real.cos δ := by
      unfold strandVX strandVY; dsimp only
      rw [hR, hR', hT, hT', hph, Real.cos_add, Real.sin_add]
      constructor <;> ring
    have haxy : strandAX o cs (u + (k : ℝ) * (2 * Real.pi)) =
        strandAX o cs u * Real.cos δ + strandAY o cs u * Real.sin δ ∧
        strandAY o cs (u + (k : ℝ) * (2 * Real.pi)) =
        -strandAX o cs u * Real.sin δ + strandAY o cs u * Real.cos δ := by
      unfold strandAX strandAY; dsimp only
      rw [hR, hR', hR'', hT, hT', hT'', hph, Real.cos_add, Real.sin_add]
      constructor <;> ring
    rw [hvxy.1, hvxy.2, hvz, haxy.1, haxy.2, haz]
    exact cross3_rot_sq_eq _ _ _ _ _ _ _ _ (Real.cos_sq_add_sin_sq δ)
  nlinarith [norm_nonneg (cross3 (strandVel o cs (u + (k : ℝ) * (2 * Real.pi))) (strandAcc o cs (u + (k : ℝ) * (2 * Real.pi)))),
             norm_nonneg (cross3 (strandVel o cs u) (strandAcc o cs u))]

lemma norm_strandVel_neg_cs (o : Bool) (u : ℝ) :
    ‖strandVel o (-1) u‖ = ‖strandVel o 1 u‖ := by
  have hsq : ‖strandVel o (-1) u‖ ^ 2 = ‖strandVel o 1 u‖ ^ 2 := by
    rw [norm_sq_R3, norm_sq_R3]
    simp only [strandVel, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    let δ : ℝ := Real.pi * cinvN
    have hph : strandPhase (-1) u = strandPhase 1 u + δ := by
      unfold strandPhase; simp only [show ¬((-1 : Int) = 1) by decide, ↓reduceIte]; dsimp only [δ]; ring
    have hxy : strandVX o (-1) u =
        strandVX o 1 u * (-Real.cos δ) + strandVY o 1 u * (-Real.sin δ) ∧
        strandVY o (-1) u =
        -strandVX o 1 u * (-Real.sin δ) + strandVY o 1 u * (-Real.cos δ) := by
      unfold strandVX strandVY; dsimp only
      rw [hph, Real.cos_add, Real.sin_add]
      push_cast; constructor <;> ring
    rw [hxy.1, hxy.2]
    have hcs : Real.cos δ ^ 2 + Real.sin δ ^ 2 = 1 := Real.cos_sq_add_sin_sq δ
    linear_combination (strandVX o 1 u ^ 2 + strandVY o 1 u ^ 2) * hcs
  nlinarith [norm_nonneg (strandVel o (-1) u), norm_nonneg (strandVel o 1 u)]

lemma norm_cross3_strandVel_Acc_neg_cs (o : Bool) (u : ℝ) :
    ‖cross3 (strandVel o (-1) u) (strandAcc o (-1) u)‖ = ‖cross3 (strandVel o 1 u) (strandAcc o 1 u)‖ := by
  have hsq : ‖cross3 (strandVel o (-1) u) (strandAcc o (-1) u)‖ ^ 2 =
      ‖cross3 (strandVel o 1 u) (strandAcc o 1 u)‖ ^ 2 := by
    rw [norm_sq_R3, norm_sq_R3]
    simp only [cross3, strandVel, strandAcc, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    let δ : ℝ := Real.pi * cinvN
    have hph : strandPhase (-1) u = strandPhase 1 u + δ := by
      unfold strandPhase; simp only [show ¬((-1 : Int) = 1) by decide, ↓reduceIte]; dsimp only [δ]; ring
    have hvxy : strandVX o (-1) u =
        strandVX o 1 u * (-Real.cos δ) + strandVY o 1 u * (-Real.sin δ) ∧
        strandVY o (-1) u =
        -strandVX o 1 u * (-Real.sin δ) + strandVY o 1 u * (-Real.cos δ) := by
      unfold strandVX strandVY; dsimp only
      rw [hph, Real.cos_add, Real.sin_add]
      push_cast; constructor <;> ring
    have haxy : strandAX o (-1) u =
        strandAX o 1 u * (-Real.cos δ) + strandAY o 1 u * (-Real.sin δ) ∧
        strandAY o (-1) u =
        -strandAX o 1 u * (-Real.sin δ) + strandAY o 1 u * (-Real.cos δ) := by
      unfold strandAX strandAY; dsimp only
      rw [hph, Real.cos_add, Real.sin_add]
      push_cast; constructor <;> ring
    rw [hvxy.1, hvxy.2, haxy.1, haxy.2]
    exact cross3_rot_sq_eq _ _ _ _ _ _ (-Real.cos δ) (-Real.sin δ) (by have := Real.cos_sq_add_sin_sq δ; linarith)
  nlinarith [norm_nonneg (cross3 (strandVel o (-1) u) (strandAcc o (-1) u)),
             norm_nonneg (cross3 (strandVel o 1 u) (strandAcc o 1 u))]


def cellLenUbFromIv (hIv gp v2m : Iv) (s0 : Int) : Int :=
  let s0Iv : Iv := ⟨s0, s0⟩
  let vmub := fadd s0Iv (fdivPos (fsub v2m (fsq s0Iv)) (fscale 2 s0Iv))
  let gpw : Iv := ⟨gp.hi - gp.lo, gp.hi - gp.lo⟩
  let cub := fadd (fmul (fscale 2 hIv) vmub) (fmul (fdivPos (fsq hIv) (fscale 4 s0Iv)) gpw)
  cub.hi

def ivHull (A B : Iv) : Iv := ⟨A.lo, B.hi⟩

lemma mem_ivHull {A B : Iv} {a b u : ℝ} (hA : A.Mem a) (hB : B.Mem b)
    (hu : u ∈ Set.Icc a b) : (ivHull A B).Mem u :=
  ⟨hA.1.trans hu.1, hu.2.trans hB.2⟩

def cellLenUb (isOuter : Bool) (M k : ℕ) (s0 : Int) : Int :=
  cellLenUbFromIv (fdivNat piIv M)
    (evalRotInvFast isOuter
      (ivHull (fdivNat (fscale (2 * (k : Int)) piIv) M)
              (fdivNat (fscale (2 * ((k + 1 : ℕ) : Int)) piIv) M))).2
    (evalRotInvFast isOuter (fdivNat (fscale (2 * (k : Int) + 1) piIv) M)).1
    s0

lemma continuous_norm_strandVel (isOuter : Bool) (cs : Int) :
    Continuous (fun u => ‖strandVel isOuter cs u‖) := by
  have hvx : Continuous (strandVX isOuter cs) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_strandVX isOuter cs u).continuousAt
  have hvy : Continuous (strandVY isOuter cs) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_strandVY isOuter cs u).continuousAt
  have hvz : Continuous (strandVZ isOuter) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_strandVZ isOuter u).continuousAt
  have heq : (fun u => ‖strandVel isOuter cs u‖) = fun u =>
      Real.sqrt (strandVX isOuter cs u ^ 2 + strandVY isOuter cs u ^ 2 + strandVZ isOuter u ^ 2) := by
    ext u
    have hsq : ‖strandVel isOuter cs u‖ ^ 2 =
        strandVX isOuter cs u ^ 2 + strandVY isOuter cs u ^ 2 + strandVZ isOuter u ^ 2 := by
      rw [norm_sq_R3]
      simp only [strandVel, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [heq]
  exact ((hvx.pow 2).add (hvy.pow 2) |>.add (hvz.pow 2)).sqrt

private lemma continuous_sum_range {f : ℕ → ℝ → ℝ} (hf : ∀ j, Continuous (f j)) (n : ℕ) :
    Continuous (fun u => ∑ j ∈ Finset.range n, f j u) := by
  induction n with
  | zero => simp [continuous_const]
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (hf k)

private lemma continuous_fourierCos (a0 : Int) (as : List Int) : Continuous (fourierCos a0 as) := by
  unfold fourierCos
  exact continuous_const.add (continuous_sum_range (fun j =>
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))) _)

private lemma continuous_fourierCosDeriv (as : List Int) : Continuous (fourierCosDeriv as) := by
  unfold fourierCosDeriv
  exact (continuous_sum_range (fun j =>
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))) _).neg

private lemma continuous_fourierCosDeriv2 (as : List Int) : Continuous (fourierCosDeriv2 as) := by
  unfold fourierCosDeriv2
  exact (continuous_sum_range (fun j =>
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))) _).neg

private lemma continuous_fourierSin (bs : List Int) : Continuous (fourierSin bs) := by
  unfold fourierSin
  exact continuous_sum_range (fun j =>
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))) _

private lemma continuous_fourierSinDeriv (bs : List Int) : Continuous (fourierSinDeriv bs) := by
  unfold fourierSinDeriv
  exact continuous_sum_range (fun j =>
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))) _

private lemma continuous_fourierSinDeriv2 (bs : List Int) : Continuous (fourierSinDeriv2 bs) := by
  unfold fourierSinDeriv2
  exact (continuous_sum_range (fun j =>
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))) _).neg

private lemma continuous_strandAccs (isOuter : Bool) :
    Continuous (strandAX isOuter 1) ∧ Continuous (strandAY isOuter 1) ∧ Continuous (strandAZ isOuter) := by
  have h1 : Continuous (strandRad isOuter) := continuous_const.sub (continuous_fourierCos _ _)
  have h2 : Continuous (strandTan isOuter) :=
    (continuous_const.mul (continuous_fourierSin _)).sub (continuous_const.mul (continuous_fourierSin _))
  have h3 : Continuous (strandRad' isOuter) := (continuous_fourierCosDeriv _).neg
  have h4 : Continuous (strandTan' isOuter) :=
    (continuous_const.mul (continuous_fourierSinDeriv _)).sub (continuous_const.mul (continuous_fourierSinDeriv _))
  have h5 : Continuous (strandRad'' isOuter) := (continuous_fourierCosDeriv2 _).neg
  have h6 : Continuous (strandTan'' isOuter) :=
    (continuous_const.mul (continuous_fourierSinDeriv2 _)).sub (continuous_const.mul (continuous_fourierSinDeriv2 _))
  have hc : Continuous (fun u : ℝ => Real.cos (u * cinvN)) :=
    Real.continuous_cos.comp (continuous_id.mul continuous_const)
  have hs : Continuous (fun u : ℝ => Real.sin (u * cinvN)) :=
    Real.continuous_sin.comp (continuous_id.mul continuous_const)
  have hddR : Continuous (fun u => strandRad'' isOuter u + 2 * cinvN * strandTan' isOuter u -
      cinvN ^ 2 * strandRad isOuter u) :=
    (h5.add ((continuous_const.mul h4))).sub (continuous_const.mul h1)
  have hddT : Continuous (fun u => strandTan'' isOuter u - 2 * cinvN * strandRad' isOuter u -
      cinvN ^ 2 * strandTan isOuter u) :=
    (h6.sub ((continuous_const.mul h3))).sub (continuous_const.mul h2)
  refine ⟨?_, ?_, ?_⟩
  · unfold strandAX strandPhase; simp only [↓reduceIte]; exact continuous_const.mul ((hddR.mul hc).add (hddT.mul hs))
  · unfold strandAY strandPhase; simp only [↓reduceIte]; exact continuous_const.mul ((hddR.neg.mul hs).add (hddT.mul hc))
  · unfold strandAZ
    exact continuous_const.mul ((continuous_const.mul (continuous_fourierSinDeriv2 _)).add
      (continuous_const.mul (continuous_fourierSinDeriv2 _)))

private lemma int_norm_cell_abstract (isOuter : Bool) {um h : ℝ} (hh_pos : 0 < h)
    {s0 : Int} (hs0 : 0 < s0) {hIv gp v2m : Iv}
    (hhIv_mem : hIv.Mem h)
    (hgp_mem : ∀ u ∈ Set.Icc (um - h) (um + h),
      gp.Mem (2 * (strandVX isOuter 1 u * strandAX isOuter 1 u +
                   strandVY isOuter 1 u * strandAY isOuter 1 u +
                   strandVZ isOuter u * strandAZ isOuter u)))
    (hv2m_mem : v2m.Mem (‖strandVel isOuter 1 um‖ ^ 2)) :
    ∫ u in (um - h)..(um + h), ‖strandVel isOuter 1 u‖ ≤
      (cellLenUbFromIv hIv gp v2m s0 : ℝ) / scaleR := by
  have hS : 0 < scaleR := scaleR_pos
  have hh2Iv_mem : hIv.sq.Mem (h * h) := Iv.mem_sq hhIv_mem
  let s0R : ℝ := (s0 : ℝ) / scaleR
  have hs0R_pos : 0 < s0R := div_pos (by exact_mod_cast hs0) hS
  have hs0Iv_mem : (⟨s0, s0⟩ : Iv).Mem s0R := ⟨le_rfl, le_rfl⟩
  let g : ℝ → ℝ := fun u => ‖strandVel isOuter 1 u‖ ^ 2
  let gpR : ℝ → ℝ := fun u =>
    2 * (strandVX isOuter 1 u * strandAX isOuter 1 u +
         strandVY isOuter 1 u * strandAY isOuter 1 u +
         strandVZ isOuter u * strandAZ isOuter u)
  have hg_eq : ∀ u, g u =
      strandVX isOuter 1 u * strandVX isOuter 1 u +
      strandVY isOuter 1 u * strandVY isOuter 1 u +
      strandVZ isOuter u * strandVZ isOuter u := by
    intro u; dsimp only [g]; rw [norm_sq_R3]
    simp only [strandVel, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hg_deriv : ∀ u, HasDerivAt g (gpR u) u := by
    intro u
    have hfn : g = fun x => strandVX isOuter 1 x * strandVX isOuter 1 x +
        strandVY isOuter 1 x * strandVY isOuter 1 x + strandVZ isOuter x * strandVZ isOuter x :=
      funext hg_eq
    rw [hfn]
    have hx := (hasDerivAt_strandVX isOuter 1 u).mul (hasDerivAt_strandVX isOuter 1 u)
    have hy := (hasDerivAt_strandVY isOuter 1 u).mul (hasDerivAt_strandVY isOuter 1 u)
    have hz := (hasDerivAt_strandVZ isOuter u).mul (hasDerivAt_strandVZ isOuter u)
    convert (hx.add hy).add hz using 1; dsimp only [gpR]; ring
  have hgpR_cont : Continuous gpR := by
    have hvx : Continuous (strandVX isOuter 1) :=
      continuous_iff_continuousAt.mpr fun u => (hasDerivAt_strandVX isOuter 1 u).continuousAt
    have hvy : Continuous (strandVY isOuter 1) :=
      continuous_iff_continuousAt.mpr fun u => (hasDerivAt_strandVY isOuter 1 u).continuousAt
    have hvz : Continuous (strandVZ isOuter) :=
      continuous_iff_continuousAt.mpr fun u => (hasDerivAt_strandVZ isOuter u).continuousAt
    have ha := continuous_strandAccs isOuter
    exact continuous_const.mul (((hvx.mul ha.1).add (hvy.mul ha.2.1)).add (hvz.mul ha.2.2))
  let gpW : ℝ := ((gp.hi - gp.lo : Int) : ℝ) / scaleR
  have hsym : ∀ t ∈ Set.Icc (0 : ℝ) h,
      ‖strandVel isOuter 1 (um + t)‖ + ‖strandVel isOuter 1 (um - t)‖ ≤
      2 * (s0R + (g um - s0R * s0R) / (2 * s0R)) + (gpW / (2 * s0R)) * t := by
    intro t ht
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hg_deriv s) (hgpR_cont.intervalIntegrable um (um + t))
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hg_deriv s) (hgpR_cont.intervalIntegrable (um - t) um)
    have hmono1 : ∫ s in um..(um + t), gpR s ≤ ∫ _s in um..(um + t), (gp.hi : ℝ) / scaleR := by
      apply intervalIntegral.integral_mono_on (by linarith [ht.1])
        (hgpR_cont.intervalIntegrable _ _) intervalIntegrable_const
      intro s hs; exact (hgp_mem s ⟨by linarith [hs.1, hh_pos], by linarith [hs.2, ht.2]⟩).2
    have hmono2 : ∫ _s in (um - t)..um, (gp.lo : ℝ) / scaleR ≤ ∫ s in (um - t)..um, gpR s := by
      apply intervalIntegral.integral_mono_on (by linarith [ht.1])
        intervalIntegrable_const (hgpR_cont.intervalIntegrable _ _)
      intro s hs; exact (hgp_mem s ⟨by linarith [hs.1, ht.2], by linarith [hs.2, hh_pos]⟩).1
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono1 hmono2
    have hg1 : g (um + t) - g um ≤ (gp.hi : ℝ) / scaleR * t := by linarith
    have hg2 : (gp.lo : ℝ) / scaleR * t ≤ g um - g (um - t) := by linarith
    have hgpW_eq : gpW = (gp.hi : ℝ) / scaleR - (gp.lo : ℝ) / scaleR := by
      dsimp only [gpW]; push_cast; rw [sub_div]
    have hgsum : g (um + t) + g (um - t) ≤ 2 * g um + gpW * t := by rw [hgpW_eq]; nlinarith
    have hamgm : ∀ u : ℝ, ‖strandVel isOuter 1 u‖ ≤ s0R + (g u - s0R * s0R) / (2 * s0R) := by
      intro u
      have hsq : 0 ≤ (‖strandVel isOuter 1 u‖ - s0R) ^ 2 := sq_nonneg _
      have h2s : 0 < 2 * s0R := by linarith
      rw [← sub_le_iff_le_add', le_div_iff₀ h2s]
      dsimp only [g]; nlinarith
    have h1 := hamgm (um + t)
    have h2 := hamgm (um - t)
    have hdiv_le : (g (um + t) - s0R * s0R) / (2 * s0R) + (g (um - t) - s0R * s0R) / (2 * s0R) ≤
        2 * ((g um - s0R * s0R) / (2 * s0R)) + (gpW / (2 * s0R)) * t := by
      have h2s : 0 < 2 * s0R := by linarith
      rw [← add_div, show 2 * ((g um - s0R * s0R) / (2 * s0R)) + gpW / (2 * s0R) * t =
          (2 * (g um - s0R * s0R) + gpW * t) / (2 * s0R) by ring]
      exact div_le_div_of_nonneg_right (by linarith) h2s.le
    linarith
  have hcont_v : Continuous (fun u => ‖strandVel isOuter 1 u‖) := continuous_norm_strandVel isOuter 1
  have hInt1 : IntervalIntegrable (fun t => ‖strandVel isOuter 1 (um + t)‖) volume 0 h :=
    (hcont_v.comp (continuous_const.add continuous_id)).intervalIntegrable 0 h
  have hInt2 : IntervalIntegrable (fun t => ‖strandVel isOuter 1 (um - t)‖) volume 0 h :=
    (hcont_v.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 h
  have hIntRHS : IntervalIntegrable
      (fun t => 2 * (s0R + (g um - s0R * s0R) / (2 * s0R)) + (gpW / (2 * s0R)) * t) volume 0 h :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 h
  have hint_le := intervalIntegral.integral_mono_on hh_pos.le (hInt1.add hInt2) hIntRHS hsym
  have hlhs_eq : ∫ t in (0 : ℝ)..h, (‖strandVel isOuter 1 (um + t)‖ + ‖strandVel isOuter 1 (um - t)‖) =
      ∫ u in (um - h)..(um + h), ‖strandVel isOuter 1 u‖ := by
    rw [intervalIntegral.integral_add hInt1 hInt2]
    have ha : ∫ t in (0 : ℝ)..h, ‖strandVel isOuter 1 (um + t)‖ =
        ∫ u in um..(um + h), ‖strandVel isOuter 1 u‖ := by
      simpa [add_zero] using intervalIntegral.integral_comp_add_left (fun u => ‖strandVel isOuter 1 u‖) um (a := (0 : ℝ)) (b := h)
    have hb : ∫ t in (0 : ℝ)..h, ‖strandVel isOuter 1 (um - t)‖ =
        ∫ u in (um - h)..um, ‖strandVel isOuter 1 u‖ := by
      simpa [sub_zero] using intervalIntegral.integral_comp_sub_left (fun u => ‖strandVel isOuter 1 u‖) um (a := (0 : ℝ)) (b := h)
    rw [ha, hb, add_comm, intervalIntegral.integral_add_adjacent_intervals
      (hcont_v.intervalIntegrable (um - h) um) (hcont_v.intervalIntegrable um (um + h))]
  have hrhs_eq : ∫ t in (0 : ℝ)..h, (2 * (s0R + (g um - s0R * s0R) / (2 * s0R)) + (gpW / (2 * s0R)) * t) =
      (2 * h) * (s0R + (g um - s0R * s0R) / (2 * s0R)) + ((h * h) / (4 * s0R)) * gpW := by
    have hadd := intervalIntegral.integral_add
      (f := fun _ : ℝ => 2 * (s0R + (g um - s0R * s0R) / (2 * s0R)))
      (g := fun t : ℝ => (gpW / (2 * s0R)) * t) (a := (0 : ℝ)) (b := h) (μ := volume)
      intervalIntegrable_const ((continuous_const.mul continuous_id).intervalIntegrable 0 h)
    rw [hadd, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        intervalIntegral.integral_const_mul, integral_id]
    have hs0_ne : s0R ≠ 0 := hs0R_pos.ne'
    field_simp [hs0_ne]; ring
  have h2s0_pos : 0 < ((⟨s0, s0⟩ : Iv).scaleInt 2).lo := by
    unfold Iv.scaleInt; simp only [show (0 : Int) ≤ 2 by decide, ↓reduceIte]; omega
  have h4s0_pos : 0 < ((⟨s0, s0⟩ : Iv).scaleInt 4).lo := by
    unfold Iv.scaleInt; simp only [show (0 : Int) ≤ 4 by decide, ↓reduceIte]; omega
  have hvmub_mem : ((⟨s0, s0⟩ : Iv).add ((v2m.sub
      ((⟨s0, s0⟩ : Iv).sq)).divPos ((⟨s0, s0⟩ : Iv).scaleInt 2))).Mem
      (s0R + (g um - s0R * s0R) / (2 * s0R)) := by
    have h2s := Iv.mem_scaleInt 2 hs0Iv_mem
    have hsub := Iv.mem_sub hv2m_mem (Iv.mem_sq hs0Iv_mem)
    have hdiv := Iv.mem_divPos hsub h2s h2s0_pos
    convert Iv.mem_add hs0Iv_mem hdiv using 1
  have h2h_mem : (hIv.scaleInt 2).Mem (2 * h) := by
    convert Iv.mem_scaleInt 2 hhIv_mem using 1
  have h4s_mem : ((⟨s0, s0⟩ : Iv).scaleInt 4).Mem (4 * s0R) := by
    convert Iv.mem_scaleInt 4 hs0Iv_mem using 1
  have hgpW_mem : (⟨gp.hi - gp.lo, gp.hi - gp.lo⟩ : Iv).Mem gpW := ⟨le_rfl, le_rfl⟩
  have hcub_mem := Iv.mem_add (Iv.mem_mul h2h_mem hvmub_mem)
    (Iv.mem_mul (Iv.mem_divPos hh2Iv_mem h4s_mem h4s0_pos) hgpW_mem)
  have hdef : cellLenUbFromIv hIv gp v2m s0 =
      (((hIv.scaleInt 2).mul ((⟨s0, s0⟩ : Iv).add ((v2m.sub
        ((⟨s0, s0⟩ : Iv).sq)).divPos ((⟨s0, s0⟩ : Iv).scaleInt 2)))).add
       ((hIv.sq.divPos ((⟨s0, s0⟩ : Iv).scaleInt 4)).mul ⟨gp.hi - gp.lo, gp.hi - gp.lo⟩)).hi := by
    unfold cellLenUbFromIv
    simp only [fadd_eq, fsub_eq, fscale_eq, fmul_eq, fsq_eq, fdivPos_eq]
  rw [← hlhs_eq, hdef]
  exact hint_le.trans (hrhs_eq ▸ hcub_mem.2)

private lemma cellLenUb_eq_fromIv (isOuter : Bool) (M k : ℕ) (s0 : Int) :
    cellLenUb isOuter M k s0 =
      cellLenUbFromIv (fdivNat piIv M)
        (evalRotInvFast isOuter
          (ivHull (fdivNat (fscale (2 * (k : Int)) piIv) M)
                  (fdivNat (fscale (2 * ((k + 1 : ℕ) : Int)) piIv) M))).2
        (evalRotInvFast isOuter (fdivNat (fscale (2 * (k : Int) + 1) piIv) M)).1
        s0 := rfl

private lemma cell_hu0_mem {M : ℕ} (hM : 0 < M) (k : ℕ) :
    (fdivNat (fscale (2 * (k : Int)) piIv) M).Mem
      (((2 * (k : Int) + 1 : Int) : ℝ) * Real.pi / (M : ℝ) - Real.pi / (M : ℝ)) := by
  have hk0 : ((2 * (k : Int) : Int) : ℝ) * Real.pi / (M : ℝ) =
      ((2 * (k : Int) + 1 : Int) : ℝ) * Real.pi / (M : ℝ) - Real.pi / (M : ℝ) := by
    push_cast; ring
  rw [fdivNat_eq, fscale_eq, ← hk0]
  simpa [mul_div_assoc] using Iv.mem_divNat (Iv.mem_scaleInt (2 * (k : Int)) mem_piIv) hM

private lemma cell_hu1_mem {M : ℕ} (hM : 0 < M) (k : ℕ) :
    (fdivNat (fscale (2 * ((k + 1 : ℕ) : Int)) piIv) M).Mem
      (((2 * (k : Int) + 1 : Int) : ℝ) * Real.pi / (M : ℝ) + Real.pi / (M : ℝ)) := by
  have hk1 : ((2 * ((k + 1 : ℕ) : Int) : Int) : ℝ) * Real.pi / (M : ℝ) =
      ((2 * (k : Int) + 1 : Int) : ℝ) * Real.pi / (M : ℝ) + Real.pi / (M : ℝ) := by
    push_cast; ring
  rw [fdivNat_eq, fscale_eq, ← hk1]
  simpa [mul_div_assoc] using Iv.mem_divNat (Iv.mem_scaleInt (2 * ((k + 1 : ℕ) : Int)) mem_piIv) hM

private lemma cell_huBox_mem {M : ℕ} (hM : 0 < M) (k : ℕ) :
    ∀ u ∈ Set.Icc
      (((2 * (k : Int) + 1 : Int) : ℝ) * Real.pi / (M : ℝ) - Real.pi / (M : ℝ))
      (((2 * (k : Int) + 1 : Int) : ℝ) * Real.pi / (M : ℝ) + Real.pi / (M : ℝ)),
      (ivHull (fdivNat (fscale (2 * (k : Int)) piIv) M)
              (fdivNat (fscale (2 * ((k + 1 : ℕ) : Int)) piIv) M)).Mem u :=
  fun _u hu => mem_ivHull (cell_hu0_mem hM k) (cell_hu1_mem hM k) hu

private lemma cell_huMid_mem {M : ℕ} (hM : 0 < M) (k : ℕ) :
    (fdivNat (fscale (2 * (k : Int) + 1) piIv) M).Mem
      (((2 * (k : Int) + 1 : Int) : ℝ) * Real.pi / (M : ℝ)) := by
  rw [fdivNat_eq, fscale_eq]
  simpa [mul_div_assoc] using Iv.mem_divNat (Iv.mem_scaleInt (2 * (k : Int) + 1) mem_piIv) hM

private lemma cell_hhIv_mem {M : ℕ} (hM : 0 < M) :
    (fdivNat piIv M).Mem (Real.pi / (M : ℝ)) := by
  rw [fdivNat_eq]; exact Iv.mem_divNat mem_piIv hM

private lemma cell_hgp_mem (isOuter : Bool) {M : ℕ} (hM : 0 < M) (k : ℕ) :
    ∀ u ∈ Set.Icc
      (((2 * (k : Int) + 1 : Int) : ℝ) * Real.pi / (M : ℝ) - Real.pi / (M : ℝ))
      (((2 * (k : Int) + 1 : Int) : ℝ) * Real.pi / (M : ℝ) + Real.pi / (M : ℝ)),
      (evalRotInvFast isOuter
        (ivHull (fdivNat (fscale (2 * (k : Int)) piIv) M)
                (fdivNat (fscale (2 * ((k + 1 : ℕ) : Int)) piIv) M))).2.Mem
        (2 * (strandVX isOuter 1 u * strandAX isOuter 1 u +
              strandVY isOuter 1 u * strandAY isOuter 1 u +
              strandVZ isOuter u * strandAZ isOuter u)) :=
  fun u hu => (mem_evalRotInvFast isOuter (cell_huBox_mem hM k u hu)).2

private lemma cell_hv2m_mem (isOuter : Bool) {M : ℕ} (hM : 0 < M) (k : ℕ) :
    (evalRotInvFast isOuter (fdivNat (fscale (2 * (k : Int) + 1) piIv) M)).1.Mem
      (‖strandVel isOuter 1 (((2 * (k : Int) + 1 : Int) : ℝ) * Real.pi / (M : ℝ))‖ ^ 2) :=
  (mem_evalRotInvFast isOuter (cell_huMid_mem hM k)).1

lemma int_norm_strandVel_cell_le (isOuter : Bool) {M : ℕ} (hM : 0 < M) (k : ℕ) {s0 : Int} (hs0 : 0 < s0) :
    ∫ u in ((2 * (k : ℝ)) * Real.pi / (M : ℝ))..((2 * ((k + 1 : ℕ) : ℝ)) * Real.pi / (M : ℝ)),
      ‖strandVel isOuter 1 u‖ ≤ (cellLenUb isOuter M k s0 : ℝ) / scaleR := by
  have hh_pos : 0 < Real.pi / (M : ℝ) := div_pos Real.pi_pos (Nat.cast_pos.mpr hM)
  have hum_sub : ((2 * (k : Int) + 1 : Int) : ℝ) * Real.pi / (M : ℝ) - Real.pi / (M : ℝ) =
      (2 * (k : ℝ)) * Real.pi / (M : ℝ) := by push_cast; ring
  have hum_add : ((2 * (k : Int) + 1 : Int) : ℝ) * Real.pi / (M : ℝ) + Real.pi / (M : ℝ) =
      (2 * ((k + 1 : ℕ) : ℝ)) * Real.pi / (M : ℝ) := by push_cast; ring
  have habs := int_norm_cell_abstract isOuter hh_pos hs0 (cell_hhIv_mem hM)
    (cell_hgp_mem isOuter hM k) (cell_hv2m_mem isOuter hM k)
  rw [hum_sub, hum_add] at habs
  rw [cellLenUb_eq_fromIv]
  exact habs

def allPos : List Int → Bool
  | [] => true
  | x :: xs => ile 1 x && allPos xs

def sumCellLen (isOuter : Bool) (M k : ℕ) : List Int → Int
  | [] => 0
  | s0 :: rest => Int.add (cellLenUb isOuter M k s0) (sumCellLen isOuter M (k + 1) rest)

lemma int_norm_strandVel_chunk_le (isOuter : Bool) {M : ℕ} (hM : 0 < M) :
    ∀ (s0s : List Int) (k : ℕ), allPos s0s = true →
    ∫ u in ((2 * (k : ℝ)) * Real.pi / (M : ℝ))..((2 * ((k + s0s.length : ℕ) : ℝ)) * Real.pi / (M : ℝ)),
      ‖strandVel isOuter 1 u‖ ≤ (sumCellLen isOuter M k s0s : ℝ) / scaleR
  | [], k, _ => by
      rw [List.length_nil, Nat.add_zero, intervalIntegral.integral_same]
      simp [sumCellLen]
  | s0 :: rest, k, hpos => by
      simp only [allPos, Bool.and_eq_true, ile_eq_true_iff] at hpos
      have h1 := int_norm_strandVel_cell_le isOuter hM k (by omega : 0 < s0)
      have h2 := int_norm_strandVel_chunk_le isOuter hM rest (k + 1) hpos.2
      have hcont := continuous_norm_strandVel isOuter 1
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont.intervalIntegrable ((2 * (k : ℝ)) * Real.pi / (M : ℝ)) ((2 * ((k + 1 : ℕ) : ℝ)) * Real.pi / (M : ℝ)))
        (hcont.intervalIntegrable ((2 * ((k + 1 : ℕ) : ℝ)) * Real.pi / (M : ℝ)) ((2 * (((k + 1) + rest.length : ℕ) : ℝ)) * Real.pi / (M : ℝ)))
      have hlen : k + (s0 :: rest).length = (k + 1) + rest.length := by simp; omega
      rw [hlen, ← hadd]
      unfold sumCellLen; change _ ≤ (((cellLenUb isOuter M k s0 + sumCellLen isOuter M (k + 1) rest : Int) : ℝ) / scaleR)
      rw [Int.cast_add, add_div]
      exact add_le_add h1 h2

lemma int_norm_strandVel_chunk_le_of_bound (isOuter : Bool) {M : ℕ} (hM : 0 < M)
    (s0s : List Int) (k nEnd : ℕ) (B : Nat)
    (hlen : k + s0s.length = nEnd)
    (hc : allPos s0s = true ∧ sumCellLen isOuter M k s0s ≤ (B : Int)) :
    ∫ u in ((2 * (k : ℝ)) * Real.pi / (M : ℝ))..((2 * ((nEnd : ℕ) : ℝ)) * Real.pi / (M : ℝ)),
      ‖strandVel isOuter 1 u‖ ≤ (B : ℝ) / scaleR := by
  have h1 := int_norm_strandVel_chunk_le isOuter hM s0s k hc.1
  rw [hlen] at h1
  have h2 : (sumCellLen isOuter M k s0s : ℝ) ≤ (B : ℝ) := by
    have := (Int.cast_le (R := ℝ)).mpr hc.2
    simpa only [Int.cast_natCast] using this
  exact h1.trans (div_le_div_of_nonneg_right h2 scaleR_pos.le)

lemma combine_int_le {f : ℝ → ℝ} (hf : Continuous f) {a b c B1 B2 : ℝ}
    (h1 : ∫ u in a..b, f u ≤ B1) (h2 : ∫ u in b..c, f u ≤ B2) :
    ∫ u in a..c, f u ≤ B1 + B2 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hf.intervalIntegrable a b) (hf.intervalIntegrable b c)]
  exact add_le_add h1 h2


def cellLenUb512 (isOuter : Bool) (k : ℕ) (s0 : Int) : Int :=
  cellLenUbFromIv halfStepIv
    (evalRotInvFromHarm (segNode isOuter (512 + k))).2
    (evalRotInvFromHarm (ptEntry isOuter k)).1
    s0

lemma int_norm_strandVel_cell_le_512 (isOuter : Bool) (k : ℕ) (hk : k < 512) {s0 : Int} (hs0 : 0 < s0) :
    ∫ u in ((2 * (k : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((k + 1 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)),
      ‖strandVel isOuter 1 u‖ ≤ (cellLenUb512 isOuter k s0 : ℝ) / scaleR := by
  have hh_pos : 0 < Real.pi / (512 : ℝ) := by positivity
  have hum_sub : (((2 * k + 1 : ℕ) : ℝ) * Real.pi / 512) - Real.pi / 512 =
      (2 * (k : ℝ)) * Real.pi / (512 : ℝ) := by push_cast; ring
  have hum_add : (((2 * k + 1 : ℕ) : ℝ) * Real.pi / 512) + Real.pi / 512 =
      (2 * ((k + 1 : ℕ) : ℝ)) * Real.pi / (512 : ℝ) := by push_cast; ring
  have hgp : ∀ u ∈ Set.Icc ((((2 * k + 1 : ℕ) : ℝ) * Real.pi / 512) - Real.pi / 512)
      ((((2 * k + 1 : ℕ) : ℝ) * Real.pi / 512) + Real.pi / 512),
      (evalRotInvFromHarm (segNode isOuter (512 + k))).2.Mem
        (2 * (strandVX isOuter 1 u * strandAX isOuter 1 u +
              strandVY isOuter 1 u * strandAY isOuter 1 u +
              strandVZ isOuter u * strandAZ isOuter u)) := by
    intro u hu
    rw [hum_sub, hum_add] at hu
    have h1 : (k : ℝ) * (2 * Real.pi / 512) ≤ u := by linarith [hu.1]
    have h2 : u ≤ ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / 512) := by linarith [hu.2]
    exact (mem_evalRotInvFromHarm isOuter (mem_segLeaf isOuter k hk h1 h2)).2
  have hv2m : (evalRotInvFromHarm (ptEntry isOuter k)).1.Mem
      (‖strandVel isOuter 1 (((2 * k + 1 : ℕ) : ℝ) * Real.pi / 512)‖ ^ 2) :=
    (mem_evalRotInvFromHarm isOuter (mem_ptEntry isOuter k hk)).1
  have habs := int_norm_cell_abstract isOuter hh_pos hs0 mem_halfStepIv hgp hv2m
  rw [hum_sub, hum_add] at habs
  exact habs

def sumCellLen512 (isOuter : Bool) (k : ℕ) : List Int → Int
  | [] => 0
  | s0 :: rest => Int.add (cellLenUb512 isOuter k s0) (sumCellLen512 isOuter (k + 1) rest)

lemma int_norm_strandVel_chunk_le_512 (isOuter : Bool) :
    ∀ (s0s : List Int) (k : ℕ), k + s0s.length ≤ 512 → allPos s0s = true →
    ∫ u in ((2 * (k : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((k + s0s.length : ℕ) : ℝ)) * Real.pi / (512 : ℝ)),
      ‖strandVel isOuter 1 u‖ ≤ (sumCellLen512 isOuter k s0s : ℝ) / scaleR
  | [], k, _, _ => by
      rw [List.length_nil, Nat.add_zero, intervalIntegral.integral_same]
      simp [sumCellLen512]
  | s0 :: rest, k, hle, hpos => by
      simp only [allPos, Bool.and_eq_true, ile_eq_true_iff] at hpos
      have hk : k < 512 := by simp at hle; omega
      have h1 := int_norm_strandVel_cell_le_512 isOuter k hk (by omega : 0 < s0)
      have h2 := int_norm_strandVel_chunk_le_512 isOuter rest (k + 1) (by simp at hle; omega) hpos.2
      have hcont := continuous_norm_strandVel isOuter 1
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont.intervalIntegrable ((2 * (k : ℝ)) * Real.pi / (512 : ℝ)) ((2 * ((k + 1 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)))
        (hcont.intervalIntegrable ((2 * ((k + 1 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)) ((2 * (((k + 1) + rest.length : ℕ) : ℝ)) * Real.pi / (512 : ℝ)))
      have hlen : k + (s0 :: rest).length = (k + 1) + rest.length := by simp; omega
      rw [hlen, ← hadd]
      unfold sumCellLen512; change _ ≤ (((cellLenUb512 isOuter k s0 + sumCellLen512 isOuter (k + 1) rest : Int) : ℝ) / scaleR)
      rw [Int.cast_add, add_div]
      exact add_le_add h1 h2

lemma int_norm_strandVel_chunk_le_of_bound_512 (isOuter : Bool)
    (s0s : List Int) (k nEnd : ℕ) (B : Nat)
    (hlen : k + s0s.length = nEnd) (hn : nEnd ≤ 512)
    (hc : allPos s0s = true ∧ sumCellLen512 isOuter k s0s ≤ (B : Int)) :
    ∫ u in ((2 * (k : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((nEnd : ℕ) : ℝ)) * Real.pi / (512 : ℝ)),
      ‖strandVel isOuter 1 u‖ ≤ (B : ℝ) / scaleR := by
  have h1 := int_norm_strandVel_chunk_le_512 isOuter s0s k (by omega) hc.1
  rw [hlen] at h1
  have h2 : (sumCellLen512 isOuter k s0s : ℝ) ≤ (B : ℝ) := by
    have := (Int.cast_le (R := ℝ)).mpr hc.2
    simpa only [Int.cast_natCast] using this
  exact h1.trans (div_le_div_of_nonneg_right h2 scaleR_pos.le)

end TightKnotC22b
