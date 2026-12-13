module

public import C22b.CertParams
public import C22b.Thickness
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv


@[expose] public section

open Real MeasureTheory Finset

namespace TightKnotC22b

noncomputable def fourierCos (a0 : Int) (as : List Int) (u : ℝ) : ℝ :=
  (a0 : ℝ) / (D11 : ℝ) +
    ∑ k ∈ Finset.range as.length, ((as.getD k 0 : Int) : ℝ) / (D11 : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * u)

noncomputable def fourierCosDeriv (as : List Int) (u : ℝ) : ℝ :=
  -∑ k ∈ Finset.range as.length,
    ((k + 1 : ℕ) : ℝ) * (((as.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.sin (((k + 1 : ℕ) : ℝ) * u)

noncomputable def fourierCosDeriv2 (as : List Int) (u : ℝ) : ℝ :=
  -∑ k ∈ Finset.range as.length,
    (((k + 1 : ℕ) : ℝ) ^ 2) * (((as.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * u)

noncomputable def fourierSin (bs : List Int) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range bs.length, ((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ) * Real.sin (((k + 1 : ℕ) : ℝ) * u)

noncomputable def fourierSinDeriv (bs : List Int) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range bs.length,
    ((k + 1 : ℕ) : ℝ) * (((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * u)

noncomputable def fourierSinDeriv2 (bs : List Int) (u : ℝ) : ℝ :=
  -∑ k ∈ Finset.range bs.length,
    (((k + 1 : ℕ) : ℝ) ^ 2) * (((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.sin (((k + 1 : ℕ) : ℝ) * u)

lemma hasDerivAt_fourierCos (a0 : Int) (as : List Int) (u : ℝ) :
    HasDerivAt (fourierCos a0 as) (fourierCosDeriv as u) u := by
  unfold fourierCos fourierCosDeriv
  have hsum : HasDerivAt
      (∑ k ∈ Finset.range as.length, fun x : ℝ =>
        ((as.getD k 0 : Int) : ℝ) / (D11 : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * x))
      (∑ k ∈ Finset.range as.length,
        -((k + 1 : ℕ) : ℝ) * (((as.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.sin (((k + 1 : ℕ) : ℝ) * u)) u := by
    apply HasDerivAt.sum; intro k _
    have h1 : HasDerivAt (fun x : ℝ => ((k + 1 : ℕ) : ℝ) * x) ((k + 1 : ℕ) : ℝ) u := by
      simpa using (hasDerivAt_id u).const_mul ((k + 1 : ℕ) : ℝ)
    have h2 := h1.cos.const_mul (((as.getD k 0 : Int) : ℝ) / (D11 : ℝ))
    convert h2 using 1; ring
  have hfn : (∑ k ∈ Finset.range as.length, fun x : ℝ =>
      ((as.getD k 0 : Int) : ℝ) / (D11 : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * x)) =
      fun x => ∑ k ∈ Finset.range as.length,
        ((as.getD k 0 : Int) : ℝ) / (D11 : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * x) := by ext x; simp
  rw [hfn] at hsum
  have hadd := (hasDerivAt_const u ((a0 : ℝ) / (D11 : ℝ))).add hsum
  convert hadd using 1
  rw [zero_add, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro k _; ring

lemma hasDerivAt_fourierCosDeriv (as : List Int) (u : ℝ) :
    HasDerivAt (fourierCosDeriv as) (fourierCosDeriv2 as u) u := by
  unfold fourierCosDeriv fourierCosDeriv2
  have hsum : HasDerivAt
      (∑ k ∈ Finset.range as.length, fun x : ℝ =>
        ((k + 1 : ℕ) : ℝ) * (((as.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.sin (((k + 1 : ℕ) : ℝ) * x))
      (∑ k ∈ Finset.range as.length,
        (((k + 1 : ℕ) : ℝ) ^ 2) * (((as.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * u)) u := by
    apply HasDerivAt.sum; intro k _
    have h1 : HasDerivAt (fun x : ℝ => ((k + 1 : ℕ) : ℝ) * x) ((k + 1 : ℕ) : ℝ) u := by
      simpa using (hasDerivAt_id u).const_mul ((k + 1 : ℕ) : ℝ)
    have h2 := h1.sin.const_mul (((k + 1 : ℕ) : ℝ) * (((as.getD k 0 : Int) : ℝ) / (D11 : ℝ)))
    convert h2 using 1; ring
  have hfn : (∑ k ∈ Finset.range as.length, fun x : ℝ =>
      ((k + 1 : ℕ) : ℝ) * (((as.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.sin (((k + 1 : ℕ) : ℝ) * x)) =
      fun x => ∑ k ∈ Finset.range as.length,
        ((k + 1 : ℕ) : ℝ) * (((as.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.sin (((k + 1 : ℕ) : ℝ) * x) := by
    ext x; simp
  rw [hfn] at hsum
  exact hsum.neg

lemma hasDerivAt_fourierSin (bs : List Int) (u : ℝ) :
    HasDerivAt (fourierSin bs) (fourierSinDeriv bs u) u := by
  unfold fourierSin fourierSinDeriv
  have hsum : HasDerivAt
      (∑ k ∈ Finset.range bs.length, fun x : ℝ =>
        ((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ) * Real.sin (((k + 1 : ℕ) : ℝ) * x))
      (∑ k ∈ Finset.range bs.length,
        ((k + 1 : ℕ) : ℝ) * (((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * u)) u := by
    apply HasDerivAt.sum; intro k _
    have h1 : HasDerivAt (fun x : ℝ => ((k + 1 : ℕ) : ℝ) * x) ((k + 1 : ℕ) : ℝ) u := by
      simpa using (hasDerivAt_id u).const_mul ((k + 1 : ℕ) : ℝ)
    have h2 := h1.sin.const_mul (((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ))
    convert h2 using 1; ring
  have hfn : (∑ k ∈ Finset.range bs.length, fun x : ℝ =>
      ((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ) * Real.sin (((k + 1 : ℕ) : ℝ) * x)) =
      fun x => ∑ k ∈ Finset.range bs.length,
        ((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ) * Real.sin (((k + 1 : ℕ) : ℝ) * x) := by ext x; simp
  rwa [hfn] at hsum

lemma hasDerivAt_fourierSinDeriv (bs : List Int) (u : ℝ) :
    HasDerivAt (fourierSinDeriv bs) (fourierSinDeriv2 bs u) u := by
  unfold fourierSinDeriv fourierSinDeriv2
  have hsum : HasDerivAt
      (∑ k ∈ Finset.range bs.length, fun x : ℝ =>
        ((k + 1 : ℕ) : ℝ) * (((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * x))
      (∑ k ∈ Finset.range bs.length,
        -(((k + 1 : ℕ) : ℝ) ^ 2) * (((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.sin (((k + 1 : ℕ) : ℝ) * u)) u := by
    apply HasDerivAt.sum; intro k _
    have h1 : HasDerivAt (fun x : ℝ => ((k + 1 : ℕ) : ℝ) * x) ((k + 1 : ℕ) : ℝ) u := by
      simpa using (hasDerivAt_id u).const_mul ((k + 1 : ℕ) : ℝ)
    have h2 := h1.cos.const_mul (((k + 1 : ℕ) : ℝ) * (((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ)))
    convert h2 using 1; ring
  have hfn : (∑ k ∈ Finset.range bs.length, fun x : ℝ =>
      ((k + 1 : ℕ) : ℝ) * (((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * x)) =
      fun x => ∑ k ∈ Finset.range bs.length,
        ((k + 1 : ℕ) : ℝ) * (((bs.getD k 0 : Int) : ℝ) / (D11 : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * x) := by
    ext x; simp
  rw [hfn] at hsum
  convert hsum using 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro k _; ring


def strandA0 (isOuter : Bool) : Int := if isOuter then aOut0 else aIn0
def strandAs (isOuter : Bool) : List Int := if isOuter then aOutTail else aInTail
def strandBs (isOuter : Bool) : List Int := if isOuter then bOutNums else bInNums
def strandTs (isOuter : Bool) : List Int := if isOuter then tOutNums else tInNums

noncomputable def strandRad (isOuter : Bool) (u : ℝ) : ℝ :=
  cR - fourierCos (strandA0 isOuter) (strandAs isOuter) u

noncomputable def strandTan (isOuter : Bool) (u : ℝ) : ℝ :=
  chs * fourierSin (strandBs isOuter) u - cRs * fourierSin (strandTs isOuter) u

noncomputable def strandRad' (isOuter : Bool) (u : ℝ) : ℝ :=
  -fourierCosDeriv (strandAs isOuter) u

noncomputable def strandTan' (isOuter : Bool) (u : ℝ) : ℝ :=
  chs * fourierSinDeriv (strandBs isOuter) u - cRs * fourierSinDeriv (strandTs isOuter) u

noncomputable def strandRad'' (isOuter : Bool) (u : ℝ) : ℝ :=
  -fourierCosDeriv2 (strandAs isOuter) u

noncomputable def strandTan'' (isOuter : Bool) (u : ℝ) : ℝ :=
  chs * fourierSinDeriv2 (strandBs isOuter) u - cRs * fourierSinDeriv2 (strandTs isOuter) u

noncomputable def strandX (isOuter : Bool) (cs : Int) (u : ℝ) : ℝ :=
  let t := u * cinvN
  clam * (cs : ℝ) * (strandRad isOuter u * Real.cos t + strandTan isOuter u * Real.sin t)

noncomputable def strandY (isOuter : Bool) (cs : Int) (u : ℝ) : ℝ :=
  let t := u * cinvN
  clam * (cs : ℝ) * (-strandRad isOuter u * Real.sin t + strandTan isOuter u * Real.cos t)

noncomputable def strandZ (isOuter : Bool) (u : ℝ) : ℝ :=
  clam * (ch * (u * cinvN) + cRs * fourierSin (strandBs isOuter) u + chs * fourierSin (strandTs isOuter) u)

noncomputable def strandVX (isOuter : Bool) (cs : Int) (u : ℝ) : ℝ :=
  let t := u * cinvN
  let dR := strandRad' isOuter u + cinvN * strandTan isOuter u
  let dT := strandTan' isOuter u - cinvN * strandRad isOuter u
  clam * (cs : ℝ) * (dR * Real.cos t + dT * Real.sin t)

noncomputable def strandVY (isOuter : Bool) (cs : Int) (u : ℝ) : ℝ :=
  let t := u * cinvN
  let dR := strandRad' isOuter u + cinvN * strandTan isOuter u
  let dT := strandTan' isOuter u - cinvN * strandRad isOuter u
  clam * (cs : ℝ) * (-dR * Real.sin t + dT * Real.cos t)

noncomputable def strandVZ (isOuter : Bool) (u : ℝ) : ℝ :=
  clam * (ch * cinvN + cRs * fourierSinDeriv (strandBs isOuter) u + chs * fourierSinDeriv (strandTs isOuter) u)

noncomputable def strandAX (isOuter : Bool) (cs : Int) (u : ℝ) : ℝ :=
  let t := u * cinvN
  let ddR := strandRad'' isOuter u + 2 * cinvN * strandTan' isOuter u - cinvN ^ 2 * strandRad isOuter u
  let ddT := strandTan'' isOuter u - 2 * cinvN * strandRad' isOuter u - cinvN ^ 2 * strandTan isOuter u
  clam * (cs : ℝ) * (ddR * Real.cos t + ddT * Real.sin t)

noncomputable def strandAY (isOuter : Bool) (cs : Int) (u : ℝ) : ℝ :=
  let t := u * cinvN
  let ddR := strandRad'' isOuter u + 2 * cinvN * strandTan' isOuter u - cinvN ^ 2 * strandRad isOuter u
  let ddT := strandTan'' isOuter u - 2 * cinvN * strandRad' isOuter u - cinvN ^ 2 * strandTan isOuter u
  clam * (cs : ℝ) * (-ddR * Real.sin t + ddT * Real.cos t)

noncomputable def strandAZ (isOuter : Bool) (u : ℝ) : ℝ :=
  clam * (cRs * fourierSinDeriv2 (strandBs isOuter) u + chs * fourierSinDeriv2 (strandTs isOuter) u)

noncomputable def strandPos (isOuter : Bool) (cs : Int) (u : ℝ) : R3 :=
  WithLp.toLp 2 ![strandX isOuter cs u, strandY isOuter cs u, strandZ isOuter u]

noncomputable def strandVel (isOuter : Bool) (cs : Int) (u : ℝ) : R3 :=
  WithLp.toLp 2 ![strandVX isOuter cs u, strandVY isOuter cs u, strandVZ isOuter u]

noncomputable def strandAcc (isOuter : Bool) (cs : Int) (u : ℝ) : R3 :=
  WithLp.toLp 2 ![strandAX isOuter cs u, strandAY isOuter cs u, strandAZ isOuter u]

lemma hasDerivAt_strandRad (isOuter : Bool) (u : ℝ) :
    HasDerivAt (strandRad isOuter) (strandRad' isOuter u) u := by
  unfold strandRad strandRad'
  have h := (hasDerivAt_const u cR).sub (hasDerivAt_fourierCos (strandA0 isOuter) (strandAs isOuter) u)
  convert h using 1; ring

lemma hasDerivAt_strandRad' (isOuter : Bool) (u : ℝ) :
    HasDerivAt (strandRad' isOuter) (strandRad'' isOuter u) u :=
  (hasDerivAt_fourierCosDeriv (strandAs isOuter) u).neg

lemma hasDerivAt_strandTan (isOuter : Bool) (u : ℝ) :
    HasDerivAt (strandTan isOuter) (strandTan' isOuter u) u :=
  ((hasDerivAt_fourierSin (strandBs isOuter) u).const_mul chs).sub
    ((hasDerivAt_fourierSin (strandTs isOuter) u).const_mul cRs)

lemma hasDerivAt_strandTan' (isOuter : Bool) (u : ℝ) :
    HasDerivAt (strandTan' isOuter) (strandTan'' isOuter u) u :=
  ((hasDerivAt_fourierSinDeriv (strandBs isOuter) u).const_mul chs).sub
    ((hasDerivAt_fourierSinDeriv (strandTs isOuter) u).const_mul cRs)

lemma hasDerivAt_strandX (isOuter : Bool) (cs : Int) (u : ℝ) :
    HasDerivAt (strandX isOuter cs) (strandVX isOuter cs u) u := by
  unfold strandX strandVX
  have ht : HasDerivAt (fun x : ℝ => x * cinvN) cinvN u := by simpa using (hasDerivAt_id u).mul_const cinvN
  have h1 := ((hasDerivAt_strandRad isOuter u).mul ht.cos).add ((hasDerivAt_strandTan isOuter u).mul ht.sin)
  convert h1.const_mul (clam * (cs : ℝ)) using 1; ring

lemma hasDerivAt_strandY (isOuter : Bool) (cs : Int) (u : ℝ) :
    HasDerivAt (strandY isOuter cs) (strandVY isOuter cs u) u := by
  unfold strandY strandVY
  have ht : HasDerivAt (fun x : ℝ => x * cinvN) cinvN u := by simpa using (hasDerivAt_id u).mul_const cinvN
  have h1 := ((hasDerivAt_strandRad isOuter u).neg.mul ht.sin).add ((hasDerivAt_strandTan isOuter u).mul ht.cos)
  convert h1.const_mul (clam * (cs : ℝ)) using 1; simp only [Pi.neg_apply]; ring

lemma hasDerivAt_strandZ (isOuter : Bool) (u : ℝ) :
    HasDerivAt (strandZ isOuter) (strandVZ isOuter u) u := by
  unfold strandZ strandVZ
  have ht : HasDerivAt (fun x : ℝ => ch * (x * cinvN)) (ch * cinvN) u := by
    have h1 : HasDerivAt (fun x : ℝ => x * cinvN) cinvN u := by simpa using (hasDerivAt_id u).mul_const cinvN
    exact h1.const_mul ch
  have h1 := (ht.add ((hasDerivAt_fourierSin (strandBs isOuter) u).const_mul cRs)).add
    ((hasDerivAt_fourierSin (strandTs isOuter) u).const_mul chs)
  exact h1.const_mul clam

lemma hasDerivAt_strandVX (isOuter : Bool) (cs : Int) (u : ℝ) :
    HasDerivAt (strandVX isOuter cs) (strandAX isOuter cs u) u := by
  unfold strandVX strandAX
  have ht : HasDerivAt (fun x : ℝ => x * cinvN) cinvN u := by simpa using (hasDerivAt_id u).mul_const cinvN
  have hdR : HasDerivAt (fun x => strandRad' isOuter x + cinvN * strandTan isOuter x)
      (strandRad'' isOuter u + cinvN * strandTan' isOuter u) u :=
    (hasDerivAt_strandRad' isOuter u).add ((hasDerivAt_strandTan isOuter u).const_mul cinvN)
  have hdT : HasDerivAt (fun x => strandTan' isOuter x - cinvN * strandRad isOuter x)
      (strandTan'' isOuter u - cinvN * strandRad' isOuter u) u :=
    (hasDerivAt_strandTan' isOuter u).sub ((hasDerivAt_strandRad isOuter u).const_mul cinvN)
  have h1 := (hdR.mul ht.cos).add (hdT.mul ht.sin)
  convert h1.const_mul (clam * (cs : ℝ)) using 1; ring

lemma hasDerivAt_strandVY (isOuter : Bool) (cs : Int) (u : ℝ) :
    HasDerivAt (strandVY isOuter cs) (strandAY isOuter cs u) u := by
  unfold strandVY strandAY
  have ht : HasDerivAt (fun x : ℝ => x * cinvN) cinvN u := by simpa using (hasDerivAt_id u).mul_const cinvN
  have hdR : HasDerivAt (fun x => strandRad' isOuter x + cinvN * strandTan isOuter x)
      (strandRad'' isOuter u + cinvN * strandTan' isOuter u) u :=
    (hasDerivAt_strandRad' isOuter u).add ((hasDerivAt_strandTan isOuter u).const_mul cinvN)
  have hdT : HasDerivAt (fun x => strandTan' isOuter x - cinvN * strandRad isOuter x)
      (strandTan'' isOuter u - cinvN * strandRad' isOuter u) u :=
    (hasDerivAt_strandTan' isOuter u).sub ((hasDerivAt_strandRad isOuter u).const_mul cinvN)
  have h1 := (hdR.neg.mul ht.sin).add (hdT.mul ht.cos)
  convert h1.const_mul (clam * (cs : ℝ)) using 1; simp only [Pi.neg_apply]; ring

lemma hasDerivAt_strandVZ (isOuter : Bool) (u : ℝ) :
    HasDerivAt (strandVZ isOuter) (strandAZ isOuter u) u := by
  unfold strandVZ strandAZ
  have h0 : HasDerivAt (fun _ : ℝ => ch * cinvN) 0 u := hasDerivAt_const u _
  have h1 := (h0.add ((hasDerivAt_fourierSinDeriv (strandBs isOuter) u).const_mul cRs)).add
    ((hasDerivAt_fourierSinDeriv (strandTs isOuter) u).const_mul chs)
  convert h1.const_mul clam using 1; ring

lemma fourierCos_add_int_two_pi (a0 : Int) (as : List Int) (u : ℝ) (k : Int) :
    fourierCos a0 as (u + (k : ℝ) * (2 * Real.pi)) = fourierCos a0 as u := by
  unfold fourierCos; congr 1
  apply Finset.sum_congr rfl; intro j _; congr 1
  have harg : ((j + 1 : ℕ) : ℝ) * (u + (k : ℝ) * (2 * Real.pi)) =
      ((j + 1 : ℕ) : ℝ) * u + (((j + 1 : Int) * k : Int) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [harg, Real.cos_add_int_mul_two_pi]

lemma fourierSin_add_int_two_pi (bs : List Int) (u : ℝ) (k : Int) :
    fourierSin bs (u + (k : ℝ) * (2 * Real.pi)) = fourierSin bs u := by
  unfold fourierSin
  apply Finset.sum_congr rfl; intro j _; congr 1
  have harg : ((j + 1 : ℕ) : ℝ) * (u + (k : ℝ) * (2 * Real.pi)) =
      ((j + 1 : ℕ) : ℝ) * u + (((j + 1 : Int) * k : Int) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [harg, Real.sin_add_int_mul_two_pi]

lemma dist_sq_strand_shift (o1 o2 : Bool) (c1 c2 : Int) (u1 u2 : ℝ) (k : Int) :
    ‖strandPos o1 c1 (u1 + (k : ℝ) * (2 * Real.pi)) - strandPos o2 c2 (u2 + (k : ℝ) * (2 * Real.pi))‖ ^ 2 =
      ‖strandPos o1 c1 u1 - strandPos o2 c2 u2‖ ^ 2 := by
  rw [norm_sq_R3, norm_sq_R3]
  simp only [PiLp.sub_apply, strandPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hR1 : strandRad o1 (u1 + (k : ℝ) * (2 * Real.pi)) = strandRad o1 u1 := by
    unfold strandRad; rw [fourierCos_add_int_two_pi]
  have hR2 : strandRad o2 (u2 + (k : ℝ) * (2 * Real.pi)) = strandRad o2 u2 := by
    unfold strandRad; rw [fourierCos_add_int_two_pi]
  have hT1 : strandTan o1 (u1 + (k : ℝ) * (2 * Real.pi)) = strandTan o1 u1 := by
    unfold strandTan; rw [fourierSin_add_int_two_pi, fourierSin_add_int_two_pi]
  have hT2 : strandTan o2 (u2 + (k : ℝ) * (2 * Real.pi)) = strandTan o2 u2 := by
    unfold strandTan; rw [fourierSin_add_int_two_pi, fourierSin_add_int_two_pi]
  have hz : strandZ o1 (u1 + (k : ℝ) * (2 * Real.pi)) - strandZ o2 (u2 + (k : ℝ) * (2 * Real.pi)) =
      strandZ o1 u1 - strandZ o2 u2 := by
    unfold strandZ
    rw [fourierSin_add_int_two_pi, fourierSin_add_int_two_pi,
        fourierSin_add_int_two_pi, fourierSin_add_int_two_pi]
    ring
  rw [hz]
  congr 1
  let δ : ℝ := (k : ℝ) * (2 * Real.pi) * cinvN
  have hxy : ∀ (o : Bool) (c : Int) (u : ℝ),
      strandX o c (u + (k : ℝ) * (2 * Real.pi)) =
        strandX o c u * Real.cos δ + strandY o c u * Real.sin δ ∧
      strandY o c (u + (k : ℝ) * (2 * Real.pi)) =
        -strandX o c u * Real.sin δ + strandY o c u * Real.cos δ := by
    intro o c u
    unfold strandX strandY; dsimp only
    have hR : strandRad o (u + (k : ℝ) * (2 * Real.pi)) = strandRad o u := by
      unfold strandRad; rw [fourierCos_add_int_two_pi]
    have hT : strandTan o (u + (k : ℝ) * (2 * Real.pi)) = strandTan o u := by
      unfold strandTan; rw [fourierSin_add_int_two_pi, fourierSin_add_int_two_pi]
    rw [hR, hT, show (u + (k : ℝ) * (2 * Real.pi)) * cinvN = u * cinvN + δ by dsimp only [δ]; ring,
        Real.cos_add, Real.sin_add]
    constructor <;> ring
  rw [(hxy o1 c1 u1).1, (hxy o2 c2 u2).1, (hxy o1 c1 u1).2, (hxy o2 c2 u2).2]
  have hcs : Real.cos δ ^ 2 + Real.sin δ ^ 2 = 1 := Real.cos_sq_add_sin_sq δ
  linear_combination ((strandX o1 c1 u1 - strandX o2 c2 u2) ^ 2 +
    (strandY o1 c1 u1 - strandY o2 c2 u2) ^ 2) * hcs

lemma strand_zero_bdy (isOuter : Bool) (cs : Int) :
    strandY isOuter cs 0 = 0 ∧ strandZ isOuter 0 = 0 ∧ strandVX isOuter cs 0 = 0 := by
  have hsin0 : ∀ bs : List Int, fourierSin bs 0 = 0 := by
    intro bs; unfold fourierSin; apply Finset.sum_eq_zero; intro k _; simp
  have hcd0 : ∀ as : List Int, fourierCosDeriv as 0 = 0 := by
    intro as; unfold fourierCosDeriv; rw [neg_eq_zero]; apply Finset.sum_eq_zero; intro k _; simp
  refine ⟨?_, ?_, ?_⟩
  · unfold strandY strandTan; simp [hsin0]
  · unfold strandZ; simp [hsin0]
  · unfold strandVX strandRad' strandTan; simp [hsin0, hcd0]


structure HarmAcc where
  A : Iv
  dA : Iv
  ddA : Iv
  B : Iv
  dB : Iv
  ddB : Iv
  T : Iv
  dT : Iv
  ddT : Iv

def evalHarmLoop (U : Iv) :
    ℕ → List Iv → List Iv → List Iv → HarmAcc → HarmAcc
  | _, [], _, _, acc => acc
  | _, _, [], _, acc => acc
  | _, _, _, [], acc => acc
  | k, ak :: aks, bk :: bks, tk :: tks, acc =>
    let kI : Int := (k : Int)
    let k2 : Int := kI * kI
    let (ck, sk) := cosSinIv (U.scaleInt kI)
    let acc' : HarmAcc := {
      A   := acc.A.add (ak.mul ck)
      dA  := acc.dA.sub ((ak.mul sk).scaleInt kI)
      ddA := acc.ddA.sub ((ak.mul ck).scaleInt k2)
      B   := acc.B.add (bk.mul sk)
      dB  := acc.dB.add ((bk.mul ck).scaleInt kI)
      ddB := acc.ddB.sub ((bk.mul sk).scaleInt k2)
      T   := acc.T.add (tk.mul sk)
      dT  := acc.dT.add ((tk.mul ck).scaleInt kI)
      ddT := acc.ddT.sub ((tk.mul sk).scaleInt k2)
    }
    evalHarmLoop U (k + 1) aks bks tks acc'

structure StrandIv where
  px : Iv
  py : Iv
  pz : Iv
  vx : Iv
  vy : Iv
  vz : Iv
  ax : Iv
  ay : Iv
  az : Iv
  rad : Iv

def evalStrandIv (isOuter : Bool) (cs : Int) (U : Iv) : StrandIv :=
  let T_iv := U.mul invN_iv
  let (ct, st) := cosSinIv T_iv
  let z0 := Iv.ofInt 0
  let a0Iv := Iv.ofRat (strandA0 isOuter) D11
  let init : HarmAcc := ⟨a0Iv, z0, z0, z0, z0, z0, z0, z0, z0⟩
  let h := evalHarmLoop U 1
    (if isOuter then aOutIv else aInIv)
    (if isOuter then bOutIv else bInIv)
    (if isOuter then tOutIv else tInIv)
    init
  let rad := R_iv.sub h.A
  let tan := (hs_iv.mul h.B).sub (Rs_iv.mul h.T)
  let rad' := h.dA.neg
  let tan' := (hs_iv.mul h.dB).sub (Rs_iv.mul h.dT)
  let rad'' := h.ddA.neg
  let tan'' := (hs_iv.mul h.ddB).sub (Rs_iv.mul h.ddT)
  let lamCs := lam_iv.scaleInt cs
  let px := lamCs.mul ((rad.mul ct).add (tan.mul st))
  let py := lamCs.mul ((rad.neg.mul st).add (tan.mul ct))
  let pz := lam_iv.mul (((h_iv.mul T_iv).add (Rs_iv.mul h.B)).add (hs_iv.mul h.T))
  let dR := rad'.add (invN_iv.mul tan)
  let dT := tan'.sub (invN_iv.mul rad)
  let vx := lamCs.mul ((dR.mul ct).add (dT.mul st))
  let vy := lamCs.mul ((dR.neg.mul st).add (dT.mul ct))
  let vz := lam_iv.mul (((h_iv.mul invN_iv).add (Rs_iv.mul h.dB)).add (hs_iv.mul h.dT))
  let ddR := (rad''.add ((invN_iv.mul tan').scaleInt 2)).sub (invN2_iv.mul rad)
  let ddT := (tan''.sub ((invN_iv.mul rad').scaleInt 2)).sub (invN2_iv.mul tan)
  let ax := lamCs.mul ((ddR.mul ct).add (ddT.mul st))
  let ay := lamCs.mul ((ddR.neg.mul st).add (ddT.mul ct))
  let az := lam_iv.mul ((Rs_iv.mul h.ddB).add (hs_iv.mul h.ddT))
  ⟨px, py, pz, vx, vy, vz, ax, ay, az, rad⟩

lemma taylor2_lower_bound {f f' f'' : ℝ → ℝ} {m : ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (hf''_cont : ContinuousOn f'' (Set.Icc 0 1))
    (hm : ∀ t ∈ Set.Icc (0 : ℝ) 1, m ≤ f'' t) :
    f 0 + f' 0 + m / 2 ≤ f 1 := by
  have hstep1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, f' 0 + m * t ≤ f' t := by
    intro t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hf' s (by rw [Set.uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩))
      ((hf''_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    have hmono : ∫ _s in (0 : ℝ)..t, m ≤ ∫ s in (0 : ℝ)..t, f'' s := by
      apply intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const
        ((hf''_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      intro s hs; exact hm s ⟨hs.1, hs.2.trans ht.2⟩
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    linarith
  have hf'_cont : ContinuousOn f' (Set.Icc 0 1) :=
    fun t ht => (hf' t ht).continuousAt.continuousWithinAt
  have hftc0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hf t (by rwa [Set.uIcc_of_le zero_le_one] at ht))
    (hf'_cont.intervalIntegrable_of_Icc zero_le_one)
  have hmono0 : ∫ t in (0 : ℝ)..1, (f' 0 + m * t) ≤ ∫ t in (0 : ℝ)..1, f' t := by
    apply intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
      (hf'_cont.intervalIntegrable_of_Icc zero_le_one)
    exact hstep1
  have hcalc : ∫ t in (0 : ℝ)..1, (f' 0 + m * t) = f' 0 + m / 2 := by
    have hadd := intervalIntegral.integral_add (f := fun _ : ℝ => f' 0) (g := fun t : ℝ => m * t)
      (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume)
      intervalIntegrable_const ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
    rw [hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_id]
    norm_num; ring
  linarith


def StrandIv.Mem (u : ℝ) (isOuter : Bool) (cs : Int) (S : StrandIv) : Prop :=
  S.px.Mem (strandX isOuter cs u) ∧ S.py.Mem (strandY isOuter cs u) ∧ S.pz.Mem (strandZ isOuter u) ∧
  S.vx.Mem (strandVX isOuter cs u) ∧ S.vy.Mem (strandVY isOuter cs u) ∧ S.vz.Mem (strandVZ isOuter u) ∧
  S.ax.Mem (strandAX isOuter cs u) ∧ S.ay.Mem (strandAY isOuter cs u) ∧ S.az.Mem (strandAZ isOuter u) ∧
  S.rad.Mem (strandRad isOuter u)

private lemma mem_evalHarmLoop {u : ℝ} {U : Iv} (hU : U.Mem u) :
    ∀ (k : ℕ) (as bs ts : List Int) (acc : HarmAcc)
      (vA vdA vddA vB vdB vddB vT vdT vddT : ℝ),
      as.length = bs.length → as.length = ts.length →
      acc.A.Mem vA → acc.dA.Mem vdA → acc.ddA.Mem vddA →
      acc.B.Mem vB → acc.dB.Mem vdB → acc.ddB.Mem vddB →
      acc.T.Mem vT → acc.dT.Mem vdT → acc.ddT.Mem vddT →
      let res := evalHarmLoop U k
        (as.map (fun p => Iv.ofRat p D11)) (bs.map (fun p => Iv.ofRat p D11))
        (ts.map (fun p => Iv.ofRat p D11)) acc
      res.A.Mem (vA + ∑ j ∈ Finset.range as.length, ((as.getD j 0 : Int) : ℝ) / (D11 : ℝ) * Real.cos (((k + j : ℕ) : ℝ) * u)) ∧
      res.dA.Mem (vdA - ∑ j ∈ Finset.range as.length, ((k + j : ℕ) : ℝ) * (((as.getD j 0 : Int) : ℝ) / (D11 : ℝ)) * Real.sin (((k + j : ℕ) : ℝ) * u)) ∧
      res.ddA.Mem (vddA - ∑ j ∈ Finset.range as.length, (((k + j : ℕ) : ℝ) ^ 2) * (((as.getD j 0 : Int) : ℝ) / (D11 : ℝ)) * Real.cos (((k + j : ℕ) : ℝ) * u)) ∧
      res.B.Mem (vB + ∑ j ∈ Finset.range bs.length, ((bs.getD j 0 : Int) : ℝ) / (D11 : ℝ) * Real.sin (((k + j : ℕ) : ℝ) * u)) ∧
      res.dB.Mem (vdB + ∑ j ∈ Finset.range bs.length, ((k + j : ℕ) : ℝ) * (((bs.getD j 0 : Int) : ℝ) / (D11 : ℝ)) * Real.cos (((k + j : ℕ) : ℝ) * u)) ∧
      res.ddB.Mem (vddB - ∑ j ∈ Finset.range bs.length, (((k + j : ℕ) : ℝ) ^ 2) * (((bs.getD j 0 : Int) : ℝ) / (D11 : ℝ)) * Real.sin (((k + j : ℕ) : ℝ) * u)) ∧
      res.T.Mem (vT + ∑ j ∈ Finset.range ts.length, ((ts.getD j 0 : Int) : ℝ) / (D11 : ℝ) * Real.sin (((k + j : ℕ) : ℝ) * u)) ∧
      res.dT.Mem (vdT + ∑ j ∈ Finset.range ts.length, ((k + j : ℕ) : ℝ) * (((ts.getD j 0 : Int) : ℝ) / (D11 : ℝ)) * Real.cos (((k + j : ℕ) : ℝ) * u)) ∧
      res.ddT.Mem (vddT - ∑ j ∈ Finset.range ts.length, (((k + j : ℕ) : ℝ) ^ 2) * (((ts.getD j 0 : Int) : ℝ) / (D11 : ℝ)) * Real.sin (((k + j : ℕ) : ℝ) * u))
  | _, [], [], [], _, _, _, _, _, _, _, _, _, _, _, _, hA, hdA, hddA, hB, hdB, hddB, hT, hdT, hddT => by
      simpa [evalHarmLoop] using ⟨hA, hdA, hddA, hB, hdB, hddB, hT, hdT, hddT⟩
  | _, [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _, _ => by simp at h1
  | _, [], [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, h2, _, _, _, _, _, _, _, _, _ => by simp at h2
  | _, _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _, _ => by simp at h1
  | _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, h2, _, _, _, _, _, _, _, _, _ => by simp at h2
  | k, a :: as, b :: bs, t :: ts, acc, vA, vdA, vddA, vB, vdB, vddB, vT, vdT, vddT,
    h1, h2, hA, hdA, hddA, hB, hdB, hddB, hT, hdT, hddT => by
      simp only [List.length_cons, Nat.succ.injEq] at h1 h2
      have hD : 0 < D11 := by decide
      have ha : (Iv.ofRat a D11).Mem ((a : ℝ) / (D11 : ℝ)) := Iv.mem_ofRat a hD
      have hb : (Iv.ofRat b D11).Mem ((b : ℝ) / (D11 : ℝ)) := Iv.mem_ofRat b hD
      have ht : (Iv.ofRat t D11).Mem ((t : ℝ) / (D11 : ℝ)) := Iv.mem_ofRat t hD
      set kI : Int := (k : Int)
      set k2 : Int := kI * kI
      have hku : (U.scaleInt kI).Mem ((k : ℝ) * u) := by
        simpa [kI] using Iv.mem_scaleInt kI hU
      have ⟨hck, hsk⟩ := mem_cosSinIv hku
      set ck := (cosSinIv (U.scaleInt kI)).1
      set sk := (cosSinIv (U.scaleInt kI)).2
      have hA' := Iv.mem_add hA (Iv.mem_mul ha hck)
      have hdA' : (acc.dA.sub (((Iv.ofRat a D11).mul sk).scaleInt kI)).Mem
          (vdA - (k : ℝ) * ((a : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u)) := by
        have := Iv.mem_sub hdA (Iv.mem_scaleInt kI (Iv.mem_mul ha hsk))
        convert this using 1; dsimp only [kI]; push_cast; ring
      have hddA' : (acc.ddA.sub (((Iv.ofRat a D11).mul ck).scaleInt k2)).Mem
          (vddA - ((k : ℝ) ^ 2) * ((a : ℝ) / (D11 : ℝ)) * Real.cos ((k : ℝ) * u)) := by
        have := Iv.mem_sub hddA (Iv.mem_scaleInt k2 (Iv.mem_mul ha hck))
        convert this using 1; dsimp only [k2, kI]; push_cast; ring
      have hB' := Iv.mem_add hB (Iv.mem_mul hb hsk)
      have hdB' : (acc.dB.add (((Iv.ofRat b D11).mul ck).scaleInt kI)).Mem
          (vdB + (k : ℝ) * ((b : ℝ) / (D11 : ℝ)) * Real.cos ((k : ℝ) * u)) := by
        have := Iv.mem_add hdB (Iv.mem_scaleInt kI (Iv.mem_mul hb hck))
        convert this using 1; dsimp only [kI]; push_cast; ring
      have hddB' : (acc.ddB.sub (((Iv.ofRat b D11).mul sk).scaleInt k2)).Mem
          (vddB - ((k : ℝ) ^ 2) * ((b : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u)) := by
        have := Iv.mem_sub hddB (Iv.mem_scaleInt k2 (Iv.mem_mul hb hsk))
        convert this using 1; dsimp only [k2, kI]; push_cast; ring
      have hT' := Iv.mem_add hT (Iv.mem_mul ht hsk)
      have hdT' : (acc.dT.add (((Iv.ofRat t D11).mul ck).scaleInt kI)).Mem
          (vdT + (k : ℝ) * ((t : ℝ) / (D11 : ℝ)) * Real.cos ((k : ℝ) * u)) := by
        have := Iv.mem_add hdT (Iv.mem_scaleInt kI (Iv.mem_mul ht hck))
        convert this using 1; dsimp only [kI]; push_cast; ring
      have hddT' : (acc.ddT.sub (((Iv.ofRat t D11).mul sk).scaleInt k2)).Mem
          (vddT - ((k : ℝ) ^ 2) * ((t : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u)) := by
        have := Iv.mem_sub hddT (Iv.mem_scaleInt k2 (Iv.mem_mul ht hsk))
        convert this using 1; dsimp only [k2, kI]; push_cast; ring
      set acc' : HarmAcc := {
        A   := acc.A.add ((Iv.ofRat a D11).mul ck)
        dA  := acc.dA.sub (((Iv.ofRat a D11).mul sk).scaleInt kI)
        ddA := acc.ddA.sub (((Iv.ofRat a D11).mul ck).scaleInt k2)
        B   := acc.B.add ((Iv.ofRat b D11).mul sk)
        dB  := acc.dB.add (((Iv.ofRat b D11).mul ck).scaleInt kI)
        ddB := acc.ddB.sub (((Iv.ofRat b D11).mul sk).scaleInt k2)
        T   := acc.T.add ((Iv.ofRat t D11).mul sk)
        dT  := acc.dT.add (((Iv.ofRat t D11).mul ck).scaleInt kI)
        ddT := acc.ddT.sub (((Iv.ofRat t D11).mul sk).scaleInt k2)
      }
      have hih := mem_evalHarmLoop hU (k + 1) as bs ts acc'
        (vA + ((a : ℝ) / (D11 : ℝ)) * Real.cos ((k : ℝ) * u))
        (vdA - (k : ℝ) * ((a : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u))
        (vddA - ((k : ℝ) ^ 2) * ((a : ℝ) / (D11 : ℝ)) * Real.cos ((k : ℝ) * u))
        (vB + ((b : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u))
        (vdB + (k : ℝ) * ((b : ℝ) / (D11 : ℝ)) * Real.cos ((k : ℝ) * u))
        (vddB - ((k : ℝ) ^ 2) * ((b : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u))
        (vT + ((t : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u))
        (vdT + (k : ℝ) * ((t : ℝ) / (D11 : ℝ)) * Real.cos ((k : ℝ) * u))
        (vddT - ((k : ℝ) ^ 2) * ((t : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u))
        h1 h2 hA' hdA' hddA' hB' hdB' hddB' hT' hdT' hddT'
      have hstep : evalHarmLoop U k
          ((a :: as).map (fun p => Iv.ofRat p D11)) ((b :: bs).map (fun p => Iv.ofRat p D11))
          ((t :: ts).map (fun p => Iv.ofRat p D11)) acc =
          evalHarmLoop U (k + 1)
          (as.map (fun p => Iv.ofRat p D11)) (bs.map (fun p => Iv.ofRat p D11))
          (ts.map (fun p => Iv.ofRat p D11)) acc' := rfl
      dsimp only at hih ⊢
      rw [hstep, List.length_cons, List.length_cons, List.length_cons]
      have hshift : ∀ (L : List Int) (x : Int) (f : ℕ → Int → ℝ),
          ∑ j ∈ Finset.range (L.length + 1), f (k + j) ((x :: L).getD j 0) =
            f k x + ∑ j ∈ Finset.range L.length, f (k + 1 + j) (L.getD j 0) := by
        intro L x f
        rw [Finset.sum_range_succ', add_comm]
        simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ]
        congr 1; apply Finset.sum_congr rfl; intro j _
        rw [show k + (j + 1) = k + 1 + j by omega]
      rcases hih with ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have he : vA + ∑ j ∈ Finset.range (as.length + 1), ((a :: as).getD j 0 : ℝ) / (D11 : ℝ) * Real.cos (((k + j : ℕ) : ℝ) * u) =
            vA + (a : ℝ) / (D11 : ℝ) * Real.cos ((k : ℝ) * u) + ∑ j ∈ Finset.range as.length, (as.getD j 0 : ℝ) / (D11 : ℝ) * Real.cos (((k + 1 + j : ℕ) : ℝ) * u) := by
          rw [hshift as a (fun m c => ((c : Int) : ℝ) / (D11 : ℝ) * Real.cos ((m : ℝ) * u))]; ring
        exact he.symm ▸ i1
      · have he : vdA - ∑ j ∈ Finset.range (as.length + 1), ((k + j : ℕ) : ℝ) * (((a :: as).getD j 0 : ℝ) / (D11 : ℝ)) * Real.sin (((k + j : ℕ) : ℝ) * u) =
            vdA - (k : ℝ) * ((a : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u) - ∑ j ∈ Finset.range as.length, ((k + 1 + j : ℕ) : ℝ) * ((as.getD j 0 : ℝ) / (D11 : ℝ)) * Real.sin (((k + 1 + j : ℕ) : ℝ) * u) := by
          rw [hshift as a (fun m c => (m : ℝ) * (((c : Int) : ℝ) / (D11 : ℝ)) * Real.sin ((m : ℝ) * u))]; ring
        exact he.symm ▸ i2
      · have he : vddA - ∑ j ∈ Finset.range (as.length + 1), ((k + j : ℕ) : ℝ) ^ 2 * (((a :: as).getD j 0 : ℝ) / (D11 : ℝ)) * Real.cos (((k + j : ℕ) : ℝ) * u) =
            vddA - (k : ℝ) ^ 2 * ((a : ℝ) / (D11 : ℝ)) * Real.cos ((k : ℝ) * u) - ∑ j ∈ Finset.range as.length, ((k + 1 + j : ℕ) : ℝ) ^ 2 * ((as.getD j 0 : ℝ) / (D11 : ℝ)) * Real.cos (((k + 1 + j : ℕ) : ℝ) * u) := by
          rw [hshift as a (fun m c => ((m : ℝ) ^ 2) * (((c : Int) : ℝ) / (D11 : ℝ)) * Real.cos ((m : ℝ) * u))]; ring
        exact he.symm ▸ i3
      · have he : vB + ∑ j ∈ Finset.range (bs.length + 1), ((b :: bs).getD j 0 : ℝ) / (D11 : ℝ) * Real.sin (((k + j : ℕ) : ℝ) * u) =
            vB + (b : ℝ) / (D11 : ℝ) * Real.sin ((k : ℝ) * u) + ∑ j ∈ Finset.range bs.length, (bs.getD j 0 : ℝ) / (D11 : ℝ) * Real.sin (((k + 1 + j : ℕ) : ℝ) * u) := by
          rw [hshift bs b (fun m c => ((c : Int) : ℝ) / (D11 : ℝ) * Real.sin ((m : ℝ) * u))]; ring
        exact he.symm ▸ i4
      · have he : vdB + ∑ j ∈ Finset.range (bs.length + 1), ((k + j : ℕ) : ℝ) * (((b :: bs).getD j 0 : ℝ) / (D11 : ℝ)) * Real.cos (((k + j : ℕ) : ℝ) * u) =
            vdB + (k : ℝ) * ((b : ℝ) / (D11 : ℝ)) * Real.cos ((k : ℝ) * u) + ∑ j ∈ Finset.range bs.length, ((k + 1 + j : ℕ) : ℝ) * ((bs.getD j 0 : ℝ) / (D11 : ℝ)) * Real.cos (((k + 1 + j : ℕ) : ℝ) * u) := by
          rw [hshift bs b (fun m c => (m : ℝ) * (((c : Int) : ℝ) / (D11 : ℝ)) * Real.cos ((m : ℝ) * u))]; ring
        exact he.symm ▸ i5
      · have he : vddB - ∑ j ∈ Finset.range (bs.length + 1), ((k + j : ℕ) : ℝ) ^ 2 * (((b :: bs).getD j 0 : ℝ) / (D11 : ℝ)) * Real.sin (((k + j : ℕ) : ℝ) * u) =
            vddB - (k : ℝ) ^ 2 * ((b : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u) - ∑ j ∈ Finset.range bs.length, ((k + 1 + j : ℕ) : ℝ) ^ 2 * ((bs.getD j 0 : ℝ) / (D11 : ℝ)) * Real.sin (((k + 1 + j : ℕ) : ℝ) * u) := by
          rw [hshift bs b (fun m c => ((m : ℝ) ^ 2) * (((c : Int) : ℝ) / (D11 : ℝ)) * Real.sin ((m : ℝ) * u))]; ring
        exact he.symm ▸ i6
      · have he : vT + ∑ j ∈ Finset.range (ts.length + 1), ((t :: ts).getD j 0 : ℝ) / (D11 : ℝ) * Real.sin (((k + j : ℕ) : ℝ) * u) =
            vT + (t : ℝ) / (D11 : ℝ) * Real.sin ((k : ℝ) * u) + ∑ j ∈ Finset.range ts.length, (ts.getD j 0 : ℝ) / (D11 : ℝ) * Real.sin (((k + 1 + j : ℕ) : ℝ) * u) := by
          rw [hshift ts t (fun m c => ((c : Int) : ℝ) / (D11 : ℝ) * Real.sin ((m : ℝ) * u))]; ring
        exact he.symm ▸ i7
      · have he : vdT + ∑ j ∈ Finset.range (ts.length + 1), ((k + j : ℕ) : ℝ) * (((t :: ts).getD j 0 : ℝ) / (D11 : ℝ)) * Real.cos (((k + j : ℕ) : ℝ) * u) =
            vdT + (k : ℝ) * ((t : ℝ) / (D11 : ℝ)) * Real.cos ((k : ℝ) * u) + ∑ j ∈ Finset.range ts.length, ((k + 1 + j : ℕ) : ℝ) * ((ts.getD j 0 : ℝ) / (D11 : ℝ)) * Real.cos (((k + 1 + j : ℕ) : ℝ) * u) := by
          rw [hshift ts t (fun m c => (m : ℝ) * (((c : Int) : ℝ) / (D11 : ℝ)) * Real.cos ((m : ℝ) * u))]; ring
        exact he.symm ▸ i8
      · have he : vddT - ∑ j ∈ Finset.range (ts.length + 1), ((k + j : ℕ) : ℝ) ^ 2 * (((t :: ts).getD j 0 : ℝ) / (D11 : ℝ)) * Real.sin (((k + j : ℕ) : ℝ) * u) =
            vddT - (k : ℝ) ^ 2 * ((t : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u) - ∑ j ∈ Finset.range ts.length, ((k + 1 + j : ℕ) : ℝ) ^ 2 * ((ts.getD j 0 : ℝ) / (D11 : ℝ)) * Real.sin (((k + 1 + j : ℕ) : ℝ) * u) := by
          rw [hshift ts t (fun m c => ((m : ℝ) ^ 2) * (((c : Int) : ℝ) / (D11 : ℝ)) * Real.sin ((m : ℝ) * u))]; ring
        exact he.symm ▸ i9

lemma mem_evalStrandIv (isOuter : Bool) (cs : Int) {u : ℝ} {U : Iv} (hU : U.Mem u) :
    (evalStrandIv isOuter cs U).Mem u isOuter cs := by
  unfold evalStrandIv StrandIv.Mem
  dsimp only
  have hT_iv : (U.mul invN_iv).Mem (u * cinvN) := Iv.mem_mul hU mem_invN_iv
  have hcst := mem_cosSinIv hT_iv
  have hD : 0 < D11 := by decide
  have hz0 : (Iv.ofInt 0).Mem (0 : ℝ) := by simpa using Iv.mem_ofInt 0
  have ha0 : (Iv.ofRat (strandA0 isOuter) D11).Mem ((strandA0 isOuter : ℝ) / (D11 : ℝ)) :=
    Iv.mem_ofRat (strandA0 isOuter) hD
  have hlen1 : (strandAs isOuter).length = (strandBs isOuter).length := by cases isOuter <;> decide
  have hlen2 : (strandAs isOuter).length = (strandTs isOuter).length := by cases isOuter <;> decide
  have hmapA : (if isOuter then aOutIv else aInIv) = (strandAs isOuter).map (fun p => Iv.ofRat p D11) := by
    cases isOuter <;> rfl
  have hmapB : (if isOuter then bOutIv else bInIv) = (strandBs isOuter).map (fun p => Iv.ofRat p D11) := by
    cases isOuter <;> rfl
  have hmapT : (if isOuter then tOutIv else tInIv) = (strandTs isOuter).map (fun p => Iv.ofRat p D11) := by
    cases isOuter <;> rfl
  rw [hmapA, hmapB, hmapT]
  set h := evalHarmLoop U 1
    ((strandAs isOuter).map (fun p => Iv.ofRat p D11))
    ((strandBs isOuter).map (fun p => Iv.ofRat p D11))
    ((strandTs isOuter).map (fun p => Iv.ofRat p D11))
    ⟨Iv.ofRat (strandA0 isOuter) D11, Iv.ofInt 0, Iv.ofInt 0, Iv.ofInt 0, Iv.ofInt 0, Iv.ofInt 0, Iv.ofInt 0, Iv.ofInt 0, Iv.ofInt 0⟩
  have hharm := mem_evalHarmLoop hU 1
    (strandAs isOuter) (strandBs isOuter) (strandTs isOuter)
    ⟨Iv.ofRat (strandA0 isOuter) D11, Iv.ofInt 0, Iv.ofInt 0, Iv.ofInt 0, Iv.ofInt 0, Iv.ofInt 0, Iv.ofInt 0, Iv.ofInt 0, Iv.ofInt 0⟩
    ((strandA0 isOuter : ℝ) / (D11 : ℝ)) 0 0 0 0 0 0 0 0
    hlen1 hlen2 ha0 hz0 hz0 hz0 hz0 hz0 hz0 hz0 hz0
  rcases hharm with ⟨hA, hdA, hddA, hB, hdB, hddB, hT, hdT, hddT⟩
  have hA' : h.A.Mem (fourierCos (strandA0 isOuter) (strandAs isOuter) u) := by
    have he : fourierCos (strandA0 isOuter) (strandAs isOuter) u =
        (strandA0 isOuter : ℝ) / (D11 : ℝ) + ∑ j ∈ Finset.range (strandAs isOuter).length,
          ((strandAs isOuter).getD j 0 : ℝ) / (D11 : ℝ) * Real.cos (((1 + j : ℕ) : ℝ) * u) := by
      unfold fourierCos; congr 1; apply Finset.sum_congr rfl; intro j _
      rw [show ((1 + j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hA
  have hdA' : h.dA.Mem (fourierCosDeriv (strandAs isOuter) u) := by
    have he : fourierCosDeriv (strandAs isOuter) u =
        0 - ∑ j ∈ Finset.range (strandAs isOuter).length,
          ((1 + j : ℕ) : ℝ) * (((strandAs isOuter).getD j 0 : ℝ) / (D11 : ℝ)) * Real.sin (((1 + j : ℕ) : ℝ) * u) := by
      unfold fourierCosDeriv; rw [zero_sub]; congr 1; apply Finset.sum_congr rfl; intro j _
      rw [show ((1 + j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hdA
  have hddA' : h.ddA.Mem (fourierCosDeriv2 (strandAs isOuter) u) := by
    have he : fourierCosDeriv2 (strandAs isOuter) u =
        0 - ∑ j ∈ Finset.range (strandAs isOuter).length,
          ((1 + j : ℕ) : ℝ) ^ 2 * (((strandAs isOuter).getD j 0 : ℝ) / (D11 : ℝ)) * Real.cos (((1 + j : ℕ) : ℝ) * u) := by
      unfold fourierCosDeriv2; rw [zero_sub]; congr 1; apply Finset.sum_congr rfl; intro j _
      rw [show ((1 + j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hddA
  have hB' : h.B.Mem (fourierSin (strandBs isOuter) u) := by
    have he : fourierSin (strandBs isOuter) u =
        0 + ∑ j ∈ Finset.range (strandBs isOuter).length,
          ((strandBs isOuter).getD j 0 : ℝ) / (D11 : ℝ) * Real.sin (((1 + j : ℕ) : ℝ) * u) := by
      unfold fourierSin; rw [zero_add]; apply Finset.sum_congr rfl; intro j _
      rw [show ((1 + j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hB
  have hdB' : h.dB.Mem (fourierSinDeriv (strandBs isOuter) u) := by
    have he : fourierSinDeriv (strandBs isOuter) u =
        0 + ∑ j ∈ Finset.range (strandBs isOuter).length,
          ((1 + j : ℕ) : ℝ) * (((strandBs isOuter).getD j 0 : ℝ) / (D11 : ℝ)) * Real.cos (((1 + j : ℕ) : ℝ) * u) := by
      unfold fourierSinDeriv; rw [zero_add]; apply Finset.sum_congr rfl; intro j _
      rw [show ((1 + j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hdB
  have hddB' : h.ddB.Mem (fourierSinDeriv2 (strandBs isOuter) u) := by
    have he : fourierSinDeriv2 (strandBs isOuter) u =
        0 - ∑ j ∈ Finset.range (strandBs isOuter).length,
          ((1 + j : ℕ) : ℝ) ^ 2 * (((strandBs isOuter).getD j 0 : ℝ) / (D11 : ℝ)) * Real.sin (((1 + j : ℕ) : ℝ) * u) := by
      unfold fourierSinDeriv2; rw [zero_sub]; congr 1; apply Finset.sum_congr rfl; intro j _
      rw [show ((1 + j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hddB
  have hT' : h.T.Mem (fourierSin (strandTs isOuter) u) := by
    have he : fourierSin (strandTs isOuter) u =
        0 + ∑ j ∈ Finset.range (strandTs isOuter).length,
          ((strandTs isOuter).getD j 0 : ℝ) / (D11 : ℝ) * Real.sin (((1 + j : ℕ) : ℝ) * u) := by
      unfold fourierSin; rw [zero_add]; apply Finset.sum_congr rfl; intro j _
      rw [show ((1 + j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hT
  have hdT' : h.dT.Mem (fourierSinDeriv (strandTs isOuter) u) := by
    have he : fourierSinDeriv (strandTs isOuter) u =
        0 + ∑ j ∈ Finset.range (strandTs isOuter).length,
          ((1 + j : ℕ) : ℝ) * (((strandTs isOuter).getD j 0 : ℝ) / (D11 : ℝ)) * Real.cos (((1 + j : ℕ) : ℝ) * u) := by
      unfold fourierSinDeriv; rw [zero_add]; apply Finset.sum_congr rfl; intro j _
      rw [show ((1 + j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hdT
  have hddT' : h.ddT.Mem (fourierSinDeriv2 (strandTs isOuter) u) := by
    have he : fourierSinDeriv2 (strandTs isOuter) u =
        0 - ∑ j ∈ Finset.range (strandTs isOuter).length,
          ((1 + j : ℕ) : ℝ) ^ 2 * (((strandTs isOuter).getD j 0 : ℝ) / (D11 : ℝ)) * Real.sin (((1 + j : ℕ) : ℝ) * u) := by
      unfold fourierSinDeriv2; rw [zero_sub]; congr 1; apply Finset.sum_congr rfl; intro j _
      rw [show ((1 + j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hddT
  have hrad := Iv.mem_sub mem_R_iv hA'
  have htan := Iv.mem_sub (Iv.mem_mul mem_hs_iv hB') (Iv.mem_mul mem_Rs_iv hT')
  have hrad' := Iv.mem_neg hdA'
  have htan' := Iv.mem_sub (Iv.mem_mul mem_hs_iv hdB') (Iv.mem_mul mem_Rs_iv hdT')
  have hrad'' := Iv.mem_neg hddA'
  have htan'' := Iv.mem_sub (Iv.mem_mul mem_hs_iv hddB') (Iv.mem_mul mem_Rs_iv hddT')
  have hlamCs : (lam_iv.scaleInt cs).Mem (clam * (cs : ℝ)) := by
    simpa [mul_comm] using Iv.mem_scaleInt cs mem_lam_iv
  have hdR := Iv.mem_add hrad' (Iv.mem_mul mem_invN_iv htan)
  have hdT_v := Iv.mem_sub htan' (Iv.mem_mul mem_invN_iv hrad)
  have hddR : ((h.ddA.neg.add ((invN_iv.mul ((hs_iv.mul h.dB).sub (Rs_iv.mul h.dT))).scaleInt 2)).sub (invN2_iv.mul (R_iv.sub h.A))).Mem
      (strandRad'' isOuter u + 2 * cinvN * strandTan' isOuter u - cinvN ^ 2 * strandRad isOuter u) := by
    have h2t := Iv.mem_scaleInt 2 (Iv.mem_mul mem_invN_iv htan')
    have hn2 := Iv.mem_mul mem_invN2_iv hrad
    have hres := Iv.mem_sub (Iv.mem_add hrad'' h2t) hn2
    have he : strandRad'' isOuter u + 2 * cinvN * strandTan' isOuter u - cinvN ^ 2 * strandRad isOuter u =
        -fourierCosDeriv2 (strandAs isOuter) u + ((2 : Int) : ℝ) * (cinvN * (chs * fourierSinDeriv (strandBs isOuter) u - cRs * fourierSinDeriv (strandTs isOuter) u)) -
        (cinvN * cinvN) * (cR - fourierCos (strandA0 isOuter) (strandAs isOuter) u) := by
      unfold strandRad'' strandTan' strandRad; push_cast; ring
    exact he ▸ hres
  have hddT_v : ((((hs_iv.mul h.ddB).sub (Rs_iv.mul h.ddT)).sub ((invN_iv.mul h.dA.neg).scaleInt 2)).sub (invN2_iv.mul ((hs_iv.mul h.B).sub (Rs_iv.mul h.T)))).Mem
      (strandTan'' isOuter u - 2 * cinvN * strandRad' isOuter u - cinvN ^ 2 * strandTan isOuter u) := by
    have h2r := Iv.mem_scaleInt 2 (Iv.mem_mul mem_invN_iv hrad')
    have hn2 := Iv.mem_mul mem_invN2_iv htan
    have hres := Iv.mem_sub (Iv.mem_sub htan'' h2r) hn2
    have he : strandTan'' isOuter u - 2 * cinvN * strandRad' isOuter u - cinvN ^ 2 * strandTan isOuter u =
        (chs * fourierSinDeriv2 (strandBs isOuter) u - cRs * fourierSinDeriv2 (strandTs isOuter) u) -
        ((2 : Int) : ℝ) * (cinvN * (-fourierCosDeriv (strandAs isOuter) u)) -
        (cinvN * cinvN) * (chs * fourierSin (strandBs isOuter) u - cRs * fourierSin (strandTs isOuter) u) := by
      unfold strandTan'' strandRad' strandTan; push_cast; ring
    exact he ▸ hres
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrad⟩
  · exact Iv.mem_mul hlamCs (Iv.mem_add (Iv.mem_mul hrad hcst.1) (Iv.mem_mul htan hcst.2))
  · convert Iv.mem_mul hlamCs (Iv.mem_add (Iv.mem_mul (Iv.mem_neg hrad) hcst.2) (Iv.mem_mul htan hcst.1)) using 1
    unfold strandY strandRad strandTan; ring
  · exact Iv.mem_mul mem_lam_iv (Iv.mem_add (Iv.mem_add (Iv.mem_mul mem_h_iv hT_iv) (Iv.mem_mul mem_Rs_iv hB'))
      (Iv.mem_mul mem_hs_iv hT'))
  · exact Iv.mem_mul hlamCs (Iv.mem_add (Iv.mem_mul hdR hcst.1) (Iv.mem_mul hdT_v hcst.2))
  · convert Iv.mem_mul hlamCs (Iv.mem_add (Iv.mem_mul (Iv.mem_neg hdR) hcst.2) (Iv.mem_mul hdT_v hcst.1)) using 1
    unfold strandVY strandRad' strandTan' strandRad strandTan; ring
  · exact Iv.mem_mul mem_lam_iv (Iv.mem_add (Iv.mem_add (Iv.mem_mul mem_h_iv mem_invN_iv) (Iv.mem_mul mem_Rs_iv hdB'))
      (Iv.mem_mul mem_hs_iv hdT'))
  · exact Iv.mem_mul hlamCs (Iv.mem_add (Iv.mem_mul hddR hcst.1) (Iv.mem_mul hddT_v hcst.2))
  · convert Iv.mem_mul hlamCs (Iv.mem_add (Iv.mem_mul (Iv.mem_neg hddR) hcst.2) (Iv.mem_mul hddT_v hcst.1)) using 1
    unfold strandAY strandRad'' strandTan'' strandRad' strandTan' strandRad strandTan; ring
  · exact Iv.mem_mul mem_lam_iv (Iv.mem_add (Iv.mem_mul mem_Rs_iv hddB') (Iv.mem_mul mem_hs_iv hddT'))

def dot3Iv (u1 u2 u3 v1 v2 v3 : Iv) : Iv :=
  ((u1.mul v1).add (u2.mul v2)).add (u3.mul v3)

def cross3Iv (u1 u2 u3 v1 v2 v3 : Iv) : Iv × Iv × Iv :=
  ((u2.mul v3).sub (u3.mul v2), (u3.mul v1).sub (u1.mul v3), (u1.mul v2).sub (u2.mul v1))

def checkBox2DWith (ev : Bool → Int → Iv → StrandIv) (o1 : Bool) (c1 : Int) (o2 : Bool) (c2 : Int)
    (uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv : Iv) : Bool :=
  let s1 := ev o1 c1 uBox
  let s2 := ev o2 c2 vBox
  let dx := s1.px.sub s2.px
  let dy := s1.py.sub s2.py
  let dz := s1.pz.sub s2.pz
  let d2Nat := dot3Iv dx dy dz dx dy dz
  if 4 * SCALE < d2Nat.lo then true
  else
    let m1 := ev o1 c1 uMid
    let m2 := ev o2 c2 vMid
    let dmx := m1.px.sub m2.px
    let dmy := m1.py.sub m2.py
    let dmz := m1.pz.sub m2.pz
    let dUx := m1.vx.sub m2.vx; let dUy := m1.vy.sub m2.vy; let dUz := m1.vz.sub m2.vz
    let dLx := m2.vx.neg; let dLy := m2.vy.neg; let dLz := m2.vz.neg
    let f0 := dot3Iv dmx dmy dmz dmx dmy dmz
    let gu := (dot3Iv dmx dmy dmz dUx dUy dUz).scaleInt 2
    let gl := (dot3Iv dmx dmy dmz dLx dLy dLz).scaleInt 2
    let dUbx := s1.vx.sub s2.vx; let dUby := s1.vy.sub s2.vy; let dUbz := s1.vz.sub s2.vz
    let dLbx := s2.vx.neg; let dLby := s2.vy.neg; let dLbz := s2.vz.neg
    let dUUx := s1.ax.sub s2.ax; let dUUy := s1.ay.sub s2.ay; let dUUz := s1.az.sub s2.az
    let dULx := s2.ax.neg; let dULy := s2.ay.neg; let dULz := s2.az.neg
    let huu := (dot3Iv dUbx dUby dUbz dUbx dUby dUbz).add (dot3Iv dx dy dz dUUx dUUy dUUz)
    let hul := ((dot3Iv dUbx dUby dUbz dLbx dLby dLbz).add (dot3Iv dx dy dz dULx dULy dULz)).scaleInt 2
    let hll := (dot3Iv dLbx dLby dLbz dLbx dLby dLbz).add (dot3Iv dx dy dz dULx dULy dULz)
    let dudl := duIv.mul dlIv
    let d2Q := ((((f0.add (gu.mul duIv)).add (gl.mul dlIv)).add (huu.mul du2Iv)).add (hul.mul dudl)).add (hll.mul dl2Iv)
    decide (4 * SCALE < d2Q.lo)

def checkBox2DIv (o1 : Bool) (c1 : Int) (o2 : Bool) (c2 : Int)
    (uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv : Iv) : Bool :=
  checkBox2DWith evalStrandIv o1 c1 o2 c2 uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv

lemma dist_sq_gt_four_of_checkBox2DWith
    {ev : Bool → Int → Iv → StrandIv}
    (hev : ∀ (o : Bool) (c : Int) {u : ℝ} {U : Iv}, U.Mem u → (ev o c U).Mem u o c)
    {o1 o2 : Bool} {c1 c2 : Int} {uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv : Iv}
    {um lm u L : ℝ}
    (hcheck : checkBox2DWith ev o1 c1 o2 c2 uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv = true)
    (hum : uMid.Mem um) (hvm : vMid.Mem (um + lm))
    (hu_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, uBox.Mem (um + t * (u - um)))
    (hv_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, vBox.Mem ((um + lm) + t * ((u - um) + (L - lm))))
    (hdu : duIv.Mem (u - um)) (hdl : dlIv.Mem (L - lm))
    (hdu2 : du2Iv.Mem ((u - um) * (u - um))) (hdl2 : dl2Iv.Mem ((L - lm) * (L - lm))) :
    4 < ‖strandPos o1 c1 u - strandPos o2 c2 (u + L)‖ ^ 2 := by
  have hS : 0 < scaleR := scaleR_pos
  have hdot_mem : ∀ {x1 x2 x3 y1 y2 y3 : ℝ} {A1 A2 A3 B1 B2 B3 : Iv},
      A1.Mem x1 → A2.Mem x2 → A3.Mem x3 → B1.Mem y1 → B2.Mem y2 → B3.Mem y3 →
      (dot3Iv A1 A2 A3 B1 B2 B3).Mem (x1 * y1 + x2 * y2 + x3 * y3) :=
    fun h1 h2 h3 g1 g2 g3 => Iv.mem_add (Iv.mem_add (Iv.mem_mul h1 g1) (Iv.mem_mul h2 g2)) (Iv.mem_mul h3 g3)
  have hgt4 : ∀ {val : ℝ} {A : Iv}, A.Mem val → 4 * SCALE < A.lo → 4 < val := by
    intro val A hA hlt
    have h4 : (4 : ℝ) < (A.lo : ℝ) / scaleR := by
      rw [lt_div_iff₀ hS]; unfold scaleR; exact_mod_cast hlt
    exact lt_of_lt_of_le h4 hA.1
  unfold checkBox2DWith at hcheck; dsimp only at hcheck
  split_ifs at hcheck with hnat
  · have hu1 : uBox.Mem u := by simpa using hu_seg 1 ⟨zero_le_one, le_rfl⟩
    have hv1 : vBox.Mem (u + L) := by
      have := hv_seg 1 ⟨zero_le_one, le_rfl⟩
      convert this using 1; ring
    have hs1 := hev o1 c1 hu1
    have hs2 := hev o2 c2 hv1
    have hdx := Iv.mem_sub hs1.1 hs2.1
    have hdy := Iv.mem_sub hs1.2.1 hs2.2.1
    have hdz := Iv.mem_sub hs1.2.2.1 hs2.2.2.1
    have hd2 := hdot_mem hdx hdy hdz hdx hdy hdz
    have hnorm : ‖strandPos o1 c1 u - strandPos o2 c2 (u + L)‖ ^ 2 =
        (strandX o1 c1 u - strandX o2 c2 (u + L)) * (strandX o1 c1 u - strandX o2 c2 (u + L)) +
        (strandY o1 c1 u - strandY o2 c2 (u + L)) * (strandY o1 c1 u - strandY o2 c2 (u + L)) +
        (strandZ o1 u - strandZ o2 (u + L)) * (strandZ o1 u - strandZ o2 (u + L)) := by
      rw [norm_sq_R3]
      simp only [PiLp.sub_apply, strandPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hnorm]; exact hgt4 hd2 hnat
  · have hq : 4 * SCALE < _ := of_decide_eq_true hcheck
    let du : ℝ := u - um
    let dl : ℝ := L - lm
    let ut : ℝ → ℝ := fun t => um + t * du
    let vt : ℝ → ℝ := fun t => (um + lm) + t * (du + dl)
    let Dx : ℝ → ℝ := fun t => strandX o1 c1 (ut t) - strandX o2 c2 (vt t)
    let Dy : ℝ → ℝ := fun t => strandY o1 c1 (ut t) - strandY o2 c2 (vt t)
    let Dz : ℝ → ℝ := fun t => strandZ o1 (ut t) - strandZ o2 (vt t)
    let Dx' : ℝ → ℝ := fun t => du * (strandVX o1 c1 (ut t) - strandVX o2 c2 (vt t)) + dl * (-strandVX o2 c2 (vt t))
    let Dy' : ℝ → ℝ := fun t => du * (strandVY o1 c1 (ut t) - strandVY o2 c2 (vt t)) + dl * (-strandVY o2 c2 (vt t))
    let Dz' : ℝ → ℝ := fun t => du * (strandVZ o1 (ut t) - strandVZ o2 (vt t)) + dl * (-strandVZ o2 (vt t))
    let Dx'' : ℝ → ℝ := fun t => du * du * (strandAX o1 c1 (ut t) - strandAX o2 c2 (vt t)) +
      (2 * du * dl + dl * dl) * (-strandAX o2 c2 (vt t))
    let Dy'' : ℝ → ℝ := fun t => du * du * (strandAY o1 c1 (ut t) - strandAY o2 c2 (vt t)) +
      (2 * du * dl + dl * dl) * (-strandAY o2 c2 (vt t))
    let Dz'' : ℝ → ℝ := fun t => du * du * (strandAZ o1 (ut t) - strandAZ o2 (vt t)) +
      (2 * du * dl + dl * dl) * (-strandAZ o2 (vt t))
    let f : ℝ → ℝ := fun t => Dx t * Dx t + Dy t * Dy t + Dz t * Dz t
    let f' : ℝ → ℝ := fun t => 2 * (Dx t * Dx' t + Dy t * Dy' t + Dz t * Dz' t)
    let f'' : ℝ → ℝ := fun t => 2 * ((Dx' t * Dx' t + Dy' t * Dy' t + Dz' t * Dz' t) +
      (Dx t * Dx'' t + Dy t * Dy'' t + Dz t * Dz'' t))
    have hd_ut : ∀ t : ℝ, HasDerivAt ut du t := fun t => by
      have h := ((hasDerivAt_id t).mul_const du).const_add um
      rw [one_mul] at h
      exact h
    have hd_vt : ∀ t : ℝ, HasDerivAt vt (du + dl) t := fun t => by
      have h := ((hasDerivAt_id t).mul_const (du + dl)).const_add (um + lm)
      rw [one_mul] at h
      exact h
    have hd_Dx : ∀ t : ℝ, HasDerivAt Dx (Dx' t) t := fun t => by
      have h1 := (hasDerivAt_strandX o1 c1 (ut t)).comp t (hd_ut t)
      have h2 := (hasDerivAt_strandX o2 c2 (vt t)).comp t (hd_vt t)
      have h := h1.sub h2
      have hder : strandVX o1 c1 (ut t) * du - strandVX o2 c2 (vt t) * (du + dl) = Dx' t := by
        dsimp only [Dx']; ring
      exact hder ▸ h
    have hd_Dy : ∀ t : ℝ, HasDerivAt Dy (Dy' t) t := fun t => by
      have h1 := (hasDerivAt_strandY o1 c1 (ut t)).comp t (hd_ut t)
      have h2 := (hasDerivAt_strandY o2 c2 (vt t)).comp t (hd_vt t)
      have h := h1.sub h2
      have hder : strandVY o1 c1 (ut t) * du - strandVY o2 c2 (vt t) * (du + dl) = Dy' t := by
        dsimp only [Dy']; ring
      exact hder ▸ h
    have hd_Dz : ∀ t : ℝ, HasDerivAt Dz (Dz' t) t := fun t => by
      have h1 := (hasDerivAt_strandZ o1 (ut t)).comp t (hd_ut t)
      have h2 := (hasDerivAt_strandZ o2 (vt t)).comp t (hd_vt t)
      have h := h1.sub h2
      have hder : strandVZ o1 (ut t) * du - strandVZ o2 (vt t) * (du + dl) = Dz' t := by
        dsimp only [Dz']; ring
      exact hder ▸ h
    have hd_Dx' : ∀ t : ℝ, HasDerivAt Dx' (Dx'' t) t := fun t => by
      have h1 := (hasDerivAt_strandVX o1 c1 (ut t)).comp t (hd_ut t)
      have h2 := (hasDerivAt_strandVX o2 c2 (vt t)).comp t (hd_vt t)
      have hsub := (h1.sub h2).const_mul du
      have hneg := h2.neg.const_mul dl
      have h := hsub.add hneg
      have hder : du * (strandAX o1 c1 (ut t) * du - strandAX o2 c2 (vt t) * (du + dl)) +
          dl * -(strandAX o2 c2 (vt t) * (du + dl)) = Dx'' t := by dsimp only [Dx'']; ring
      exact (hder ▸ h).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
        simp only [Dx', Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Function.comp_apply])
    have hd_Dy' : ∀ t : ℝ, HasDerivAt Dy' (Dy'' t) t := fun t => by
      have h1 := (hasDerivAt_strandVY o1 c1 (ut t)).comp t (hd_ut t)
      have h2 := (hasDerivAt_strandVY o2 c2 (vt t)).comp t (hd_vt t)
      have hsub := (h1.sub h2).const_mul du
      have hneg := h2.neg.const_mul dl
      have h := hsub.add hneg
      have hder : du * (strandAY o1 c1 (ut t) * du - strandAY o2 c2 (vt t) * (du + dl)) +
          dl * -(strandAY o2 c2 (vt t) * (du + dl)) = Dy'' t := by dsimp only [Dy'']; ring
      exact (hder ▸ h).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
        simp only [Dy', Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Function.comp_apply])
    have hd_Dz' : ∀ t : ℝ, HasDerivAt Dz' (Dz'' t) t := fun t => by
      have h1 := (hasDerivAt_strandVZ o1 (ut t)).comp t (hd_ut t)
      have h2 := (hasDerivAt_strandVZ o2 (vt t)).comp t (hd_vt t)
      have hsub := (h1.sub h2).const_mul du
      have hneg := h2.neg.const_mul dl
      have h := hsub.add hneg
      have hder : du * (strandAZ o1 (ut t) * du - strandAZ o2 (vt t) * (du + dl)) +
          dl * -(strandAZ o2 (vt t) * (du + dl)) = Dz'' t := by dsimp only [Dz'']; ring
      exact (hder ▸ h).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
        simp only [Dz', Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Function.comp_apply])
    have hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t := fun t _ => by
      have hx := (hd_Dx t).mul (hd_Dx t)
      have hy := (hd_Dy t).mul (hd_Dy t)
      have hz := (hd_Dz t).mul (hd_Dz t)
      convert (hx.add hy).add hz using 1; dsimp only [f']; ring
    have hf' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' t) t := fun t _ => by
      have hx := (hd_Dx t).mul (hd_Dx' t)
      have hy := (hd_Dy t).mul (hd_Dy' t)
      have hz := (hd_Dz t).mul (hd_Dz' t)
      convert ((hx.add hy).add hz).const_mul 2 using 1; dsimp only [f'']; ring
    have hf''_cont : ContinuousOn f'' (Set.Icc 0 1) := by
      have hc : Continuous f'' := by
        have hcD : Continuous Dx ∧ Continuous Dy ∧ Continuous Dz :=
          ⟨continuous_iff_continuousAt.mpr (fun t => (hd_Dx t).continuousAt),
           continuous_iff_continuousAt.mpr (fun t => (hd_Dy t).continuousAt),
           continuous_iff_continuousAt.mpr (fun t => (hd_Dz t).continuousAt)⟩
        have hcD' : Continuous Dx' ∧ Continuous Dy' ∧ Continuous Dz' :=
          ⟨continuous_iff_continuousAt.mpr (fun t => (hd_Dx' t).continuousAt),
           continuous_iff_continuousAt.mpr (fun t => (hd_Dy' t).continuousAt),
           continuous_iff_continuousAt.mpr (fun t => (hd_Dz' t).continuousAt)⟩
        have hcA : Continuous (fun t => strandAX o1 c1 (ut t)) ∧ Continuous (fun t => strandAX o2 c2 (vt t)) ∧
            Continuous (fun t => strandAY o1 c1 (ut t)) ∧ Continuous (fun t => strandAY o2 c2 (vt t)) ∧
            Continuous (fun t => strandAZ o1 (ut t)) ∧ Continuous (fun t => strandAZ o2 (vt t)) := by
          unfold strandAX strandAY strandAZ strandRad'' strandTan'' strandRad' strandTan' strandRad strandTan
            fourierCos fourierCosDeriv fourierCosDeriv2 fourierSin fourierSinDeriv fourierSinDeriv2 ut vt
          refine ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩
        have hcD'' : Continuous Dx'' ∧ Continuous Dy'' ∧ Continuous Dz'' :=
          ⟨by dsimp only [Dx'']; exact (continuous_const.mul (hcA.1.sub hcA.2.1)).add (continuous_const.mul hcA.2.1.neg),
           by dsimp only [Dy'']; exact (continuous_const.mul (hcA.2.2.1.sub hcA.2.2.2.1)).add (continuous_const.mul hcA.2.2.2.1.neg),
           by dsimp only [Dz'']; exact (continuous_const.mul (hcA.2.2.2.2.1.sub hcA.2.2.2.2.2)).add (continuous_const.mul hcA.2.2.2.2.2.neg)⟩
        exact continuous_const.mul
          (((hcD'.1.mul hcD'.1).add (hcD'.2.1.mul hcD'.2.1)).add (hcD'.2.2.mul hcD'.2.2) |>.add
           (((hcD.1.mul hcD''.1).add (hcD.2.1.mul hcD''.2.1)).add (hcD.2.2.mul hcD''.2.2)))
      exact hc.continuousOn
    let s1 := ev o1 c1 uBox
    let s2 := ev o2 c2 vBox
    let dx := s1.px.sub s2.px; let dy := s1.py.sub s2.py; let dz := s1.pz.sub s2.pz
    let dUbx := s1.vx.sub s2.vx; let dUby := s1.vy.sub s2.vy; let dUbz := s1.vz.sub s2.vz
    let dLbx := s2.vx.neg; let dLby := s2.vy.neg; let dLbz := s2.vz.neg
    let dUUx := s1.ax.sub s2.ax; let dUUy := s1.ay.sub s2.ay; let dUUz := s1.az.sub s2.az
    let dULx := s2.ax.neg; let dULy := s2.ay.neg; let dULz := s2.az.neg
    let huu := (dot3Iv dUbx dUby dUbz dUbx dUby dUbz).add (dot3Iv dx dy dz dUUx dUUy dUUz)
    let hul := ((dot3Iv dUbx dUby dUbz dLbx dLby dLbz).add (dot3Iv dx dy dz dULx dULy dULz)).scaleInt 2
    let hll := (dot3Iv dLbx dLby dLbz dLbx dLby dLbz).add (dot3Iv dx dy dz dULx dULy dULz)
    let quadIv := ((huu.mul du2Iv).add (hul.mul (duIv.mul dlIv))).add (hll.mul dl2Iv)
    have hquad_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, quadIv.Mem (f'' t / 2) := by
      intro t ht
      have h1 := hev o1 c1 (hu_seg t ht)
      have h2 := hev o2 c2 (hv_seg t ht)
      have hdx' := Iv.mem_sub h1.1 h2.1
      have hdy' := Iv.mem_sub h1.2.1 h2.2.1
      have hdz' := Iv.mem_sub h1.2.2.1 h2.2.2.1
      have hdUx := Iv.mem_sub h1.2.2.2.1 h2.2.2.2.1
      have hdUy := Iv.mem_sub h1.2.2.2.2.1 h2.2.2.2.2.1
      have hdUz := Iv.mem_sub h1.2.2.2.2.2.1 h2.2.2.2.2.2.1
      have hdLx := Iv.mem_neg h2.2.2.2.1
      have hdLy := Iv.mem_neg h2.2.2.2.2.1
      have hdLz := Iv.mem_neg h2.2.2.2.2.2.1
      have hdUUx := Iv.mem_sub h1.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.1
      have hdUUy := Iv.mem_sub h1.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.1
      have hdUUz := Iv.mem_sub h1.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.1
      have hdULx := Iv.mem_neg h2.2.2.2.2.2.2.1
      have hdULy := Iv.mem_neg h2.2.2.2.2.2.2.2.1
      have hdULz := Iv.mem_neg h2.2.2.2.2.2.2.2.2.1
      have hhuu := Iv.mem_add (hdot_mem hdUx hdUy hdUz hdUx hdUy hdUz) (hdot_mem hdx' hdy' hdz' hdUUx hdUUy hdUUz)
      have hhul := Iv.mem_scaleInt 2 (Iv.mem_add (hdot_mem hdUx hdUy hdUz hdLx hdLy hdLz) (hdot_mem hdx' hdy' hdz' hdULx hdULy hdULz))
      have hhll := Iv.mem_add (hdot_mem hdLx hdLy hdLz hdLx hdLy hdLz) (hdot_mem hdx' hdy' hdz' hdULx hdULy hdULz)
      have hq' := Iv.mem_add (Iv.mem_add (Iv.mem_mul hhuu hdu2) (Iv.mem_mul hhul (Iv.mem_mul hdu hdl))) (Iv.mem_mul hhll hdl2)
      convert hq' using 1
      dsimp only [f'', Dx, Dy, Dz, Dx', Dy', Dz', Dx'', Dy'', Dz'']
      push_cast; ring
    have hm_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, 2 * ((quadIv.lo : ℝ) / scaleR) ≤ f'' t := by
      intro t ht; linarith [(hquad_mem t ht).1]
    have htay := taylor2_lower_bound hf hf' hf''_cont hm_le
    have hm1 := hev o1 c1 hum
    have hm2 := hev o2 c2 hvm
    have hdmx := Iv.mem_sub hm1.1 hm2.1
    have hdmy := Iv.mem_sub hm1.2.1 hm2.2.1
    have hdmz := Iv.mem_sub hm1.2.2.1 hm2.2.2.1
    have hdmUx := Iv.mem_sub hm1.2.2.2.1 hm2.2.2.2.1
    have hdmUy := Iv.mem_sub hm1.2.2.2.2.1 hm2.2.2.2.2.1
    have hdmUz := Iv.mem_sub hm1.2.2.2.2.2.1 hm2.2.2.2.2.2.1
    have hdmLx := Iv.mem_neg hm2.2.2.2.1
    have hdmLy := Iv.mem_neg hm2.2.2.2.2.1
    have hdmLz := Iv.mem_neg hm2.2.2.2.2.2.1
    have hf0_m := hdot_mem hdmx hdmy hdmz hdmx hdmy hdmz
    have hgu_m := Iv.mem_scaleInt 2 (hdot_mem hdmx hdmy hdmz hdmUx hdmUy hdmUz)
    have hgl_m := Iv.mem_scaleInt 2 (hdot_mem hdmx hdmy hdmz hdmLx hdmLy hdmLz)
    have hlin_m := Iv.mem_add (Iv.mem_add hf0_m (Iv.mem_mul hgu_m hdu)) (Iv.mem_mul hgl_m hdl)
    have hlin_eq : f 0 + f' 0 =
        ((strandX o1 c1 um - strandX o2 c2 (um + lm)) * (strandX o1 c1 um - strandX o2 c2 (um + lm)) +
         (strandY o1 c1 um - strandY o2 c2 (um + lm)) * (strandY o1 c1 um - strandY o2 c2 (um + lm)) +
         (strandZ o1 um - strandZ o2 (um + lm)) * (strandZ o1 um - strandZ o2 (um + lm))) +
        ((2 : Int) : ℝ) * ((strandX o1 c1 um - strandX o2 c2 (um + lm)) * (strandVX o1 c1 um - strandVX o2 c2 (um + lm)) +
         (strandY o1 c1 um - strandY o2 c2 (um + lm)) * (strandVY o1 c1 um - strandVY o2 c2 (um + lm)) +
         (strandZ o1 um - strandZ o2 (um + lm)) * (strandVZ o1 um - strandVZ o2 (um + lm))) * du +
        ((2 : Int) : ℝ) * ((strandX o1 c1 um - strandX o2 c2 (um + lm)) * (-strandVX o2 c2 (um + lm)) +
         (strandY o1 c1 um - strandY o2 c2 (um + lm)) * (-strandVY o2 c2 (um + lm)) +
         (strandZ o1 um - strandZ o2 (um + lm)) * (-strandVZ o2 (um + lm))) * dl := by
      dsimp only [f, f', Dx, Dy, Dz, Dx', Dy', Dz', ut, vt]; push_cast; ring
    have hf1_eq : ‖strandPos o1 c1 u - strandPos o2 c2 (u + L)‖ ^ 2 = f 1 := by
      rw [norm_sq_R3]
      simp only [PiLp.sub_apply, strandPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      dsimp only [f, Dx, Dy, Dz, ut, vt, du, dl]
      rw [show um + 1 * (u - um) = u by ring, show um + lm + 1 * (u - um + (L - lm)) = u + L by ring]
      ring
    rw [hf1_eq]
    let linIv := ((dot3Iv ((ev o1 c1 uMid).px.sub (ev o2 c2 vMid).px)
        ((ev o1 c1 uMid).py.sub (ev o2 c2 vMid).py)
        ((ev o1 c1 uMid).pz.sub (ev o2 c2 vMid).pz)
        ((ev o1 c1 uMid).px.sub (ev o2 c2 vMid).px)
        ((ev o1 c1 uMid).py.sub (ev o2 c2 vMid).py)
        ((ev o1 c1 uMid).pz.sub (ev o2 c2 vMid).pz)).add
      (((dot3Iv ((ev o1 c1 uMid).px.sub (ev o2 c2 vMid).px)
        ((ev o1 c1 uMid).py.sub (ev o2 c2 vMid).py)
        ((ev o1 c1 uMid).pz.sub (ev o2 c2 vMid).pz)
        ((ev o1 c1 uMid).vx.sub (ev o2 c2 vMid).vx)
        ((ev o1 c1 uMid).vy.sub (ev o2 c2 vMid).vy)
        ((ev o1 c1 uMid).vz.sub (ev o2 c2 vMid).vz)).scaleInt 2).mul duIv)).add
      (((dot3Iv ((ev o1 c1 uMid).px.sub (ev o2 c2 vMid).px)
        ((ev o1 c1 uMid).py.sub (ev o2 c2 vMid).py)
        ((ev o1 c1 uMid).pz.sub (ev o2 c2 vMid).pz)
        (ev o2 c2 vMid).vx.neg (ev o2 c2 vMid).vy.neg (ev o2 c2 vMid).vz.neg).scaleInt 2).mul dlIv)
    have hd2Q_lo : 4 * SCALE < linIv.lo + quadIv.lo := by
      have heq_lo : (((linIv.add (huu.mul du2Iv)).add (hul.mul (duIv.mul dlIv))).add (hll.mul dl2Iv)).lo =
          linIv.lo + quadIv.lo := by
        simp only [quadIv, Iv.add]; omega
      linarith [hq, heq_lo]
    have h4lt : (4 : ℝ) < (linIv.lo : ℝ) / scaleR + (quadIv.lo : ℝ) / scaleR := by
      rw [← add_div, lt_div_iff₀ hS]
      have hcast : ((4 * SCALE : Int) : ℝ) < ((linIv.lo + quadIv.lo : Int) : ℝ) := by exact_mod_cast hd2Q_lo
      unfold scaleR; push_cast at hcast; linarith
    have hlin_bound : (linIv.lo : ℝ) / scaleR ≤ f 0 + f' 0 := by
      rw [hlin_eq]; exact hlin_m.1
    linarith [htay, h4lt, hlin_bound]

lemma dist_sq_gt_four_of_checkBox2DIv
    {o1 o2 : Bool} {c1 c2 : Int} {uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv : Iv}
    {um lm u L : ℝ}
    (hcheck : checkBox2DIv o1 c1 o2 c2 uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv = true)
    (hum : uMid.Mem um) (hvm : vMid.Mem (um + lm))
    (hu_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, uBox.Mem (um + t * (u - um)))
    (hv_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, vBox.Mem ((um + lm) + t * ((u - um) + (L - lm))))
    (hdu : duIv.Mem (u - um)) (hdl : dlIv.Mem (L - lm))
    (hdu2 : du2Iv.Mem ((u - um) * (u - um))) (hdl2 : dl2Iv.Mem ((L - lm) * (L - lm))) :
    4 < ‖strandPos o1 c1 u - strandPos o2 c2 (u + L)‖ ^ 2 :=
  dist_sq_gt_four_of_checkBox2DWith (fun o c _ _ h => mem_evalStrandIv o c h)
    hcheck hum hvm hu_seg hv_seg hdu hdl hdu2 hdl2

def checkCurv1DWith (ev : Bool → Int → Iv → StrandIv) (isOuter : Bool) (v2Max : Int) (U : Iv) : Bool :=
  let s := ev isOuter 1 U
  let v2 := dot3Iv s.vx s.vy s.vz s.vx s.vy s.vz
  let (cx, cy, cz) := cross3Iv s.vx s.vy s.vz s.ax s.ay s.az
  let cr2 := dot3Iv cx cy cz cx cy cz
  let km := ((v2.mul v2).mul v2).sub cr2
  let lrad := lam_iv.mul s.rad
  decide (0 < v2.lo) && decide (v2.hi ≤ v2Max) && decide (0 < km.lo) && decide (SCALE < lrad.lo)

def checkCurv1DIv (isOuter : Bool) (v2Max : Int) (U : Iv) : Bool :=
  checkCurv1DWith evalStrandIv isOuter v2Max U

lemma speed_curv_rad_of_checkCurv1DWith {ev : Bool → Int → Iv → StrandIv}
    (hev : ∀ (o : Bool) (c : Int) {u : ℝ} {U : Iv}, U.Mem u → (ev o c U).Mem u o c)
    {isOuter : Bool} {v2Max : Int} {U : Iv} {u : ℝ}
    (hcheck : checkCurv1DWith ev isOuter v2Max U = true) (hu : U.Mem u) :
    0 < ‖strandVel isOuter 1 u‖ ∧
    ‖strandVel isOuter 1 u‖ ^ 2 ≤ (v2Max : ℝ) / scaleR ∧
    ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ < ‖strandVel isOuter 1 u‖ ^ 3 ∧
    1 < clam * strandRad isOuter u := by
  unfold checkCurv1DWith at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hcheck
  rcases hcheck with ⟨hvlo, hvhi, hkm, hrad_gt⟩
  have hS : 0 < scaleR := scaleR_pos
  have hs := hev isOuter 1 hu
  have hdot : ∀ {x1 x2 x3 y1 y2 y3 : ℝ} {A1 A2 A3 B1 B2 B3 : Iv},
      A1.Mem x1 → A2.Mem x2 → A3.Mem x3 → B1.Mem y1 → B2.Mem y2 → B3.Mem y3 →
      (dot3Iv A1 A2 A3 B1 B2 B3).Mem (x1 * y1 + x2 * y2 + x3 * y3) :=
    fun h1 h2 h3 g1 g2 g3 => Iv.mem_add (Iv.mem_add (Iv.mem_mul h1 g1) (Iv.mem_mul h2 g2)) (Iv.mem_mul h3 g3)
  have hv2_m := hdot hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1
  have hcx := Iv.mem_sub (Iv.mem_mul hs.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.1) (Iv.mem_mul hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1)
  have hcy := Iv.mem_sub (Iv.mem_mul hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1) (Iv.mem_mul hs.2.2.2.1 hs.2.2.2.2.2.2.2.2.1)
  have hcz := Iv.mem_sub (Iv.mem_mul hs.2.2.2.1 hs.2.2.2.2.2.2.2.1) (Iv.mem_mul hs.2.2.2.2.1 hs.2.2.2.2.2.2.1)
  have hcr2_m := hdot hcx hcy hcz hcx hcy hcz
  have hkm_m := Iv.mem_sub (Iv.mem_mul (Iv.mem_mul hv2_m hv2_m) hv2_m) hcr2_m
  have hlrad_m := Iv.mem_mul mem_lam_iv hs.2.2.2.2.2.2.2.2.2
  have hv2_eq : ‖strandVel isOuter 1 u‖ ^ 2 =
      strandVX isOuter 1 u * strandVX isOuter 1 u +
      strandVY isOuter 1 u * strandVY isOuter 1 u +
      strandVZ isOuter u * strandVZ isOuter u := by
    rw [norm_sq_R3]
    simp only [strandVel, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hcr2_eq : ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ ^ 2 =
      (strandVY isOuter 1 u * strandAZ isOuter u - strandVZ isOuter u * strandAY isOuter 1 u) *
      (strandVY isOuter 1 u * strandAZ isOuter u - strandVZ isOuter u * strandAY isOuter 1 u) +
      (strandVZ isOuter u * strandAX isOuter 1 u - strandVX isOuter 1 u * strandAZ isOuter u) *
      (strandVZ isOuter u * strandAX isOuter 1 u - strandVX isOuter 1 u * strandAZ isOuter u) +
      (strandVX isOuter 1 u * strandAY isOuter 1 u - strandVY isOuter 1 u * strandAX isOuter 1 u) *
      (strandVX isOuter 1 u * strandAY isOuter 1 u - strandVY isOuter 1 u * strandAX isOuter 1 u) := by
    rw [norm_sq_R3]
    simp only [cross3, strandVel, strandAcc, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hv2_pos : 0 < ‖strandVel isOuter 1 u‖ ^ 2 := by
    rw [hv2_eq]
    have h0 : (0 : ℝ) < ((dot3Iv _ _ _ _ _ _).lo : ℝ) / scaleR := div_pos (by exact_mod_cast hvlo) hS
    exact lt_of_lt_of_le h0 hv2_m.1
  have hv_pos : 0 < ‖strandVel isOuter 1 u‖ := by
    nlinarith [norm_nonneg (strandVel isOuter 1 u)]
  have hv2_ub : ‖strandVel isOuter 1 u‖ ^ 2 ≤ (v2Max : ℝ) / scaleR := by
    rw [hv2_eq]
    exact hv2_m.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hvhi) hS.le)
  have hkm_pos : 0 < (‖strandVel isOuter 1 u‖ ^ 2) ^ 3 - ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ ^ 2 := by
    rw [hv2_eq, hcr2_eq]
    have h0 : (0 : ℝ) < (((((dot3Iv _ _ _ _ _ _).mul _).mul _).sub _).lo : ℝ) / scaleR :=
      div_pos (by exact_mod_cast hkm) hS
    have h1 := lt_of_lt_of_le h0 hkm_m.1
    linarith [show (strandVX isOuter 1 u * strandVX isOuter 1 u + strandVY isOuter 1 u * strandVY isOuter 1 u +
        strandVZ isOuter u * strandVZ isOuter u) ^ 3 =
        (strandVX isOuter 1 u * strandVX isOuter 1 u + strandVY isOuter 1 u * strandVY isOuter 1 u +
        strandVZ isOuter u * strandVZ isOuter u) *
        (strandVX isOuter 1 u * strandVX isOuter 1 u + strandVY isOuter 1 u * strandVY isOuter 1 u +
        strandVZ isOuter u * strandVZ isOuter u) *
        (strandVX isOuter 1 u * strandVX isOuter 1 u + strandVY isOuter 1 u * strandVY isOuter 1 u +
        strandVZ isOuter u * strandVZ isOuter u) by ring]
  have hcurv : ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ < ‖strandVel isOuter 1 u‖ ^ 3 := by
    have hsq : ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ ^ 2 < (‖strandVel isOuter 1 u‖ ^ 3) ^ 2 := by
      have : (‖strandVel isOuter 1 u‖ ^ 2) ^ 3 = (‖strandVel isOuter 1 u‖ ^ 3) ^ 2 := by ring
      linarith
    nlinarith [norm_nonneg (cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)), pow_pos hv_pos 3]
  have hrad_one : 1 < clam * strandRad isOuter u := by
    have h1 : (1 : ℝ) < ((lam_iv.mul (ev isOuter 1 U).rad).lo : ℝ) / scaleR := by
      rw [lt_div_iff₀ hS, one_mul]; unfold scaleR; exact_mod_cast hrad_gt
    exact lt_of_lt_of_le h1 hlrad_m.1
  exact ⟨hv_pos, hv2_ub, hcurv, hrad_one⟩

lemma speed_curv_rad_of_checkCurv1DIv {isOuter : Bool} {v2Max : Int} {U : Iv} {u : ℝ}
    (hcheck : checkCurv1DIv isOuter v2Max U = true) (hu : U.Mem u) :
    0 < ‖strandVel isOuter 1 u‖ ∧
    ‖strandVel isOuter 1 u‖ ^ 2 ≤ (v2Max : ℝ) / scaleR ∧
    ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ < ‖strandVel isOuter 1 u‖ ^ 3 ∧
    1 < clam * strandRad isOuter u :=
  speed_curv_rad_of_checkCurv1DWith (fun o c _ _ h => mem_evalStrandIv o c h) hcheck hu


def fevalHarmStrict (U : Iv) :
    ℕ → List Iv → List Iv → List Iv →
    Iv → Iv → Iv → Iv → Iv → Iv → Iv → Iv → Iv → HarmAcc
  | _, [], _, _, a, da, dda, b, db, ddb, t, dt, ddt =>
    ⟨a, da, dda, b, db, ddb, t, dt, ddt⟩
  | _, _, [], _, a, da, dda, b, db, ddb, t, dt, ddt =>
    ⟨a, da, dda, b, db, ddb, t, dt, ddt⟩
  | _, _, _, [], a, da, dda, b, db, ddb, t, dt, ddt =>
    ⟨a, da, dda, b, db, ddb, t, dt, ddt⟩
  | k, ak :: aks, bk :: bks, tk :: tks, a, da, dda, b, db, ddb, t, dt, ddt =>
    let kI : Int := Int.ofNat k
    let k2 : Int := Int.mul kI kI
    match fcosSinIv (fscale kI U) with
    | (⟨clo, chi⟩, ⟨slo, shi⟩) =>
      let ck : Iv := ⟨clo, chi⟩
      let sk : Iv := ⟨slo, shi⟩
      match fmul ak ck, fmul bk sk, fmul tk sk with
      | ⟨akc1, akc2⟩, ⟨bks1, bks2⟩, ⟨tks1, tks2⟩ =>
        let akC : Iv := ⟨akc1, akc2⟩
        let bkS : Iv := ⟨bks1, bks2⟩
        let tkS : Iv := ⟨tks1, tks2⟩
        match fadd a akC, fsub da (fscale kI (fmul ak sk)), fsub dda (fscale k2 akC),
              fadd b bkS, fadd db (fscale kI (fmul bk ck)), fsub ddb (fscale k2 bkS),
              fadd t tkS, fadd dt (fscale kI (fmul tk ck)), fsub ddt (fscale k2 tkS) with
        | ⟨a1, a2⟩, ⟨da1, da2⟩, ⟨dda1, dda2⟩, ⟨b1, b2⟩, ⟨db1, db2⟩, ⟨ddb1, ddb2⟩, ⟨t1, t2⟩, ⟨dt1, dt2⟩, ⟨ddt1, ddt2⟩ =>
          fevalHarmStrict U (k + 1) aks bks tks
            ⟨a1, a2⟩ ⟨da1, da2⟩ ⟨dda1, dda2⟩
            ⟨b1, b2⟩ ⟨db1, db2⟩ ⟨ddb1, ddb2⟩
            ⟨t1, t2⟩ ⟨dt1, dt2⟩ ⟨ddt1, ddt2⟩

def fevalHarmLoop (U : Iv) (k : ℕ) (aks bks tks : List Iv) (acc : HarmAcc) : HarmAcc :=
  fevalHarmStrict U k aks bks tks acc.A acc.dA acc.ddA acc.B acc.dB acc.ddB acc.T acc.dT acc.ddT

private lemma fevalHarmStrict_eq (U : Iv) :
    ∀ (k : ℕ) (aks bks tks : List Iv) (a da dda b db ddb t dt ddt : Iv),
      fevalHarmStrict U k aks bks tks a da dda b db ddb t dt ddt =
      evalHarmLoop U k aks bks tks ⟨a, da, dda, b, db, ddb, t, dt, ddt⟩
  | _, [], _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _, _ :: _, [], _, _, _, _, _, _, _, _, _, _ => rfl
  | _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, _ => rfl
  | k, ak :: aks, bk :: bks, tk :: tks, a, da, dda, b, db, ddb, t, dt, ddt => by
      unfold fevalHarmStrict evalHarmLoop
      simp only [fcosSinIv_eq, fscale_eq, fadd_eq, fsub_eq, fmul_eq]
      cases hcs : cosSinIv (U.scaleInt (Int.ofNat k)) with
      | mk c s =>
        cases c with
        | mk clo chi =>
          cases s with
          | mk slo shi =>
            dsimp only
            cases ak.mul ⟨clo, chi⟩ with | mk akc1 akc2 =>
            cases bk.mul ⟨slo, shi⟩ with | mk bks1 bks2 =>
            cases tk.mul ⟨slo, shi⟩ with | mk tks1 tks2 =>
            dsimp only
            cases a.add ⟨akc1, akc2⟩ with | mk a1 a2 =>
            cases da.sub ((ak.mul ⟨slo, shi⟩).scaleInt (Int.ofNat k)) with | mk da1 da2 =>
            cases dda.sub ((⟨akc1, akc2⟩ : Iv).scaleInt (Int.mul (Int.ofNat k) (Int.ofNat k))) with | mk dda1 dda2 =>
            cases b.add ⟨bks1, bks2⟩ with | mk b1 b2 =>
            cases db.add ((bk.mul ⟨clo, chi⟩).scaleInt (Int.ofNat k)) with | mk db1 db2 =>
            cases ddb.sub ((⟨bks1, bks2⟩ : Iv).scaleInt (Int.mul (Int.ofNat k) (Int.ofNat k))) with | mk ddb1 ddb2 =>
            cases t.add ⟨tks1, tks2⟩ with | mk t1 t2 =>
            cases dt.add ((tk.mul ⟨clo, chi⟩).scaleInt (Int.ofNat k)) with | mk dt1 dt2 =>
            cases ddt.sub ((⟨tks1, tks2⟩ : Iv).scaleInt (Int.mul (Int.ofNat k) (Int.ofNat k))) with | mk ddt1 ddt2 =>
            exact fevalHarmStrict_eq U (k + 1) aks bks tks _ _ _ _ _ _ _ _ _

lemma fevalHarmLoop_eq (U : Iv) (k : ℕ) (aks bks tks : List Iv) (acc : HarmAcc) :
    fevalHarmLoop U k aks bks tks acc = evalHarmLoop U k aks bks tks acc := by
  cases acc; exact fevalHarmStrict_eq U k aks bks tks _ _ _ _ _ _ _ _ _

def fevalStrandFromHarm (cs : Int) (T_iv ct st : Iv) : HarmAcc → StrandIv
  | ⟨hA, hdA, hddA, hB, hdB, hddB, hT, hdT, hddT⟩ =>
    match fsub R_iv_lit hA,
          fsub (fmul hs_iv_lit hB) (fmul Rs_iv_lit hT),
          fneg hdA,
          fsub (fmul hs_iv_lit hdB) (fmul Rs_iv_lit hdT),
          fneg hddA,
          fsub (fmul hs_iv_lit hddB) (fmul Rs_iv_lit hddT),
          fscale cs lam_iv_lit with
    | ⟨r1, r2⟩, ⟨t1, t2⟩, ⟨dr1, dr2⟩, ⟨dt1, dt2⟩, ⟨ddr1, ddr2⟩, ⟨ddt1, ddt2⟩, ⟨lc1, lc2⟩ =>
      let rad : Iv := ⟨r1, r2⟩
      let tan : Iv := ⟨t1, t2⟩
      let rad' : Iv := ⟨dr1, dr2⟩
      let tan' : Iv := ⟨dt1, dt2⟩
      let rad'' : Iv := ⟨ddr1, ddr2⟩
      let tan'' : Iv := ⟨ddt1, ddt2⟩
      let lamCs : Iv := ⟨lc1, lc2⟩
      match fadd rad' (fmul invN_iv_lit tan),
            fsub tan' (fmul invN_iv_lit rad),
            fsub (fadd rad'' (fscale 2 (fmul invN_iv_lit tan'))) (fmul invN2_iv_lit rad),
            fsub (fsub tan'' (fscale 2 (fmul invN_iv_lit rad'))) (fmul invN2_iv_lit tan) with
      | ⟨dR1, dR2⟩, ⟨dT1, dT2⟩, ⟨ddR1, ddR2⟩, ⟨ddT1, ddT2⟩ =>
        let dR : Iv := ⟨dR1, dR2⟩
        let dT : Iv := ⟨dT1, dT2⟩
        let ddR : Iv := ⟨ddR1, ddR2⟩
        let ddT : Iv := ⟨ddT1, ddT2⟩
        ⟨ fmul lamCs (fadd (fmul rad ct) (fmul tan st)),
          fmul lamCs (fadd (fmul (fneg rad) st) (fmul tan ct)),
          fmul lam_iv_lit (fadd (fadd (fmul h_iv_lit T_iv) (fmul Rs_iv_lit hB)) (fmul hs_iv_lit hT)),
          fmul lamCs (fadd (fmul dR ct) (fmul dT st)),
          fmul lamCs (fadd (fmul (fneg dR) st) (fmul dT ct)),
          fmul lam_iv_lit (fadd (fadd (fmul h_iv_lit invN_iv_lit) (fmul Rs_iv_lit hdB)) (fmul hs_iv_lit hdT)),
          fmul lamCs (fadd (fmul ddR ct) (fmul ddT st)),
          fmul lamCs (fadd (fmul (fneg ddR) st) (fmul ddT ct)),
          fmul lam_iv_lit (fadd (fmul Rs_iv_lit hddB) (fmul hs_iv_lit hddT)),
          rad ⟩

def fevalStrandIv (isOuter : Bool) (cs : Int) (U : Iv) : StrandIv :=
  match fmul U invN_iv_lit with
  | ⟨tlo, thi⟩ =>
    let T_iv : Iv := ⟨tlo, thi⟩
    match fcosSinIv T_iv with
    | (⟨ct1, ct2⟩, ⟨st1, st2⟩) =>
      let z0 : Iv := ⟨0, 0⟩
      let a0Iv := if isOuter then aOut0_iv_lit else aIn0_iv_lit
      fevalStrandFromHarm cs T_iv ⟨ct1, ct2⟩ ⟨st1, st2⟩
        (fevalHarmStrict U 1
          (if isOuter then aOutIvLit else aInIvLit)
          (if isOuter then bOutIvLit else bInIvLit)
          (if isOuter then tOutIvLit else tInIvLit)
          a0Iv z0 z0 z0 z0 z0 z0 z0 z0)

private lemma fevalStrandFromHarm_eq (cs : Int) (T_iv ct st : Iv) (H : HarmAcc) :
    fevalStrandFromHarm cs T_iv ct st H =
      let rad := R_iv.sub H.A
      let tan := (hs_iv.mul H.B).sub (Rs_iv.mul H.T)
      let rad' := H.dA.neg
      let tan' := (hs_iv.mul H.dB).sub (Rs_iv.mul H.dT)
      let rad'' := H.ddA.neg
      let tan'' := (hs_iv.mul H.ddB).sub (Rs_iv.mul H.ddT)
      let dR := rad'.add (invN_iv.mul tan)
      let dT := tan'.sub (invN_iv.mul rad)
      let ddR := (rad''.add ((invN_iv.mul tan').scaleInt 2)).sub (invN2_iv.mul rad)
      let ddT := (tan''.sub ((invN_iv.mul rad').scaleInt 2)).sub (invN2_iv.mul tan)
      let lamCs := lam_iv.scaleInt cs
      ⟨ lamCs.mul ((rad.mul ct).add (tan.mul st)),
        lamCs.mul ((rad.neg.mul st).add (tan.mul ct)),
        lam_iv.mul (((h_iv.mul T_iv).add (Rs_iv.mul H.B)).add (hs_iv.mul H.T)),
        lamCs.mul ((dR.mul ct).add (dT.mul st)),
        lamCs.mul ((dR.neg.mul st).add (dT.mul ct)),
        lam_iv.mul (((h_iv.mul invN_iv).add (Rs_iv.mul H.dB)).add (hs_iv.mul H.dT)),
        lamCs.mul ((ddR.mul ct).add (ddT.mul st)),
        lamCs.mul ((ddR.neg.mul st).add (ddT.mul ct)),
        lam_iv.mul ((Rs_iv.mul H.ddB).add (hs_iv.mul H.ddT)),
        rad ⟩ := by
  cases H
  unfold fevalStrandFromHarm
  simp only [fadd_eq, fsub_eq, fneg_eq, fscale_eq, fmul_eq,
    scalar_iv_lit_eq.1, scalar_iv_lit_eq.2.1, scalar_iv_lit_eq.2.2.1, scalar_iv_lit_eq.2.2.2.1,
    scalar_iv_lit_eq.2.2.2.2.1, scalar_iv_lit_eq.2.2.2.2.2.1, scalar_iv_lit_eq.2.2.2.2.2.2.1]

lemma fevalStrandIv_eq (isOuter : Bool) (cs : Int) (U : Iv) :
    fevalStrandIv isOuter cs U = evalStrandIv isOuter cs U := by
  unfold fevalStrandIv evalStrandIv
  have hz0 : (⟨0, 0⟩ : Iv) = Iv.ofInt 0 := rfl
  rw [fmul_eq, scalar_iv_lit_eq.2.2.2.2.2.1]
  cases U.mul invN_iv with | mk tlo thi =>
  dsimp only
  rw [fcosSinIv_eq]
  cases cosSinIv ⟨tlo, thi⟩ with | mk ct st =>
  cases ct with | mk ct1 ct2 =>
  cases st with | mk st1 st2 =>
  dsimp only
  rw [fevalHarmStrict_eq, hz0,
    scalar_iv_lit_eq.2.2.2.2.2.2.2.1, scalar_iv_lit_eq.2.2.2.2.2.2.2.2,
    list_iv_lit_eq.1, list_iv_lit_eq.2.1, list_iv_lit_eq.2.2.1,
    list_iv_lit_eq.2.2.2.1, list_iv_lit_eq.2.2.2.2.1, list_iv_lit_eq.2.2.2.2.2]
  have ha0 : (if isOuter then Iv.ofRat aOut0 D11 else Iv.ofRat aIn0 D11) = Iv.ofRat (strandA0 isOuter) D11 := by
    cases isOuter <;> rfl
  rw [ha0]
  exact fevalStrandFromHarm_eq cs ⟨tlo, thi⟩ ⟨ct1, ct2⟩ ⟨st1, st2⟩ _

@[inline] def fdot3Iv (u1 u2 u3 v1 v2 v3 : Iv) : Iv :=
  fadd (fadd (fmul u1 v1) (fmul u2 v2)) (fmul u3 v3)

@[inline] def fcross3Iv (u1 u2 u3 v1 v2 v3 : Iv) : Iv × Iv × Iv :=
  (fsub (fmul u2 v3) (fmul u3 v2),
   fsub (fmul u3 v1) (fmul u1 v3),
   fsub (fmul u1 v2) (fmul u2 v1))

lemma fdot3Iv_eq (u1 u2 u3 v1 v2 v3 : Iv) : fdot3Iv u1 u2 u3 v1 v2 v3 = dot3Iv u1 u2 u3 v1 v2 v3 := by
  simp [fdot3Iv, dot3Iv, fadd_eq, fmul_eq]

lemma fcross3Iv_eq (u1 u2 u3 v1 v2 v3 : Iv) : fcross3Iv u1 u2 u3 v1 v2 v3 = cross3Iv u1 u2 u3 v1 v2 v3 := by
  simp [fcross3Iv, cross3Iv, fsub_eq, fmul_eq]

def fcheckBox2DIv (o1 : Bool) (c1 : Int) (o2 : Bool) (c2 : Int)
    (uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv : Iv) : Bool :=
  match fevalStrandIv o1 c1 uBox, fevalStrandIv o2 c2 vBox with
  | ⟨p1x, p1y, p1z, v1x, v1y, v1z, a1x, a1y, a1z, _⟩,
    ⟨p2x, p2y, p2z, v2x, v2y, v2z, a2x, a2y, a2z, _⟩ =>
    match fsub p1x p2x, fsub p1y p2y, fsub p1z p2z with
    | ⟨dx1, dx2⟩, ⟨dy1, dy2⟩, ⟨dz1, dz2⟩ =>
      let dx : Iv := ⟨dx1, dx2⟩
      let dy : Iv := ⟨dy1, dy2⟩
      let dz : Iv := ⟨dz1, dz2⟩
      let d2Nat := fdot3Iv dx dy dz dx dy dz
      if ile (Int.add (Int.mul 4 SCALE) 1) d2Nat.lo then true
      else
        match fevalStrandIv o1 c1 uMid, fevalStrandIv o2 c2 vMid with
        | ⟨m1px, m1py, m1pz, m1vx, m1vy, m1vz, _, _, _, _⟩,
          ⟨m2px, m2py, m2pz, m2vx, m2vy, m2vz, _, _, _, _⟩ =>
          match fsub m1px m2px, fsub m1py m2py, fsub m1pz m2pz,
                fsub m1vx m2vx, fsub m1vy m2vy, fsub m1vz m2vz,
                fneg m2vx, fneg m2vy, fneg m2vz with
          | ⟨dmx1, dmx2⟩, ⟨dmy1, dmy2⟩, ⟨dmz1, dmz2⟩,
            ⟨dUx1, dUx2⟩, ⟨dUy1, dUy2⟩, ⟨dUz1, dUz2⟩,
            ⟨dLx1, dLx2⟩, ⟨dLy1, dLy2⟩, ⟨dLz1, dLz2⟩ =>
            let dmx : Iv := ⟨dmx1, dmx2⟩; let dmy : Iv := ⟨dmy1, dmy2⟩; let dmz : Iv := ⟨dmz1, dmz2⟩
            let f0 := fdot3Iv dmx dmy dmz dmx dmy dmz
            let gu := fscale 2 (fdot3Iv dmx dmy dmz ⟨dUx1, dUx2⟩ ⟨dUy1, dUy2⟩ ⟨dUz1, dUz2⟩)
            let gl := fscale 2 (fdot3Iv dmx dmy dmz ⟨dLx1, dLx2⟩ ⟨dLy1, dLy2⟩ ⟨dLz1, dLz2⟩)
            match fsub v1x v2x, fsub v1y v2y, fsub v1z v2z,
                  fneg v2x, fneg v2y, fneg v2z,
                  fsub a1x a2x, fsub a1y a2y, fsub a1z a2z,
                  fneg a2x, fneg a2y, fneg a2z with
            | ⟨u1, u2⟩, ⟨u3, u4⟩, ⟨u5, u6⟩,
              ⟨l1, l2⟩, ⟨l3, l4⟩, ⟨l5, l6⟩,
              ⟨uu1, uu2⟩, ⟨uu3, uu4⟩, ⟨uu5, uu6⟩,
              ⟨ul1, ul2⟩, ⟨ul3, ul4⟩, ⟨ul5, ul6⟩ =>
              let dUbx : Iv := ⟨u1, u2⟩; let dUby : Iv := ⟨u3, u4⟩; let dUbz : Iv := ⟨u5, u6⟩
              let dLbx : Iv := ⟨l1, l2⟩; let dLby : Iv := ⟨l3, l4⟩; let dLbz : Iv := ⟨l5, l6⟩
              let dULx : Iv := ⟨ul1, ul2⟩; let dULy : Iv := ⟨ul3, ul4⟩; let dULz : Iv := ⟨ul5, ul6⟩
              let huu := fadd (fdot3Iv dUbx dUby dUbz dUbx dUby dUbz) (fdot3Iv dx dy dz ⟨uu1, uu2⟩ ⟨uu3, uu4⟩ ⟨uu5, uu6⟩)
              let hul := fscale 2 (fadd (fdot3Iv dUbx dUby dUbz dLbx dLby dLbz) (fdot3Iv dx dy dz dULx dULy dULz))
              let hll := fadd (fdot3Iv dLbx dLby dLbz dLbx dLby dLbz) (fdot3Iv dx dy dz dULx dULy dULz)
              let dudl := fmul duIv dlIv
              let d2Q := fadd (fadd (fadd (fadd (fadd f0 (fmul gu duIv)) (fmul gl dlIv)) (fmul huu du2Iv)) (fmul hul dudl)) (fmul hll dl2Iv)
              ile (Int.add (Int.mul 4 SCALE) 1) d2Q.lo

lemma fcheckBox2DIv_eq (o1 : Bool) (c1 : Int) (o2 : Bool) (c2 : Int)
    (uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv : Iv) :
    fcheckBox2DIv o1 c1 o2 c2 uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv =
    checkBox2DIv o1 c1 o2 c2 uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv := by
  unfold fcheckBox2DIv checkBox2DIv checkBox2DWith
  simp only [fevalStrandIv_eq, fdot3Iv_eq, fadd_eq, fsub_eq, fneg_eq, fscale_eq, fmul_eq, ile_eq_decide]
  have hlt_iff : ∀ x : Int, decide (Int.add (Int.mul 4 SCALE) 1 ≤ x) = decide (4 * SCALE < x) := by
    intro x
    by_cases h : 4 * SCALE < x
    · have h1 : Int.add (Int.mul 4 SCALE) 1 ≤ x := by change 4 * SCALE + 1 ≤ x; omega
      rw [decide_eq_true h1, decide_eq_true h]
    · have h1 : ¬ Int.add (Int.mul 4 SCALE) 1 ≤ x := by change ¬ (4 * SCALE + 1 ≤ x); omega
      rw [decide_eq_false h1, decide_eq_false h]
  cases evalStrandIv o1 c1 uBox with | mk p1x p1y p1z v1x v1y v1z a1x a1y a1z rad1 =>
  cases evalStrandIv o2 c2 vBox with | mk p2x p2y p2z v2x v2y v2z a2x a2y a2z rad2 =>
  dsimp only
  cases p1x.sub p2x with | mk dx1 dx2 =>
  cases p1y.sub p2y with | mk dy1 dy2 =>
  cases p1z.sub p2z with | mk dz1 dz2 =>
  dsimp only
  rw [hlt_iff]
  by_cases hnat : 4 * SCALE < (dot3Iv ⟨dx1, dx2⟩ ⟨dy1, dy2⟩ ⟨dz1, dz2⟩ ⟨dx1, dx2⟩ ⟨dy1, dy2⟩ ⟨dz1, dz2⟩).lo
  · simp only [hnat, decide_true, ↓reduceIte]
  · simp only [hnat, decide_false, Bool.false_eq_true, ↓reduceIte]
    cases evalStrandIv o1 c1 uMid with | mk m1px m1py m1pz m1vx m1vy m1vz m1ax m1ay m1az m1r =>
    cases evalStrandIv o2 c2 vMid with | mk m2px m2py m2pz m2vx m2vy m2vz m2ax m2ay m2az m2r =>
    dsimp only
    cases m1px.sub m2px with | mk dmx1 dmx2 =>
    cases m1py.sub m2py with | mk dmy1 dmy2 =>
    cases m1pz.sub m2pz with | mk dmz1 dmz2 =>
    cases m1vx.sub m2vx with | mk dUx1 dUx2 =>
    cases m1vy.sub m2vy with | mk dUy1 dUy2 =>
    cases m1vz.sub m2vz with | mk dUz1 dUz2 =>
    cases m2vx.neg with | mk dLx1 dLx2 =>
    cases m2vy.neg with | mk dLy1 dLy2 =>
    cases m2vz.neg with | mk dLz1 dLz2 =>
    dsimp only
    cases v1x.sub v2x with | mk u1 u2 =>
    cases v1y.sub v2y with | mk u3 u4 =>
    cases v1z.sub v2z with | mk u5 u6 =>
    cases v2x.neg with | mk l1 l2 =>
    cases v2y.neg with | mk l3 l4 =>
    cases v2z.neg with | mk l5 l6 =>
    cases a1x.sub a2x with | mk uu1 uu2 =>
    cases a1y.sub a2y with | mk uu3 uu4 =>
    cases a1z.sub a2z with | mk uu5 uu6 =>
    cases a2x.neg with | mk ul1 ul2 =>
    cases a2y.neg with | mk ul3 ul4 =>
    cases a2z.neg with | mk ul5 ul6 =>
    dsimp only
    exact hlt_iff _

def fcheckCurv1DIv (isOuter : Bool) (v2Max : Int) (U : Iv) : Bool :=
  match fevalStrandIv isOuter 1 U with
  | ⟨_, _, _, vx, vy, vz, ax, ay, az, rad⟩ =>
    match fdot3Iv vx vy vz vx vy vz, fcross3Iv vx vy vz ax ay az with
    | ⟨v2lo, v2hi⟩, (cx, cy, cz) =>
      let v2 : Iv := ⟨v2lo, v2hi⟩
      let cr2 := fdot3Iv cx cy cz cx cy cz
      let km := fsub (fmul (fmul v2 v2) v2) cr2
      let lrad := fmul lam_iv_lit rad
      ile 1 v2lo && ile v2hi v2Max && ile 1 km.lo && ile (Int.add SCALE 1) lrad.lo

lemma fcheckCurv1DIv_eq (isOuter : Bool) (v2Max : Int) (U : Iv) :
    fcheckCurv1DIv isOuter v2Max U = checkCurv1DIv isOuter v2Max U := by
  unfold fcheckCurv1DIv checkCurv1DIv checkCurv1DWith
  simp only [fevalStrandIv_eq, fdot3Iv_eq, fcross3Iv_eq, fsub_eq, fmul_eq, scalar_iv_lit_eq.2.1, ile_eq_decide]
  have h1 : ∀ x : Int, decide ((1 : Int) ≤ x) = decide (0 < x) := fun x => by
    by_cases h : 0 < x <;> [rw [decide_eq_true (by omega), decide_eq_true h];
                            rw [decide_eq_false (by omega), decide_eq_false h]]
  have h2 : ∀ x : Int, decide (Int.add SCALE 1 ≤ x) = decide (SCALE < x) := fun x => by
    by_cases h : SCALE < x
    · rw [decide_eq_true (by change SCALE + 1 ≤ x; omega), decide_eq_true h]
    · rw [decide_eq_false (by change ¬ (SCALE + 1 ≤ x); omega), decide_eq_false h]
  cases evalStrandIv isOuter 1 U with | mk px py pz vx vy vz ax ay az rad =>
  dsimp only
  cases dot3Iv vx vy vz vx vy vz with | mk v2lo v2hi =>
  dsimp only
  simp only [h1, h2]


def fevalHarmFast :
    ℕ → List (Iv × Iv) → List Iv → List Iv → List Iv →
    Iv → Iv → Iv → Iv → Iv → Iv → Iv → Iv → Iv → HarmAcc
  | _, [], _, _, _, a, da, dda, b, db, ddb, t, dt, ddt =>
    ⟨a, da, dda, b, db, ddb, t, dt, ddt⟩
  | _, _, [], _, _, a, da, dda, b, db, ddb, t, dt, ddt =>
    ⟨a, da, dda, b, db, ddb, t, dt, ddt⟩
  | _, _, _, [], _, a, da, dda, b, db, ddb, t, dt, ddt =>
    ⟨a, da, dda, b, db, ddb, t, dt, ddt⟩
  | _, _, _, _, [], a, da, dda, b, db, ddb, t, dt, ddt =>
    ⟨a, da, dda, b, db, ddb, t, dt, ddt⟩
  | k, (ck, sk) :: css, ak :: aks, bk :: bks, tk :: tks, a, da, dda, b, db, ddb, t, dt, ddt =>
    let kI : Int := Int.ofNat k
    let k2 : Int := Int.mul kI kI
    match ck, sk with
    | ⟨clo, chi⟩, ⟨slo, shi⟩ =>
      let ckv : Iv := ⟨clo, chi⟩
      let skv : Iv := ⟨slo, shi⟩
      match fmulSign ak ckv, fmulSign bk skv, fmulSign tk skv with
      | ⟨akc1, akc2⟩, ⟨bks1, bks2⟩, ⟨tks1, tks2⟩ =>
        let akC : Iv := ⟨akc1, akc2⟩
        let bkS : Iv := ⟨bks1, bks2⟩
        let tkS : Iv := ⟨tks1, tks2⟩
        match fadd a akC, fsub da (fscale kI (fmulSign ak skv)), fsub dda (fscale k2 akC),
              fadd b bkS, fadd db (fscale kI (fmulSign bk ckv)), fsub ddb (fscale k2 bkS),
              fadd t tkS, fadd dt (fscale kI (fmulSign tk ckv)), fsub ddt (fscale k2 tkS) with
        | ⟨a1, a2⟩, ⟨da1, da2⟩, ⟨dda1, dda2⟩, ⟨b1, b2⟩, ⟨db1, db2⟩, ⟨ddb1, ddb2⟩, ⟨t1, t2⟩, ⟨dt1, dt2⟩, ⟨ddt1, ddt2⟩ =>
          fevalHarmFast (k + 1) css aks bks tks
            ⟨a1, a2⟩ ⟨da1, da2⟩ ⟨dda1, dda2⟩
            ⟨b1, b2⟩ ⟨db1, db2⟩ ⟨ddb1, ddb2⟩
            ⟨t1, t2⟩ ⟨dt1, dt2⟩ ⟨ddt1, ddt2⟩

private lemma fevalHarmFast_cons (k : ℕ) (ck sk : Iv) (css : List (Iv × Iv))
    (ak bk tk : Iv) (aks bks tks : List Iv) (a da dda b db ddb t dt ddt : Iv) :
    fevalHarmFast k ((ck, sk) :: css) (ak :: aks) (bk :: bks) (tk :: tks) a da dda b db ddb t dt ddt =
    fevalHarmFast (k + 1) css aks bks tks
      (fadd a (fmulSign ak ck))
      (fsub da (fscale (Int.ofNat k) (fmulSign ak sk)))
      (fsub dda (fscale (Int.mul (Int.ofNat k) (Int.ofNat k)) (fmulSign ak ck)))
      (fadd b (fmulSign bk sk))
      (fadd db (fscale (Int.ofNat k) (fmulSign bk ck)))
      (fsub ddb (fscale (Int.mul (Int.ofNat k) (Int.ofNat k)) (fmulSign bk sk)))
      (fadd t (fmulSign tk sk))
      (fadd dt (fscale (Int.ofNat k) (fmulSign tk ck)))
      (fsub ddt (fscale (Int.mul (Int.ofNat k) (Int.ofNat k)) (fmulSign tk sk))) := by
  rcases ck with ⟨clo, chi⟩
  rcases sk with ⟨slo, shi⟩
  conv_lhs => unfold fevalHarmFast

private lemma mem_fevalHarmFast {u : ℝ} (k : ℕ) (css : List (Iv × Iv)) :
    ∀ (as bs ts : List Int)
      (a da dda b db ddb t dt ddt : Iv)
      (vA vdA vddA vB vdB vddB vT vdT vddT : ℝ),
      css.length = as.length → as.length = bs.length → as.length = ts.length →
      (∀ j < css.length, (css.getD j (⟨0, 0⟩, ⟨0, 0⟩)).1.Mem (Real.cos (((k + j : ℕ) : ℝ) * u)) ∧
                         (css.getD j (⟨0, 0⟩, ⟨0, 0⟩)).2.Mem (Real.sin (((k + j : ℕ) : ℝ) * u))) →
      a.Mem vA → da.Mem vdA → dda.Mem vddA →
      b.Mem vB → db.Mem vdB → ddb.Mem vddB →
      t.Mem vT → dt.Mem vdT → ddt.Mem vddT →
      let res := fevalHarmFast k css
        (as.map (fun p => Iv.ofRat p D11)) (bs.map (fun p => Iv.ofRat p D11))
        (ts.map (fun p => Iv.ofRat p D11)) a da dda b db ddb t dt ddt
      res.A.Mem (vA + ∑ j ∈ Finset.range as.length, ((as.getD j 0 : Int) : ℝ) / (D11 : ℝ) * Real.cos (((k + j : ℕ) : ℝ) * u)) ∧
      res.dA.Mem (vdA - ∑ j ∈ Finset.range as.length, ((k + j : ℕ) : ℝ) * (((as.getD j 0 : Int) : ℝ) / (D11 : ℝ)) * Real.sin (((k + j : ℕ) : ℝ) * u)) ∧
      res.ddA.Mem (vddA - ∑ j ∈ Finset.range as.length, (((k + j : ℕ) : ℝ) ^ 2) * (((as.getD j 0 : Int) : ℝ) / (D11 : ℝ)) * Real.cos (((k + j : ℕ) : ℝ) * u)) ∧
      res.B.Mem (vB + ∑ j ∈ Finset.range bs.length, ((bs.getD j 0 : Int) : ℝ) / (D11 : ℝ) * Real.sin (((k + j : ℕ) : ℝ) * u)) ∧
      res.dB.Mem (vdB + ∑ j ∈ Finset.range bs.length, ((k + j : ℕ) : ℝ) * (((bs.getD j 0 : Int) : ℝ) / (D11 : ℝ)) * Real.cos (((k + j : ℕ) : ℝ) * u)) ∧
      res.ddB.Mem (vddB - ∑ j ∈ Finset.range bs.length, (((k + j : ℕ) : ℝ) ^ 2) * (((bs.getD j 0 : Int) : ℝ) / (D11 : ℝ)) * Real.sin (((k + j : ℕ) : ℝ) * u)) ∧
      res.T.Mem (vT + ∑ j ∈ Finset.range ts.length, ((ts.getD j 0 : Int) : ℝ) / (D11 : ℝ) * Real.sin (((k + j : ℕ) : ℝ) * u)) ∧
      res.dT.Mem (vdT + ∑ j ∈ Finset.range ts.length, ((k + j : ℕ) : ℝ) * (((ts.getD j 0 : Int) : ℝ) / (D11 : ℝ)) * Real.cos (((k + j : ℕ) : ℝ) * u)) ∧
      res.ddT.Mem (vddT - ∑ j ∈ Finset.range ts.length, (((k + j : ℕ) : ℝ) ^ 2) * (((ts.getD j 0 : Int) : ℝ) / (D11 : ℝ)) * Real.sin (((k + j : ℕ) : ℝ) * u)) := by
  induction css generalizing k with
  | nil =>
    intro as bs ts a da dda b db ddb t dt ddt vA vdA vddA vB vdB vddB vT vdT vddT
      h0 h1 h2 _ hA hdA hddA hB hdB hddB hT hdT hddT
    cases as with
    | cons _ _ => simp at h0
    | nil =>
      cases bs with
      | cons _ _ => simp at h1
      | nil =>
        cases ts with
        | cons _ _ => simp at h2
        | nil =>
          simpa [fevalHarmFast] using ⟨hA, hdA, hddA, hB, hdB, hddB, hT, hdT, hddT⟩
  | cons cs css ih =>
    rcases cs with ⟨ck, sk⟩
    intro as bs ts a da dda b db ddb t dt ddt vA vdA vddA vB vdB vddB vT vdT vddT
      h0 h1 h2 hcs hA hdA hddA hB hdB hddB hT hdT hddT
    cases as with
    | nil => simp at h0
    | cons a0 as =>
      cases bs with
      | nil => simp at h1
      | cons b0 bs =>
        cases ts with
        | nil => simp at h2
        | cons t0 ts =>
          simp only [List.length_cons, Nat.succ.injEq] at h0 h1 h2
          have hD : 0 < D11 := by decide
          have ha : (Iv.ofRat a0 D11).Mem ((a0 : ℝ) / (D11 : ℝ)) := Iv.mem_ofRat a0 hD
          have hb : (Iv.ofRat b0 D11).Mem ((b0 : ℝ) / (D11 : ℝ)) := Iv.mem_ofRat b0 hD
          have ht : (Iv.ofRat t0 D11).Mem ((t0 : ℝ) / (D11 : ℝ)) := Iv.mem_ofRat t0 hD
          have hcs0 : ck.Mem (Real.cos ((k : ℝ) * u)) ∧ sk.Mem (Real.sin ((k : ℝ) * u)) := by
            simpa using hcs 0 (by simp)
          have hcs' : ∀ j < css.length, (css.getD j (⟨0, 0⟩, ⟨0, 0⟩)).1.Mem (Real.cos (((k + 1 + j : ℕ) : ℝ) * u)) ∧
              (css.getD j (⟨0, 0⟩, ⟨0, 0⟩)).2.Mem (Real.sin (((k + 1 + j : ℕ) : ℝ) * u)) := by
            intro j hj
            have h := hcs (j + 1) (by simp; omega)
            simpa [show k + (j + 1) = k + 1 + j by omega] using h
          set kI : Int := Int.ofNat k
          set k2 : Int := Int.mul kI kI
          have hakC := mem_fmulSign ha hcs0.1
          have hbkS := mem_fmulSign hb hcs0.2
          have htkS := mem_fmulSign ht hcs0.2
          have hA' : (fadd a (fmulSign (Iv.ofRat a0 D11) ck)).Mem (vA + (a0 : ℝ) / (D11 : ℝ) * Real.cos ((k : ℝ) * u)) := by
            rw [fadd_eq]; exact Iv.mem_add hA hakC
          have hkI_r : (kI : ℝ) = (k : ℝ) := by
            dsimp only [kI]; change ((k : Int) : ℝ) = (k : ℝ); push_cast; rfl
          have hdA' : (fsub da (fscale kI (fmulSign (Iv.ofRat a0 D11) sk))).Mem
              (vdA - (k : ℝ) * ((a0 : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u)) := by
            rw [fsub_eq, fscale_eq]
            have := Iv.mem_sub hdA (Iv.mem_scaleInt kI (mem_fmulSign ha hcs0.2))
            rw [hkI_r] at this; convert this using 1; ring
          have hk2_r : (k2 : ℝ) = (k : ℝ) ^ 2 := by
            dsimp only [k2, kI]
            change (((k : Int) * (k : Int) : Int) : ℝ) = (k : ℝ) ^ 2
            push_cast; ring
          have hddA' : (fsub dda (fscale k2 (fmulSign (Iv.ofRat a0 D11) ck))).Mem
              (vddA - ((k : ℝ) ^ 2) * ((a0 : ℝ) / (D11 : ℝ)) * Real.cos ((k : ℝ) * u)) := by
            rw [fsub_eq, fscale_eq]
            have := Iv.mem_sub hddA (Iv.mem_scaleInt k2 hakC)
            rw [hk2_r] at this; convert this using 1; ring
          have hB' : (fadd b (fmulSign (Iv.ofRat b0 D11) sk)).Mem (vB + (b0 : ℝ) / (D11 : ℝ) * Real.sin ((k : ℝ) * u)) := by
            rw [fadd_eq]; exact Iv.mem_add hB hbkS
          have hdB' : (fadd db (fscale kI (fmulSign (Iv.ofRat b0 D11) ck))).Mem
              (vdB + (k : ℝ) * ((b0 : ℝ) / (D11 : ℝ)) * Real.cos ((k : ℝ) * u)) := by
            rw [fadd_eq, fscale_eq]
            have := Iv.mem_add hdB (Iv.mem_scaleInt kI (mem_fmulSign hb hcs0.1))
            rw [hkI_r] at this; convert this using 1; ring
          have hddB' : (fsub ddb (fscale k2 (fmulSign (Iv.ofRat b0 D11) sk))).Mem
              (vddB - ((k : ℝ) ^ 2) * ((b0 : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u)) := by
            rw [fsub_eq, fscale_eq]
            have := Iv.mem_sub hddB (Iv.mem_scaleInt k2 hbkS)
            rw [hk2_r] at this; convert this using 1; ring
          have hT' : (fadd t (fmulSign (Iv.ofRat t0 D11) sk)).Mem (vT + (t0 : ℝ) / (D11 : ℝ) * Real.sin ((k : ℝ) * u)) := by
            rw [fadd_eq]; exact Iv.mem_add hT htkS
          have hdT' : (fadd dt (fscale kI (fmulSign (Iv.ofRat t0 D11) ck))).Mem
              (vdT + (k : ℝ) * ((t0 : ℝ) / (D11 : ℝ)) * Real.cos ((k : ℝ) * u)) := by
            rw [fadd_eq, fscale_eq]
            have := Iv.mem_add hdT (Iv.mem_scaleInt kI (mem_fmulSign ht hcs0.1))
            rw [hkI_r] at this; convert this using 1; ring
          have hddT' : (fsub ddt (fscale k2 (fmulSign (Iv.ofRat t0 D11) sk))).Mem
              (vddT - ((k : ℝ) ^ 2) * ((t0 : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u)) := by
            rw [fsub_eq, fscale_eq]
            have := Iv.mem_sub hddT (Iv.mem_scaleInt k2 htkS)
            rw [hk2_r] at this; convert this using 1; ring
          have hih := ih (k + 1) as bs ts
            (fadd a (fmulSign (Iv.ofRat a0 D11) ck))
            (fsub da (fscale kI (fmulSign (Iv.ofRat a0 D11) sk)))
            (fsub dda (fscale k2 (fmulSign (Iv.ofRat a0 D11) ck)))
            (fadd b (fmulSign (Iv.ofRat b0 D11) sk))
            (fadd db (fscale kI (fmulSign (Iv.ofRat b0 D11) ck)))
            (fsub ddb (fscale k2 (fmulSign (Iv.ofRat b0 D11) sk)))
            (fadd t (fmulSign (Iv.ofRat t0 D11) sk))
            (fadd dt (fscale kI (fmulSign (Iv.ofRat t0 D11) ck)))
            (fsub ddt (fscale k2 (fmulSign (Iv.ofRat t0 D11) sk)))
            (vA + (a0 : ℝ) / (D11 : ℝ) * Real.cos ((k : ℝ) * u))
            (vdA - (k : ℝ) * ((a0 : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u))
            (vddA - ((k : ℝ) ^ 2) * ((a0 : ℝ) / (D11 : ℝ)) * Real.cos ((k : ℝ) * u))
            (vB + (b0 : ℝ) / (D11 : ℝ) * Real.sin ((k : ℝ) * u))
            (vdB + (k : ℝ) * ((b0 : ℝ) / (D11 : ℝ)) * Real.cos ((k : ℝ) * u))
            (vddB - ((k : ℝ) ^ 2) * ((b0 : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u))
            (vT + (t0 : ℝ) / (D11 : ℝ) * Real.sin ((k : ℝ) * u))
            (vdT + (k : ℝ) * ((t0 : ℝ) / (D11 : ℝ)) * Real.cos ((k : ℝ) * u))
            (vddT - ((k : ℝ) ^ 2) * ((t0 : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u))
            h0 h1 h2 hcs' hA' hdA' hddA' hB' hdB' hddB' hT' hdT' hddT'
          have hstep : fevalHarmFast k ((ck, sk) :: css)
              ((a0 :: as).map (fun p => Iv.ofRat p D11)) ((b0 :: bs).map (fun p => Iv.ofRat p D11))
              ((t0 :: ts).map (fun p => Iv.ofRat p D11)) a da dda b db ddb t dt ddt =
              fevalHarmFast (k + 1) css
              (as.map (fun p => Iv.ofRat p D11)) (bs.map (fun p => Iv.ofRat p D11))
              (ts.map (fun p => Iv.ofRat p D11))
              (fadd a (fmulSign (Iv.ofRat a0 D11) ck))
              (fsub da (fscale kI (fmulSign (Iv.ofRat a0 D11) sk)))
              (fsub dda (fscale k2 (fmulSign (Iv.ofRat a0 D11) ck)))
              (fadd b (fmulSign (Iv.ofRat b0 D11) sk))
              (fadd db (fscale kI (fmulSign (Iv.ofRat b0 D11) ck)))
              (fsub ddb (fscale k2 (fmulSign (Iv.ofRat b0 D11) sk)))
              (fadd t (fmulSign (Iv.ofRat t0 D11) sk))
              (fadd dt (fscale kI (fmulSign (Iv.ofRat t0 D11) ck)))
              (fsub ddt (fscale k2 (fmulSign (Iv.ofRat t0 D11) sk))) :=
            fevalHarmFast_cons k ck sk css (Iv.ofRat a0 D11) (Iv.ofRat b0 D11) (Iv.ofRat t0 D11) _ _ _ a da dda b db ddb t dt ddt
          dsimp only at hih ⊢
          rw [hstep, List.length_cons, List.length_cons, List.length_cons]
          have hshift : ∀ (L : List Int) (x : Int) (f : ℕ → Int → ℝ),
              ∑ j ∈ Finset.range (L.length + 1), f (k + j) ((x :: L).getD j 0) =
                f k x + ∑ j ∈ Finset.range L.length, f (k + 1 + j) (L.getD j 0) := by
            intro L x f
            rw [Finset.sum_range_succ', add_comm]
            simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ]
            congr 1; apply Finset.sum_congr rfl; intro j _
            rw [show k + (j + 1) = k + 1 + j by omega]
          rcases hih with ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · have he : vA + ∑ j ∈ Finset.range (as.length + 1), ((a0 :: as).getD j 0 : ℝ) / (D11 : ℝ) * Real.cos (((k + j : ℕ) : ℝ) * u) =
                vA + (a0 : ℝ) / (D11 : ℝ) * Real.cos ((k : ℝ) * u) + ∑ j ∈ Finset.range as.length, (as.getD j 0 : ℝ) / (D11 : ℝ) * Real.cos (((k + 1 + j : ℕ) : ℝ) * u) := by
              rw [hshift as a0 (fun m c => ((c : Int) : ℝ) / (D11 : ℝ) * Real.cos ((m : ℝ) * u))]; ring
            exact he.symm ▸ i1
          · have he : vdA - ∑ j ∈ Finset.range (as.length + 1), ((k + j : ℕ) : ℝ) * (((a0 :: as).getD j 0 : ℝ) / (D11 : ℝ)) * Real.sin (((k + j : ℕ) : ℝ) * u) =
                vdA - (k : ℝ) * ((a0 : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u) - ∑ j ∈ Finset.range as.length, ((k + 1 + j : ℕ) : ℝ) * ((as.getD j 0 : ℝ) / (D11 : ℝ)) * Real.sin (((k + 1 + j : ℕ) : ℝ) * u) := by
              rw [hshift as a0 (fun m c => (m : ℝ) * (((c : Int) : ℝ) / (D11 : ℝ)) * Real.sin ((m : ℝ) * u))]; ring
            exact he.symm ▸ i2
          · have he : vddA - ∑ j ∈ Finset.range (as.length + 1), ((k + j : ℕ) : ℝ) ^ 2 * (((a0 :: as).getD j 0 : ℝ) / (D11 : ℝ)) * Real.cos (((k + j : ℕ) : ℝ) * u) =
                vddA - (k : ℝ) ^ 2 * ((a0 : ℝ) / (D11 : ℝ)) * Real.cos ((k : ℝ) * u) - ∑ j ∈ Finset.range as.length, ((k + 1 + j : ℕ) : ℝ) ^ 2 * ((as.getD j 0 : ℝ) / (D11 : ℝ)) * Real.cos (((k + 1 + j : ℕ) : ℝ) * u) := by
              rw [hshift as a0 (fun m c => ((m : ℝ) ^ 2) * (((c : Int) : ℝ) / (D11 : ℝ)) * Real.cos ((m : ℝ) * u))]; ring
            exact he.symm ▸ i3
          · have he : vB + ∑ j ∈ Finset.range (bs.length + 1), ((b0 :: bs).getD j 0 : ℝ) / (D11 : ℝ) * Real.sin (((k + j : ℕ) : ℝ) * u) =
                vB + (b0 : ℝ) / (D11 : ℝ) * Real.sin ((k : ℝ) * u) + ∑ j ∈ Finset.range bs.length, (bs.getD j 0 : ℝ) / (D11 : ℝ) * Real.sin (((k + 1 + j : ℕ) : ℝ) * u) := by
              rw [hshift bs b0 (fun m c => ((c : Int) : ℝ) / (D11 : ℝ) * Real.sin ((m : ℝ) * u))]; ring
            exact he.symm ▸ i4
          · have he : vdB + ∑ j ∈ Finset.range (bs.length + 1), ((k + j : ℕ) : ℝ) * (((b0 :: bs).getD j 0 : ℝ) / (D11 : ℝ)) * Real.cos (((k + j : ℕ) : ℝ) * u) =
                vdB + (k : ℝ) * ((b0 : ℝ) / (D11 : ℝ)) * Real.cos ((k : ℝ) * u) + ∑ j ∈ Finset.range bs.length, ((k + 1 + j : ℕ) : ℝ) * ((bs.getD j 0 : ℝ) / (D11 : ℝ)) * Real.cos (((k + 1 + j : ℕ) : ℝ) * u) := by
              rw [hshift bs b0 (fun m c => (m : ℝ) * (((c : Int) : ℝ) / (D11 : ℝ)) * Real.cos ((m : ℝ) * u))]; ring
            exact he.symm ▸ i5
          · have he : vddB - ∑ j ∈ Finset.range (bs.length + 1), ((k + j : ℕ) : ℝ) ^ 2 * (((b0 :: bs).getD j 0 : ℝ) / (D11 : ℝ)) * Real.sin (((k + j : ℕ) : ℝ) * u) =
                vddB - (k : ℝ) ^ 2 * ((b0 : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u) - ∑ j ∈ Finset.range bs.length, ((k + 1 + j : ℕ) : ℝ) ^ 2 * ((bs.getD j 0 : ℝ) / (D11 : ℝ)) * Real.sin (((k + 1 + j : ℕ) : ℝ) * u) := by
              rw [hshift bs b0 (fun m c => ((m : ℝ) ^ 2) * (((c : Int) : ℝ) / (D11 : ℝ)) * Real.sin ((m : ℝ) * u))]; ring
            exact he.symm ▸ i6
          · have he : vT + ∑ j ∈ Finset.range (ts.length + 1), ((t0 :: ts).getD j 0 : ℝ) / (D11 : ℝ) * Real.sin (((k + j : ℕ) : ℝ) * u) =
                vT + (t0 : ℝ) / (D11 : ℝ) * Real.sin ((k : ℝ) * u) + ∑ j ∈ Finset.range ts.length, (ts.getD j 0 : ℝ) / (D11 : ℝ) * Real.sin (((k + 1 + j : ℕ) : ℝ) * u) := by
              rw [hshift ts t0 (fun m c => ((c : Int) : ℝ) / (D11 : ℝ) * Real.sin ((m : ℝ) * u))]; ring
            exact he.symm ▸ i7
          · have he : vdT + ∑ j ∈ Finset.range (ts.length + 1), ((k + j : ℕ) : ℝ) * (((t0 :: ts).getD j 0 : ℝ) / (D11 : ℝ)) * Real.cos (((k + j : ℕ) : ℝ) * u) =
                vdT + (k : ℝ) * ((t0 : ℝ) / (D11 : ℝ)) * Real.cos ((k : ℝ) * u) + ∑ j ∈ Finset.range ts.length, ((k + 1 + j : ℕ) : ℝ) * ((ts.getD j 0 : ℝ) / (D11 : ℝ)) * Real.cos (((k + 1 + j : ℕ) : ℝ) * u) := by
              rw [hshift ts t0 (fun m c => (m : ℝ) * (((c : Int) : ℝ) / (D11 : ℝ)) * Real.cos ((m : ℝ) * u))]; ring
            exact he.symm ▸ i8
          · have he : vddT - ∑ j ∈ Finset.range (ts.length + 1), ((k + j : ℕ) : ℝ) ^ 2 * (((t0 :: ts).getD j 0 : ℝ) / (D11 : ℝ)) * Real.sin (((k + j : ℕ) : ℝ) * u) =
                vddT - (k : ℝ) ^ 2 * ((t0 : ℝ) / (D11 : ℝ)) * Real.sin ((k : ℝ) * u) - ∑ j ∈ Finset.range ts.length, ((k + 1 + j : ℕ) : ℝ) ^ 2 * ((ts.getD j 0 : ℝ) / (D11 : ℝ)) * Real.sin (((k + 1 + j : ℕ) : ℝ) * u) := by
              rw [hshift ts t0 (fun m c => ((m : ℝ) ^ 2) * (((c : Int) : ℝ) / (D11 : ℝ)) * Real.sin ((m : ℝ) * u))]; ring
            exact he.symm ▸ i9

def evalHarm24Fast (isOuter : Bool) (U : Iv) : HarmAcc :=
  let z0 : Iv := ⟨0, 0⟩
  let a0Iv := if isOuter then aOut0_iv_lit else aIn0_iv_lit
  fevalHarmFast 1 (evalCosSin24 U)
    (if isOuter then aOutIvLit else aInIvLit)
    (if isOuter then bOutIvLit else bInIvLit)
    (if isOuter then tOutIvLit else tInIvLit)
    a0Iv z0 z0 z0 z0 z0 z0 z0 z0

private lemma mem_evalHarm24Fast (isOuter : Bool) {u : ℝ} {U : Iv} (hU : U.Mem u) :
    let h := evalHarm24Fast isOuter U
    h.A.Mem (fourierCos (strandA0 isOuter) (strandAs isOuter) u) ∧
    h.dA.Mem (fourierCosDeriv (strandAs isOuter) u) ∧
    h.ddA.Mem (fourierCosDeriv2 (strandAs isOuter) u) ∧
    h.B.Mem (fourierSin (strandBs isOuter) u) ∧
    h.dB.Mem (fourierSinDeriv (strandBs isOuter) u) ∧
    h.ddB.Mem (fourierSinDeriv2 (strandBs isOuter) u) ∧
    h.T.Mem (fourierSin (strandTs isOuter) u) ∧
    h.dT.Mem (fourierSinDeriv (strandTs isOuter) u) ∧
    h.ddT.Mem (fourierSinDeriv2 (strandTs isOuter) u) := by
  unfold evalHarm24Fast
  have hD : 0 < D11 := by decide
  have hz0 : (⟨0, 0⟩ : Iv).Mem (0 : ℝ) := ⟨by simp, by simp⟩
  have ha0_eq : (if isOuter then aOut0_iv_lit else aIn0_iv_lit) = Iv.ofRat (strandA0 isOuter) D11 := by
    rw [scalar_iv_lit_eq.2.2.2.2.2.2.2.1, scalar_iv_lit_eq.2.2.2.2.2.2.2.2]
    cases isOuter <;> rfl
  have ha0 : (Iv.ofRat (strandA0 isOuter) D11).Mem ((strandA0 isOuter : ℝ) / (D11 : ℝ)) :=
    Iv.mem_ofRat (strandA0 isOuter) hD
  have hmapA : (if isOuter then aOutIvLit else aInIvLit) = (strandAs isOuter).map (fun p => Iv.ofRat p D11) := by
    rw [list_iv_lit_eq.1, list_iv_lit_eq.2.2.2.1]; cases isOuter <;> rfl
  have hmapB : (if isOuter then bOutIvLit else bInIvLit) = (strandBs isOuter).map (fun p => Iv.ofRat p D11) := by
    rw [list_iv_lit_eq.2.1, list_iv_lit_eq.2.2.2.2.1]; cases isOuter <;> rfl
  have hmapT : (if isOuter then tOutIvLit else tInIvLit) = (strandTs isOuter).map (fun p => Iv.ofRat p D11) := by
    rw [list_iv_lit_eq.2.2.1, list_iv_lit_eq.2.2.2.2.2]; cases isOuter <;> rfl
  rw [ha0_eq, hmapA, hmapB, hmapT]
  have hcs24 := mem_evalCosSin24 hU
  have hlenA : (strandAs isOuter).length = 24 := by cases isOuter <;> decide
  have hlen1 : (strandAs isOuter).length = (strandBs isOuter).length := by cases isOuter <;> decide
  have hlen2 : (strandAs isOuter).length = (strandTs isOuter).length := by cases isOuter <;> decide
  have hcs_m : ∀ j < (evalCosSin24 U).length,
      ((evalCosSin24 U).getD j (⟨0, 0⟩, ⟨0, 0⟩)).1.Mem (Real.cos (((1 + j : ℕ) : ℝ) * u)) ∧
      ((evalCosSin24 U).getD j (⟨0, 0⟩, ⟨0, 0⟩)).2.Mem (Real.sin (((1 + j : ℕ) : ℝ) * u)) := by
    intro j hj
    rw [hcs24.1] at hj
    have h := hcs24.2 j hj
    rwa [show ((1 + j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
  have hharm := mem_fevalHarmFast 1 (evalCosSin24 U) (strandAs isOuter) (strandBs isOuter) (strandTs isOuter)
    (Iv.ofRat (strandA0 isOuter) D11) ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩
    ((strandA0 isOuter : ℝ) / (D11 : ℝ)) 0 0 0 0 0 0 0 0
    (hcs24.1.trans hlenA.symm) hlen1 hlen2 hcs_m ha0 hz0 hz0 hz0 hz0 hz0 hz0 hz0 hz0
  rcases hharm with ⟨hA, hdA, hddA, hB, hdB, hddB, hT, hdT, hddT⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have he : fourierCos (strandA0 isOuter) (strandAs isOuter) u =
        (strandA0 isOuter : ℝ) / (D11 : ℝ) + ∑ j ∈ Finset.range (strandAs isOuter).length,
          ((strandAs isOuter).getD j 0 : ℝ) / (D11 : ℝ) * Real.cos (((1 + j : ℕ) : ℝ) * u) := by
      unfold fourierCos; congr 1; apply Finset.sum_congr rfl; intro j _
      rw [show ((1 + j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hA
  · have he : fourierCosDeriv (strandAs isOuter) u =
        0 - ∑ j ∈ Finset.range (strandAs isOuter).length,
          ((1 + j : ℕ) : ℝ) * (((strandAs isOuter).getD j 0 : ℝ) / (D11 : ℝ)) * Real.sin (((1 + j : ℕ) : ℝ) * u) := by
      unfold fourierCosDeriv; rw [zero_sub]; congr 1; apply Finset.sum_congr rfl; intro j _
      rw [show ((1 + j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hdA
  · have he : fourierCosDeriv2 (strandAs isOuter) u =
        0 - ∑ j ∈ Finset.range (strandAs isOuter).length,
          ((1 + j : ℕ) : ℝ) ^ 2 * (((strandAs isOuter).getD j 0 : ℝ) / (D11 : ℝ)) * Real.cos (((1 + j : ℕ) : ℝ) * u) := by
      unfold fourierCosDeriv2; rw [zero_sub]; congr 1; apply Finset.sum_congr rfl; intro j _
      rw [show ((1 + j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hddA
  · have he : fourierSin (strandBs isOuter) u =
        0 + ∑ j ∈ Finset.range (strandBs isOuter).length,
          ((strandBs isOuter).getD j 0 : ℝ) / (D11 : ℝ) * Real.sin (((1 + j : ℕ) : ℝ) * u) := by
      unfold fourierSin; rw [zero_add]; apply Finset.sum_congr rfl; intro j _
      rw [show ((1 + j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hB
  · have he : fourierSinDeriv (strandBs isOuter) u =
        0 + ∑ j ∈ Finset.range (strandBs isOuter).length,
          ((1 + j : ℕ) : ℝ) * (((strandBs isOuter).getD j 0 : ℝ) / (D11 : ℝ)) * Real.cos (((1 + j : ℕ) : ℝ) * u) := by
      unfold fourierSinDeriv; rw [zero_add]; apply Finset.sum_congr rfl; intro j _
      rw [show ((1 + j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hdB
  · have he : fourierSinDeriv2 (strandBs isOuter) u =
        0 - ∑ j ∈ Finset.range (strandBs isOuter).length,
          ((1 + j : ℕ) : ℝ) ^ 2 * (((strandBs isOuter).getD j 0 : ℝ) / (D11 : ℝ)) * Real.sin (((1 + j : ℕ) : ℝ) * u) := by
      unfold fourierSinDeriv2; rw [zero_sub]; congr 1; apply Finset.sum_congr rfl; intro j _
      rw [show ((1 + j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hddB
  · have he : fourierSin (strandTs isOuter) u =
        0 + ∑ j ∈ Finset.range (strandTs isOuter).length,
          ((strandTs isOuter).getD j 0 : ℝ) / (D11 : ℝ) * Real.sin (((1 + j : ℕ) : ℝ) * u) := by
      unfold fourierSin; rw [zero_add]; apply Finset.sum_congr rfl; intro j _
      rw [show ((1 + j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hT
  · have he : fourierSinDeriv (strandTs isOuter) u =
        0 + ∑ j ∈ Finset.range (strandTs isOuter).length,
          ((1 + j : ℕ) : ℝ) * (((strandTs isOuter).getD j 0 : ℝ) / (D11 : ℝ)) * Real.cos (((1 + j : ℕ) : ℝ) * u) := by
      unfold fourierSinDeriv; rw [zero_add]; apply Finset.sum_congr rfl; intro j _
      rw [show ((1 + j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hdT
  · have he : fourierSinDeriv2 (strandTs isOuter) u =
        0 - ∑ j ∈ Finset.range (strandTs isOuter).length,
          ((1 + j : ℕ) : ℝ) ^ 2 * (((strandTs isOuter).getD j 0 : ℝ) / (D11 : ℝ)) * Real.sin (((1 + j : ℕ) : ℝ) * u) := by
      unfold fourierSinDeriv2; rw [zero_sub]; congr 1; apply Finset.sum_congr rfl; intro j _
      rw [show ((1 + j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    exact he ▸ hddT

def fevalStrandFast (isOuter : Bool) (cs : Int) (U : Iv) : StrandIv :=
  match fmul U invN_iv_lit with
  | ⟨tlo, thi⟩ =>
    let T_iv : Iv := ⟨tlo, thi⟩
    match fcosSinIv T_iv with
    | (⟨ct1, ct2⟩, ⟨st1, st2⟩) =>
      fevalStrandFromHarm cs T_iv ⟨ct1, ct2⟩ ⟨st1, st2⟩ (evalHarm24Fast isOuter U)

lemma mem_fevalStrandFast (isOuter : Bool) (cs : Int) {u : ℝ} {U : Iv} (hU : U.Mem u) :
    (fevalStrandFast isOuter cs U).Mem u isOuter cs := by
  unfold fevalStrandFast
  rw [fmul_eq, scalar_iv_lit_eq.2.2.2.2.2.1]
  have hT_iv : (U.mul invN_iv).Mem (u * cinvN) := Iv.mem_mul hU mem_invN_iv
  cases hT : U.mul invN_iv with | mk tlo thi =>
  rw [hT] at hT_iv
  dsimp only
  have hcst := mem_cosSinIv hT_iv
  rw [fcosSinIv_eq]
  cases hcs : cosSinIv ⟨tlo, thi⟩ with | mk ct st =>
  cases ct with | mk ct1 ct2 => cases st with | mk st1 st2 =>
  rw [hcs] at hcst
  dsimp only
  rw [fevalStrandFromHarm_eq]
  rcases mem_evalHarm24Fast isOuter hU with ⟨hA', hdA', hddA', hB', hdB', hddB', hT', hdT', hddT'⟩
  set h := evalHarm24Fast isOuter U
  have hrad := Iv.mem_sub mem_R_iv hA'
  have htan := Iv.mem_sub (Iv.mem_mul mem_hs_iv hB') (Iv.mem_mul mem_Rs_iv hT')
  have hrad' := Iv.mem_neg hdA'
  have htan' := Iv.mem_sub (Iv.mem_mul mem_hs_iv hdB') (Iv.mem_mul mem_Rs_iv hdT')
  have hrad'' := Iv.mem_neg hddA'
  have htan'' := Iv.mem_sub (Iv.mem_mul mem_hs_iv hddB') (Iv.mem_mul mem_Rs_iv hddT')
  have hlamCs : (lam_iv.scaleInt cs).Mem (clam * (cs : ℝ)) := by
    simpa [mul_comm] using Iv.mem_scaleInt cs mem_lam_iv
  have hdR := Iv.mem_add hrad' (Iv.mem_mul mem_invN_iv htan)
  have hdT_v := Iv.mem_sub htan' (Iv.mem_mul mem_invN_iv hrad)
  have hddR : ((h.ddA.neg.add ((invN_iv.mul ((hs_iv.mul h.dB).sub (Rs_iv.mul h.dT))).scaleInt 2)).sub (invN2_iv.mul (R_iv.sub h.A))).Mem
      (strandRad'' isOuter u + 2 * cinvN * strandTan' isOuter u - cinvN ^ 2 * strandRad isOuter u) := by
    have h2t := Iv.mem_scaleInt 2 (Iv.mem_mul mem_invN_iv htan')
    have hn2 := Iv.mem_mul mem_invN2_iv hrad
    have hres := Iv.mem_sub (Iv.mem_add hrad'' h2t) hn2
    have he : strandRad'' isOuter u + 2 * cinvN * strandTan' isOuter u - cinvN ^ 2 * strandRad isOuter u =
        -fourierCosDeriv2 (strandAs isOuter) u + ((2 : Int) : ℝ) * (cinvN * (chs * fourierSinDeriv (strandBs isOuter) u - cRs * fourierSinDeriv (strandTs isOuter) u)) -
        (cinvN * cinvN) * (cR - fourierCos (strandA0 isOuter) (strandAs isOuter) u) := by
      unfold strandRad'' strandTan' strandRad; push_cast; ring
    exact he ▸ hres
  have hddT_v : ((((hs_iv.mul h.ddB).sub (Rs_iv.mul h.ddT)).sub ((invN_iv.mul h.dA.neg).scaleInt 2)).sub (invN2_iv.mul ((hs_iv.mul h.B).sub (Rs_iv.mul h.T)))).Mem
      (strandTan'' isOuter u - 2 * cinvN * strandRad' isOuter u - cinvN ^ 2 * strandTan isOuter u) := by
    have h2r := Iv.mem_scaleInt 2 (Iv.mem_mul mem_invN_iv hrad')
    have hn2 := Iv.mem_mul mem_invN2_iv htan
    have hres := Iv.mem_sub (Iv.mem_sub htan'' h2r) hn2
    have he : strandTan'' isOuter u - 2 * cinvN * strandRad' isOuter u - cinvN ^ 2 * strandTan isOuter u =
        (chs * fourierSinDeriv2 (strandBs isOuter) u - cRs * fourierSinDeriv2 (strandTs isOuter) u) -
        ((2 : Int) : ℝ) * (cinvN * (-fourierCosDeriv (strandAs isOuter) u)) -
        (cinvN * cinvN) * (chs * fourierSin (strandBs isOuter) u - cRs * fourierSin (strandTs isOuter) u) := by
      unfold strandTan'' strandRad' strandTan; push_cast; ring
    exact he ▸ hres
  unfold StrandIv.Mem
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrad⟩
  · exact Iv.mem_mul hlamCs (Iv.mem_add (Iv.mem_mul hrad hcst.1) (Iv.mem_mul htan hcst.2))
  · convert Iv.mem_mul hlamCs (Iv.mem_add (Iv.mem_mul (Iv.mem_neg hrad) hcst.2) (Iv.mem_mul htan hcst.1)) using 1
    unfold strandY strandRad strandTan; ring
  · exact Iv.mem_mul mem_lam_iv (Iv.mem_add (Iv.mem_add (Iv.mem_mul mem_h_iv hT_iv) (Iv.mem_mul mem_Rs_iv hB'))
      (Iv.mem_mul mem_hs_iv hT'))
  · exact Iv.mem_mul hlamCs (Iv.mem_add (Iv.mem_mul hdR hcst.1) (Iv.mem_mul hdT_v hcst.2))
  · convert Iv.mem_mul hlamCs (Iv.mem_add (Iv.mem_mul (Iv.mem_neg hdR) hcst.2) (Iv.mem_mul hdT_v hcst.1)) using 1
    unfold strandVY strandRad' strandTan' strandRad strandTan; ring
  · exact Iv.mem_mul mem_lam_iv (Iv.mem_add (Iv.mem_add (Iv.mem_mul mem_h_iv mem_invN_iv) (Iv.mem_mul mem_Rs_iv hdB'))
      (Iv.mem_mul mem_hs_iv hdT'))
  · exact Iv.mem_mul hlamCs (Iv.mem_add (Iv.mem_mul hddR hcst.1) (Iv.mem_mul hddT_v hcst.2))
  · convert Iv.mem_mul hlamCs (Iv.mem_add (Iv.mem_mul (Iv.mem_neg hddR) hcst.2) (Iv.mem_mul hddT_v hcst.1)) using 1
    unfold strandAY strandRad'' strandTan'' strandRad' strandTan' strandRad strandTan; ring
  · exact Iv.mem_mul mem_lam_iv (Iv.mem_add (Iv.mem_mul mem_Rs_iv hddB') (Iv.mem_mul mem_hs_iv hddT'))

def evalRotInvFast (isOuter : Bool) (U : Iv) : Iv × Iv :=
  match evalHarm24Fast isOuter U with
  | ⟨hA, hdA, hddA, hB, hdB, hddB, hT, hdT, hddT⟩ =>
    match fsub R_iv_lit hA,
          fsub (fmulSign hs_iv_lit hB) (fmulSign Rs_iv_lit hT),
          fneg hdA,
          fsub (fmulSign hs_iv_lit hdB) (fmulSign Rs_iv_lit hdT),
          fneg hddA,
          fsub (fmulSign hs_iv_lit hddB) (fmulSign Rs_iv_lit hddT),
          fsq lam_iv_lit with
    | ⟨r1, r2⟩, ⟨t1, t2⟩, ⟨dr1, dr2⟩, ⟨dt1, dt2⟩, ⟨ddr1, ddr2⟩, ⟨ddt1, ddt2⟩, ⟨l2a, l2b⟩ =>
      let rad : Iv := ⟨r1, r2⟩; let tan : Iv := ⟨t1, t2⟩
      let rad' : Iv := ⟨dr1, dr2⟩; let tan' : Iv := ⟨dt1, dt2⟩
      let rad'' : Iv := ⟨ddr1, ddr2⟩; let tan'' : Iv := ⟨ddt1, ddt2⟩
      let lam2 : Iv := ⟨l2a, l2b⟩
      match fadd rad' (fmulSign invN_iv_lit tan),
            fsub tan' (fmulSign invN_iv_lit rad),
            fadd (fadd (fmulSign h_iv_lit invN_iv_lit) (fmulSign Rs_iv_lit hdB)) (fmulSign hs_iv_lit hdT),
            fadd rad'' (fmulSign invN_iv_lit tan'),
            fsub tan'' (fmulSign invN_iv_lit rad'),
            fadd (fmulSign Rs_iv_lit hddB) (fmulSign hs_iv_lit hddT) with
      | ⟨dR1, dR2⟩, ⟨dT1, dT2⟩, ⟨vz1, vz2⟩, ⟨dR'1, dR'2⟩, ⟨dT'1, dT'2⟩, ⟨az1, az2⟩ =>
        let dR : Iv := ⟨dR1, dR2⟩; let dT : Iv := ⟨dT1, dT2⟩; let vz0 : Iv := ⟨vz1, vz2⟩
        let v2 := fmulSign lam2 (fadd (fadd (fsq dR) (fsq dT)) (fsq vz0))
        let gp := fscale 2 (fmulSign lam2 (fadd (fadd (fmul dR ⟨dR'1, dR'2⟩) (fmul dT ⟨dT'1, dT'2⟩)) (fmul vz0 ⟨az1, az2⟩)))
        (v2, gp)

lemma mem_evalRotInvFast (isOuter : Bool) {u : ℝ} {U : Iv} (hU : U.Mem u) :
    (evalRotInvFast isOuter U).1.Mem (‖strandVel isOuter 1 u‖ ^ 2) ∧
    (evalRotInvFast isOuter U).2.Mem
      (2 * (strandVX isOuter 1 u * strandAX isOuter 1 u +
            strandVY isOuter 1 u * strandAY isOuter 1 u +
            strandVZ isOuter u * strandAZ isOuter u)) := by
  have hharm := mem_evalHarm24Fast isOuter hU
  unfold evalRotInvFast
  set H := evalHarm24Fast isOuter U
  rcases hharm with ⟨hA', hdA', hddA', hB', hdB', hddB', hT', hdT', hddT'⟩
  have hR_m : R_iv_lit.Mem cR := by rw [scalar_iv_lit_eq.1]; exact mem_R_iv
  have hlam_m : lam_iv_lit.Mem clam := by rw [scalar_iv_lit_eq.2.1]; exact mem_lam_iv
  have hh_m : h_iv_lit.Mem ch := by rw [scalar_iv_lit_eq.2.2.1]; exact mem_h_iv
  have hhs_m : hs_iv_lit.Mem chs := by rw [scalar_iv_lit_eq.2.2.2.1]; exact mem_hs_iv
  have hRs_m : Rs_iv_lit.Mem cRs := by rw [scalar_iv_lit_eq.2.2.2.2.1]; exact mem_Rs_iv
  have hinvN_m : invN_iv_lit.Mem cinvN := by rw [scalar_iv_lit_eq.2.2.2.2.2.1]; exact mem_invN_iv
  cases hH : H with | mk hA hdA hddA hB hdB hddB hT hdT hddT =>
  rw [hH] at hA' hdA' hddA' hB' hdB' hddB' hT' hdT' hddT'
  dsimp only at hA' hdA' hddA' hB' hdB' hddB' hT' hdT' hddT' ⊢
  have hrad : (fsub R_iv_lit hA).Mem (strandRad isOuter u) := by
    rw [fsub_eq]; exact Iv.mem_sub hR_m hA'
  have htan : (fsub (fmulSign hs_iv_lit hB) (fmulSign Rs_iv_lit hT)).Mem (strandTan isOuter u) := by
    rw [fsub_eq]; exact Iv.mem_sub (mem_fmulSign hhs_m hB') (mem_fmulSign hRs_m hT')
  have hrad' : (fneg hdA).Mem (strandRad' isOuter u) := by rw [fneg_eq]; exact Iv.mem_neg hdA'
  have htan' : (fsub (fmulSign hs_iv_lit hdB) (fmulSign Rs_iv_lit hdT)).Mem (strandTan' isOuter u) := by
    rw [fsub_eq]; exact Iv.mem_sub (mem_fmulSign hhs_m hdB') (mem_fmulSign hRs_m hdT')
  have hrad'' : (fneg hddA).Mem (strandRad'' isOuter u) := by rw [fneg_eq]; exact Iv.mem_neg hddA'
  have htan'' : (fsub (fmulSign hs_iv_lit hddB) (fmulSign Rs_iv_lit hddT)).Mem (strandTan'' isOuter u) := by
    rw [fsub_eq]; exact Iv.mem_sub (mem_fmulSign hhs_m hddB') (mem_fmulSign hRs_m hddT')
  have hlam2 : (fsq lam_iv_lit).Mem (clam * clam) := by rw [fsq_eq]; exact Iv.mem_sq hlam_m
  rcases hrad_iv : fsub R_iv_lit hA with ⟨r1, r2⟩
  rcases htan_iv : fsub (fmulSign hs_iv_lit hB) (fmulSign Rs_iv_lit hT) with ⟨t1, t2⟩
  rcases hrad'_iv : fneg hdA with ⟨rp1, rp2⟩
  rcases htan'_iv : fsub (fmulSign hs_iv_lit hdB) (fmulSign Rs_iv_lit hdT) with ⟨tp1, tp2⟩
  rcases hrad''_iv : fneg hddA with ⟨rpp1, rpp2⟩
  rcases htan''_iv : fsub (fmulSign hs_iv_lit hddB) (fmulSign Rs_iv_lit hddT) with ⟨tpp1, tpp2⟩
  rcases hlam2_iv : fsq lam_iv_lit with ⟨l1, l2⟩
  rw [hrad_iv] at hrad; rw [htan_iv] at htan; rw [hrad'_iv] at hrad'; rw [htan'_iv] at htan'
  rw [hrad''_iv] at hrad''; rw [htan''_iv] at htan''; rw [hlam2_iv] at hlam2
  dsimp only
  set dR_r : ℝ := strandRad' isOuter u + cinvN * strandTan isOuter u
  set dT_r : ℝ := strandTan' isOuter u - cinvN * strandRad isOuter u
  set vz0_r : ℝ := ch * cinvN + cRs * fourierSinDeriv (strandBs isOuter) u + chs * fourierSinDeriv (strandTs isOuter) u
  set dR'_r : ℝ := strandRad'' isOuter u + cinvN * strandTan' isOuter u
  set dT'_r : ℝ := strandTan'' isOuter u - cinvN * strandRad' isOuter u
  set az0_r : ℝ := cRs * fourierSinDeriv2 (strandBs isOuter) u + chs * fourierSinDeriv2 (strandTs isOuter) u
  have hdR_m : (fadd ⟨rp1, rp2⟩ (fmulSign invN_iv_lit ⟨t1, t2⟩)).Mem dR_r := by
    rw [fadd_eq]; exact Iv.mem_add hrad' (mem_fmulSign hinvN_m htan)
  have hdT_m : (fsub ⟨tp1, tp2⟩ (fmulSign invN_iv_lit ⟨r1, r2⟩)).Mem dT_r := by
    rw [fsub_eq]; exact Iv.mem_sub htan' (mem_fmulSign hinvN_m hrad)
  have hvz0_m : (fadd (fadd (fmulSign h_iv_lit invN_iv_lit) (fmulSign Rs_iv_lit hdB)) (fmulSign hs_iv_lit hdT)).Mem vz0_r := by
    rw [fadd_eq, fadd_eq]
    exact Iv.mem_add (Iv.mem_add (mem_fmulSign hh_m hinvN_m) (mem_fmulSign hRs_m hdB')) (mem_fmulSign hhs_m hdT')
  have hdR'_m : (fadd ⟨rpp1, rpp2⟩ (fmulSign invN_iv_lit ⟨tp1, tp2⟩)).Mem dR'_r := by
    rw [fadd_eq]; exact Iv.mem_add hrad'' (mem_fmulSign hinvN_m htan')
  have hdT'_m : (fsub ⟨tpp1, tpp2⟩ (fmulSign invN_iv_lit ⟨rp1, rp2⟩)).Mem dT'_r := by
    rw [fsub_eq]; exact Iv.mem_sub htan'' (mem_fmulSign hinvN_m hrad')
  have haz0_m : (fadd (fmulSign Rs_iv_lit hddB) (fmulSign hs_iv_lit hddT)).Mem az0_r := by
    rw [fadd_eq]; exact Iv.mem_add (mem_fmulSign hRs_m hddB') (mem_fmulSign hhs_m hddT')
  rcases hdR_iv : fadd ⟨rp1, rp2⟩ (fmulSign invN_iv_lit ⟨t1, t2⟩) with ⟨dR1, dR2⟩
  rcases hdT_iv : fsub ⟨tp1, tp2⟩ (fmulSign invN_iv_lit ⟨r1, r2⟩) with ⟨dT1, dT2⟩
  rcases hvz_iv : fadd (fadd (fmulSign h_iv_lit invN_iv_lit) (fmulSign Rs_iv_lit hdB)) (fmulSign hs_iv_lit hdT) with ⟨vz1, vz2⟩
  rcases hdR'_iv : fadd ⟨rpp1, rpp2⟩ (fmulSign invN_iv_lit ⟨tp1, tp2⟩) with ⟨dR'1, dR'2⟩
  rcases hdT'_iv : fsub ⟨tpp1, tpp2⟩ (fmulSign invN_iv_lit ⟨rp1, rp2⟩) with ⟨dT'1, dT'2⟩
  rcases haz_iv : fadd (fmulSign Rs_iv_lit hddB) (fmulSign hs_iv_lit hddT) with ⟨az1, az2⟩
  rw [hdR_iv] at hdR_m; rw [hdT_iv] at hdT_m; rw [hvz_iv] at hvz0_m
  rw [hdR'_iv] at hdR'_m; rw [hdT'_iv] at hdT'_m; rw [haz_iv] at haz0_m
  dsimp only
  have hv2_m : (fmulSign ⟨l1, l2⟩ (fadd (fadd (fsq ⟨dR1, dR2⟩) (fsq ⟨dT1, dT2⟩)) (fsq ⟨vz1, vz2⟩))).Mem
      ((clam * clam) * (dR_r * dR_r + dT_r * dT_r + vz0_r * vz0_r)) := by
    apply mem_fmulSign hlam2
    rw [fadd_eq, fadd_eq, fsq_eq, fsq_eq, fsq_eq]
    exact Iv.mem_add (Iv.mem_add (Iv.mem_sq hdR_m) (Iv.mem_sq hdT_m)) (Iv.mem_sq hvz0_m)
  have hgp_m : (fscale 2 (fmulSign ⟨l1, l2⟩ (fadd (fadd (fmul ⟨dR1, dR2⟩ ⟨dR'1, dR'2⟩) (fmul ⟨dT1, dT2⟩ ⟨dT'1, dT'2⟩)) (fmul ⟨vz1, vz2⟩ ⟨az1, az2⟩)))).Mem
      (((2 : Int) : ℝ) * ((clam * clam) * (dR_r * dR'_r + dT_r * dT'_r + vz0_r * az0_r))) := by
    rw [fscale_eq]
    apply Iv.mem_scaleInt 2
    apply mem_fmulSign hlam2
    rw [fadd_eq, fadd_eq, fmul_eq, fmul_eq, fmul_eq]
    exact Iv.mem_add (Iv.mem_add (Iv.mem_mul hdR_m hdR'_m) (Iv.mem_mul hdT_m hdT'_m)) (Iv.mem_mul hvz0_m haz0_m)
  have hcs2 : Real.sin (u * cinvN) ^ 2 + Real.cos (u * cinvN) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  constructor
  · have hv2_eq : ‖strandVel isOuter 1 u‖ ^ 2 = (clam * clam) * (dR_r * dR_r + dT_r * dT_r + vz0_r * vz0_r) := by
      rw [norm_sq_R3]
      simp only [strandVel, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      unfold strandVX strandVY strandVZ
      dsimp only [dR_r, dT_r, vz0_r]
      have h1 : (clam * (1 : Int) * (dR_r * Real.cos (u * cinvN) + dT_r * Real.sin (u * cinvN))) ^ 2 +
          (clam * (1 : Int) * (-dR_r * Real.sin (u * cinvN) + dT_r * Real.cos (u * cinvN))) ^ 2 =
          (clam * clam) * (dR_r * dR_r + dT_r * dT_r) * (Real.sin (u * cinvN) ^ 2 + Real.cos (u * cinvN) ^ 2) := by
        push_cast; ring
      have h2 : (clam * (1 : Int) * ((strandRad' isOuter u + cinvN * strandTan isOuter u) * Real.cos (u * cinvN) +
          (strandTan' isOuter u - cinvN * strandRad isOuter u) * Real.sin (u * cinvN))) ^ 2 +
          (clam * (1 : Int) * (-(strandRad' isOuter u + cinvN * strandTan isOuter u) * Real.sin (u * cinvN) +
          (strandTan' isOuter u - cinvN * strandRad isOuter u) * Real.cos (u * cinvN))) ^ 2 =
          (clam * clam) * (dR_r * dR_r + dT_r * dT_r) := by
        dsimp only [dR_r, dT_r] at h1 ⊢; rw [h1, hcs2, mul_one]
      linarith [h2]
    exact hv2_eq.symm ▸ hv2_m
  · have hgp_eq : 2 * (strandVX isOuter 1 u * strandAX isOuter 1 u +
        strandVY isOuter 1 u * strandAY isOuter 1 u + strandVZ isOuter u * strandAZ isOuter u) =
        ((2 : Int) : ℝ) * ((clam * clam) * (dR_r * dR'_r + dT_r * dT'_r + vz0_r * az0_r)) := by
      unfold strandVX strandVY strandVZ strandAX strandAY strandAZ
      have hxy : (clam * ((1 : Int) : ℝ) * (dR_r * Real.cos (u * cinvN) + dT_r * Real.sin (u * cinvN))) *
          (clam * ((1 : Int) : ℝ) * ((dR'_r + cinvN * dT_r) * Real.cos (u * cinvN) + (dT'_r - cinvN * dR_r) * Real.sin (u * cinvN))) +
          (clam * ((1 : Int) : ℝ) * (-dR_r * Real.sin (u * cinvN) + dT_r * Real.cos (u * cinvN))) *
          (clam * ((1 : Int) : ℝ) * (-(dR'_r + cinvN * dT_r) * Real.sin (u * cinvN) + (dT'_r - cinvN * dR_r) * Real.cos (u * cinvN))) =
          (clam * clam) * (dR_r * dR'_r + dT_r * dT'_r) * (Real.sin (u * cinvN) ^ 2 + Real.cos (u * cinvN) ^ 2) := by
        push_cast; ring
      rw [hcs2, mul_one] at hxy
      have hddR : strandRad'' isOuter u + 2 * cinvN * strandTan' isOuter u - cinvN ^ 2 * strandRad isOuter u = dR'_r + cinvN * dT_r := by
        dsimp only [dR'_r, dT_r]; ring
      have hddT : strandTan'' isOuter u - 2 * cinvN * strandRad' isOuter u - cinvN ^ 2 * strandTan isOuter u = dT'_r - cinvN * dR_r := by
        dsimp only [dT'_r, dR_r]; ring
      rw [hddR, hddT]
      change 2 * ((clam * ((1 : Int) : ℝ) * (dR_r * Real.cos (u * cinvN) + dT_r * Real.sin (u * cinvN))) *
          (clam * ((1 : Int) : ℝ) * ((dR'_r + cinvN * dT_r) * Real.cos (u * cinvN) + (dT'_r - cinvN * dR_r) * Real.sin (u * cinvN))) +
          (clam * ((1 : Int) : ℝ) * (-dR_r * Real.sin (u * cinvN) + dT_r * Real.cos (u * cinvN))) *
          (clam * ((1 : Int) : ℝ) * (-(dR'_r + cinvN * dT_r) * Real.sin (u * cinvN) + (dT'_r - cinvN * dR_r) * Real.cos (u * cinvN))) +
          (clam * vz0_r) * (clam * az0_r)) = _
      rw [hxy]; push_cast; ring
    exact hgp_eq.symm ▸ hgp_m

def fcheckBox2DWith (ev : Bool → Int → Iv → StrandIv) (o1 : Bool) (c1 : Int) (o2 : Bool) (c2 : Int)
    (uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv : Iv) : Bool :=
  match ev o1 c1 uBox, ev o2 c2 vBox with
  | ⟨p1x, p1y, p1z, v1x, v1y, v1z, a1x, a1y, a1z, _⟩,
    ⟨p2x, p2y, p2z, v2x, v2y, v2z, a2x, a2y, a2z, _⟩ =>
    match fsub p1x p2x, fsub p1y p2y, fsub p1z p2z with
    | ⟨dx1, dx2⟩, ⟨dy1, dy2⟩, ⟨dz1, dz2⟩ =>
      let dx : Iv := ⟨dx1, dx2⟩; let dy : Iv := ⟨dy1, dy2⟩; let dz : Iv := ⟨dz1, dz2⟩
      let d2Nat := fdot3Iv dx dy dz dx dy dz
      if ile (Int.add (Int.mul 4 SCALE) 1) d2Nat.lo then true
      else
        match ev o1 c1 uMid, ev o2 c2 vMid with
        | ⟨m1px, m1py, m1pz, m1vx, m1vy, m1vz, _, _, _, _⟩,
          ⟨m2px, m2py, m2pz, m2vx, m2vy, m2vz, _, _, _, _⟩ =>
          match fsub m1px m2px, fsub m1py m2py, fsub m1pz m2pz,
                fsub m1vx m2vx, fsub m1vy m2vy, fsub m1vz m2vz,
                fneg m2vx, fneg m2vy, fneg m2vz with
          | ⟨dmx1, dmx2⟩, ⟨dmy1, dmy2⟩, ⟨dmz1, dmz2⟩,
            ⟨dUx1, dUx2⟩, ⟨dUy1, dUy2⟩, ⟨dUz1, dUz2⟩,
            ⟨dLx1, dLx2⟩, ⟨dLy1, dLy2⟩, ⟨dLz1, dLz2⟩ =>
            let dmx : Iv := ⟨dmx1, dmx2⟩; let dmy : Iv := ⟨dmy1, dmy2⟩; let dmz : Iv := ⟨dmz1, dmz2⟩
            let f0 := fdot3Iv dmx dmy dmz dmx dmy dmz
            let gu := fscale 2 (fdot3Iv dmx dmy dmz ⟨dUx1, dUx2⟩ ⟨dUy1, dUy2⟩ ⟨dUz1, dUz2⟩)
            let gl := fscale 2 (fdot3Iv dmx dmy dmz ⟨dLx1, dLx2⟩ ⟨dLy1, dLy2⟩ ⟨dLz1, dLz2⟩)
            match fsub v1x v2x, fsub v1y v2y, fsub v1z v2z,
                  fneg v2x, fneg v2y, fneg v2z,
                  fsub a1x a2x, fsub a1y a2y, fsub a1z a2z,
                  fneg a2x, fneg a2y, fneg a2z with
            | ⟨u1, u2⟩, ⟨u3, u4⟩, ⟨u5, u6⟩,
              ⟨l1, l2⟩, ⟨l3, l4⟩, ⟨l5, l6⟩,
              ⟨uu1, uu2⟩, ⟨uu3, uu4⟩, ⟨uu5, uu6⟩,
              ⟨ul1, ul2⟩, ⟨ul3, ul4⟩, ⟨ul5, ul6⟩ =>
              let dUbx : Iv := ⟨u1, u2⟩; let dUby : Iv := ⟨u3, u4⟩; let dUbz : Iv := ⟨u5, u6⟩
              let dLbx : Iv := ⟨l1, l2⟩; let dLby : Iv := ⟨l3, l4⟩; let dLbz : Iv := ⟨l5, l6⟩
              let dULx : Iv := ⟨ul1, ul2⟩; let dULy : Iv := ⟨ul3, ul4⟩; let dULz : Iv := ⟨ul5, ul6⟩
              let huu := fadd (fdot3Iv dUbx dUby dUbz dUbx dUby dUbz) (fdot3Iv dx dy dz ⟨uu1, uu2⟩ ⟨uu3, uu4⟩ ⟨uu5, uu6⟩)
              let hul := fscale 2 (fadd (fdot3Iv dUbx dUby dUbz dLbx dLby dLbz) (fdot3Iv dx dy dz dULx dULy dULz))
              let hll := fadd (fdot3Iv dLbx dLby dLbz dLbx dLby dLbz) (fdot3Iv dx dy dz dULx dULy dULz)
              let dudl := fmul duIv dlIv
              let d2Q := fadd (fadd (fadd (fadd (fadd f0 (fmul gu duIv)) (fmul gl dlIv)) (fmul huu du2Iv)) (fmul hul dudl)) (fmul hll dl2Iv)
              ile (Int.add (Int.mul 4 SCALE) 1) d2Q.lo

lemma fcheckBox2DWith_eq (ev : Bool → Int → Iv → StrandIv) (o1 : Bool) (c1 : Int) (o2 : Bool) (c2 : Int)
    (uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv : Iv) :
    fcheckBox2DWith ev o1 c1 o2 c2 uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv =
    checkBox2DWith ev o1 c1 o2 c2 uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv := by
  unfold fcheckBox2DWith checkBox2DWith
  simp only [fdot3Iv_eq, fadd_eq, fsub_eq, fneg_eq, fscale_eq, fmul_eq, ile_eq_decide]
  have hlt_iff : ∀ x : Int, decide (Int.add (Int.mul 4 SCALE) 1 ≤ x) = decide (4 * SCALE < x) := by
    intro x
    by_cases h : 4 * SCALE < x
    · have h1 : Int.add (Int.mul 4 SCALE) 1 ≤ x := by change 4 * SCALE + 1 ≤ x; omega
      rw [decide_eq_true h1, decide_eq_true h]
    · have h1 : ¬ Int.add (Int.mul 4 SCALE) 1 ≤ x := by change ¬ (4 * SCALE + 1 ≤ x); omega
      rw [decide_eq_false h1, decide_eq_false h]
  cases ev o1 c1 uBox with | mk p1x p1y p1z v1x v1y v1z a1x a1y a1z rad1 =>
  cases ev o2 c2 vBox with | mk p2x p2y p2z v2x v2y v2z a2x a2y a2z rad2 =>
  dsimp only
  cases p1x.sub p2x with | mk dx1 dx2 =>
  cases p1y.sub p2y with | mk dy1 dy2 =>
  cases p1z.sub p2z with | mk dz1 dz2 =>
  dsimp only
  rw [hlt_iff]
  by_cases hnat : 4 * SCALE < (dot3Iv ⟨dx1, dx2⟩ ⟨dy1, dy2⟩ ⟨dz1, dz2⟩ ⟨dx1, dx2⟩ ⟨dy1, dy2⟩ ⟨dz1, dz2⟩).lo
  · simp only [hnat, decide_true, ↓reduceIte]
  · simp only [hnat, decide_false, Bool.false_eq_true, ↓reduceIte]
    cases ev o1 c1 uMid with | mk m1px m1py m1pz m1vx m1vy m1vz m1ax m1ay m1az m1r =>
    cases ev o2 c2 vMid with | mk m2px m2py m2pz m2vx m2vy m2vz m2ax m2ay m2az m2r =>
    dsimp only
    cases m1px.sub m2px with | mk dmx1 dmx2 =>
    cases m1py.sub m2py with | mk dmy1 dmy2 =>
    cases m1pz.sub m2pz with | mk dmz1 dmz2 =>
    cases m1vx.sub m2vx with | mk dUx1 dUx2 =>
    cases m1vy.sub m2vy with | mk dUy1 dUy2 =>
    cases m1vz.sub m2vz with | mk dUz1 dUz2 =>
    cases m2vx.neg with | mk dLx1 dLx2 =>
    cases m2vy.neg with | mk dLy1 dLy2 =>
    cases m2vz.neg with | mk dLz1 dLz2 =>
    dsimp only
    cases v1x.sub v2x with | mk u1 u2 =>
    cases v1y.sub v2y with | mk u3 u4 =>
    cases v1z.sub v2z with | mk u5 u6 =>
    cases v2x.neg with | mk l1 l2 =>
    cases v2y.neg with | mk l3 l4 =>
    cases v2z.neg with | mk l5 l6 =>
    cases a1x.sub a2x with | mk uu1 uu2 =>
    cases a1y.sub a2y with | mk uu3 uu4 =>
    cases a1z.sub a2z with | mk uu5 uu6 =>
    cases a2x.neg with | mk ul1 ul2 =>
    cases a2y.neg with | mk ul3 ul4 =>
    cases a2z.neg with | mk ul5 ul6 =>
    dsimp only
    exact hlt_iff _

def fcheckBox2DFast (o1 : Bool) (c1 : Int) (o2 : Bool) (c2 : Int)
    (uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv : Iv) : Bool :=
  fcheckBox2DWith fevalStrandFast o1 c1 o2 c2 uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv ||
  fcheckBox2DWith fevalStrandIv o1 c1 o2 c2 uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv

lemma dist_sq_gt_four_of_fcheckBox2DFast
    {o1 o2 : Bool} {c1 c2 : Int} {uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv : Iv}
    {um lm u L : ℝ}
    (hcheck : fcheckBox2DFast o1 c1 o2 c2 uBox vBox uMid vMid duIv dlIv du2Iv dl2Iv = true)
    (hum : uMid.Mem um) (hvm : vMid.Mem (um + lm))
    (hu_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, uBox.Mem (um + t * (u - um)))
    (hv_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, vBox.Mem ((um + lm) + t * ((u - um) + (L - lm))))
    (hdu : duIv.Mem (u - um)) (hdl : dlIv.Mem (L - lm))
    (hdu2 : du2Iv.Mem ((u - um) * (u - um))) (hdl2 : dl2Iv.Mem ((L - lm) * (L - lm))) :
    4 < ‖strandPos o1 c1 u - strandPos o2 c2 (u + L)‖ ^ 2 := by
  unfold fcheckBox2DFast at hcheck
  simp only [Bool.or_eq_true, fcheckBox2DWith_eq] at hcheck
  rcases hcheck with hfast | hslow
  · exact dist_sq_gt_four_of_checkBox2DWith (fun o c _ _ h => mem_fevalStrandFast o c h)
      hfast hum hvm hu_seg hv_seg hdu hdl hdu2 hdl2
  · exact dist_sq_gt_four_of_checkBox2DWith (fun o c _ _ h => by rw [fevalStrandIv_eq]; exact mem_evalStrandIv o c h)
      hslow hum hvm hu_seg hv_seg hdu hdl hdu2 hdl2

def fcheckCurv1DWith (ev : Bool → Int → Iv → StrandIv) (isOuter : Bool) (v2Max : Int) (U : Iv) : Bool :=
  match ev isOuter 1 U with
  | ⟨_, _, _, vx, vy, vz, ax, ay, az, rad⟩ =>
    match fdot3Iv vx vy vz vx vy vz, fcross3Iv vx vy vz ax ay az with
    | ⟨v2lo, v2hi⟩, (cx, cy, cz) =>
      let v2 : Iv := ⟨v2lo, v2hi⟩
      let cr2 := fdot3Iv cx cy cz cx cy cz
      let km := fsub (fmul (fmul v2 v2) v2) cr2
      let lrad := fmulSign lam_iv_lit rad
      ile 1 v2lo && ile v2hi v2Max && ile 1 km.lo && ile (Int.add SCALE 1) lrad.lo

def fcheckCurv1DFast (isOuter : Bool) (v2Max : Int) (U : Iv) : Bool :=
  fcheckCurv1DWith fevalStrandFast isOuter v2Max U ||
  fcheckCurv1DWith fevalStrandIv isOuter v2Max U

lemma speed_curv_rad_of_fcheckCurv1DWith {ev : Bool → Int → Iv → StrandIv}
    (hev : ∀ (o : Bool) (c : Int) {u : ℝ} {U : Iv}, U.Mem u → (ev o c U).Mem u o c)
    {isOuter : Bool} {v2Max : Int} {U : Iv} {u : ℝ}
    (hcheck : fcheckCurv1DWith ev isOuter v2Max U = true) (hu : U.Mem u) :
    0 < ‖strandVel isOuter 1 u‖ ∧
    ‖strandVel isOuter 1 u‖ ^ 2 ≤ (v2Max : ℝ) / scaleR ∧
    ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ < ‖strandVel isOuter 1 u‖ ^ 3 ∧
    1 < clam * strandRad isOuter u := by
  have hS : 0 < scaleR := scaleR_pos
  have hs := hev isOuter 1 hu
  unfold fcheckCurv1DWith at hcheck
  cases hevU : ev isOuter 1 U with | mk px py pz vx vy vz ax ay az rad =>
  rw [hevU] at hs hcheck
  dsimp only at hcheck
  rw [fdot3Iv_eq, fcross3Iv_eq] at hcheck
  cases hv2 : dot3Iv vx vy vz vx vy vz with | mk v2lo v2hi =>
  rw [hv2] at hcheck
  dsimp only at hcheck
  simp only [Bool.and_eq_true, ile_eq_true_iff, fdot3Iv_eq, fsub_eq, fmul_eq, and_assoc] at hcheck
  rcases hcheck with ⟨hvlo, hvhi, hkm, hrad_gt⟩
  have hdot : ∀ {x1 x2 x3 y1 y2 y3 : ℝ} {A1 A2 A3 B1 B2 B3 : Iv},
      A1.Mem x1 → A2.Mem x2 → A3.Mem x3 → B1.Mem y1 → B2.Mem y2 → B3.Mem y3 →
      (dot3Iv A1 A2 A3 B1 B2 B3).Mem (x1 * y1 + x2 * y2 + x3 * y3) :=
    fun h1 h2 h3 g1 g2 g3 => Iv.mem_add (Iv.mem_add (Iv.mem_mul h1 g1) (Iv.mem_mul h2 g2)) (Iv.mem_mul h3 g3)
  have hv2_m : (⟨v2lo, v2hi⟩ : Iv).Mem
      (strandVX isOuter 1 u * strandVX isOuter 1 u + strandVY isOuter 1 u * strandVY isOuter 1 u +
       strandVZ isOuter u * strandVZ isOuter u) :=
    hv2 ▸ hdot hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1
  have hcx := Iv.mem_sub (Iv.mem_mul hs.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.1) (Iv.mem_mul hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1)
  have hcy := Iv.mem_sub (Iv.mem_mul hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1) (Iv.mem_mul hs.2.2.2.1 hs.2.2.2.2.2.2.2.2.1)
  have hcz := Iv.mem_sub (Iv.mem_mul hs.2.2.2.1 hs.2.2.2.2.2.2.2.1) (Iv.mem_mul hs.2.2.2.2.1 hs.2.2.2.2.2.2.1)
  have hcr2_m := hdot hcx hcy hcz hcx hcy hcz
  have hkm_m := Iv.mem_sub (Iv.mem_mul (Iv.mem_mul hv2_m hv2_m) hv2_m) hcr2_m
  have hlam_m : lam_iv_lit.Mem clam := by rw [scalar_iv_lit_eq.2.1]; exact mem_lam_iv
  have hlrad_m := mem_fmulSign hlam_m hs.2.2.2.2.2.2.2.2.2
  have hv2_eq : ‖strandVel isOuter 1 u‖ ^ 2 =
      strandVX isOuter 1 u * strandVX isOuter 1 u +
      strandVY isOuter 1 u * strandVY isOuter 1 u +
      strandVZ isOuter u * strandVZ isOuter u := by
    rw [norm_sq_R3]
    simp only [strandVel, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hcr2_eq : ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ ^ 2 =
      (strandVY isOuter 1 u * strandAZ isOuter u - strandVZ isOuter u * strandAY isOuter 1 u) *
      (strandVY isOuter 1 u * strandAZ isOuter u - strandVZ isOuter u * strandAY isOuter 1 u) +
      (strandVZ isOuter u * strandAX isOuter 1 u - strandVX isOuter 1 u * strandAZ isOuter u) *
      (strandVZ isOuter u * strandAX isOuter 1 u - strandVX isOuter 1 u * strandAZ isOuter u) +
      (strandVX isOuter 1 u * strandAY isOuter 1 u - strandVY isOuter 1 u * strandAX isOuter 1 u) *
      (strandVX isOuter 1 u * strandAY isOuter 1 u - strandVY isOuter 1 u * strandAX isOuter 1 u) := by
    rw [norm_sq_R3]
    simp only [cross3, strandVel, strandAcc, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hv2_pos : 0 < ‖strandVel isOuter 1 u‖ ^ 2 := by
    rw [hv2_eq]
    have h0 : (0 : ℝ) < (v2lo : ℝ) / scaleR := div_pos (by exact_mod_cast (by omega : (0 : Int) < v2lo)) hS
    exact lt_of_lt_of_le h0 hv2_m.1
  have hv_pos : 0 < ‖strandVel isOuter 1 u‖ := by nlinarith [norm_nonneg (strandVel isOuter 1 u)]
  have hv2_ub : ‖strandVel isOuter 1 u‖ ^ 2 ≤ (v2Max : ℝ) / scaleR := by
    rw [hv2_eq]
    exact hv2_m.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hvhi) hS.le)
  have hkm_pos : 0 < (‖strandVel isOuter 1 u‖ ^ 2) ^ 3 - ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ ^ 2 := by
    rw [hv2_eq, hcr2_eq]
    have h0 : (0 : ℝ) < (((((⟨v2lo, v2hi⟩ : Iv).mul ⟨v2lo, v2hi⟩).mul ⟨v2lo, v2hi⟩).sub _).lo : ℝ) / scaleR :=
      div_pos (by exact_mod_cast (lt_of_lt_of_le (by decide : (0 : Int) < 1) hkm)) hS
    have h1 := lt_of_lt_of_le h0 hkm_m.1
    linarith [show (strandVX isOuter 1 u * strandVX isOuter 1 u + strandVY isOuter 1 u * strandVY isOuter 1 u +
        strandVZ isOuter u * strandVZ isOuter u) ^ 3 =
        (strandVX isOuter 1 u * strandVX isOuter 1 u + strandVY isOuter 1 u * strandVY isOuter 1 u +
        strandVZ isOuter u * strandVZ isOuter u) *
        (strandVX isOuter 1 u * strandVX isOuter 1 u + strandVY isOuter 1 u * strandVY isOuter 1 u +
        strandVZ isOuter u * strandVZ isOuter u) *
        (strandVX isOuter 1 u * strandVX isOuter 1 u + strandVY isOuter 1 u * strandVY isOuter 1 u +
        strandVZ isOuter u * strandVZ isOuter u) by ring]
  have hcurv : ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ < ‖strandVel isOuter 1 u‖ ^ 3 := by
    have hsq : ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ ^ 2 < (‖strandVel isOuter 1 u‖ ^ 3) ^ 2 := by
      have : (‖strandVel isOuter 1 u‖ ^ 2) ^ 3 = (‖strandVel isOuter 1 u‖ ^ 3) ^ 2 := by ring
      linarith
    nlinarith [norm_nonneg (cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)), pow_pos hv_pos 3]
  have hrad_one : 1 < clam * strandRad isOuter u := by
    have h1 : (1 : ℝ) < ((fmulSign lam_iv_lit rad).lo : ℝ) / scaleR := by
      rw [lt_div_iff₀ hS, one_mul]; unfold scaleR
      have hgt : SCALE < (fmulSign lam_iv_lit rad).lo := by change SCALE + 1 ≤ _ at hrad_gt; omega
      exact_mod_cast hgt
    exact lt_of_lt_of_le h1 hlrad_m.1
  exact ⟨hv_pos, hv2_ub, hcurv, hrad_one⟩

lemma speed_curv_rad_of_fcheckCurv1DFast {isOuter : Bool} {v2Max : Int} {U : Iv} {u : ℝ}
    (hcheck : fcheckCurv1DFast isOuter v2Max U = true) (hu : U.Mem u) :
    0 < ‖strandVel isOuter 1 u‖ ∧
    ‖strandVel isOuter 1 u‖ ^ 2 ≤ (v2Max : ℝ) / scaleR ∧
    ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ < ‖strandVel isOuter 1 u‖ ^ 3 ∧
    1 < clam * strandRad isOuter u := by
  unfold fcheckCurv1DFast at hcheck
  simp only [Bool.or_eq_true] at hcheck
  rcases hcheck with hfast | hslow
  · exact speed_curv_rad_of_fcheckCurv1DWith (fun o c _ _ h => mem_fevalStrandFast o c h) hfast hu
  · exact speed_curv_rad_of_fcheckCurv1DWith (fun o c _ _ h => by rw [fevalStrandIv_eq]; exact mem_evalStrandIv o c h) hslow hu

end TightKnotC22b
