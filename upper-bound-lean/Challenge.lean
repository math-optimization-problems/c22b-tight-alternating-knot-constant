module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tight Alternating Knot Constant `C_{22b}` — Challenge Specification

A sufficient geometric statement for an upper bound on `teorth/optimizationproblems`
constant `22b`, using the 3-point circumradius thickness of Gonzalez-Maddocks (1999)
and Cantarella-Kusner-Sullivan (2002). For every integer `n ≥ 1`, let `c_n = 4880 * n + 3`
(the crossing number of the alternating torus knot `T(2, c_n)` by Murasugi 1987, cited
outside Lean). The target theorem asserts the existence of an `L_n`-periodic, `1`-Lipschitz
simple closed curve `γ_n : ℝ → ℝ³` of thickness at least `1` and contour length at most
`L_n ≤ (706780 / 100000) * c_n + 1352 / 10`, ambient isotopic in `ℝ³` to the standard
`(2, c_n)` torus knot. Combined with Murasugi (1987) and taking `n → ∞`, this implies
`C_{22b} ≤ 7.06780` (see `README.md`).
-/

@[expose] public section

namespace TightKnotC22b

/-- Ambient Euclidean space `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Standard 3D cross product on `ℝ³`. -/
noncomputable def cross3 (u v : R3) : R3 :=
  WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- A simple closed `L`-periodic, `1`-Lipschitz curve in `ℝ³` (contour length `≤ L`)
    with 3-point circumradius thickness at least `τ > 0`: for every triple `s₁, s₂, s₃`,
      `2 * τ * ‖(γ s₂ - γ s₁) × (γ s₃ - γ s₁)‖ ≤ ‖γ s₂ - γ s₁‖ * ‖γ s₃ - γ s₂‖ * ‖γ s₁ - γ s₃‖`. -/
structure ThickClosedCurve (L τ : ℝ) where
  γ : ℝ → R3
  hL : 0 < L
  hτ : 0 < τ
  hPeriodic : ∀ t, γ (t + L) = γ t
  hLip : ∀ s t, ‖γ s - γ t‖ ≤ |s - t|
  hInj : ∀ s t, 0 ≤ s → s < L → 0 ≤ t → t < L → γ s = γ t → s = t
  hThick : ∀ s₁ s₂ s₃,
    2 * τ * ‖cross3 (γ s₂ - γ s₁) (γ s₃ - γ s₁)‖ ≤
      ‖γ s₂ - γ s₁‖ * ‖γ s₃ - γ s₂‖ * ‖γ s₁ - γ s₃‖

/-- Standard `(2, c)` torus knot (used here for odd `c`) embedded on the torus
    of major radius `2` and minor radius `1`. -/
noncomputable def stdTorusKnot (c : ℕ) (t : ℝ) : R3 :=
  WithLp.toLp 2
    ![ (2 + Real.cos ((c : ℝ) * t)) * Real.cos (2 * t),
       (2 + Real.cos ((c : ℝ) * t)) * Real.sin (2 * t),
       Real.sin ((c : ℝ) * t) ]

/-- Ambient isotopy in `ℝ³` carrying `S₁` onto `S₂` via a jointly continuous family
    `H : [0, 1] × ℝ³ → ℝ³` of global homeomorphisms of `ℝ³` starting at the identity.
    (In Euclidean space, joint continuity of the inverse follows from invariance of domain
    applied to `(s, x) ↦ (s, H s x)`.) -/
def AmbientIsotopic (S₁ S₂ : Set R3) : Prop :=
  ∃ H : ℝ → R3 → R3,
    Continuous (Function.uncurry H) ∧
    (∀ x, H 0 x = x) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ G : R3 → R3,
      Continuous G ∧ (∀ x, G (H s x) = x) ∧ (∀ x, H s (G x) = x)) ∧
    H 1 '' S₁ = S₂

/-- Target limiting slope `706780 / 10^5 = 7.06780`. -/
noncomputable def c22bLimBound : ℝ := (706780 : ℝ) / 100000

/-- Additive cap-length allowance `1352 / 10 = 135.2` for the split-cap closure. -/
noncomputable def c22bCapOverhead : ℝ := (1352 : ℝ) / 10

/-- Geometric upper-bound theorem for `T(2, 4880 * n + 3)`:
    for every `n ≥ 1`, there exists a simple closed curve of thickness at least `1`
    and contour length at most `L_n ≤ c22bLimBound * (4880 * n + 3) + c22bCapOverhead`,
    ambient isotopic in `ℝ³` to `stdTorusKnot (4880 * n + 3)`. -/
theorem c22b_alternating_torus_knot_ropelength_bound (n : ℕ) (hn : 1 ≤ n) :
    ∃ (L : ℝ) (C : ThickClosedCurve L 1),
      L ≤ c22bLimBound * ((4880 * n + 3 : ℕ) : ℝ) + c22bCapOverhead ∧
      AmbientIsotopic (C.γ '' Set.Ico 0 L) (stdTorusKnot (4880 * n + 3) '' Set.Ico 0 (2 * Real.pi)) := by
  sorry

end TightKnotC22b
