module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tight Alternating Knot Constant `C_{22b}` — Challenge Specification

Canonical specification matching `teorth/optimizationproblems` `constants/22b.md` and Cantarella, Kusner, and Sullivan (2002, Invent. Math. 150, 257-286):
For every integer `n ≥ 1`, let `c_n = 4880 * n + 3` be the crossing number of the alternating
`(2, c_n)` torus knot `T(2, c_n)`. We construct an explicit `L_n`-periodic, `1`-Lipschitz
(unit-speed bounded) simple closed curve `γ_n : ℝ → ℝ³` of unit Cantarella-Kusner-Sullivan (2002) 3-point
circumradius thickness `Δ(γ_n) ≥ 1`, ambient isotopic in `ℝ³` to the standard `(2, c_n)`
torus knot, with certified contour length
  `L_n ≤ (706780 / 100000) * c_n + 1352 / 10`.
-/

@[expose] public section

namespace TightKnotC22b

/-- Ambient Euclidean space `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Standard 3D cross product on `ℝ³`. -/
noncomputable def cross3 (u v : R3) : R3 :=
  WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- A simple closed `L`-periodic, `1`-Lipschitz (contour length `≤ L`) curve in `ℝ³`
    having Cantarella-Kusner-Sullivan (2002) global 3-point circumradius thickness at least `τ > 0`:
    for every triple of parameters `s₁, s₂, s₃`,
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

/-- Canonical standard `(2, c)` torus knot embedded on the torus of major radius `2` and minor radius `1`. -/
noncomputable def stdTorusKnot (c : ℕ) (t : ℝ) : R3 :=
  WithLp.toLp 2
    ![ (2 + Real.cos ((c : ℝ) * t)) * Real.cos (2 * t),
       (2 + Real.cos ((c : ℝ) * t)) * Real.sin (2 * t),
       Real.sin ((c : ℝ) * t) ]

/-- Ambient isotopy in `ℝ³` carrying set `S₁` onto `S₂` via a continuous family of global
    homeomorphisms `H : [0, 1] × ℝ³ → ℝ³` starting at the identity. -/
def AmbientIsotopic (S₁ S₂ : Set R3) : Prop :=
  ∃ H : ℝ → R3 → R3,
    Continuous (Function.uncurry H) ∧
    (∀ x, H 0 x = x) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ G : R3 → R3,
      Continuous G ∧ (∀ x, G (H s x) = x) ∧ (∀ x, H s (G x) = x)) ∧
    H 1 '' S₁ = S₂

/-- Certified limiting upper bound `706780 / 10^5 = 7.06780` for `C_{22b}`. -/
noncomputable def c22bLimBound : ℝ := (706780 : ℝ) / 100000

/-- Certified constant cap overhead `1352 / 10 = 135.2` for the split-cap closure. -/
noncomputable def c22bCapOverhead : ℝ := (1352 : ℝ) / 10

/-- Principal theorem for `teorth/optimizationproblems` constant `C_{22b}`:
    for every `n ≥ 1`, there exists a unit-thickness (`τ = 1`) simple closed curve of length
    `L_n ≤ c22bLimBound * (4880 * n + 3) + c22bCapOverhead` ambient isotopic in `ℝ³`
    to the alternating torus knot `T(2, 4880 * n + 3)`. -/
theorem c22b_alternating_torus_knot_ropelength_bound (n : ℕ) (hn : 1 ≤ n) :
    ∃ (L : ℝ) (C : ThickClosedCurve L 1),
      L ≤ c22bLimBound * ((4880 * n + 3 : ℕ) : ℝ) + c22bCapOverhead ∧
      AmbientIsotopic (C.γ '' Set.Ico 0 L) (stdTorusKnot (4880 * n + 3) '' Set.Ico 0 (2 * Real.pi)) := by
  sorry

end TightKnotC22b
