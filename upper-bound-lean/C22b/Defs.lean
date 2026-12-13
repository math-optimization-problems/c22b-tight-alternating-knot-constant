module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic


@[expose] public section

namespace TightKnotC22b

abbrev R3 := EuclideanSpace ℝ (Fin 3)

noncomputable def cross3 (u v : R3) : R3 :=
  WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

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

noncomputable def stdTorusKnot (c : ℕ) (t : ℝ) : R3 :=
  WithLp.toLp 2
    ![ (2 + Real.cos ((c : ℝ) * t)) * Real.cos (2 * t),
       (2 + Real.cos ((c : ℝ) * t)) * Real.sin (2 * t),
       Real.sin ((c : ℝ) * t) ]

def AmbientIsotopic (S₁ S₂ : Set R3) : Prop :=
  ∃ H : ℝ → R3 → R3,
    Continuous (Function.uncurry H) ∧
    (∀ x, H 0 x = x) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ G : R3 → R3,
      Continuous G ∧ (∀ x, G (H s x) = x) ∧ (∀ x, H s (G x) = x)) ∧
    H 1 '' S₁ = S₂

noncomputable def c22bLimBound : ℝ := (706780 : ℝ) / 100000

noncomputable def c22bCapOverhead : ℝ := (1352 : ℝ) / 10

end TightKnotC22b
