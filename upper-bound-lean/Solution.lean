module

public import C22b.IsotopyCap


@[expose] public section

namespace TightKnotC22b

theorem c22b_alternating_torus_knot_ropelength_bound (n : ℕ) (hn : 1 ≤ n) :
    ∃ (L : ℝ) (C : ThickClosedCurve L 1),
      L ≤ c22bLimBound * ((4880 * n + 3 : ℕ) : ℝ) + c22bCapOverhead ∧
      AmbientIsotopic (C.γ '' Set.Ico 0 L) (stdTorusKnot (4880 * n + 3) '' Set.Ico 0 (2 * Real.pi)) :=
  ⟨(rawLoop n hn).len, thickKnotCurve n hn, rawLoop_len_le n hn, thickKnotCurve_ambientIsotopic n hn⟩

end TightKnotC22b
