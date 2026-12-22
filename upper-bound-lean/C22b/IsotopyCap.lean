module

public import C22b.IsotopyCapTop
public import C22b.IsotopyCapBot


@[expose] public section

namespace TightKnotC22b

theorem thickKnotCurve_ambientIsotopic (n : ℕ) (hn : 1 ≤ n) :
    AmbientIsotopic ((thickKnotCurve n hn).γ '' Set.Ico 0 (rawLoop n hn).len)
      (stdTorusKnot (64 * n + 1) '' Set.Ico 0 (2 * Real.pi)) := by
  have hp1 : 1 ≤ 16 * n := by omega
  have hpeven : Even (16 * n) := ⟨8 * n, by omega⟩
  have h4p : 4 * (16 * n) + 1 = 64 * n + 1 := by omega
  have h1 := body_full_to_preFan n hn
  have h2 := isotopy_top_caps_and_hFan n
  have h3 := isotopy_bot_caps (16 * n)
  have h4 : AmbientIsotopic (TorusPreGFlat (16 * n))
      (stdTorusKnot (64 * n + 1) '' Set.Ico 0 (2 * Real.pi)) := by
    rw [← h4p]; exact ambientIsotopic_torusPreGFlat hp1 hpeven
  exact ambientIsotopic_trans h1
    (ambientIsotopic_trans h2
      (ambientIsotopic_trans h3 h4))

end TightKnotC22b
