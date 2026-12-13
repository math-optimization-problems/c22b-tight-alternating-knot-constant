module

public import C22b.IsotopyCapTop
public import C22b.IsotopyCapBot


@[expose] public section

namespace TightKnotC22b

theorem thickKnotCurve_ambientIsotopic (n : ℕ) (hn : 1 ≤ n) :
    AmbientIsotopic ((thickKnotCurve n hn).γ '' Set.Ico 0 (rawLoop n hn).len)
      (stdTorusKnot (4880 * n + 3) '' Set.Ico 0 (2 * Real.pi)) := by
  have hp1 : 1 ≤ 1220 * n := by omega
  have hpeven : Even (1220 * n) := ⟨610 * n, by omega⟩
  have h4p : 4 * (1220 * n) + 3 = 4880 * n + 3 := by omega
  have h1 := body_full_to_preFan n hn
  have h2 := isotopy_top_caps_and_hFan n
  have h3 := isotopy_bot_caps (1220 * n)
  have h4 : AmbientIsotopic (TorusPreG (1220 * n))
      (stdTorusKnot (4880 * n + 3) '' Set.Ico 0 (2 * Real.pi)) := by
    rw [← h4p]; exact ambientIsotopic_torusPreG hp1 hpeven
  exact ambientIsotopic_trans h1
    (ambientIsotopic_trans h2
      (ambientIsotopic_trans h3 h4))

end TightKnotC22b
