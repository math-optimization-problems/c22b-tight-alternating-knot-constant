module

public import C22b.SuperhelixLenOut
public import C22b.SuperhelixLenInCurv

@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b

theorem strandLen_sum_le :
    (∫ u in (0 : ℝ)..(2 * Real.pi), ‖strandVel true 1 u‖) +
    (∫ u in (0 : ℝ)..(2 * Real.pi), ‖strandVel false 1 u‖) ≤ 2 * (69688 / 10000 : ℝ) := by
  have hsum := add_le_add strandLen_out_le strandLen_in_le
  have hnum : (3259487819766532 : ℝ) / scaleR + (663545009717210 : ℝ) / scaleR ≤ 2 * (69688 / 10000 : ℝ) := by
    unfold scaleR SCALE; norm_num
  exact hsum.trans hnum

end TightKnotC22b
