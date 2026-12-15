module

public import C22b.SuperhelixLenOut
public import C22b.SuperhelixLenInCurv

@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b

theorem strandLen_sum_le :
    (∫ u in (0 : ℝ)..(2 * Real.pi), ‖strandVel true 1 u‖) +
    (∫ u in (0 : ℝ)..(2 * Real.pi), ‖strandVel false 1 u‖) ≤ 2 * (706780 / 100000 : ℝ) := by
  have hsum := add_le_add strandLen_out_le strandLen_in_le
  have hnum : (3384030818846032 : ℝ) / scaleR + (594708178433126 : ℝ) / scaleR ≤ 2 * (706780 / 100000 : ℝ) := by
    unfold scaleR SCALE; norm_num
  exact hsum.trans hnum

end TightKnotC22b
