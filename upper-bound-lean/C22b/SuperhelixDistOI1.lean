module

public import C22b.SuperhelixDistOI1A
public import C22b.SuperhelixDistOI1B
import C22b.SuperhelixLenCurv

@[expose] public section

namespace TightKnotC22b

lemma cert_body_oi_1 : ∀ u L : ℝ, (⟨0, 884279719003556⟩ : Iv).Mem u → (⟨0, 2533274790395904⟩ : Iv).Mem L →
    4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1_partA oi1_partB

end TightKnotC22b
