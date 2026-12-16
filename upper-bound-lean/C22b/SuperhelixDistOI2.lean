module

public import C22b.SuperhelixDistOI2A
public import C22b.SuperhelixDistOI2B
import C22b.SuperhelixDistMain

@[expose] public section

namespace TightKnotC22b

lemma cert_body_oi_2 : ∀ u L : ℝ, (⟨884279719003556, 1768559438007112⟩ : Iv).Mem u → (⟨0, 2533274790395904⟩ : Iv).Mem L →
    4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2_partA oi2_partB

end TightKnotC22b
