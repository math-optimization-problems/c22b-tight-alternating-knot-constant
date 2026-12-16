module

public import C22b.SuperhelixDistMainA
public import C22b.SuperhelixDistMainB
import C22b.SuperhelixDistOI2B


@[expose] public section

namespace TightKnotC22b

private lemma boo_nd_74 : ∀ u L : ℝ, (⟨0, 1768559438007112⟩ : Iv).Mem u → (⟨411094203485913, 2814749767106560⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY boo_nd_22 boo_nd_73
lemma cert_body_oo : ∀ u L : ℝ, (⟨0, 1768559438007112⟩ : Iv).Mem u → (⟨411094203485913, 2814749767106560⟩ : Iv).Mem L →
    4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 := boo_nd_74

end TightKnotC22b
