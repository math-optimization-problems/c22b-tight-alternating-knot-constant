module

public import C22b.SuperhelixDistOI2a0
public import C22b.SuperhelixDistOI2a1
public import C22b.SuperhelixDistOI2b0
public import C22b.SuperhelixDistOI2b1
public import C22b.SuperhelixDistOI2c0
public import C22b.SuperhelixDistOI2c1
public import C22b.SuperhelixDistOI2d0
public import C22b.SuperhelixDistOI2d1
import C22b.SuperhelixLenOut

@[expose] public section

open Real

namespace TightKnotC22b

lemma cert_body_oi_2 :
    ∀ u L : ℝ, (⟨884279719003556, 1768559438007112⟩ : Iv).Mem u → (⟨0, 2814749767106560⟩ : Iv).Mem L →
      4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX
    (cover2D_joinX (cover2D_joinY cert_body_oi_2a0 cert_body_oi_2a1)
                   (cover2D_joinY cert_body_oi_2b0 cert_body_oi_2b1))
    (cover2D_joinX (cover2D_joinY cert_body_oi_2c0 cert_body_oi_2c1)
                   (cover2D_joinY cert_body_oi_2d0 cert_body_oi_2d1))

end TightKnotC22b
