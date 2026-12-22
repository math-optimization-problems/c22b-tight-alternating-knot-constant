module

public import C22b.SuperhelixDistOI1a0
public import C22b.SuperhelixDistOI1a1
public import C22b.SuperhelixDistOI1b0
public import C22b.SuperhelixDistOI1b1
public import C22b.SuperhelixDistOI1c0
public import C22b.SuperhelixDistOI1c1
public import C22b.SuperhelixDistOI1d0
public import C22b.SuperhelixDistOI1d1

@[expose] public section

open Real

namespace TightKnotC22b

lemma cert_body_oi_1 :
    ∀ u L : ℝ, (⟨0, 884279719003556⟩ : Iv).Mem u → (⟨0, 2814749767106560⟩ : Iv).Mem L →
      4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX
    (cover2D_joinX (cover2D_joinY cert_body_oi_1a0 cert_body_oi_1a1)
                   (cover2D_joinY cert_body_oi_1b0 cert_body_oi_1b1))
    (cover2D_joinX (cover2D_joinY cert_body_oi_1c0 cert_body_oi_1c1)
                   (cover2D_joinY cert_body_oi_1d0 cert_body_oi_1d1))

end TightKnotC22b
