module

public import C22b.CapSepBase
import C22b.CapCertOO6


@[expose] public section

namespace TightKnotC22b

private lemma oip_chk_2 : checkRectCover (checkCapCell (evCap0 true).px (capQ_iv true) (capCz_iv true) (capSinθ_iv true) true false 1 (capθ_iv true).hi (Iv.ofRat 213 100) false) 331577119760336 386839973053725 0 1266637395197952 [(331577119760336, 386839973053725)] [⟨331577119760336, 386839973053725, 0, 1266637395197952, false⟩] = true := by decide +kernel
lemma oip_sub_2 : ∀ φ u : ℝ, (⟨331577119760336, 386839973053725⟩ : Iv).Mem φ → (⟨0, 1266637395197952⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover oip_chk_2
private lemma oip_chk_11 : checkRectCover (checkCapCell (evCap0 true).px (capQ_iv true) (capCz_iv true) (capSinθ_iv true) true false 1 (capθ_iv true).hi (Iv.ofRat 213 100) false) 438648898016278 442102826347115 118747255799808 158329674399744 [(438648898016278, 440375862181696), (440375862181696, 441239344264405), (441239344264405, 442102826347115)] [⟨438648898016278, 440375862181696, 118747255799808, 138538465099776, false⟩, ⟨440375862181696, 441239344264405, 118747255799808, 138538465099776, false⟩, ⟨441239344264405, 442102826347115, 118747255799808, 138538465099776, false⟩, ⟨438648898016278, 440375862181696, 138538465099776, 158329674399744, false⟩, ⟨440375862181696, 441239344264405, 138538465099776, 158329674399744, false⟩, ⟨441239344264405, 442102826347115, 138538465099776, 148434069749760, false⟩, ⟨441239344264405, 442102826347115, 148434069749760, 158329674399744, false⟩] = true := by decide +kernel
lemma oip_sub_11 : ∀ φ u : ℝ, (⟨438648898016278, 442102826347115⟩ : Iv).Mem φ → (⟨118747255799808, 158329674399744⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover oip_chk_11
private lemma oip_chk_22 : checkRectCover (checkCapCell (evCap0 true).px (capQ_iv true) (capCz_iv true) (capSinθ_iv true) true false 1 (capθ_iv true).hi (Iv.ofRat 213 100) false) 428287113023767 442102826347115 474989023199232 633318697598976 [(428287113023767, 435194969685441), (435194969685441, 438648898016278), (438648898016278, 442102826347115)] [⟨428287113023767, 435194969685441, 474989023199232, 554153860399104, false⟩, ⟨435194969685441, 438648898016278, 474989023199232, 554153860399104, false⟩, ⟨438648898016278, 442102826347115, 474989023199232, 554153860399104, false⟩, ⟨428287113023767, 435194969685441, 554153860399104, 633318697598976, false⟩, ⟨435194969685441, 442102826347115, 554153860399104, 633318697598976, false⟩] = true := by decide +kernel
lemma oip_sub_22 : ∀ φ u : ℝ, (⟨428287113023767, 442102826347115⟩ : Iv).Mem φ → (⟨474989023199232, 633318697598976⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover oip_chk_22

end TightKnotC22b
