module

public import C22b.CapSepBase
import C22b.CapCertOO7


@[expose] public section

namespace TightKnotC22b

private lemma oip_chk_3 : checkRectCover (checkCapCell (evCap0 true).px (capQ_iv true) (capCz_iv true) (capSinθ_iv true) true false 1 (capθ_iv true).hi (Iv.ofRat 213 100) false) 386839973053725 414471399700420 0 633318697598976 [(386839973053725, 414471399700420)] [⟨386839973053725, 414471399700420, 0, 316659348799488, false⟩, ⟨386839973053725, 414471399700420, 316659348799488, 633318697598976, false⟩] = true := by decide +kernel
lemma oip_sub_3 : ∀ φ u : ℝ, (⟨386839973053725, 414471399700420⟩ : Iv).Mem φ → (⟨0, 633318697598976⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover oip_chk_3
private lemma oip_chk_12 : checkRectCover (checkCapCell (evCap0 true).px (capQ_iv true) (capCz_iv true) (capSinθ_iv true) true false 1 (capθ_iv true).hi (Iv.ofRat 213 100) false) 428287113023767 435194969685441 158329674399744 316659348799488 [(428287113023767, 431741041354604), (431741041354604, 435194969685441)] [⟨428287113023767, 431741041354604, 158329674399744, 237494511599616, false⟩, ⟨431741041354604, 435194969685441, 158329674399744, 237494511599616, false⟩, ⟨428287113023767, 431741041354604, 237494511599616, 316659348799488, false⟩, ⟨431741041354604, 435194969685441, 237494511599616, 316659348799488, false⟩] = true := by decide +kernel
lemma oip_sub_12 : ∀ φ u : ℝ, (⟨428287113023767, 435194969685441⟩ : Iv).Mem φ → (⟨158329674399744, 316659348799488⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover oip_chk_12
private lemma oip_chk_17 : checkRectCover (checkCapCell (evCap0 true).px (capQ_iv true) (capCz_iv true) (capSinθ_iv true) true false 1 (capθ_iv true).hi (Iv.ofRat 213 100) false) 438648898016278 442102826347115 237494511599616 277076930199552 [(438648898016278, 440375862181696), (440375862181696, 441239344264405), (441239344264405, 442102826347115)] [⟨438648898016278, 440375862181696, 237494511599616, 257285720899584, false⟩, ⟨440375862181696, 441239344264405, 237494511599616, 257285720899584, false⟩, ⟨441239344264405, 442102826347115, 237494511599616, 247390116249600, false⟩, ⟨441239344264405, 442102826347115, 247390116249600, 257285720899584, false⟩, ⟨438648898016278, 440375862181696, 257285720899584, 277076930199552, false⟩, ⟨440375862181696, 441239344264405, 257285720899584, 277076930199552, false⟩, ⟨441239344264405, 442102826347115, 257285720899584, 267181325549568, false⟩, ⟨441239344264405, 442102826347115, 267181325549568, 277076930199552, false⟩] = true := by decide +kernel
lemma oip_sub_17 : ∀ φ u : ℝ, (⟨438648898016278, 442102826347115⟩ : Iv).Mem φ → (⟨237494511599616, 277076930199552⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover oip_chk_17

end TightKnotC22b
