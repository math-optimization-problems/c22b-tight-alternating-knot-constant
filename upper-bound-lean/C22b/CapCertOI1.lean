module

public import C22b.CapSepBase
import C22b.CapCertOO8


@[expose] public section

namespace TightKnotC22b

private lemma oip_chk_1 : checkRectCover (checkCapCell (evCap0 true).px (capQ_iv true) (capCz_iv true) (capSinθ_iv true) true false 1 (capθ_iv true).hi (Iv.ofRat 213 100) false) 221051413173557 331577119760336 0 2533274790395904 [(221051413173557, 331577119760336)] [⟨221051413173557, 331577119760336, 0, 2533274790395904, false⟩] = true := by decide +kernel
lemma oip_sub_1 : ∀ φ u : ℝ, (⟨221051413173557, 331577119760336⟩ : Iv).Mem φ → (⟨0, 2533274790395904⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover oip_chk_1
private lemma oip_chk_10 : checkRectCover (checkCapCell (evCap0 true).px (capQ_iv true) (capCz_iv true) (capSinθ_iv true) true false 1 (capθ_iv true).hi (Iv.ofRat 213 100) false) 438648898016278 442102826347115 79164837199872 118747255799808 [(438648898016278, 440375862181696), (440375862181696, 441239344264405), (441239344264405, 442102826347115)] [⟨438648898016278, 440375862181696, 79164837199872, 98956046499840, false⟩, ⟨440375862181696, 441239344264405, 79164837199872, 98956046499840, false⟩, ⟨441239344264405, 442102826347115, 79164837199872, 98956046499840, false⟩, ⟨438648898016278, 440375862181696, 98956046499840, 118747255799808, false⟩, ⟨440375862181696, 441239344264405, 98956046499840, 118747255799808, false⟩, ⟨441239344264405, 442102826347115, 98956046499840, 118747255799808, false⟩] = true := by decide +kernel
lemma oip_sub_10 : ∀ φ u : ℝ, (⟨438648898016278, 442102826347115⟩ : Iv).Mem φ → (⟨79164837199872, 118747255799808⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover oip_chk_10
private lemma oip_chk_19 : checkRectCover (checkCapCell (evCap0 true).px (capQ_iv true) (capCz_iv true) (capSinθ_iv true) true false 1 (capθ_iv true).hi (Iv.ofRat 213 100) false) 414471399700420 428287113023767 316659348799488 633318697598976 [(414471399700420, 421379256362093), (421379256362093, 428287113023767)] [⟨414471399700420, 421379256362093, 316659348799488, 474989023199232, false⟩, ⟨421379256362093, 428287113023767, 316659348799488, 474989023199232, false⟩, ⟨414471399700420, 428287113023767, 474989023199232, 633318697598976, false⟩] = true := by decide +kernel
lemma oip_sub_19 : ∀ φ u : ℝ, (⟨414471399700420, 428287113023767⟩ : Iv).Mem φ → (⟨316659348799488, 633318697598976⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover oip_chk_19
private lemma oip_chk_24 : checkRectCover (checkCapCell (evCap0 true).px (capQ_iv true) (capCz_iv true) (capSinθ_iv true) true false 1 (capθ_iv true).hi (Iv.ofRat 213 100) false) 331577119760336 442102826347115 1266637395197952 2533274790395904 [(331577119760336, 442102826347115)] [⟨331577119760336, 442102826347115, 1266637395197952, 2533274790395904, false⟩] = true := by decide +kernel
lemma oip_sub_24 : ∀ φ u : ℝ, (⟨331577119760336, 442102826347115⟩ : Iv).Mem φ → (⟨1266637395197952, 2533274790395904⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover oip_chk_24

end TightKnotC22b
