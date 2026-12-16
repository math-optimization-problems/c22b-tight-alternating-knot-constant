module

public import C22b.CapSepBase
import C22b.CapCertOO3


@[expose] public section

namespace TightKnotC22b

private lemma oip_chk_0 : checkRectCover (checkCapCell (evCap0 true).px (capQ_iv true) (capCz_iv true) (capSinθ_iv true) true false 1 (capθ_iv true).hi (Iv.ofRat 213 100) false) 0 221051413173557 0 2533274790395904 [(0, 221051413173557)] [⟨0, 221051413173557, 0, 2533274790395904, false⟩] = true := by decide +kernel
lemma oip_sub_0 : ∀ φ u : ℝ, (⟨0, 221051413173557⟩ : Iv).Mem φ → (⟨0, 2533274790395904⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover oip_chk_0
private lemma oip_chk_9 : checkRectCover (checkCapCell (evCap0 true).px (capQ_iv true) (capCz_iv true) (capSinθ_iv true) true false 1 (capθ_iv true).hi (Iv.ofRat 213 100) false) 435194969685441 438648898016278 79164837199872 158329674399744 [(435194969685441, 436921933850859), (436921933850859, 438648898016278)] [⟨435194969685441, 436921933850859, 79164837199872, 118747255799808, false⟩, ⟨436921933850859, 438648898016278, 79164837199872, 118747255799808, false⟩, ⟨435194969685441, 436921933850859, 118747255799808, 158329674399744, false⟩, ⟨436921933850859, 438648898016278, 118747255799808, 158329674399744, false⟩] = true := by decide +kernel
lemma oip_sub_9 : ∀ φ u : ℝ, (⟨435194969685441, 438648898016278⟩ : Iv).Mem φ → (⟨79164837199872, 158329674399744⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover oip_chk_9
private lemma oip_chk_16 : checkRectCover (checkCapCell (evCap0 true).px (capQ_iv true) (capCz_iv true) (capSinθ_iv true) true false 1 (capθ_iv true).hi (Iv.ofRat 213 100) false) 435194969685441 438648898016278 237494511599616 316659348799488 [(435194969685441, 436921933850859), (436921933850859, 438648898016278)] [⟨435194969685441, 436921933850859, 237494511599616, 277076930199552, false⟩, ⟨436921933850859, 438648898016278, 237494511599616, 277076930199552, false⟩, ⟨435194969685441, 436921933850859, 277076930199552, 316659348799488, false⟩, ⟨436921933850859, 438648898016278, 277076930199552, 316659348799488, false⟩] = true := by decide +kernel
lemma oip_sub_16 : ∀ φ u : ℝ, (⟨435194969685441, 438648898016278⟩ : Iv).Mem φ → (⟨237494511599616, 316659348799488⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover oip_chk_16
private lemma oip_chk_23 : checkRectCover (checkCapCell (evCap0 true).px (capQ_iv true) (capCz_iv true) (capSinθ_iv true) true false 1 (capθ_iv true).hi (Iv.ofRat 213 100) false) 386839973053725 442102826347115 633318697598976 1266637395197952 [(386839973053725, 414471399700420), (414471399700420, 428287113023767), (428287113023767, 435194969685441), (435194969685441, 442102826347115)] [⟨386839973053725, 414471399700420, 633318697598976, 1266637395197952, false⟩, ⟨414471399700420, 428287113023767, 633318697598976, 949978046398464, false⟩, ⟨428287113023767, 435194969685441, 633318697598976, 791648371998720, false⟩, ⟨435194969685441, 442102826347115, 633318697598976, 712483534798848, false⟩, ⟨435194969685441, 442102826347115, 712483534798848, 791648371998720, false⟩, ⟨428287113023767, 442102826347115, 791648371998720, 949978046398464, false⟩, ⟨414471399700420, 442102826347115, 949978046398464, 1266637395197952, false⟩] = true := by decide +kernel
lemma oip_sub_23 : ∀ φ u : ℝ, (⟨386839973053725, 442102826347115⟩ : Iv).Mem φ → (⟨633318697598976, 1266637395197952⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover oip_chk_23

end TightKnotC22b
