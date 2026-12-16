module

public import C22b.CapSepBase
import C22b.CapCertOI3


@[expose] public section

namespace TightKnotC22b

private lemma oip_chk_4 : checkRectCover (checkCapCell (evCap0 true).px (capQ_iv true) (capCz_iv true) (capSinθ_iv true) true false 1 (capθ_iv true).hi (Iv.ofRat 213 100) false) 414471399700420 428287113023767 0 316659348799488 [(414471399700420, 421379256362093), (421379256362093, 428287113023767)] [⟨414471399700420, 428287113023767, 0, 158329674399744, false⟩, ⟨414471399700420, 421379256362093, 158329674399744, 316659348799488, false⟩, ⟨421379256362093, 428287113023767, 158329674399744, 316659348799488, false⟩] = true := by decide +kernel
lemma oip_sub_4 : ∀ φ u : ℝ, (⟨414471399700420, 428287113023767⟩ : Iv).Mem φ → (⟨0, 316659348799488⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover oip_chk_4
private lemma oip_chk_13 : checkRectCover (checkCapCell (evCap0 true).px (capQ_iv true) (capCz_iv true) (capSinθ_iv true) true false 1 (capθ_iv true).hi (Iv.ofRat 213 100) false) 435194969685441 438648898016278 158329674399744 237494511599616 [(435194969685441, 436921933850859), (436921933850859, 438648898016278)] [⟨435194969685441, 436921933850859, 158329674399744, 197912092999680, false⟩, ⟨436921933850859, 438648898016278, 158329674399744, 197912092999680, false⟩, ⟨435194969685441, 436921933850859, 197912092999680, 237494511599616, false⟩, ⟨436921933850859, 438648898016278, 197912092999680, 237494511599616, false⟩] = true := by decide +kernel
lemma oip_sub_13 : ∀ φ u : ℝ, (⟨435194969685441, 438648898016278⟩ : Iv).Mem φ → (⟨158329674399744, 237494511599616⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover oip_chk_13
private lemma oip_chk_20 : checkRectCover (checkCapCell (evCap0 true).px (capQ_iv true) (capCz_iv true) (capSinθ_iv true) true false 1 (capθ_iv true).hi (Iv.ofRat 213 100) false) 428287113023767 435194969685441 316659348799488 474989023199232 [(428287113023767, 431741041354604), (431741041354604, 435194969685441)] [⟨428287113023767, 431741041354604, 316659348799488, 395824185999360, false⟩, ⟨431741041354604, 435194969685441, 316659348799488, 395824185999360, false⟩, ⟨428287113023767, 435194969685441, 395824185999360, 474989023199232, false⟩] = true := by decide +kernel
lemma oip_sub_20 : ∀ φ u : ℝ, (⟨428287113023767, 435194969685441⟩ : Iv).Mem φ → (⟨316659348799488, 474989023199232⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover oip_chk_20

end TightKnotC22b
