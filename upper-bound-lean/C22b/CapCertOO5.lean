module

public import C22b.CapSepBase
import C22b.CapCertIO8


@[expose] public section

namespace TightKnotC22b

private lemma oop_chk_5 : checkRectCover (checkCapCell (evCap0 true).px (capQ_iv true) (capCz_iv true) (capSinθ_iv true) true true 1 (capθ_iv true).hi (Iv.ofRat 213 100) true) 0 221051413173557 1266637395197952 2533274790395904 [(0, 221051413173557)] [⟨0, 221051413173557, 1266637395197952, 2533274790395904, false⟩] = true := by decide +kernel
lemma oop_sub_5 : ∀ φ u : ℝ, (⟨0, 221051413173557⟩ : Iv).Mem φ → (⟨1266637395197952, 2533274790395904⟩ : Iv).Mem u → (true = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos true 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover oop_chk_5
private lemma oop_chk_10 : checkRectCover (checkCapCell (evCap0 true).px (capQ_iv true) (capCz_iv true) (capSinθ_iv true) true true 1 (capθ_iv true).hi (Iv.ofRat 213 100) true) 331577119760336 386839973053725 1583296743997440 1899956092796928 [(331577119760336, 359208546407030), (359208546407030, 386839973053725)] [⟨331577119760336, 359208546407030, 1583296743997440, 1741626418397184, false⟩, ⟨359208546407030, 386839973053725, 1583296743997440, 1662461581197312, false⟩, ⟨359208546407030, 386839973053725, 1662461581197312, 1741626418397184, false⟩, ⟨331577119760336, 386839973053725, 1741626418397184, 1899956092796928, false⟩] = true := by decide +kernel
lemma oop_sub_10 : ∀ φ u : ℝ, (⟨331577119760336, 386839973053725⟩ : Iv).Mem φ → (⟨1583296743997440, 1899956092796928⟩ : Iv).Mem u → (true = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos true 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover oop_chk_10
private lemma oop_chk_16 : checkRectCover (checkCapCell (evCap0 true).px (capQ_iv true) (capCz_iv true) (capSinθ_iv true) true true 1 (capθ_iv true).hi (Iv.ofRat 213 100) true) 428287113023767 435194969685441 1662461581197312 1702043999797248 [(428287113023767, 431741041354604), (431741041354604, 435194969685441)] [⟨428287113023767, 431741041354604, 1662461581197312, 1682252790497280, false⟩, ⟨431741041354604, 435194969685441, 1662461581197312, 1682252790497280, false⟩, ⟨428287113023767, 431741041354604, 1682252790497280, 1692148395147264, false⟩, ⟨431741041354604, 435194969685441, 1682252790497280, 1692148395147264, false⟩, ⟨428287113023767, 431741041354604, 1692148395147264, 1702043999797248, false⟩, ⟨431741041354604, 435194969685441, 1692148395147264, 1702043999797248, false⟩] = true := by decide +kernel
lemma oop_sub_16 : ∀ φ u : ℝ, (⟨428287113023767, 435194969685441⟩ : Iv).Mem φ → (⟨1662461581197312, 1702043999797248⟩ : Iv).Mem u → (true = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos true 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover oop_chk_16
private lemma oop_chk_24 : checkRectCover (checkCapCell (evCap0 true).px (capQ_iv true) (capCz_iv true) (capSinθ_iv true) true true 1 (capθ_iv true).hi (Iv.ofRat 213 100) true) 414471399700420 428287113023767 1741626418397184 1820791255597056 [(414471399700420, 421379256362093), (421379256362093, 428287113023767)] [⟨414471399700420, 421379256362093, 1741626418397184, 1781208836997120, false⟩, ⟨421379256362093, 428287113023767, 1741626418397184, 1761417627697152, false⟩, ⟨421379256362093, 428287113023767, 1761417627697152, 1781208836997120, false⟩, ⟨414471399700420, 428287113023767, 1781208836997120, 1820791255597056, false⟩] = true := by decide +kernel
lemma oop_sub_24 : ∀ φ u : ℝ, (⟨414471399700420, 428287113023767⟩ : Iv).Mem φ → (⟨1741626418397184, 1820791255597056⟩ : Iv).Mem u → (true = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos true 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover oop_chk_24
private lemma oop_chk_29 : checkRectCover (checkCapCell (evCap0 true).px (capQ_iv true) (capCz_iv true) (capSinθ_iv true) true true 1 (capθ_iv true).hi (Iv.ofRat 213 100) true) 435194969685441 442102826347115 1761417627697152 1781208836997120 [(435194969685441, 438648898016278), (438648898016278, 440375862181696), (440375862181696, 442102826347115)] [⟨435194969685441, 438648898016278, 1761417627697152, 1781208836997120, false⟩, ⟨438648898016278, 440375862181696, 1761417627697152, 1771313232347136, false⟩, ⟨440375862181696, 442102826347115, 1761417627697152, 1771313232347136, false⟩, ⟨438648898016278, 442102826347115, 1771313232347136, 1781208836997120, false⟩] = true := by decide +kernel
lemma oop_sub_29 : ∀ φ u : ℝ, (⟨435194969685441, 442102826347115⟩ : Iv).Mem φ → (⟨1761417627697152, 1781208836997120⟩ : Iv).Mem u → (true = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos true 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover oop_chk_29

end TightKnotC22b
