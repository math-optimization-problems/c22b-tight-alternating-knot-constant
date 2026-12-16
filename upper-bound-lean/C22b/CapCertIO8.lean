module

public import C22b.CapSepBase
import C22b.CapCertIO5


@[expose] public section

namespace TightKnotC22b

private lemma iop_chk_8 : checkRectCover (checkCapCell (evCap0 false).px (capQ_iv false) (capCz_iv false) (capSinθ_iv false) false true 1 (capθ_iv false).hi (Iv.ofRat 35 100) false) 7811850940397 8332641003091 29686813949952 39582418599936 [(7811850940397, 8072245971744), (8072245971744, 8202443487417), (8202443487417, 8332641003091)] [⟨7811850940397, 8072245971744, 29686813949952, 34634616274944, false⟩, ⟨8072245971744, 8202443487417, 29686813949952, 34634616274944, false⟩, ⟨8202443487417, 8332641003091, 29686813949952, 32160715112448, false⟩, ⟨8202443487417, 8332641003091, 32160715112448, 34634616274944, false⟩, ⟨7811850940397, 8072245971744, 34634616274944, 39582418599936, false⟩, ⟨8072245971744, 8202443487417, 34634616274944, 39582418599936, false⟩, ⟨8202443487417, 8332641003091, 34634616274944, 37108517437440, false⟩, ⟨8202443487417, 8332641003091, 37108517437440, 39582418599936, false⟩] = true := by decide +kernel
lemma iop_sub_8 : ∀ φ u : ℝ, (⟨7811850940397, 8332641003091⟩ : Iv).Mem φ → (⟨29686813949952, 39582418599936⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ false * (capΘ false - φ) + vMaxReal false * u) → φ ≤ capΘ false → 0 ≤ u → 4 < ‖bfPos false 1 φ - strandPos true 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover iop_chk_8
private lemma iop_chk_33 : checkRectCover (checkCapCell (evCap0 false).px (capQ_iv false) (capCz_iv false) (capSinθ_iv false) false true 1 (capθ_iv false).hi (Iv.ofRat 35 100) false) 7291060877704 8332641003091 277076930199552 316659348799488 [(7291060877704, 7811850940397), (7811850940397, 8332641003091)] [⟨7291060877704, 7811850940397, 277076930199552, 286972534849536, false⟩, ⟨7811850940397, 8332641003091, 277076930199552, 286972534849536, false⟩, ⟨7291060877704, 7811850940397, 286972534849536, 296868139499520, false⟩, ⟨7811850940397, 8332641003091, 286972534849536, 296868139499520, false⟩, ⟨7291060877704, 7811850940397, 296868139499520, 306763744149504, false⟩, ⟨7811850940397, 8332641003091, 296868139499520, 306763744149504, false⟩, ⟨7291060877704, 7811850940397, 306763744149504, 316659348799488, false⟩, ⟨7811850940397, 8332641003091, 306763744149504, 316659348799488, false⟩] = true := by decide +kernel
lemma iop_sub_33 : ∀ φ u : ℝ, (⟨7291060877704, 8332641003091⟩ : Iv).Mem φ → (⟨277076930199552, 316659348799488⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ false * (capΘ false - φ) + vMaxReal false * u) → φ ≤ capΘ false → 0 ≤ u → 4 < ‖bfPos false 1 φ - strandPos true 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover iop_chk_33
private lemma iop_chk_57 : checkRectCover (checkCapCell (evCap0 false).px (capQ_iv false) (capCz_iv false) (capSinθ_iv false) false true 1 (capθ_iv false).hi (Iv.ofRat 35 100) false) 8072245971744 8332641003091 430458802274304 435406604599296 [(8072245971744, 8202443487417), (8202443487417, 8267542245254), (8267542245254, 8332641003091)] [⟨8072245971744, 8202443487417, 430458802274304, 432932703436800, false⟩, ⟨8202443487417, 8267542245254, 430458802274304, 432932703436800, false⟩, ⟨8267542245254, 8332641003091, 430458802274304, 432932703436800, false⟩, ⟨8072245971744, 8202443487417, 432932703436800, 435406604599296, false⟩, ⟨8202443487417, 8267542245254, 432932703436800, 435406604599296, false⟩, ⟨8267542245254, 8332641003091, 432932703436800, 435406604599296, false⟩] = true := by decide +kernel
lemma iop_sub_57 : ∀ φ u : ℝ, (⟨8072245971744, 8332641003091⟩ : Iv).Mem φ → (⟨430458802274304, 435406604599296⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ false * (capΘ false - φ) + vMaxReal false * u) → φ ≤ capΘ false → 0 ≤ u → 4 < ‖bfPos false 1 φ - strandPos true 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover iop_chk_57
private lemma iop_chk_77 : checkRectCover (checkCapCell (evCap0 false).px (capQ_iv false) (capCz_iv false) (capSinθ_iv false) false true 1 (capθ_iv false).hi (Iv.ofRat 35 100) false) 6249480752318 7291060877704 514571441799168 554153860399104 [(6249480752318, 7291060877704)] [⟨6249480752318, 7291060877704, 514571441799168, 534362651099136, false⟩, ⟨6249480752318, 7291060877704, 534362651099136, 554153860399104, false⟩] = true := by decide +kernel
lemma iop_sub_77 : ∀ φ u : ℝ, (⟨6249480752318, 7291060877704⟩ : Iv).Mem φ → (⟨514571441799168, 554153860399104⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ false * (capΘ false - φ) + vMaxReal false * u) → φ ≤ capΘ false → 0 ≤ u → 4 < ‖bfPos false 1 φ - strandPos true 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover iop_chk_77
private lemma iop_chk_84 : checkRectCover (checkCapCell (evCap0 false).px (capQ_iv false) (capCz_iv false) (capSinθ_iv false) false true 1 (capθ_iv false).hi (Iv.ofRat 35 100) false) 4166320501545 6249480752318 633318697598976 712483534798848 [(4166320501545, 6249480752318)] [⟨4166320501545, 6249480752318, 633318697598976, 672901116198912, false⟩, ⟨4166320501545, 6249480752318, 672901116198912, 712483534798848, false⟩] = true := by decide +kernel
lemma iop_sub_84 : ∀ φ u : ℝ, (⟨4166320501545, 6249480752318⟩ : Iv).Mem φ → (⟨633318697598976, 712483534798848⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ false * (capΘ false - φ) + vMaxReal false * u) → φ ≤ capΘ false → 0 ≤ u → 4 < ‖bfPos false 1 φ - strandPos true 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover iop_chk_84

end TightKnotC22b
