module

public import C22b.CapSepBase
import C22b.CapCertIO3


@[expose] public section

namespace TightKnotC22b

private lemma iop_chk_13 : checkRectCover (checkCapCell (evCap0 false).px (capQ_iv false) (capCz_iv false) (capSinθ_iv false) false true 1 (capθ_iv false).hi (Iv.ofRat 35 100) false) 7291060877704 7811850940397 59373627899904 79164837199872 [(7291060877704, 7551455909050), (7551455909050, 7811850940397)] [⟨7291060877704, 7551455909050, 59373627899904, 69269232549888, false⟩, ⟨7551455909050, 7811850940397, 59373627899904, 69269232549888, false⟩, ⟨7291060877704, 7551455909050, 69269232549888, 79164837199872, false⟩, ⟨7551455909050, 7811850940397, 69269232549888, 79164837199872, false⟩] = true := by decide +kernel
lemma iop_sub_13 : ∀ φ u : ℝ, (⟨7291060877704, 7811850940397⟩ : Iv).Mem φ → (⟨59373627899904, 79164837199872⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ false * (capΘ false - φ) + vMaxReal false * u) → φ ≤ capΘ false → 0 ≤ u → 4 < ‖bfPos false 1 φ - strandPos true 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover iop_chk_13
private lemma iop_chk_23 : checkRectCover (checkCapCell (evCap0 false).px (capQ_iv false) (capCz_iv false) (capSinθ_iv false) false true 1 (capθ_iv false).hi (Iv.ofRat 35 100) false) 7291060877704 8332641003091 138538465099776 158329674399744 [(7291060877704, 7811850940397), (7811850940397, 8072245971744), (8072245971744, 8332641003091)] [⟨7291060877704, 7811850940397, 138538465099776, 148434069749760, false⟩, ⟨7811850940397, 8072245971744, 138538465099776, 148434069749760, false⟩, ⟨8072245971744, 8332641003091, 138538465099776, 148434069749760, false⟩, ⟨7291060877704, 7811850940397, 148434069749760, 158329674399744, false⟩, ⟨7811850940397, 8072245971744, 148434069749760, 158329674399744, false⟩, ⟨8072245971744, 8332641003091, 148434069749760, 158329674399744, false⟩] = true := by decide +kernel
lemma iop_sub_23 : ∀ φ u : ℝ, (⟨7291060877704, 8332641003091⟩ : Iv).Mem φ → (⟨138538465099776, 158329674399744⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ false * (capΘ false - φ) + vMaxReal false * u) → φ ≤ capΘ false → 0 ≤ u → 4 < ‖bfPos false 1 φ - strandPos true 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover iop_chk_23
private lemma iop_chk_41 : checkRectCover (checkCapCell (evCap0 false).px (capQ_iv false) (capCz_iv false) (capSinθ_iv false) false true 1 (capθ_iv false).hi (Iv.ofRat 35 100) false) 7811850940397 8332641003091 356241767399424 376032976699392 [(7811850940397, 8072245971744), (8072245971744, 8332641003091)] [⟨7811850940397, 8072245971744, 356241767399424, 361189569724416, false⟩, ⟨8072245971744, 8332641003091, 356241767399424, 361189569724416, false⟩, ⟨7811850940397, 8072245971744, 361189569724416, 366137372049408, false⟩, ⟨8072245971744, 8332641003091, 361189569724416, 366137372049408, false⟩, ⟨7811850940397, 8072245971744, 366137372049408, 371085174374400, false⟩, ⟨8072245971744, 8332641003091, 366137372049408, 371085174374400, false⟩, ⟨7811850940397, 8072245971744, 371085174374400, 376032976699392, false⟩, ⟨8072245971744, 8332641003091, 371085174374400, 376032976699392, false⟩] = true := by decide +kernel
lemma iop_sub_41 : ∀ φ u : ℝ, (⟨7811850940397, 8332641003091⟩ : Iv).Mem φ → (⟨356241767399424, 376032976699392⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ false * (capΘ false - φ) + vMaxReal false * u) → φ ≤ capΘ false → 0 ≤ u → 4 < ‖bfPos false 1 φ - strandPos true 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover iop_chk_41
private lemma iop_chk_63 : checkRectCover (checkCapCell (evCap0 false).px (capQ_iv false) (capCz_iv false) (capSinθ_iv false) false true 1 (capθ_iv false).hi (Iv.ofRat 35 100) false) 7811850940397 8072245971744 445302209249280 455197813899264 [(7811850940397, 8072245971744)] [⟨7811850940397, 8072245971744, 445302209249280, 450250011574272, false⟩, ⟨7811850940397, 8072245971744, 450250011574272, 455197813899264, false⟩] = true := by decide +kernel
lemma iop_sub_63 : ∀ φ u : ℝ, (⟨7811850940397, 8072245971744⟩ : Iv).Mem φ → (⟨445302209249280, 455197813899264⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ false * (capΘ false - φ) + vMaxReal false * u) → φ ≤ capΘ false → 0 ≤ u → 4 < ‖bfPos false 1 φ - strandPos true 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover iop_chk_63
private lemma iop_chk_69 : checkRectCover (checkCapCell (evCap0 false).px (capQ_iv false) (capCz_iv false) (capSinθ_iv false) false true 1 (capθ_iv false).hi (Iv.ofRat 35 100) false) 0 4166320501545 474989023199232 633318697598976 [(0, 4166320501545)] [⟨0, 4166320501545, 474989023199232, 554153860399104, false⟩, ⟨0, 4166320501545, 554153860399104, 633318697598976, false⟩] = true := by decide +kernel
lemma iop_sub_69 : ∀ φ u : ℝ, (⟨0, 4166320501545⟩ : Iv).Mem φ → (⟨474989023199232, 633318697598976⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ false * (capΘ false - φ) + vMaxReal false * u) → φ ≤ capΘ false → 0 ≤ u → 4 < ‖bfPos false 1 φ - strandPos true 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover iop_chk_69
private lemma iop_chk_79 : checkRectCover (checkCapCell (evCap0 false).px (capQ_iv false) (capCz_iv false) (capSinθ_iv false) false true 1 (capθ_iv false).hi (Iv.ofRat 35 100) false) 7291060877704 8332641003091 534362651099136 554153860399104 [(7291060877704, 7811850940397), (7811850940397, 8072245971744), (8072245971744, 8332641003091)] [⟨7291060877704, 7811850940397, 534362651099136, 554153860399104, false⟩, ⟨7811850940397, 8072245971744, 534362651099136, 544258255749120, false⟩, ⟨8072245971744, 8332641003091, 534362651099136, 544258255749120, false⟩, ⟨7811850940397, 8072245971744, 544258255749120, 554153860399104, false⟩, ⟨8072245971744, 8332641003091, 544258255749120, 554153860399104, false⟩] = true := by decide +kernel
lemma iop_sub_79 : ∀ φ u : ℝ, (⟨7291060877704, 8332641003091⟩ : Iv).Mem φ → (⟨534362651099136, 554153860399104⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ false * (capΘ false - φ) + vMaxReal false * u) → φ ≤ capΘ false → 0 ≤ u → 4 < ‖bfPos false 1 φ - strandPos true 1 u‖ ^ 2 :=
  dist_sq_gt_four_of_capCover iop_chk_79

end TightKnotC22b
