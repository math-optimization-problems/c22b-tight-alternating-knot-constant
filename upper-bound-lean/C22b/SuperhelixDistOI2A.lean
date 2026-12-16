module

public import C22b.SuperhelixDistOI2A1
public import C22b.SuperhelixDistOI2A2
public import C22b.SuperhelixDistOI2A3
import C22b.SuperhelixLenInCurv

@[expose] public section

namespace TightKnotC22b

private lemma oi2a_nd_0 : ∀ u L : ℝ, (⟨884279719003556, 994814683879000⟩ : Iv).Mem u → (⟨0, 158329674399744⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_sub_0 oi2a_sub_1
private lemma oi2a_nd_1 : ∀ u L : ℝ, (⟨994814683879000, 1105349648754445⟩ : Iv).Mem u → (⟨0, 158329674399744⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_sub_2 oi2a_sub_3
private lemma oi2a_nd_2 : ∀ u L : ℝ, (⟨884279719003556, 1105349648754445⟩ : Iv).Mem u → (⟨0, 158329674399744⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2a_nd_0 oi2a_nd_1
private lemma oi2a_nd_3 : ∀ u L : ℝ, (⟨884279719003556, 939547201441278⟩ : Iv).Mem u → (⟨237494511599616, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_sub_5 oi2a_sub_6
private lemma oi2a_nd_4 : ∀ u L : ℝ, (⟨939547201441278, 994814683879000⟩ : Iv).Mem u → (⟨237494511599616, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_sub_7 oi2a_sub_8
private lemma oi2a_nd_5 : ∀ u L : ℝ, (⟨884279719003556, 994814683879000⟩ : Iv).Mem u → (⟨237494511599616, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2a_nd_3 oi2a_nd_4
private lemma oi2a_nd_6 : ∀ u L : ℝ, (⟨884279719003556, 994814683879000⟩ : Iv).Mem u → (⟨158329674399744, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_sub_4 oi2a_nd_5
private lemma oi2a_nd_7 : ∀ u L : ℝ, (⟨994814683879000, 1050082166316722⟩ : Iv).Mem u → (⟨237494511599616, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_sub_10 oi2a_sub_11
private lemma oi2a_nd_8 : ∀ u L : ℝ, (⟨1050082166316722, 1105349648754445⟩ : Iv).Mem u → (⟨237494511599616, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_sub_12 oi2a_sub_13
private lemma oi2a_nd_9 : ∀ u L : ℝ, (⟨994814683879000, 1105349648754445⟩ : Iv).Mem u → (⟨237494511599616, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2a_nd_7 oi2a_nd_8
private lemma oi2a_nd_10 : ∀ u L : ℝ, (⟨994814683879000, 1105349648754445⟩ : Iv).Mem u → (⟨158329674399744, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_sub_9 oi2a_nd_9
private lemma oi2a_nd_11 : ∀ u L : ℝ, (⟨884279719003556, 1105349648754445⟩ : Iv).Mem u → (⟨158329674399744, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2a_nd_6 oi2a_nd_10
private lemma oi2a_nd_12 : ∀ u L : ℝ, (⟨884279719003556, 1105349648754445⟩ : Iv).Mem u → (⟨0, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_nd_2 oi2a_nd_11
private lemma oi2a_nd_13 : ∀ u L : ℝ, (⟨1105349648754445, 1215884613629889⟩ : Iv).Mem u → (⟨0, 158329674399744⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_sub_14 oi2a_sub_15
private lemma oi2a_nd_14 : ∀ u L : ℝ, (⟨1105349648754445, 1326419578505334⟩ : Iv).Mem u → (⟨0, 158329674399744⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2a_nd_13 oi2a_sub_16
private lemma oi2a_nd_15 : ∀ u L : ℝ, (⟨1105349648754445, 1215884613629889⟩ : Iv).Mem u → (⟨237494511599616, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2a_sub_18 oi2a_sub_19
private lemma oi2a_nd_16 : ∀ u L : ℝ, (⟨1105349648754445, 1215884613629889⟩ : Iv).Mem u → (⟨158329674399744, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_sub_17 oi2a_nd_15
private lemma oi2a_nd_17 : ∀ u L : ℝ, (⟨1215884613629889, 1326419578505334⟩ : Iv).Mem u → (⟨158329674399744, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_sub_20 oi2a_sub_21
private lemma oi2a_nd_18 : ∀ u L : ℝ, (⟨1105349648754445, 1326419578505334⟩ : Iv).Mem u → (⟨158329674399744, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2a_nd_16 oi2a_nd_17
private lemma oi2a_nd_19 : ∀ u L : ℝ, (⟨1105349648754445, 1326419578505334⟩ : Iv).Mem u → (⟨0, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_nd_14 oi2a_nd_18
private lemma oi2a_nd_20 : ∀ u L : ℝ, (⟨884279719003556, 1326419578505334⟩ : Iv).Mem u → (⟨0, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2a_nd_12 oi2a_nd_19
private lemma oi2a_nd_21 : ∀ u L : ℝ, (⟨884279719003556, 939547201441278⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_sub_22 oi2a_sub_23
private lemma oi2a_nd_22 : ∀ u L : ℝ, (⟨939547201441278, 994814683879000⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_sub_24 oi2a_sub_25
private lemma oi2a_nd_23 : ∀ u L : ℝ, (⟨884279719003556, 994814683879000⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2a_nd_21 oi2a_nd_22
private lemma oi2a_nd_24 : ∀ u L : ℝ, (⟨884279719003556, 994814683879000⟩ : Iv).Mem u → (⟨316659348799488, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_nd_23 oi2a_sub_26
private lemma oi2a_nd_25 : ∀ u L : ℝ, (⟨994814683879000, 1050082166316722⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_sub_27 oi2a_sub_28
private lemma oi2a_nd_26 : ∀ u L : ℝ, (⟨1050082166316722, 1105349648754445⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_sub_29 oi2a_sub_30
private lemma oi2a_nd_27 : ∀ u L : ℝ, (⟨994814683879000, 1105349648754445⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2a_nd_25 oi2a_nd_26
private lemma oi2a_nd_28 : ∀ u L : ℝ, (⟨1050082166316722, 1105349648754445⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_sub_32 oi2a_sub_33
private lemma oi2a_nd_29 : ∀ u L : ℝ, (⟨994814683879000, 1105349648754445⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2a_sub_31 oi2a_nd_28
private lemma oi2a_nd_30 : ∀ u L : ℝ, (⟨994814683879000, 1105349648754445⟩ : Iv).Mem u → (⟨316659348799488, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_nd_27 oi2a_nd_29
private lemma oi2a_nd_31 : ∀ u L : ℝ, (⟨884279719003556, 1105349648754445⟩ : Iv).Mem u → (⟨316659348799488, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2a_nd_24 oi2a_nd_30
private lemma oi2a_nd_32 : ∀ u L : ℝ, (⟨994814683879000, 1105349648754445⟩ : Iv).Mem u → (⟨474989023199232, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_sub_35 oi2a_sub_36
private lemma oi2a_nd_33 : ∀ u L : ℝ, (⟨884279719003556, 1105349648754445⟩ : Iv).Mem u → (⟨474989023199232, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2a_sub_34 oi2a_nd_32
private lemma oi2a_nd_34 : ∀ u L : ℝ, (⟨884279719003556, 1105349648754445⟩ : Iv).Mem u → (⟨316659348799488, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_nd_31 oi2a_nd_33
private lemma oi2a_nd_35 : ∀ u L : ℝ, (⟨1105349648754445, 1160617131192167⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_sub_37 oi2a_sub_38
private lemma oi2a_nd_36 : ∀ u L : ℝ, (⟨1160617131192167, 1215884613629889⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_sub_39 oi2a_sub_40
private lemma oi2a_nd_37 : ∀ u L : ℝ, (⟨1105349648754445, 1215884613629889⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2a_nd_35 oi2a_nd_36
private lemma oi2a_nd_38 : ∀ u L : ℝ, (⟨1105349648754445, 1160617131192167⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_sub_41 oi2a_sub_42
private lemma oi2a_nd_39 : ∀ u L : ℝ, (⟨1160617131192167, 1215884613629889⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_sub_43 oi2a_sub_44
private lemma oi2a_nd_40 : ∀ u L : ℝ, (⟨1105349648754445, 1215884613629889⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2a_nd_38 oi2a_nd_39
private lemma oi2a_nd_41 : ∀ u L : ℝ, (⟨1105349648754445, 1215884613629889⟩ : Iv).Mem u → (⟨316659348799488, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_nd_37 oi2a_nd_40
private lemma oi2a_nd_42 : ∀ u L : ℝ, (⟨1215884613629889, 1271152096067611⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_sub_45 oi2a_sub_46
private lemma oi2a_nd_43 : ∀ u L : ℝ, (⟨1215884613629889, 1326419578505334⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2a_nd_42 oi2a_sub_47
private lemma oi2a_nd_44 : ∀ u L : ℝ, (⟨1215884613629889, 1271152096067611⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_sub_48 oi2a_sub_49
private lemma oi2a_nd_45 : ∀ u L : ℝ, (⟨1271152096067611, 1326419578505334⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_sub_50 oi2a_sub_51
private lemma oi2a_nd_46 : ∀ u L : ℝ, (⟨1215884613629889, 1326419578505334⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2a_nd_44 oi2a_nd_45
private lemma oi2a_nd_47 : ∀ u L : ℝ, (⟨1215884613629889, 1326419578505334⟩ : Iv).Mem u → (⟨316659348799488, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_nd_43 oi2a_nd_46
private lemma oi2a_nd_48 : ∀ u L : ℝ, (⟨1105349648754445, 1326419578505334⟩ : Iv).Mem u → (⟨316659348799488, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2a_nd_41 oi2a_nd_47
private lemma oi2a_nd_49 : ∀ u L : ℝ, (⟨1105349648754445, 1215884613629889⟩ : Iv).Mem u → (⟨474989023199232, 554153860399104⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2a_sub_52 oi2a_sub_53
private lemma oi2a_nd_50 : ∀ u L : ℝ, (⟨1105349648754445, 1215884613629889⟩ : Iv).Mem u → (⟨474989023199232, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_nd_49 oi2a_sub_54
private lemma oi2a_nd_51 : ∀ u L : ℝ, (⟨1215884613629889, 1326419578505334⟩ : Iv).Mem u → (⟨474989023199232, 554153860399104⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2a_sub_55 oi2a_sub_56
private lemma oi2a_nd_52 : ∀ u L : ℝ, (⟨1215884613629889, 1326419578505334⟩ : Iv).Mem u → (⟨474989023199232, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_nd_51 oi2a_sub_57
private lemma oi2a_nd_53 : ∀ u L : ℝ, (⟨1105349648754445, 1326419578505334⟩ : Iv).Mem u → (⟨474989023199232, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2a_nd_50 oi2a_nd_52
private lemma oi2a_nd_54 : ∀ u L : ℝ, (⟨1105349648754445, 1326419578505334⟩ : Iv).Mem u → (⟨316659348799488, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_nd_48 oi2a_nd_53
private lemma oi2a_nd_55 : ∀ u L : ℝ, (⟨884279719003556, 1326419578505334⟩ : Iv).Mem u → (⟨316659348799488, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2a_nd_34 oi2a_nd_54
private lemma oi2a_nd_56 : ∀ u L : ℝ, (⟨884279719003556, 1326419578505334⟩ : Iv).Mem u → (⟨0, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_nd_20 oi2a_nd_55
private lemma oi2a_nd_57 : ∀ u L : ℝ, (⟨1105349648754445, 1326419578505334⟩ : Iv).Mem u → (⟨633318697598976, 949978046398464⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_sub_59 oi2a_sub_60
private lemma oi2a_nd_58 : ∀ u L : ℝ, (⟨884279719003556, 1326419578505334⟩ : Iv).Mem u → (⟨633318697598976, 949978046398464⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2a_sub_58 oi2a_nd_57
private lemma oi2a_nd_59 : ∀ u L : ℝ, (⟨884279719003556, 1326419578505334⟩ : Iv).Mem u → (⟨633318697598976, 1266637395197952⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_nd_58 oi2a_sub_61
private lemma oi2a_nd_60 : ∀ u L : ℝ, (⟨884279719003556, 1326419578505334⟩ : Iv).Mem u → (⟨0, 1266637395197952⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_nd_56 oi2a_nd_59
private lemma oi2a_nd_61 : ∀ u L : ℝ, (⟨884279719003556, 1326419578505334⟩ : Iv).Mem u → (⟨1266637395197952, 2533274790395904⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_sub_62 oi2a_sub_63
private lemma oi2a_nd_62 : ∀ u L : ℝ, (⟨884279719003556, 1326419578505334⟩ : Iv).Mem u → (⟨0, 2533274790395904⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2a_nd_60 oi2a_nd_61
lemma oi2_partA : ∀ u L : ℝ, (⟨884279719003556, 1326419578505334⟩ : Iv).Mem u → (⟨0, 2533274790395904⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 := oi2a_nd_62

end TightKnotC22b
