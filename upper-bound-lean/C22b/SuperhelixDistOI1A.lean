module

public import C22b.SuperhelixDistOI1A1
public import C22b.SuperhelixDistOI1A2
public import C22b.SuperhelixDistOI1A3
import C22b.SuperhelixDistMainA1

@[expose] public section

namespace TightKnotC22b

private lemma oi1a_nd_0 : ∀ u L : ℝ, (⟨0, 55267482437722⟩ : Iv).Mem u → (⟨0, 79164837199872⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_0 oi1a_sub_1
private lemma oi1a_nd_1 : ∀ u L : ℝ, (⟨0, 110534964875444⟩ : Iv).Mem u → (⟨0, 79164837199872⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1a_nd_0 oi1a_sub_2
private lemma oi1a_nd_2 : ∀ u L : ℝ, (⟨0, 55267482437722⟩ : Iv).Mem u → (⟨79164837199872, 158329674399744⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_3 oi1a_sub_4
private lemma oi1a_nd_3 : ∀ u L : ℝ, (⟨0, 110534964875444⟩ : Iv).Mem u → (⟨79164837199872, 158329674399744⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1a_nd_2 oi1a_sub_5
private lemma oi1a_nd_4 : ∀ u L : ℝ, (⟨0, 110534964875444⟩ : Iv).Mem u → (⟨0, 158329674399744⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_nd_1 oi1a_nd_3
private lemma oi1a_nd_5 : ∀ u L : ℝ, (⟨110534964875444, 221069929750889⟩ : Iv).Mem u → (⟨0, 158329674399744⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_6 oi1a_sub_7
private lemma oi1a_nd_6 : ∀ u L : ℝ, (⟨0, 221069929750889⟩ : Iv).Mem u → (⟨0, 158329674399744⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1a_nd_4 oi1a_nd_5
private lemma oi1a_nd_7 : ∀ u L : ℝ, (⟨0, 55267482437722⟩ : Iv).Mem u → (⟨158329674399744, 237494511599616⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_8 oi1a_sub_9
private lemma oi1a_nd_8 : ∀ u L : ℝ, (⟨55267482437722, 110534964875444⟩ : Iv).Mem u → (⟨158329674399744, 237494511599616⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_10 oi1a_sub_11
private lemma oi1a_nd_9 : ∀ u L : ℝ, (⟨0, 110534964875444⟩ : Iv).Mem u → (⟨158329674399744, 237494511599616⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1a_nd_7 oi1a_nd_8
private lemma oi1a_nd_10 : ∀ u L : ℝ, (⟨0, 55267482437722⟩ : Iv).Mem u → (⟨237494511599616, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_12 oi1a_sub_13
private lemma oi1a_nd_11 : ∀ u L : ℝ, (⟨55267482437722, 110534964875444⟩ : Iv).Mem u → (⟨237494511599616, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_14 oi1a_sub_15
private lemma oi1a_nd_12 : ∀ u L : ℝ, (⟨0, 110534964875444⟩ : Iv).Mem u → (⟨237494511599616, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1a_nd_10 oi1a_nd_11
private lemma oi1a_nd_13 : ∀ u L : ℝ, (⟨0, 110534964875444⟩ : Iv).Mem u → (⟨158329674399744, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_nd_9 oi1a_nd_12
private lemma oi1a_nd_14 : ∀ u L : ℝ, (⟨110534964875444, 221069929750889⟩ : Iv).Mem u → (⟨237494511599616, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1a_sub_17 oi1a_sub_18
private lemma oi1a_nd_15 : ∀ u L : ℝ, (⟨110534964875444, 221069929750889⟩ : Iv).Mem u → (⟨158329674399744, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_16 oi1a_nd_14
private lemma oi1a_nd_16 : ∀ u L : ℝ, (⟨0, 221069929750889⟩ : Iv).Mem u → (⟨158329674399744, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1a_nd_13 oi1a_nd_15
private lemma oi1a_nd_17 : ∀ u L : ℝ, (⟨0, 221069929750889⟩ : Iv).Mem u → (⟨0, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_nd_6 oi1a_nd_16
private lemma oi1a_nd_18 : ∀ u L : ℝ, (⟨221069929750889, 331604894626333⟩ : Iv).Mem u → (⟨158329674399744, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_20 oi1a_sub_21
private lemma oi1a_nd_19 : ∀ u L : ℝ, (⟨221069929750889, 442139859501778⟩ : Iv).Mem u → (⟨158329674399744, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1a_nd_18 oi1a_sub_22
private lemma oi1a_nd_20 : ∀ u L : ℝ, (⟨221069929750889, 442139859501778⟩ : Iv).Mem u → (⟨0, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_19 oi1a_nd_19
private lemma oi1a_nd_21 : ∀ u L : ℝ, (⟨0, 442139859501778⟩ : Iv).Mem u → (⟨0, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1a_nd_17 oi1a_nd_20
private lemma oi1a_nd_22 : ∀ u L : ℝ, (⟨55267482437722, 110534964875444⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_24 oi1a_sub_25
private lemma oi1a_nd_23 : ∀ u L : ℝ, (⟨0, 110534964875444⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1a_sub_23 oi1a_nd_22
private lemma oi1a_nd_24 : ∀ u L : ℝ, (⟨55267482437722, 110534964875444⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_27 oi1a_sub_28
private lemma oi1a_nd_25 : ∀ u L : ℝ, (⟨0, 110534964875444⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1a_sub_26 oi1a_nd_24
private lemma oi1a_nd_26 : ∀ u L : ℝ, (⟨0, 110534964875444⟩ : Iv).Mem u → (⟨316659348799488, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_nd_23 oi1a_nd_25
private lemma oi1a_nd_27 : ∀ u L : ℝ, (⟨110534964875444, 165802447313166⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_29 oi1a_sub_30
private lemma oi1a_nd_28 : ∀ u L : ℝ, (⟨110534964875444, 221069929750889⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1a_nd_27 oi1a_sub_31
private lemma oi1a_nd_29 : ∀ u L : ℝ, (⟨110534964875444, 165802447313166⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_32 oi1a_sub_33
private lemma oi1a_nd_30 : ∀ u L : ℝ, (⟨165802447313166, 221069929750889⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_34 oi1a_sub_35
private lemma oi1a_nd_31 : ∀ u L : ℝ, (⟨110534964875444, 221069929750889⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1a_nd_29 oi1a_nd_30
private lemma oi1a_nd_32 : ∀ u L : ℝ, (⟨110534964875444, 221069929750889⟩ : Iv).Mem u → (⟨316659348799488, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_nd_28 oi1a_nd_31
private lemma oi1a_nd_33 : ∀ u L : ℝ, (⟨0, 221069929750889⟩ : Iv).Mem u → (⟨316659348799488, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1a_nd_26 oi1a_nd_32
private lemma oi1a_nd_34 : ∀ u L : ℝ, (⟨0, 110534964875444⟩ : Iv).Mem u → (⟨474989023199232, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_36 oi1a_sub_37
private lemma oi1a_nd_35 : ∀ u L : ℝ, (⟨110534964875444, 165802447313166⟩ : Iv).Mem u → (⟨474989023199232, 554153860399104⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_38 oi1a_sub_39
private lemma oi1a_nd_36 : ∀ u L : ℝ, (⟨165802447313166, 221069929750889⟩ : Iv).Mem u → (⟨474989023199232, 554153860399104⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_40 oi1a_sub_41
private lemma oi1a_nd_37 : ∀ u L : ℝ, (⟨110534964875444, 221069929750889⟩ : Iv).Mem u → (⟨474989023199232, 554153860399104⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1a_nd_35 oi1a_nd_36
private lemma oi1a_nd_38 : ∀ u L : ℝ, (⟨110534964875444, 221069929750889⟩ : Iv).Mem u → (⟨474989023199232, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_nd_37 oi1a_sub_42
private lemma oi1a_nd_39 : ∀ u L : ℝ, (⟨0, 221069929750889⟩ : Iv).Mem u → (⟨474989023199232, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1a_nd_34 oi1a_nd_38
private lemma oi1a_nd_40 : ∀ u L : ℝ, (⟨0, 221069929750889⟩ : Iv).Mem u → (⟨316659348799488, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_nd_33 oi1a_nd_39
private lemma oi1a_nd_41 : ∀ u L : ℝ, (⟨221069929750889, 276337412188611⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_44 oi1a_sub_45
private lemma oi1a_nd_42 : ∀ u L : ℝ, (⟨276337412188611, 331604894626333⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_46 oi1a_sub_47
private lemma oi1a_nd_43 : ∀ u L : ℝ, (⟨221069929750889, 331604894626333⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1a_nd_41 oi1a_nd_42
private lemma oi1a_nd_44 : ∀ u L : ℝ, (⟨221069929750889, 331604894626333⟩ : Iv).Mem u → (⟨316659348799488, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_43 oi1a_nd_43
private lemma oi1a_nd_45 : ∀ u L : ℝ, (⟨331604894626333, 386872377064055⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_49 oi1a_sub_50
private lemma oi1a_nd_46 : ∀ u L : ℝ, (⟨386872377064055, 442139859501778⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_51 oi1a_sub_52
private lemma oi1a_nd_47 : ∀ u L : ℝ, (⟨331604894626333, 442139859501778⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1a_nd_45 oi1a_nd_46
private lemma oi1a_nd_48 : ∀ u L : ℝ, (⟨331604894626333, 442139859501778⟩ : Iv).Mem u → (⟨316659348799488, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_48 oi1a_nd_47
private lemma oi1a_nd_49 : ∀ u L : ℝ, (⟨221069929750889, 442139859501778⟩ : Iv).Mem u → (⟨316659348799488, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1a_nd_44 oi1a_nd_48
private lemma oi1a_nd_50 : ∀ u L : ℝ, (⟨221069929750889, 276337412188611⟩ : Iv).Mem u → (⟨474989023199232, 554153860399104⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_53 oi1a_sub_54
private lemma oi1a_nd_51 : ∀ u L : ℝ, (⟨276337412188611, 331604894626333⟩ : Iv).Mem u → (⟨474989023199232, 554153860399104⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_55 oi1a_sub_56
private lemma oi1a_nd_52 : ∀ u L : ℝ, (⟨221069929750889, 331604894626333⟩ : Iv).Mem u → (⟨474989023199232, 554153860399104⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1a_nd_50 oi1a_nd_51
private lemma oi1a_nd_53 : ∀ u L : ℝ, (⟨221069929750889, 331604894626333⟩ : Iv).Mem u → (⟨474989023199232, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_nd_52 oi1a_sub_57
private lemma oi1a_nd_54 : ∀ u L : ℝ, (⟨331604894626333, 386872377064055⟩ : Iv).Mem u → (⟨474989023199232, 554153860399104⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_58 oi1a_sub_59
private lemma oi1a_nd_55 : ∀ u L : ℝ, (⟨386872377064055, 442139859501778⟩ : Iv).Mem u → (⟨474989023199232, 554153860399104⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_60 oi1a_sub_61
private lemma oi1a_nd_56 : ∀ u L : ℝ, (⟨331604894626333, 442139859501778⟩ : Iv).Mem u → (⟨474989023199232, 554153860399104⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1a_nd_54 oi1a_nd_55
private lemma oi1a_nd_57 : ∀ u L : ℝ, (⟨331604894626333, 442139859501778⟩ : Iv).Mem u → (⟨474989023199232, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_nd_56 oi1a_sub_62
private lemma oi1a_nd_58 : ∀ u L : ℝ, (⟨221069929750889, 442139859501778⟩ : Iv).Mem u → (⟨474989023199232, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1a_nd_53 oi1a_nd_57
private lemma oi1a_nd_59 : ∀ u L : ℝ, (⟨221069929750889, 442139859501778⟩ : Iv).Mem u → (⟨316659348799488, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_nd_49 oi1a_nd_58
private lemma oi1a_nd_60 : ∀ u L : ℝ, (⟨0, 442139859501778⟩ : Iv).Mem u → (⟨316659348799488, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1a_nd_40 oi1a_nd_59
private lemma oi1a_nd_61 : ∀ u L : ℝ, (⟨0, 442139859501778⟩ : Iv).Mem u → (⟨0, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_nd_21 oi1a_nd_60
private lemma oi1a_nd_62 : ∀ u L : ℝ, (⟨0, 221069929750889⟩ : Iv).Mem u → (⟨633318697598976, 949978046398464⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_63 oi1a_sub_64
private lemma oi1a_nd_63 : ∀ u L : ℝ, (⟨221069929750889, 442139859501778⟩ : Iv).Mem u → (⟨633318697598976, 791648371998720⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1a_sub_65 oi1a_sub_66
private lemma oi1a_nd_64 : ∀ u L : ℝ, (⟨221069929750889, 442139859501778⟩ : Iv).Mem u → (⟨633318697598976, 949978046398464⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_nd_63 oi1a_sub_67
private lemma oi1a_nd_65 : ∀ u L : ℝ, (⟨0, 442139859501778⟩ : Iv).Mem u → (⟨633318697598976, 949978046398464⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1a_nd_62 oi1a_nd_64
private lemma oi1a_nd_66 : ∀ u L : ℝ, (⟨0, 442139859501778⟩ : Iv).Mem u → (⟨633318697598976, 1266637395197952⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_nd_65 oi1a_sub_68
private lemma oi1a_nd_67 : ∀ u L : ℝ, (⟨0, 442139859501778⟩ : Iv).Mem u → (⟨0, 1266637395197952⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_nd_61 oi1a_nd_66
private lemma oi1a_nd_68 : ∀ u L : ℝ, (⟨0, 442139859501778⟩ : Iv).Mem u → (⟨1266637395197952, 2533274790395904⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_sub_69 oi1a_sub_70
private lemma oi1a_nd_69 : ∀ u L : ℝ, (⟨0, 442139859501778⟩ : Iv).Mem u → (⟨0, 2533274790395904⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1a_nd_67 oi1a_nd_68
lemma oi1_partA : ∀ u L : ℝ, (⟨0, 442139859501778⟩ : Iv).Mem u → (⟨0, 2533274790395904⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 := oi1a_nd_69

end TightKnotC22b
