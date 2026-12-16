module

public import C22b.SuperhelixDistOI1B1
public import C22b.SuperhelixDistOI1B2
public import C22b.SuperhelixDistOI1B3
import C22b.SuperhelixDistOI1A

@[expose] public section

namespace TightKnotC22b

private lemma oi1b_nd_0 : ∀ u L : ℝ, (⟨442139859501778, 663209789252667⟩ : Iv).Mem u → (⟨0, 158329674399744⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_sub_0 oi1b_sub_1
private lemma oi1b_nd_1 : ∀ u L : ℝ, (⟨607942306814944, 663209789252667⟩ : Iv).Mem u → (⟨237494511599616, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_sub_5 oi1b_sub_6
private lemma oi1b_nd_2 : ∀ u L : ℝ, (⟨552674824377222, 663209789252667⟩ : Iv).Mem u → (⟨237494511599616, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_sub_4 oi1b_nd_1
private lemma oi1b_nd_3 : ∀ u L : ℝ, (⟨552674824377222, 663209789252667⟩ : Iv).Mem u → (⟨158329674399744, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_sub_3 oi1b_nd_2
private lemma oi1b_nd_4 : ∀ u L : ℝ, (⟨442139859501778, 663209789252667⟩ : Iv).Mem u → (⟨158329674399744, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_sub_2 oi1b_nd_3
private lemma oi1b_nd_5 : ∀ u L : ℝ, (⟨442139859501778, 663209789252667⟩ : Iv).Mem u → (⟨0, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_nd_0 oi1b_nd_4
private lemma oi1b_nd_6 : ∀ u L : ℝ, (⟨718477271690389, 773744754128111⟩ : Iv).Mem u → (⟨79164837199872, 158329674399744⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_sub_9 oi1b_sub_10
private lemma oi1b_nd_7 : ∀ u L : ℝ, (⟨663209789252667, 773744754128111⟩ : Iv).Mem u → (⟨79164837199872, 158329674399744⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_sub_8 oi1b_nd_6
private lemma oi1b_nd_8 : ∀ u L : ℝ, (⟨663209789252667, 773744754128111⟩ : Iv).Mem u → (⟨0, 158329674399744⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_sub_7 oi1b_nd_7
private lemma oi1b_nd_9 : ∀ u L : ℝ, (⟨773744754128111, 884279719003556⟩ : Iv).Mem u → (⟨0, 79164837199872⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_sub_11 oi1b_sub_12
private lemma oi1b_nd_10 : ∀ u L : ℝ, (⟨773744754128111, 829012236565833⟩ : Iv).Mem u → (⟨79164837199872, 158329674399744⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_sub_13 oi1b_sub_14
private lemma oi1b_nd_11 : ∀ u L : ℝ, (⟨773744754128111, 884279719003556⟩ : Iv).Mem u → (⟨79164837199872, 158329674399744⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_nd_10 oi1b_sub_15
private lemma oi1b_nd_12 : ∀ u L : ℝ, (⟨773744754128111, 884279719003556⟩ : Iv).Mem u → (⟨0, 158329674399744⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_nd_9 oi1b_nd_11
private lemma oi1b_nd_13 : ∀ u L : ℝ, (⟨663209789252667, 884279719003556⟩ : Iv).Mem u → (⟨0, 158329674399744⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_nd_8 oi1b_nd_12
private lemma oi1b_nd_14 : ∀ u L : ℝ, (⟨663209789252667, 718477271690389⟩ : Iv).Mem u → (⟨158329674399744, 237494511599616⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_sub_16 oi1b_sub_17
private lemma oi1b_nd_15 : ∀ u L : ℝ, (⟨718477271690389, 773744754128111⟩ : Iv).Mem u → (⟨158329674399744, 237494511599616⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_sub_18 oi1b_sub_19
private lemma oi1b_nd_16 : ∀ u L : ℝ, (⟨663209789252667, 773744754128111⟩ : Iv).Mem u → (⟨158329674399744, 237494511599616⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_nd_14 oi1b_nd_15
private lemma oi1b_nd_17 : ∀ u L : ℝ, (⟨663209789252667, 718477271690389⟩ : Iv).Mem u → (⟨237494511599616, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_sub_20 oi1b_sub_21
private lemma oi1b_nd_18 : ∀ u L : ℝ, (⟨718477271690389, 773744754128111⟩ : Iv).Mem u → (⟨237494511599616, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_sub_22 oi1b_sub_23
private lemma oi1b_nd_19 : ∀ u L : ℝ, (⟨663209789252667, 773744754128111⟩ : Iv).Mem u → (⟨237494511599616, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_nd_17 oi1b_nd_18
private lemma oi1b_nd_20 : ∀ u L : ℝ, (⟨663209789252667, 773744754128111⟩ : Iv).Mem u → (⟨158329674399744, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_nd_16 oi1b_nd_19
private lemma oi1b_nd_21 : ∀ u L : ℝ, (⟨773744754128111, 829012236565833⟩ : Iv).Mem u → (⟨158329674399744, 237494511599616⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_sub_24 oi1b_sub_25
private lemma oi1b_nd_22 : ∀ u L : ℝ, (⟨773744754128111, 884279719003556⟩ : Iv).Mem u → (⟨158329674399744, 237494511599616⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_nd_21 oi1b_sub_26
private lemma oi1b_nd_23 : ∀ u L : ℝ, (⟨773744754128111, 829012236565833⟩ : Iv).Mem u → (⟨237494511599616, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_sub_27 oi1b_sub_28
private lemma oi1b_nd_24 : ∀ u L : ℝ, (⟨829012236565833, 884279719003556⟩ : Iv).Mem u → (⟨237494511599616, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_sub_29 oi1b_sub_30
private lemma oi1b_nd_25 : ∀ u L : ℝ, (⟨773744754128111, 884279719003556⟩ : Iv).Mem u → (⟨237494511599616, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_nd_23 oi1b_nd_24
private lemma oi1b_nd_26 : ∀ u L : ℝ, (⟨773744754128111, 884279719003556⟩ : Iv).Mem u → (⟨158329674399744, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_nd_22 oi1b_nd_25
private lemma oi1b_nd_27 : ∀ u L : ℝ, (⟨663209789252667, 884279719003556⟩ : Iv).Mem u → (⟨158329674399744, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_nd_20 oi1b_nd_26
private lemma oi1b_nd_28 : ∀ u L : ℝ, (⟨663209789252667, 884279719003556⟩ : Iv).Mem u → (⟨0, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_nd_13 oi1b_nd_27
private lemma oi1b_nd_29 : ∀ u L : ℝ, (⟨442139859501778, 884279719003556⟩ : Iv).Mem u → (⟨0, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_nd_5 oi1b_nd_28
private lemma oi1b_nd_30 : ∀ u L : ℝ, (⟨497407341939500, 552674824377222⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_sub_32 oi1b_sub_33
private lemma oi1b_nd_31 : ∀ u L : ℝ, (⟨442139859501778, 552674824377222⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_sub_31 oi1b_nd_30
private lemma oi1b_nd_32 : ∀ u L : ℝ, (⟨442139859501778, 497407341939500⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_sub_34 oi1b_sub_35
private lemma oi1b_nd_33 : ∀ u L : ℝ, (⟨497407341939500, 552674824377222⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_sub_36 oi1b_sub_37
private lemma oi1b_nd_34 : ∀ u L : ℝ, (⟨442139859501778, 552674824377222⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_nd_32 oi1b_nd_33
private lemma oi1b_nd_35 : ∀ u L : ℝ, (⟨442139859501778, 552674824377222⟩ : Iv).Mem u → (⟨316659348799488, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_nd_31 oi1b_nd_34
private lemma oi1b_nd_36 : ∀ u L : ℝ, (⟨552674824377222, 607942306814944⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_sub_38 oi1b_sub_39
private lemma oi1b_nd_37 : ∀ u L : ℝ, (⟨607942306814944, 663209789252667⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_sub_40 oi1b_sub_41
private lemma oi1b_nd_38 : ∀ u L : ℝ, (⟨552674824377222, 663209789252667⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_nd_36 oi1b_nd_37
private lemma oi1b_nd_39 : ∀ u L : ℝ, (⟨552674824377222, 607942306814944⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_sub_42 oi1b_sub_43
private lemma oi1b_nd_40 : ∀ u L : ℝ, (⟨607942306814944, 663209789252667⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_sub_44 oi1b_sub_45
private lemma oi1b_nd_41 : ∀ u L : ℝ, (⟨552674824377222, 663209789252667⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_nd_39 oi1b_nd_40
private lemma oi1b_nd_42 : ∀ u L : ℝ, (⟨552674824377222, 663209789252667⟩ : Iv).Mem u → (⟨316659348799488, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_nd_38 oi1b_nd_41
private lemma oi1b_nd_43 : ∀ u L : ℝ, (⟨442139859501778, 663209789252667⟩ : Iv).Mem u → (⟨316659348799488, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_nd_35 oi1b_nd_42
private lemma oi1b_nd_44 : ∀ u L : ℝ, (⟨442139859501778, 552674824377222⟩ : Iv).Mem u → (⟨474989023199232, 554153860399104⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_sub_46 oi1b_sub_47
private lemma oi1b_nd_45 : ∀ u L : ℝ, (⟨442139859501778, 552674824377222⟩ : Iv).Mem u → (⟨474989023199232, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_nd_44 oi1b_sub_48
private lemma oi1b_nd_46 : ∀ u L : ℝ, (⟨552674824377222, 663209789252667⟩ : Iv).Mem u → (⟨474989023199232, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_sub_49 oi1b_sub_50
private lemma oi1b_nd_47 : ∀ u L : ℝ, (⟨442139859501778, 663209789252667⟩ : Iv).Mem u → (⟨474989023199232, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_nd_45 oi1b_nd_46
private lemma oi1b_nd_48 : ∀ u L : ℝ, (⟨442139859501778, 663209789252667⟩ : Iv).Mem u → (⟨316659348799488, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_nd_43 oi1b_nd_47
private lemma oi1b_nd_49 : ∀ u L : ℝ, (⟨663209789252667, 718477271690389⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_sub_51 oi1b_sub_52
private lemma oi1b_nd_50 : ∀ u L : ℝ, (⟨718477271690389, 773744754128111⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_sub_53 oi1b_sub_54
private lemma oi1b_nd_51 : ∀ u L : ℝ, (⟨663209789252667, 773744754128111⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_nd_49 oi1b_nd_50
private lemma oi1b_nd_52 : ∀ u L : ℝ, (⟨663209789252667, 773744754128111⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_sub_55 oi1b_sub_56
private lemma oi1b_nd_53 : ∀ u L : ℝ, (⟨663209789252667, 773744754128111⟩ : Iv).Mem u → (⟨316659348799488, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_nd_51 oi1b_nd_52
private lemma oi1b_nd_54 : ∀ u L : ℝ, (⟨773744754128111, 829012236565833⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_sub_57 oi1b_sub_58
private lemma oi1b_nd_55 : ∀ u L : ℝ, (⟨829012236565833, 884279719003556⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_sub_59 oi1b_sub_60
private lemma oi1b_nd_56 : ∀ u L : ℝ, (⟨773744754128111, 884279719003556⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_nd_54 oi1b_nd_55
private lemma oi1b_nd_57 : ∀ u L : ℝ, (⟨773744754128111, 884279719003556⟩ : Iv).Mem u → (⟨316659348799488, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_nd_56 oi1b_sub_61
private lemma oi1b_nd_58 : ∀ u L : ℝ, (⟨663209789252667, 884279719003556⟩ : Iv).Mem u → (⟨316659348799488, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_nd_53 oi1b_nd_57
private lemma oi1b_nd_59 : ∀ u L : ℝ, (⟨663209789252667, 884279719003556⟩ : Iv).Mem u → (⟨474989023199232, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_sub_62 oi1b_sub_63
private lemma oi1b_nd_60 : ∀ u L : ℝ, (⟨663209789252667, 884279719003556⟩ : Iv).Mem u → (⟨316659348799488, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_nd_58 oi1b_nd_59
private lemma oi1b_nd_61 : ∀ u L : ℝ, (⟨442139859501778, 884279719003556⟩ : Iv).Mem u → (⟨316659348799488, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_nd_48 oi1b_nd_60
private lemma oi1b_nd_62 : ∀ u L : ℝ, (⟨442139859501778, 884279719003556⟩ : Iv).Mem u → (⟨0, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_nd_29 oi1b_nd_61
private lemma oi1b_nd_63 : ∀ u L : ℝ, (⟨442139859501778, 663209789252667⟩ : Iv).Mem u → (⟨633318697598976, 949978046398464⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_sub_64 oi1b_sub_65
private lemma oi1b_nd_64 : ∀ u L : ℝ, (⟨442139859501778, 884279719003556⟩ : Iv).Mem u → (⟨633318697598976, 949978046398464⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi1b_nd_63 oi1b_sub_66
private lemma oi1b_nd_65 : ∀ u L : ℝ, (⟨442139859501778, 884279719003556⟩ : Iv).Mem u → (⟨633318697598976, 1266637395197952⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_nd_64 oi1b_sub_67
private lemma oi1b_nd_66 : ∀ u L : ℝ, (⟨442139859501778, 884279719003556⟩ : Iv).Mem u → (⟨0, 1266637395197952⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_nd_62 oi1b_nd_65
private lemma oi1b_nd_67 : ∀ u L : ℝ, (⟨442139859501778, 884279719003556⟩ : Iv).Mem u → (⟨0, 2533274790395904⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi1b_nd_66 oi1b_sub_68
lemma oi1_partB : ∀ u L : ℝ, (⟨442139859501778, 884279719003556⟩ : Iv).Mem u → (⟨0, 2533274790395904⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 := oi1b_nd_67

end TightKnotC22b
