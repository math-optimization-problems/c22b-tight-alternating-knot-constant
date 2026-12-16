module

public import C22b.SuperhelixDistOI2B1
public import C22b.SuperhelixDistOI2B2
public import C22b.SuperhelixDistOI2B3
import C22b.SuperhelixDistMainB

@[expose] public section

namespace TightKnotC22b

private lemma oi2b_nd_0 : ∀ u L : ℝ, (⟨1326419578505334, 1436954543380778⟩ : Iv).Mem u → (⟨158329674399744, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_sub_1 oi2b_sub_2
private lemma oi2b_nd_1 : ∀ u L : ℝ, (⟨1436954543380778, 1547489508256223⟩ : Iv).Mem u → (⟨158329674399744, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_sub_3 oi2b_sub_4
private lemma oi2b_nd_2 : ∀ u L : ℝ, (⟨1326419578505334, 1547489508256223⟩ : Iv).Mem u → (⟨158329674399744, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2b_nd_0 oi2b_nd_1
private lemma oi2b_nd_3 : ∀ u L : ℝ, (⟨1326419578505334, 1547489508256223⟩ : Iv).Mem u → (⟨0, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_sub_0 oi2b_nd_2
private lemma oi2b_nd_4 : ∀ u L : ℝ, (⟨1547489508256223, 1658024473131667⟩ : Iv).Mem u → (⟨0, 158329674399744⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_sub_5 oi2b_sub_6
private lemma oi2b_nd_5 : ∀ u L : ℝ, (⟨1713291955569389, 1768559438007112⟩ : Iv).Mem u → (⟨0, 79164837199872⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_sub_8 oi2b_sub_9
private lemma oi2b_nd_6 : ∀ u L : ℝ, (⟨1658024473131667, 1768559438007112⟩ : Iv).Mem u → (⟨0, 79164837199872⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2b_sub_7 oi2b_nd_5
private lemma oi2b_nd_7 : ∀ u L : ℝ, (⟨1658024473131667, 1713291955569389⟩ : Iv).Mem u → (⟨79164837199872, 158329674399744⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_sub_10 oi2b_sub_11
private lemma oi2b_nd_8 : ∀ u L : ℝ, (⟨1713291955569389, 1768559438007112⟩ : Iv).Mem u → (⟨79164837199872, 158329674399744⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_sub_12 oi2b_sub_13
private lemma oi2b_nd_9 : ∀ u L : ℝ, (⟨1658024473131667, 1768559438007112⟩ : Iv).Mem u → (⟨79164837199872, 158329674399744⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2b_nd_7 oi2b_nd_8
private lemma oi2b_nd_10 : ∀ u L : ℝ, (⟨1658024473131667, 1768559438007112⟩ : Iv).Mem u → (⟨0, 158329674399744⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_nd_6 oi2b_nd_9
private lemma oi2b_nd_11 : ∀ u L : ℝ, (⟨1547489508256223, 1768559438007112⟩ : Iv).Mem u → (⟨0, 158329674399744⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2b_nd_4 oi2b_nd_10
private lemma oi2b_nd_12 : ∀ u L : ℝ, (⟨1547489508256223, 1658024473131667⟩ : Iv).Mem u → (⟨158329674399744, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_sub_14 oi2b_sub_15
private lemma oi2b_nd_13 : ∀ u L : ℝ, (⟨1658024473131667, 1713291955569389⟩ : Iv).Mem u → (⟨158329674399744, 237494511599616⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_sub_16 oi2b_sub_17
private lemma oi2b_nd_14 : ∀ u L : ℝ, (⟨1713291955569389, 1768559438007112⟩ : Iv).Mem u → (⟨158329674399744, 237494511599616⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_sub_18 oi2b_sub_19
private lemma oi2b_nd_15 : ∀ u L : ℝ, (⟨1658024473131667, 1768559438007112⟩ : Iv).Mem u → (⟨158329674399744, 237494511599616⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2b_nd_13 oi2b_nd_14
private lemma oi2b_nd_16 : ∀ u L : ℝ, (⟨1713291955569389, 1768559438007112⟩ : Iv).Mem u → (⟨237494511599616, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_sub_21 oi2b_sub_22
private lemma oi2b_nd_17 : ∀ u L : ℝ, (⟨1658024473131667, 1768559438007112⟩ : Iv).Mem u → (⟨237494511599616, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2b_sub_20 oi2b_nd_16
private lemma oi2b_nd_18 : ∀ u L : ℝ, (⟨1658024473131667, 1768559438007112⟩ : Iv).Mem u → (⟨158329674399744, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_nd_15 oi2b_nd_17
private lemma oi2b_nd_19 : ∀ u L : ℝ, (⟨1547489508256223, 1768559438007112⟩ : Iv).Mem u → (⟨158329674399744, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2b_nd_12 oi2b_nd_18
private lemma oi2b_nd_20 : ∀ u L : ℝ, (⟨1547489508256223, 1768559438007112⟩ : Iv).Mem u → (⟨0, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_nd_11 oi2b_nd_19
private lemma oi2b_nd_21 : ∀ u L : ℝ, (⟨1326419578505334, 1768559438007112⟩ : Iv).Mem u → (⟨0, 316659348799488⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2b_nd_3 oi2b_nd_20
private lemma oi2b_nd_22 : ∀ u L : ℝ, (⟨1326419578505334, 1436954543380778⟩ : Iv).Mem u → (⟨316659348799488, 395824185999360⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2b_sub_23 oi2b_sub_24
private lemma oi2b_nd_23 : ∀ u L : ℝ, (⟨1326419578505334, 1381687060943056⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_sub_25 oi2b_sub_26
private lemma oi2b_nd_24 : ∀ u L : ℝ, (⟨1326419578505334, 1436954543380778⟩ : Iv).Mem u → (⟨395824185999360, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2b_nd_23 oi2b_sub_27
private lemma oi2b_nd_25 : ∀ u L : ℝ, (⟨1326419578505334, 1436954543380778⟩ : Iv).Mem u → (⟨316659348799488, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_nd_22 oi2b_nd_24
private lemma oi2b_nd_26 : ∀ u L : ℝ, (⟨1436954543380778, 1547489508256223⟩ : Iv).Mem u → (⟨316659348799488, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_sub_28 oi2b_sub_29
private lemma oi2b_nd_27 : ∀ u L : ℝ, (⟨1326419578505334, 1547489508256223⟩ : Iv).Mem u → (⟨316659348799488, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2b_nd_25 oi2b_nd_26
private lemma oi2b_nd_28 : ∀ u L : ℝ, (⟨1326419578505334, 1436954543380778⟩ : Iv).Mem u → (⟨474989023199232, 554153860399104⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2b_sub_30 oi2b_sub_31
private lemma oi2b_nd_29 : ∀ u L : ℝ, (⟨1326419578505334, 1436954543380778⟩ : Iv).Mem u → (⟨474989023199232, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_nd_28 oi2b_sub_32
private lemma oi2b_nd_30 : ∀ u L : ℝ, (⟨1326419578505334, 1547489508256223⟩ : Iv).Mem u → (⟨474989023199232, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2b_nd_29 oi2b_sub_33
private lemma oi2b_nd_31 : ∀ u L : ℝ, (⟨1326419578505334, 1547489508256223⟩ : Iv).Mem u → (⟨316659348799488, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_nd_27 oi2b_nd_30
private lemma oi2b_nd_32 : ∀ u L : ℝ, (⟨1547489508256223, 1658024473131667⟩ : Iv).Mem u → (⟨316659348799488, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_sub_34 oi2b_sub_35
private lemma oi2b_nd_33 : ∀ u L : ℝ, (⟨1658024473131667, 1768559438007112⟩ : Iv).Mem u → (⟨316659348799488, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_sub_36 oi2b_sub_37
private lemma oi2b_nd_34 : ∀ u L : ℝ, (⟨1547489508256223, 1768559438007112⟩ : Iv).Mem u → (⟨316659348799488, 474989023199232⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2b_nd_32 oi2b_nd_33
private lemma oi2b_nd_35 : ∀ u L : ℝ, (⟨1547489508256223, 1768559438007112⟩ : Iv).Mem u → (⟨316659348799488, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_nd_34 oi2b_sub_38
private lemma oi2b_nd_36 : ∀ u L : ℝ, (⟨1326419578505334, 1768559438007112⟩ : Iv).Mem u → (⟨316659348799488, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2b_nd_31 oi2b_nd_35
private lemma oi2b_nd_37 : ∀ u L : ℝ, (⟨1326419578505334, 1768559438007112⟩ : Iv).Mem u → (⟨0, 633318697598976⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_nd_21 oi2b_nd_36
private lemma oi2b_nd_38 : ∀ u L : ℝ, (⟨1547489508256223, 1768559438007112⟩ : Iv).Mem u → (⟨633318697598976, 949978046398464⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_sub_40 oi2b_sub_41
private lemma oi2b_nd_39 : ∀ u L : ℝ, (⟨1326419578505334, 1768559438007112⟩ : Iv).Mem u → (⟨633318697598976, 949978046398464⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinX oi2b_sub_39 oi2b_nd_38
private lemma oi2b_nd_40 : ∀ u L : ℝ, (⟨1326419578505334, 1768559438007112⟩ : Iv).Mem u → (⟨633318697598976, 1266637395197952⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_nd_39 oi2b_sub_42
private lemma oi2b_nd_41 : ∀ u L : ℝ, (⟨1326419578505334, 1768559438007112⟩ : Iv).Mem u → (⟨0, 1266637395197952⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_nd_37 oi2b_nd_40
private lemma oi2b_nd_42 : ∀ u L : ℝ, (⟨1326419578505334, 1768559438007112⟩ : Iv).Mem u → (⟨1266637395197952, 2533274790395904⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_sub_43 oi2b_sub_44
private lemma oi2b_nd_43 : ∀ u L : ℝ, (⟨1326419578505334, 1768559438007112⟩ : Iv).Mem u → (⟨0, 2533274790395904⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 :=
  cover2D_joinY oi2b_nd_41 oi2b_nd_42
lemma oi2_partB : ∀ u L : ℝ, (⟨1326419578505334, 1768559438007112⟩ : Iv).Mem u → (⟨0, 2533274790395904⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false 1 (u + L)‖ ^ 2 := oi2b_nd_43

end TightKnotC22b
