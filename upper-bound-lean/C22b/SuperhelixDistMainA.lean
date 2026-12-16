module

public import C22b.SuperhelixDistMainA1
public import C22b.SuperhelixDistMainA2
public import C22b.SuperhelixDistMainA3
import C22b.SuperhelixDistOI2A

@[expose] public section

namespace TightKnotC22b

private lemma booA_nd_0 : ∀ u L : ℝ, (⟨0, 442139859501778⟩ : Iv).Mem u → (⟨411094203485913, 1012008094391074⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booA_sub_0 booA_sub_1
private lemma booA_nd_1 : ∀ u L : ℝ, (⟨442139859501778, 884279719003556⟩ : Iv).Mem u → (⟨411094203485913, 711551148938493⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booA_sub_2 booA_sub_3
private lemma booA_nd_2 : ∀ u L : ℝ, (⟨442139859501778, 884279719003556⟩ : Iv).Mem u → (⟨411094203485913, 1012008094391074⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booA_nd_1 booA_sub_4
private lemma booA_nd_3 : ∀ u L : ℝ, (⟨0, 884279719003556⟩ : Iv).Mem u → (⟨411094203485913, 1012008094391074⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booA_nd_0 booA_nd_2
private lemma booA_nd_4 : ∀ u L : ℝ, (⟨0, 442139859501778⟩ : Iv).Mem u → (⟨1312465039843655, 1612921985296236⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booA_sub_6 booA_sub_7
private lemma booA_nd_5 : ∀ u L : ℝ, (⟨0, 442139859501778⟩ : Iv).Mem u → (⟨1012008094391074, 1612921985296236⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booA_sub_5 booA_nd_4
private lemma booA_nd_6 : ∀ u L : ℝ, (⟨442139859501778, 884279719003556⟩ : Iv).Mem u → (⟨1312465039843655, 1612921985296236⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booA_sub_9 booA_sub_10
private lemma booA_nd_7 : ∀ u L : ℝ, (⟨442139859501778, 884279719003556⟩ : Iv).Mem u → (⟨1012008094391074, 1612921985296236⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booA_sub_8 booA_nd_6
private lemma booA_nd_8 : ∀ u L : ℝ, (⟨0, 884279719003556⟩ : Iv).Mem u → (⟨1012008094391074, 1612921985296236⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booA_nd_5 booA_nd_7
private lemma booA_nd_9 : ∀ u L : ℝ, (⟨0, 884279719003556⟩ : Iv).Mem u → (⟨411094203485913, 1612921985296236⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booA_nd_3 booA_nd_8
private lemma booA_nd_10 : ∀ u L : ℝ, (⟨884279719003556, 1326419578505334⟩ : Iv).Mem u → (⟨411094203485913, 711551148938493⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booA_sub_11 booA_sub_12
private lemma booA_nd_11 : ∀ u L : ℝ, (⟨884279719003556, 1326419578505334⟩ : Iv).Mem u → (⟨411094203485913, 1012008094391074⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booA_nd_10 booA_sub_13
private lemma booA_nd_12 : ∀ u L : ℝ, (⟨1326419578505334, 1768559438007112⟩ : Iv).Mem u → (⟨411094203485913, 711551148938493⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booA_sub_14 booA_sub_15
private lemma booA_nd_13 : ∀ u L : ℝ, (⟨1326419578505334, 1768559438007112⟩ : Iv).Mem u → (⟨411094203485913, 1012008094391074⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booA_nd_12 booA_sub_16
private lemma booA_nd_14 : ∀ u L : ℝ, (⟨884279719003556, 1768559438007112⟩ : Iv).Mem u → (⟨411094203485913, 1012008094391074⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booA_nd_11 booA_nd_13
private lemma booA_nd_15 : ∀ u L : ℝ, (⟨884279719003556, 1326419578505334⟩ : Iv).Mem u → (⟨1312465039843655, 1612921985296236⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booA_sub_18 booA_sub_19
private lemma booA_nd_16 : ∀ u L : ℝ, (⟨884279719003556, 1326419578505334⟩ : Iv).Mem u → (⟨1012008094391074, 1612921985296236⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booA_sub_17 booA_nd_15
private lemma booA_nd_17 : ∀ u L : ℝ, (⟨1326419578505334, 1768559438007112⟩ : Iv).Mem u → (⟨1312465039843655, 1612921985296236⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booA_sub_21 booA_sub_22
private lemma booA_nd_18 : ∀ u L : ℝ, (⟨1326419578505334, 1768559438007112⟩ : Iv).Mem u → (⟨1012008094391074, 1612921985296236⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booA_sub_20 booA_nd_17
private lemma booA_nd_19 : ∀ u L : ℝ, (⟨884279719003556, 1768559438007112⟩ : Iv).Mem u → (⟨1012008094391074, 1612921985296236⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booA_nd_16 booA_nd_18
private lemma booA_nd_20 : ∀ u L : ℝ, (⟨884279719003556, 1768559438007112⟩ : Iv).Mem u → (⟨411094203485913, 1612921985296236⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booA_nd_14 booA_nd_19
private lemma booA_nd_21 : ∀ u L : ℝ, (⟨0, 1768559438007112⟩ : Iv).Mem u → (⟨411094203485913, 1612921985296236⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booA_nd_9 booA_nd_20
lemma boo_nd_22 : ∀ u L : ℝ, (⟨0, 1768559438007112⟩ : Iv).Mem u → (⟨411094203485913, 1612921985296236⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 := booA_nd_21
private lemma ooo_nd_0 : ∀ u L : ℝ, (⟨0, 442139859501778⟩ : Iv).Mem u → (⟨0, 703687441776640⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true (-1) (u + L)‖ ^ 2 :=
  cover2D_joinY ooo_sub_0 ooo_sub_1
private lemma ooo_nd_1 : ∀ u L : ℝ, (⟨0, 884279719003556⟩ : Iv).Mem u → (⟨0, 703687441776640⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true (-1) (u + L)‖ ^ 2 :=
  cover2D_joinX ooo_nd_0 ooo_sub_2
private lemma ooo_nd_2 : ∀ u L : ℝ, (⟨0, 884279719003556⟩ : Iv).Mem u → (⟨703687441776640, 1407374883553280⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true (-1) (u + L)‖ ^ 2 :=
  cover2D_joinX ooo_sub_3 ooo_sub_4
private lemma ooo_nd_3 : ∀ u L : ℝ, (⟨0, 884279719003556⟩ : Iv).Mem u → (⟨0, 1407374883553280⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true (-1) (u + L)‖ ^ 2 :=
  cover2D_joinY ooo_nd_1 ooo_nd_2
private lemma ooo_nd_4 : ∀ u L : ℝ, (⟨1658024473131667, 1768559438007112⟩ : Iv).Mem u → (⟨0, 87960930222080⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true (-1) (u + L)‖ ^ 2 :=
  cover2D_joinX ooo_sub_8 ooo_sub_9
private lemma ooo_nd_5 : ∀ u L : ℝ, (⟨1658024473131667, 1768559438007112⟩ : Iv).Mem u → (⟨0, 175921860444160⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true (-1) (u + L)‖ ^ 2 :=
  cover2D_joinY ooo_nd_4 ooo_sub_10
private lemma ooo_nd_6 : ∀ u L : ℝ, (⟨1547489508256223, 1768559438007112⟩ : Iv).Mem u → (⟨0, 175921860444160⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true (-1) (u + L)‖ ^ 2 :=
  cover2D_joinX ooo_sub_7 ooo_nd_5
private lemma ooo_nd_7 : ∀ u L : ℝ, (⟨1547489508256223, 1768559438007112⟩ : Iv).Mem u → (⟨0, 351843720888320⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true (-1) (u + L)‖ ^ 2 :=
  cover2D_joinY ooo_nd_6 ooo_sub_11
private lemma ooo_nd_8 : ∀ u L : ℝ, (⟨1326419578505334, 1768559438007112⟩ : Iv).Mem u → (⟨0, 351843720888320⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true (-1) (u + L)‖ ^ 2 :=
  cover2D_joinX ooo_sub_6 ooo_nd_7
private lemma ooo_nd_9 : ∀ u L : ℝ, (⟨1326419578505334, 1768559438007112⟩ : Iv).Mem u → (⟨0, 703687441776640⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true (-1) (u + L)‖ ^ 2 :=
  cover2D_joinY ooo_nd_8 ooo_sub_12
private lemma ooo_nd_10 : ∀ u L : ℝ, (⟨884279719003556, 1768559438007112⟩ : Iv).Mem u → (⟨0, 703687441776640⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true (-1) (u + L)‖ ^ 2 :=
  cover2D_joinX ooo_sub_5 ooo_nd_9
private lemma ooo_nd_11 : ∀ u L : ℝ, (⟨884279719003556, 1768559438007112⟩ : Iv).Mem u → (⟨703687441776640, 1407374883553280⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true (-1) (u + L)‖ ^ 2 :=
  cover2D_joinX ooo_sub_13 ooo_sub_14
private lemma ooo_nd_12 : ∀ u L : ℝ, (⟨884279719003556, 1768559438007112⟩ : Iv).Mem u → (⟨0, 1407374883553280⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true (-1) (u + L)‖ ^ 2 :=
  cover2D_joinY ooo_nd_10 ooo_nd_11
private lemma ooo_nd_13 : ∀ u L : ℝ, (⟨0, 1768559438007112⟩ : Iv).Mem u → (⟨0, 1407374883553280⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true (-1) (u + L)‖ ^ 2 :=
  cover2D_joinX ooo_nd_3 ooo_nd_12
private lemma ooo_nd_14 : ∀ u L : ℝ, (⟨0, 442139859501778⟩ : Iv).Mem u → (⟨1407374883553280, 2111062325329920⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true (-1) (u + L)‖ ^ 2 :=
  cover2D_joinY ooo_sub_15 ooo_sub_16
private lemma ooo_nd_15 : ∀ u L : ℝ, (⟨0, 884279719003556⟩ : Iv).Mem u → (⟨1407374883553280, 2111062325329920⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true (-1) (u + L)‖ ^ 2 :=
  cover2D_joinX ooo_nd_14 ooo_sub_17
private lemma ooo_nd_16 : ∀ u L : ℝ, (⟨0, 884279719003556⟩ : Iv).Mem u → (⟨2111062325329920, 2814749767106560⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true (-1) (u + L)‖ ^ 2 :=
  cover2D_joinX ooo_sub_18 ooo_sub_19
private lemma ooo_nd_17 : ∀ u L : ℝ, (⟨0, 884279719003556⟩ : Iv).Mem u → (⟨1407374883553280, 2814749767106560⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true (-1) (u + L)‖ ^ 2 :=
  cover2D_joinY ooo_nd_15 ooo_nd_16
private lemma ooo_nd_18 : ∀ u L : ℝ, (⟨1326419578505334, 1768559438007112⟩ : Iv).Mem u → (⟨1407374883553280, 2111062325329920⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true (-1) (u + L)‖ ^ 2 :=
  cover2D_joinY ooo_sub_21 ooo_sub_22
private lemma ooo_nd_19 : ∀ u L : ℝ, (⟨884279719003556, 1768559438007112⟩ : Iv).Mem u → (⟨1407374883553280, 2111062325329920⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true (-1) (u + L)‖ ^ 2 :=
  cover2D_joinX ooo_sub_20 ooo_nd_18
private lemma ooo_nd_20 : ∀ u L : ℝ, (⟨1326419578505334, 1768559438007112⟩ : Iv).Mem u → (⟨2111062325329920, 2814749767106560⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true (-1) (u + L)‖ ^ 2 :=
  cover2D_joinY ooo_sub_24 ooo_sub_25
private lemma ooo_nd_21 : ∀ u L : ℝ, (⟨884279719003556, 1768559438007112⟩ : Iv).Mem u → (⟨2111062325329920, 2814749767106560⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true (-1) (u + L)‖ ^ 2 :=
  cover2D_joinX ooo_sub_23 ooo_nd_20
private lemma ooo_nd_22 : ∀ u L : ℝ, (⟨884279719003556, 1768559438007112⟩ : Iv).Mem u → (⟨1407374883553280, 2814749767106560⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true (-1) (u + L)‖ ^ 2 :=
  cover2D_joinY ooo_nd_19 ooo_nd_21
private lemma ooo_nd_23 : ∀ u L : ℝ, (⟨0, 1768559438007112⟩ : Iv).Mem u → (⟨1407374883553280, 2814749767106560⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true (-1) (u + L)‖ ^ 2 :=
  cover2D_joinX ooo_nd_17 ooo_nd_22
private lemma ooo_nd_24 : ∀ u L : ℝ, (⟨0, 1768559438007112⟩ : Iv).Mem u → (⟨0, 2814749767106560⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true (-1) (u + L)‖ ^ 2 :=
  cover2D_joinY ooo_nd_13 ooo_nd_23
lemma cert_opp_oo : ∀ u L : ℝ, (⟨0, 1768559438007112⟩ : Iv).Mem u → (⟨0, 2814749767106560⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true (-1) (u + L)‖ ^ 2 := ooo_nd_24
lemma cert_opp_oi : ∀ u L : ℝ, (⟨0, 1768559438007112⟩ : Iv).Mem u → (⟨0, 2533274790395904⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos false (-1) (u + L)‖ ^ 2 := ooi_sub_0
lemma cert_opp_ii : ∀ u L : ℝ, (⟨0, 1768559438007112⟩ : Iv).Mem u → (⟨0, 1970324836974592⟩ : Iv).Mem L → 4 < ‖strandPos false 1 u - strandPos false (-1) (u + L)‖ ^ 2 := oii_sub_0

end TightKnotC22b
