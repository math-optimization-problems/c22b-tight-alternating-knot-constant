module

public import C22b.SuperhelixDistMainB1
public import C22b.SuperhelixDistMainB2
public import C22b.SuperhelixDistMainB3
import C22b.SuperhelixDistOI1B

@[expose] public section

namespace TightKnotC22b

private lemma booB_nd_0 : ∀ u L : ℝ, (⟨0, 27633741218861⟩ : Iv).Mem u → (⟨1725593339840953, 1763150458022526⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_sub_2 booB_sub_3
private lemma booB_nd_1 : ∀ u L : ℝ, (⟨0, 55267482437722⟩ : Iv).Mem u → (⟨1725593339840953, 1763150458022526⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booB_nd_0 booB_sub_4
private lemma booB_nd_2 : ∀ u L : ℝ, (⟨0, 55267482437722⟩ : Iv).Mem u → (⟨1688036221659381, 1763150458022526⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_sub_1 booB_nd_1
private lemma booB_nd_3 : ∀ u L : ℝ, (⟨0, 110534964875444⟩ : Iv).Mem u → (⟨1688036221659381, 1763150458022526⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booB_nd_2 booB_sub_5
private lemma booB_nd_4 : ∀ u L : ℝ, (⟨0, 110534964875444⟩ : Iv).Mem u → (⟨1612921985296236, 1763150458022526⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_sub_0 booB_nd_3
private lemma booB_nd_5 : ∀ u L : ℝ, (⟨110534964875444, 221069929750889⟩ : Iv).Mem u → (⟨1612921985296236, 1763150458022526⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_sub_6 booB_sub_7
private lemma booB_nd_6 : ∀ u L : ℝ, (⟨0, 221069929750889⟩ : Iv).Mem u → (⟨1612921985296236, 1763150458022526⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booB_nd_4 booB_nd_5
private lemma booB_nd_7 : ∀ u L : ℝ, (⟨0, 110534964875444⟩ : Iv).Mem u → (⟨1763150458022526, 1913378930748817⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_sub_8 booB_sub_9
private lemma booB_nd_8 : ∀ u L : ℝ, (⟨0, 221069929750889⟩ : Iv).Mem u → (⟨1763150458022526, 1913378930748817⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booB_nd_7 booB_sub_10
private lemma booB_nd_9 : ∀ u L : ℝ, (⟨0, 221069929750889⟩ : Iv).Mem u → (⟨1612921985296236, 1913378930748817⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_nd_6 booB_nd_8
private lemma booB_nd_10 : ∀ u L : ℝ, (⟨221069929750889, 442139859501778⟩ : Iv).Mem u → (⟨1612921985296236, 1763150458022526⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booB_sub_11 booB_sub_12
private lemma booB_nd_11 : ∀ u L : ℝ, (⟨221069929750889, 442139859501778⟩ : Iv).Mem u → (⟨1763150458022526, 1913378930748817⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booB_sub_13 booB_sub_14
private lemma booB_nd_12 : ∀ u L : ℝ, (⟨221069929750889, 442139859501778⟩ : Iv).Mem u → (⟨1612921985296236, 1913378930748817⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_nd_10 booB_nd_11
private lemma booB_nd_13 : ∀ u L : ℝ, (⟨0, 442139859501778⟩ : Iv).Mem u → (⟨1612921985296236, 1913378930748817⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booB_nd_9 booB_nd_12
private lemma booB_nd_14 : ∀ u L : ℝ, (⟨0, 442139859501778⟩ : Iv).Mem u → (⟨1913378930748817, 2213835876201398⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booB_sub_15 booB_sub_16
private lemma booB_nd_15 : ∀ u L : ℝ, (⟨0, 442139859501778⟩ : Iv).Mem u → (⟨1612921985296236, 2213835876201398⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_nd_13 booB_nd_14
private lemma booB_nd_16 : ∀ u L : ℝ, (⟨442139859501778, 663209789252667⟩ : Iv).Mem u → (⟨1612921985296236, 1913378930748817⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_sub_17 booB_sub_18
private lemma booB_nd_17 : ∀ u L : ℝ, (⟨663209789252667, 884279719003556⟩ : Iv).Mem u → (⟨1612921985296236, 1913378930748817⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_sub_19 booB_sub_20
private lemma booB_nd_18 : ∀ u L : ℝ, (⟨442139859501778, 884279719003556⟩ : Iv).Mem u → (⟨1612921985296236, 1913378930748817⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booB_nd_16 booB_nd_17
private lemma booB_nd_19 : ∀ u L : ℝ, (⟨442139859501778, 884279719003556⟩ : Iv).Mem u → (⟨1913378930748817, 2213835876201398⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booB_sub_21 booB_sub_22
private lemma booB_nd_20 : ∀ u L : ℝ, (⟨442139859501778, 884279719003556⟩ : Iv).Mem u → (⟨1612921985296236, 2213835876201398⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_nd_18 booB_nd_19
private lemma booB_nd_21 : ∀ u L : ℝ, (⟨0, 884279719003556⟩ : Iv).Mem u → (⟨1612921985296236, 2213835876201398⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booB_nd_15 booB_nd_20
private lemma booB_nd_22 : ∀ u L : ℝ, (⟨0, 442139859501778⟩ : Iv).Mem u → (⟨2213835876201398, 2814749767106560⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_sub_23 booB_sub_24
private lemma booB_nd_23 : ∀ u L : ℝ, (⟨442139859501778, 884279719003556⟩ : Iv).Mem u → (⟨2213835876201398, 2814749767106560⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_sub_25 booB_sub_26
private lemma booB_nd_24 : ∀ u L : ℝ, (⟨0, 884279719003556⟩ : Iv).Mem u → (⟨2213835876201398, 2814749767106560⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booB_nd_22 booB_nd_23
private lemma booB_nd_25 : ∀ u L : ℝ, (⟨0, 884279719003556⟩ : Iv).Mem u → (⟨1612921985296236, 2814749767106560⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_nd_21 booB_nd_24
private lemma booB_nd_26 : ∀ u L : ℝ, (⟨884279719003556, 1105349648754445⟩ : Iv).Mem u → (⟨1612921985296236, 1913378930748817⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_sub_27 booB_sub_28
private lemma booB_nd_27 : ∀ u L : ℝ, (⟨1105349648754445, 1326419578505334⟩ : Iv).Mem u → (⟨1612921985296236, 1913378930748817⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_sub_29 booB_sub_30
private lemma booB_nd_28 : ∀ u L : ℝ, (⟨884279719003556, 1326419578505334⟩ : Iv).Mem u → (⟨1612921985296236, 1913378930748817⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booB_nd_26 booB_nd_27
private lemma booB_nd_29 : ∀ u L : ℝ, (⟨884279719003556, 1326419578505334⟩ : Iv).Mem u → (⟨1913378930748817, 2213835876201398⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booB_sub_31 booB_sub_32
private lemma booB_nd_30 : ∀ u L : ℝ, (⟨884279719003556, 1326419578505334⟩ : Iv).Mem u → (⟨1612921985296236, 2213835876201398⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_nd_28 booB_nd_29
private lemma booB_nd_31 : ∀ u L : ℝ, (⟨1326419578505334, 1547489508256223⟩ : Iv).Mem u → (⟨1612921985296236, 1763150458022526⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booB_sub_33 booB_sub_34
private lemma booB_nd_32 : ∀ u L : ℝ, (⟨1326419578505334, 1547489508256223⟩ : Iv).Mem u → (⟨1763150458022526, 1913378930748817⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booB_sub_35 booB_sub_36
private lemma booB_nd_33 : ∀ u L : ℝ, (⟨1326419578505334, 1547489508256223⟩ : Iv).Mem u → (⟨1612921985296236, 1913378930748817⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_nd_31 booB_nd_32
private lemma booB_nd_34 : ∀ u L : ℝ, (⟨1547489508256223, 1658024473131667⟩ : Iv).Mem u → (⟨1612921985296236, 1763150458022526⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_sub_37 booB_sub_38
private lemma booB_nd_35 : ∀ u L : ℝ, (⟨1713291955569389, 1768559438007112⟩ : Iv).Mem u → (⟨1725593339840953, 1763150458022526⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booB_sub_42 booB_sub_43
private lemma booB_nd_36 : ∀ u L : ℝ, (⟨1713291955569389, 1768559438007112⟩ : Iv).Mem u → (⟨1688036221659381, 1763150458022526⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_sub_41 booB_nd_35
private lemma booB_nd_37 : ∀ u L : ℝ, (⟨1658024473131667, 1768559438007112⟩ : Iv).Mem u → (⟨1688036221659381, 1763150458022526⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booB_sub_40 booB_nd_36
private lemma booB_nd_38 : ∀ u L : ℝ, (⟨1658024473131667, 1768559438007112⟩ : Iv).Mem u → (⟨1612921985296236, 1763150458022526⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_sub_39 booB_nd_37
private lemma booB_nd_39 : ∀ u L : ℝ, (⟨1547489508256223, 1768559438007112⟩ : Iv).Mem u → (⟨1612921985296236, 1763150458022526⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booB_nd_34 booB_nd_38
private lemma booB_nd_40 : ∀ u L : ℝ, (⟨1658024473131667, 1768559438007112⟩ : Iv).Mem u → (⟨1763150458022526, 1913378930748817⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_sub_45 booB_sub_46
private lemma booB_nd_41 : ∀ u L : ℝ, (⟨1547489508256223, 1768559438007112⟩ : Iv).Mem u → (⟨1763150458022526, 1913378930748817⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booB_sub_44 booB_nd_40
private lemma booB_nd_42 : ∀ u L : ℝ, (⟨1547489508256223, 1768559438007112⟩ : Iv).Mem u → (⟨1612921985296236, 1913378930748817⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_nd_39 booB_nd_41
private lemma booB_nd_43 : ∀ u L : ℝ, (⟨1326419578505334, 1768559438007112⟩ : Iv).Mem u → (⟨1612921985296236, 1913378930748817⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booB_nd_33 booB_nd_42
private lemma booB_nd_44 : ∀ u L : ℝ, (⟨1326419578505334, 1768559438007112⟩ : Iv).Mem u → (⟨1913378930748817, 2213835876201398⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booB_sub_47 booB_sub_48
private lemma booB_nd_45 : ∀ u L : ℝ, (⟨1326419578505334, 1768559438007112⟩ : Iv).Mem u → (⟨1612921985296236, 2213835876201398⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_nd_43 booB_nd_44
private lemma booB_nd_46 : ∀ u L : ℝ, (⟨884279719003556, 1768559438007112⟩ : Iv).Mem u → (⟨1612921985296236, 2213835876201398⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booB_nd_30 booB_nd_45
private lemma booB_nd_47 : ∀ u L : ℝ, (⟨884279719003556, 1326419578505334⟩ : Iv).Mem u → (⟨2213835876201398, 2814749767106560⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_sub_49 booB_sub_50
private lemma booB_nd_48 : ∀ u L : ℝ, (⟨1326419578505334, 1768559438007112⟩ : Iv).Mem u → (⟨2213835876201398, 2814749767106560⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_sub_51 booB_sub_52
private lemma booB_nd_49 : ∀ u L : ℝ, (⟨884279719003556, 1768559438007112⟩ : Iv).Mem u → (⟨2213835876201398, 2814749767106560⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booB_nd_47 booB_nd_48
private lemma booB_nd_50 : ∀ u L : ℝ, (⟨884279719003556, 1768559438007112⟩ : Iv).Mem u → (⟨1612921985296236, 2814749767106560⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinY booB_nd_46 booB_nd_49
private lemma booB_nd_51 : ∀ u L : ℝ, (⟨0, 1768559438007112⟩ : Iv).Mem u → (⟨1612921985296236, 2814749767106560⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 :=
  cover2D_joinX booB_nd_25 booB_nd_50
lemma boo_nd_73 : ∀ u L : ℝ, (⟨0, 1768559438007112⟩ : Iv).Mem u → (⟨1612921985296236, 2814749767106560⟩ : Iv).Mem L → 4 < ‖strandPos true 1 u - strandPos true 1 (u + L)‖ ^ 2 := booB_nd_51

end TightKnotC22b
