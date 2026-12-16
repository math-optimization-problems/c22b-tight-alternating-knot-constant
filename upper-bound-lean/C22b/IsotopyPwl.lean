module

public import C22b.IsotopyPwlCore
import C22b.HarmTableCoreA


@[expose] public section

open Real

namespace TightKnotC22b

lemma ambientIsotopic_scaleY {c : ℝ} (hc : 0 < c) (S : Set R3) :
    AmbientIsotopic S ((fun p : R3 => mkPt (p 0) (c * p 1) (p 2)) '' S) := by
  have hpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < (1 - s) + s * c := fun s hs => by
    rcases eq_or_lt_of_le hs.1 with rfl | hsp
    · norm_num
    · nlinarith [hs.2]
  have h := ambientIsotopic_of_family
    (fun s p => mkPt (p 0) (((1 - s) + s * c) * p 1) (p 2))
    (fun s p => mkPt (p 0) (p 1 / ((1 - s) + s * c)) (p 2))
    (continuous_toLp3 ((continuous_proj3 0).comp continuous_snd)
      (((continuous_const.sub continuous_fst).add (continuous_fst.mul continuous_const)).mul ((continuous_proj3 1).comp continuous_snd))
      ((continuous_proj3 2).comp continuous_snd))
    (fun s _ => continuous_toLp3 (continuous_proj3 0) ((continuous_proj3 1).div_const _) (continuous_proj3 2))
    (fun p => by ext i; fin_cases i <;> simp)
    (fun s hs p => by ext i; fin_cases i <;> simp [mul_div_cancel_left₀ _ (hpos s hs).ne'])
    (fun s hs p => by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ (hpos s hs).ne']) S
  simpa using h

lemma ambientIsotopic_monotoneX {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφm : StrictMono φ) (hφs : Function.Surjective φ) (S : Set R3) :
    AmbientIsotopic S ((fun p : R3 => mkPt (φ (p 0)) (p 1) (p 2)) '' S) := by
  let H : ℝ → R3 → R3 := fun s p => mkPt ((1 - s) * p 0 + s * φ (p 0)) (p 1) (p 2)
  refine ⟨H, continuous_toLp3
    (((continuous_const.sub continuous_fst).mul ((continuous_proj3 0).comp continuous_snd)).add
      (continuous_fst.mul (hφc.comp ((continuous_proj3 0).comp continuous_snd))))
    ((continuous_proj3 1).comp continuous_snd) ((continuous_proj3 2).comp continuous_snd),
    fun p => by ext i; fin_cases i <;> simp [H], fun s hs => ?_, by congr 1; ext p i; fin_cases i <;> simp [H]⟩
  let f : Unit → ℝ → ℝ := fun _ x => (1 - s) * x + s * φ x
  have hfc : Continuous (Function.uncurry f) :=
    (continuous_const.mul continuous_snd).add (continuous_const.mul (hφc.comp continuous_snd))
  have hfm : ∀ u, StrictMono (f u) := fun _ a b hab => by
    rcases eq_or_lt_of_le hs.1 with rfl | hsp
    · simpa [f] using hab
    · have := hφm hab; dsimp only [f]; nlinarith [hs.2]
  have hfs : ∀ u, Function.Surjective (f u) := fun _ y => by
    rcases eq_or_lt_of_le hs.1 with rfl | hsp
    · exact ⟨y, by simp [f]⟩
    · obtain ⟨za, hza⟩ := hφs (min y 0); obtain ⟨zb, hzb⟩ := hφs (max y 0)
      have ha : f () (min za (min y 0)) ≤ y := by
        have h1 : φ (min za (min y 0)) ≤ y := (hφm.monotone (min_le_left _ _)).trans (hza ▸ min_le_left _ _)
        have h2 : min za (min y 0) ≤ y := (min_le_right _ _).trans (min_le_left _ _)
        dsimp only [f]; nlinarith [hs.1, hs.2]
      have hb : y ≤ f () (max zb (max y 0)) := by
        have h1 : y ≤ φ (max zb (max y 0)) := (hzb ▸ le_max_left _ _).trans (hφm.monotone (le_max_left _ _))
        have h2 : y ≤ max zb (max y 0) := (le_max_left _ _).trans (le_max_right _ _)
        dsimp only [f]; nlinarith [hs.1, hs.2]
      have hab : min za (min y 0) ≤ max zb (max y 0) := le_of_not_gt fun hgt => by have := hfm () hgt; linarith
      obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab (hfc.comp ((continuous_const (y := ())).prodMk continuous_id)).continuousOn ⟨ha, hb⟩
      exact ⟨x, hx⟩
  obtain ⟨g, hgc, hgl, hgr⟩ := continuous_param_inv hfc hfm hfs
  exact ⟨fun p => mkPt (g () (p 0)) (p 1) (p 2),
    continuous_toLp3 (hgc.comp (continuous_const.prodMk (continuous_proj3 0))) (continuous_proj3 1) (continuous_proj3 2),
    fun p => by ext i; fin_cases i <;> simp [H]; exact hgl () (p 0),
    fun p => by ext i; fin_cases i <;> simp [H]; exact hgr () (p 0)⟩

private lemma rot2_norm_sq (a dx dy : ℝ) :
    (Real.cos a * dx - Real.sin a * dy) ^ 2 + (Real.sin a * dx + Real.cos a * dy) ^ 2 = dx ^ 2 + dy ^ 2 := by
  linear_combination (dx ^ 2 + dy ^ 2) * Real.cos_sq_add_sin_sq a

private noncomputable def rotAround (cx : ℝ) (θ : ℝ → ℝ → ℝ) (s sgn : ℝ) (p : R3) : R3 :=
  let dx := p 0 - cx; let dy := p 1; let ang := sgn * (s * θ (Real.sqrt (dx ^ 2 + dy ^ 2)) (p 2))
  mkPt (cx + Real.cos ang * dx - Real.sin ang * dy) (Real.sin ang * dx + Real.cos ang * dy) (p 2)

lemma ambientIsotopic_rotZ_around {cx : ℝ} {θ : ℝ → ℝ → ℝ}
    (hθ : Continuous (Function.uncurry θ)) (S : Set R3) :
    AmbientIsotopic S ((fun p : R3 =>
      let dx := p 0 - cx; let dy := p 1; let r := Real.sqrt (dx ^ 2 + dy ^ 2); let ang := θ r (p 2)
      mkPt (cx + Real.cos ang * dx - Real.sin ang * dy) (Real.sin ang * dx + Real.cos ang * dy) (p 2)) '' S) := by
  have hcont : ∀ (sgn : ℝ), Continuous (fun q : ℝ × R3 => rotAround cx θ q.1 sgn q.2) := fun sgn => by
    have hdx : Continuous (fun q : ℝ × R3 => q.2 0 - cx) := ((continuous_proj3 0).comp continuous_snd).sub continuous_const
    have hdy : Continuous (fun q : ℝ × R3 => q.2 1) := (continuous_proj3 1).comp continuous_snd
    have hang : Continuous (fun q : ℝ × R3 => sgn * (q.1 * θ (Real.sqrt ((q.2 0 - cx) ^ 2 + q.2 1 ^ 2)) (q.2 2))) :=
      continuous_const.mul (continuous_fst.mul (hθ.comp ((((hdx.pow 2).add (hdy.pow 2)).sqrt).prodMk ((continuous_proj3 2).comp continuous_snd))))
    exact continuous_toLp3 ((continuous_const.add ((Real.continuous_cos.comp hang).mul hdx)).sub ((Real.continuous_sin.comp hang).mul hdy))
      (((Real.continuous_sin.comp hang).mul hdx).add ((Real.continuous_cos.comp hang).mul hdy))
      ((continuous_proj3 2).comp continuous_snd)
  have hcomp : ∀ (s sgn : ℝ) (p : R3), rotAround cx θ s (-sgn) (rotAround cx θ s sgn p) = p := fun s sgn p => by
    set r0 := Real.sqrt ((p 0 - cx) ^ 2 + p 1 ^ 2)
    set a0 := sgn * (s * θ r0 (p 2))
    have h0 : (rotAround cx θ s sgn p) 0 - cx = Real.cos a0 * (p 0 - cx) - Real.sin a0 * p 1 := by
      simp [rotAround, r0, a0]; ring
    have h1 : (rotAround cx θ s sgn p) 1 = Real.sin a0 * (p 0 - cx) + Real.cos a0 * p 1 := by
      simp [rotAround, r0, a0]
    have h2 : (rotAround cx θ s sgn p) 2 = p 2 := by simp [rotAround]
    have hr : Real.sqrt (((rotAround cx θ s sgn p) 0 - cx) ^ 2 + (rotAround cx θ s sgn p) 1 ^ 2) = r0 := by
      rw [h0, h1, rot2_norm_sq]
    have hang : -sgn * (s * θ (Real.sqrt (((rotAround cx θ s sgn p) 0 - cx) ^ 2 + (rotAround cx θ s sgn p) 1 ^ 2))
        ((rotAround cx θ s sgn p) 2)) = -a0 := by
      rw [hr, h2]; dsimp only [a0]; ring
    ext i; fin_cases i
    · change cx + Real.cos _ * ((rotAround cx θ s sgn p) 0 - cx) - Real.sin _ * (rotAround cx θ s sgn p) 1 = p 0
      rw [hang, Real.cos_neg, Real.sin_neg, h0, h1]; linear_combination (p 0 - cx) * Real.cos_sq_add_sin_sq a0
    · change Real.sin _ * ((rotAround cx θ s sgn p) 0 - cx) + Real.cos _ * (rotAround cx θ s sgn p) 1 = p 1
      rw [hang, Real.cos_neg, Real.sin_neg, h0, h1]; linear_combination p 1 * Real.cos_sq_add_sin_sq a0
    · exact h2
  have h0 : ∀ p : R3, rotAround cx θ 0 1 p = p := fun p => by
    ext i; fin_cases i
    · change cx + Real.cos _ * (p 0 - cx) - Real.sin _ * p 1 = p 0
      simp only [zero_mul, mul_zero, Real.cos_zero, Real.sin_zero]; ring
    · change Real.sin _ * (p 0 - cx) + Real.cos _ * p 1 = p 1
      simp only [zero_mul, mul_zero, Real.cos_zero, Real.sin_zero]; ring
    · rfl
  have hG : ∀ s : ℝ, Continuous (fun p : R3 => rotAround cx θ s (-1) p) := fun s => by
    have hp : Continuous (fun p : R3 => (s, p)) := continuous_const.prodMk continuous_id
    simpa [Function.comp_def] using (hcont (-1)).comp hp
  have h := ambientIsotopic_of_family (fun s p => rotAround cx θ s 1 p) (fun s p => rotAround cx θ s (-1) p)
    (hcont 1) (fun s _ => hG s)
    h0 (fun s _ p => hcomp s 1 p)
    (fun s _ p => by have h1 := hcomp s (-1) p; rw [neg_neg] at h1; exact h1) S
  have hEq : (fun p : R3 => rotAround cx θ 1 1 p) = fun p : R3 =>
      let dx := p 0 - cx; let dy := p 1; let r := Real.sqrt (dx ^ 2 + dy ^ 2); let ang := θ r (p 2)
      mkPt (cx + Real.cos ang * dx - Real.sin ang * dy) (Real.sin ang * dx + Real.cos ang * dy) (p 2) := by
    ext p i; fin_cases i <;> (unfold rotAround; simp only [one_mul])
  rw [hEq] at h
  exact h

end TightKnotC22b
