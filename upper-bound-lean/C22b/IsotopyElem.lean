module

public import C22b.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import C22b.IntervalArith


@[expose] public section

open Real

namespace TightKnotC22b


abbrev mkPt (x y z : ℝ) : R3 := WithLp.toLp 2 ![x, y, z]

lemma continuous_proj3 (i : Fin 3) : Continuous (fun p : R3 => p i) :=
  (EuclideanSpace.proj i).continuous

lemma continuous_toLp3 {α : Type*} [TopologicalSpace α] {f0 f1 f2 : α → ℝ}
    (h0 : Continuous f0) (h1 : Continuous f1) (h2 : Continuous f2) :
    Continuous (fun a => mkPt (f0 a) (f1 a) (f2 a)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp
    (continuous_pi fun i => by fin_cases i <;> simpa using ‹_›)

lemma ambientIsotopic_of_family (H G : ℝ → R3 → R3)
    (hHc : Continuous (Function.uncurry H))
    (hGc : ∀ s ∈ Set.Icc (0 : ℝ) 1, Continuous (G s))
    (h0 : ∀ p, H 0 p = p)
    (hL : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ p, G s (H s p) = p)
    (hR : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ p, H s (G s p) = p)
    (S : Set R3) : AmbientIsotopic S (H 1 '' S) :=
  ⟨H, hHc, h0, fun s hs => ⟨G s, hGc s hs, hL s hs, hR s hs⟩, rfl⟩


lemma ambientIsotopic_refl (S : Set R3) : AmbientIsotopic S S :=
  ⟨fun _ x => x, continuous_snd, fun _ => rfl,
   fun _ _ => ⟨id, continuous_id, fun _ => rfl, fun _ => rfl⟩, Set.image_id S⟩

lemma ambientIsotopic_of_eq {S₁ S₂ : Set R3} (h : S₁ = S₂) : AmbientIsotopic S₁ S₂ :=
  h ▸ ambientIsotopic_refl S₁

lemma ambientIsotopic_trans {S₁ S₂ S₃ : Set R3}
    (h12 : AmbientIsotopic S₁ S₂) (h23 : AmbientIsotopic S₂ S₃) :
    AmbientIsotopic S₁ S₃ := by
  obtain ⟨H₁, c₁, z₁, inv₁, img₁⟩ := h12
  obtain ⟨H₂, c₂, z₂, inv₂, img₂⟩ := h23
  let H : ℝ → R3 → R3 := fun s x => if s ≤ (1 : ℝ) / 2 then H₁ (2 * s) x else H₂ (2 * s - 1) (H₁ 1 x)
  have h1_end : Continuous (H₁ 1) := c₁.comp (continuous_const.prodMk continuous_id)
  have hHc : Continuous (Function.uncurry H) := Continuous.if_le
    (c₁.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))
    (c₂.comp (((continuous_const.mul continuous_fst).sub continuous_const).prodMk (h1_end.comp continuous_snd)))
    continuous_fst continuous_const (fun p hp => by rw [hp]; norm_num; exact (z₂ _).symm)
  refine ⟨H, hHc, fun x => by simp [H, z₁], fun s hs => ?_, ?_⟩
  · by_cases hle : s ≤ (1 : ℝ) / 2
    · obtain ⟨G₁, cG₁, l₁, r₁⟩ := inv₁ (2 * s) ⟨by linarith [hs.1], by linarith⟩
      exact ⟨G₁, cG₁, fun x => by simp only [H, hle, ↓reduceIte]; exact l₁ x,
        fun x => by simp only [H, hle, ↓reduceIte]; exact r₁ x⟩
    · obtain ⟨G₁, cG₁, l₁, r₁⟩ := inv₁ 1 ⟨by norm_num, le_rfl⟩
      obtain ⟨G₂, cG₂, l₂, r₂⟩ := inv₂ (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
      exact ⟨G₁ ∘ G₂, cG₁.comp cG₂,
        fun x => by simp only [Function.comp, H, hle, ↓reduceIte, l₂, l₁],
        fun x => by simp only [Function.comp, H, hle, ↓reduceIte, r₁, r₂]⟩
  · have hEq : H 1 = H₂ 1 ∘ H₁ 1 := funext fun x => by simp [H]; norm_num
    rw [hEq, Set.image_comp, img₁, img₂]


private lemma cont_snd_proj (i : Fin 3) : Continuous (fun q : ℝ × R3 => q.2 i) :=
  (continuous_proj3 i).comp continuous_snd

lemma ambientIsotopic_shearX {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (S : Set R3) :
    AmbientIsotopic S ((fun p : R3 => mkPt (p 0 + f (p 1) (p 2)) (p 1) (p 2)) '' S) := by
  have h := ambientIsotopic_of_family
    (fun s p => mkPt (p 0 + s * f (p 1) (p 2)) (p 1) (p 2))
    (fun s p => mkPt (p 0 - s * f (p 1) (p 2)) (p 1) (p 2))
    (continuous_toLp3 ((cont_snd_proj 0).add (continuous_fst.mul (hf.comp ((cont_snd_proj 1).prodMk (cont_snd_proj 2)))))
      (cont_snd_proj 1) (cont_snd_proj 2))
    (fun s _ => continuous_toLp3 ((continuous_proj3 0).sub (continuous_const.mul (hf.comp ((continuous_proj3 1).prodMk (continuous_proj3 2)))))
      (continuous_proj3 1) (continuous_proj3 2))
    (fun p => by ext i; fin_cases i <;> simp)
    (fun s _ p => by ext i; fin_cases i <;> simp)
    (fun s _ p => by ext i; fin_cases i <;> simp) S
  simpa using h

lemma ambientIsotopic_shearY {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (S : Set R3) :
    AmbientIsotopic S ((fun p : R3 => mkPt (p 0) (p 1 + f (p 0) (p 2)) (p 2)) '' S) := by
  have h := ambientIsotopic_of_family
    (fun s p => mkPt (p 0) (p 1 + s * f (p 0) (p 2)) (p 2))
    (fun s p => mkPt (p 0) (p 1 - s * f (p 0) (p 2)) (p 2))
    (continuous_toLp3 (cont_snd_proj 0)
      ((cont_snd_proj 1).add (continuous_fst.mul (hf.comp ((cont_snd_proj 0).prodMk (cont_snd_proj 2)))))
      (cont_snd_proj 2))
    (fun s _ => continuous_toLp3 (continuous_proj3 0)
      ((continuous_proj3 1).sub (continuous_const.mul (hf.comp ((continuous_proj3 0).prodMk (continuous_proj3 2)))))
      (continuous_proj3 2))
    (fun p => by ext i; fin_cases i <;> simp)
    (fun s _ p => by ext i; fin_cases i <;> simp)
    (fun s _ p => by ext i; fin_cases i <;> simp) S
  simpa using h

lemma ambientIsotopic_shearZ {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (S : Set R3) :
    AmbientIsotopic S ((fun p : R3 => mkPt (p 0) (p 1) (p 2 + f (p 0) (p 1))) '' S) := by
  have h := ambientIsotopic_of_family
    (fun s p => mkPt (p 0) (p 1) (p 2 + s * f (p 0) (p 1)))
    (fun s p => mkPt (p 0) (p 1) (p 2 - s * f (p 0) (p 1)))
    (continuous_toLp3 (cont_snd_proj 0) (cont_snd_proj 1)
      ((cont_snd_proj 2).add (continuous_fst.mul (hf.comp ((cont_snd_proj 0).prodMk (cont_snd_proj 1))))))
    (fun s _ => continuous_toLp3 (continuous_proj3 0) (continuous_proj3 1)
      ((continuous_proj3 2).sub (continuous_const.mul (hf.comp ((continuous_proj3 0).prodMk (continuous_proj3 1))))))
    (fun p => by ext i; fin_cases i <;> simp)
    (fun s _ p => by ext i; fin_cases i <;> simp)
    (fun s _ p => by ext i; fin_cases i <;> simp) S
  simpa using h

lemma ambientIsotopic_rotZ {θ : ℝ → ℝ} (hθ : Continuous θ) (S : Set R3) :
    AmbientIsotopic S
      ((fun p : R3 => mkPt (Real.cos (θ (p 2)) * p 0 - Real.sin (θ (p 2)) * p 1)
        (Real.sin (θ (p 2)) * p 0 + Real.cos (θ (p 2)) * p 1) (p 2)) '' S) := by
  have hang : Continuous (fun q : ℝ × R3 => q.1 * θ (q.2 2)) :=
    continuous_fst.mul (hθ.comp (cont_snd_proj 2))
  have h := ambientIsotopic_of_family
    (fun s p => mkPt (Real.cos (s * θ (p 2)) * p 0 - Real.sin (s * θ (p 2)) * p 1)
      (Real.sin (s * θ (p 2)) * p 0 + Real.cos (s * θ (p 2)) * p 1) (p 2))
    (fun s p => mkPt (Real.cos (s * θ (p 2)) * p 0 + Real.sin (s * θ (p 2)) * p 1)
      (-Real.sin (s * θ (p 2)) * p 0 + Real.cos (s * θ (p 2)) * p 1) (p 2))
    (continuous_toLp3
      (((Real.continuous_cos.comp hang).mul (cont_snd_proj 0)).sub ((Real.continuous_sin.comp hang).mul (cont_snd_proj 1)))
      (((Real.continuous_sin.comp hang).mul (cont_snd_proj 0)).add ((Real.continuous_cos.comp hang).mul (cont_snd_proj 1)))
      (cont_snd_proj 2))
    (fun s _ =>
      have ha : Continuous (fun p : R3 => s * θ (p 2)) := continuous_const.mul (hθ.comp (continuous_proj3 2))
      continuous_toLp3
        (((Real.continuous_cos.comp ha).mul (continuous_proj3 0)).add ((Real.continuous_sin.comp ha).mul (continuous_proj3 1)))
        ((((Real.continuous_sin.comp ha).neg).mul (continuous_proj3 0)).add ((Real.continuous_cos.comp ha).mul (continuous_proj3 1)))
        (continuous_proj3 2))
    (fun p => by ext i; fin_cases i <;> simp)
    (fun s _ p => by
      ext i; fin_cases i
      · simp; linear_combination p 0 * Real.cos_sq_add_sin_sq (s * θ (p 2))
      · simp; linear_combination p 1 * Real.cos_sq_add_sin_sq (s * θ (p 2))
      · simp)
    (fun s _ p => by
      ext i; fin_cases i
      · simp; linear_combination p 0 * Real.cos_sq_add_sin_sq (s * θ (p 2))
      · simp; linear_combination p 1 * Real.cos_sq_add_sin_sq (s * θ (p 2))
      · simp) S
  simpa using h

lemma ambientIsotopic_rotX_neg_pi_half (S : Set R3) :
    AmbientIsotopic S ((fun p : R3 => mkPt (p 0) (p 2) (-p 1)) '' S) := by
  have ha : Continuous (fun q : ℝ × R3 => q.1 * (-(Real.pi / 2))) := continuous_fst.mul continuous_const
  have h := ambientIsotopic_of_family
    (fun s p => mkPt (p 0)
      (Real.cos (s * (-(Real.pi / 2))) * p 1 - Real.sin (s * (-(Real.pi / 2))) * p 2)
      (Real.sin (s * (-(Real.pi / 2))) * p 1 + Real.cos (s * (-(Real.pi / 2))) * p 2))
    (fun s p => mkPt (p 0)
      (Real.cos (s * (-(Real.pi / 2))) * p 1 + Real.sin (s * (-(Real.pi / 2))) * p 2)
      (-Real.sin (s * (-(Real.pi / 2))) * p 1 + Real.cos (s * (-(Real.pi / 2))) * p 2))
    (continuous_toLp3 (cont_snd_proj 0)
      (((Real.continuous_cos.comp ha).mul (cont_snd_proj 1)).sub ((Real.continuous_sin.comp ha).mul (cont_snd_proj 2)))
      (((Real.continuous_sin.comp ha).mul (cont_snd_proj 1)).add ((Real.continuous_cos.comp ha).mul (cont_snd_proj 2))))
    (fun _ _ => continuous_toLp3 (continuous_proj3 0)
      ((continuous_const.mul (continuous_proj3 1)).add (continuous_const.mul (continuous_proj3 2)))
      ((continuous_const.mul (continuous_proj3 1)).add (continuous_const.mul (continuous_proj3 2))))
    (fun p => by ext i; fin_cases i <;> simp)
    (fun s _ p => by
      ext i; fin_cases i
      · simp
      · simp; linear_combination p 1 * Real.cos_sq_add_sin_sq (s * (Real.pi / 2))
      · simp; linear_combination p 2 * Real.cos_sq_add_sin_sq (s * (Real.pi / 2)))
    (fun s _ p => by
      ext i; fin_cases i
      · simp
      · simp; linear_combination p 1 * Real.cos_sq_add_sin_sq (s * (Real.pi / 2))
      · simp; linear_combination p 2 * Real.cos_sq_add_sin_sq (s * (Real.pi / 2))) S
  simpa [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two] using h


lemma continuous_param_inv {α : Type*} [TopologicalSpace α]
    {f : α → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (hmono : ∀ a, StrictMono (f a)) (hsurj : ∀ a, Function.Surjective (f a)) :
    ∃ g : α → ℝ → ℝ,
      Continuous (Function.uncurry g) ∧ (∀ a x, g a (f a x) = x) ∧ (∀ a y, f a (g a y) = y) := by
  choose g hR using fun a y => hsurj a y
  have hL : ∀ a x, g a (f a x) = x := fun a x => (hmono a).injective (hR a (f a x))
  refine ⟨g, continuous_iff_continuousAt.mpr fun ⟨a₀, y₀⟩ => ?_, hL, hR⟩
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  set x₀ := g a₀ y₀
  have hlt₁ : f a₀ (x₀ - ε / 2) < y₀ := hR a₀ y₀ ▸ hmono a₀ (by linarith)
  have hlt₂ : y₀ < f a₀ (x₀ + ε / 2) := hR a₀ y₀ ▸ hmono a₀ (by linarith)
  set m₁ := (f a₀ (x₀ - ε / 2) + y₀) / 2 with hm₁
  set m₂ := (y₀ + f a₀ (x₀ + ε / 2)) / 2 with hm₂
  have hU₁ : {a : α | f a (x₀ - ε / 2) < m₁} ∈ nhds a₀ :=
    (isOpen_lt (hf.comp (continuous_id.prodMk continuous_const)) continuous_const).mem_nhds
      (show f a₀ (x₀ - ε / 2) < m₁ by linarith [hm₁])
  have hU₂ : {a : α | m₂ < f a (x₀ + ε / 2)} ∈ nhds a₀ :=
    (isOpen_lt continuous_const (hf.comp (continuous_id.prodMk continuous_const))).mem_nhds
      (show m₂ < f a₀ (x₀ + ε / 2) by linarith [hm₂])
  have hMem : ({a : α | f a (x₀ - ε / 2) < m₁} ∩ {a : α | m₂ < f a (x₀ + ε / 2)}) ×ˢ Set.Ioo m₁ m₂ ∈ nhds (a₀, y₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Filter.inter_mem hU₁ hU₂)
      (isOpen_Ioo.mem_nhds ⟨show m₁ < y₀ by linarith [hm₁], show y₀ < m₂ by linarith [hm₂]⟩)
  filter_upwards [hMem] with ⟨a, y⟩ ⟨⟨ha₁, ha₂⟩, ⟨hy₁, hy₂⟩⟩
  change f a (x₀ - ε / 2) < m₁ at ha₁; change m₂ < f a (x₀ + ε / 2) at ha₂
  have hx₁ : x₀ - ε / 2 < g a y := (hmono a).lt_iff_lt.mp (by rw [hR]; exact lt_trans ha₁ hy₁)
  have hx₂ : g a y < x₀ + ε / 2 := (hmono a).lt_iff_lt.mp (by rw [hR]; exact lt_trans hy₂ ha₂)
  dsimp only [Function.uncurry]; rw [Real.dist_eq, abs_lt]; constructor <;> linarith

lemma ambientIsotopic_monotoneZ {ψ : ℝ → ℝ} (hψc : Continuous ψ)
    (hψm : StrictMono ψ) (hψs : Function.Surjective ψ) (S : Set R3) :
    AmbientIsotopic S ((fun p : R3 => mkPt (p 0) (p 1) (ψ (p 2))) '' S) := by
  let H : ℝ → R3 → R3 := fun s p => mkPt (p 0) (p 1) ((1 - s) * p 2 + s * ψ (p 2))
  refine ⟨H, continuous_toLp3 (cont_snd_proj 0) (cont_snd_proj 1)
    (((continuous_const.sub continuous_fst).mul (cont_snd_proj 2)).add
      (continuous_fst.mul (hψc.comp (cont_snd_proj 2)))),
    fun p => by ext i; fin_cases i <;> simp [H], fun s hs => ?_, by congr 1; ext p i; fin_cases i <;> simp [H]⟩
  let f : Unit → ℝ → ℝ := fun _ z => (1 - s) * z + s * ψ z
  have hfc : Continuous (Function.uncurry f) :=
    (continuous_const.mul continuous_snd).add (continuous_const.mul (hψc.comp continuous_snd))
  have hfm : ∀ u, StrictMono (f u) := fun _ z₁ z₂ hlt => by
    have hψlt := hψm hlt
    rcases eq_or_lt_of_le hs.1 with rfl | hpos
    · simpa [f] using hlt
    · dsimp only [f]; nlinarith [hs.2]
  have hfs : ∀ u, Function.Surjective (f u) := fun _ y => by
    rcases eq_or_lt_of_le hs.1 with rfl | hpos
    · exact ⟨y, by simp [f]⟩
    · obtain ⟨za, hza⟩ := hψs (min y 0); obtain ⟨zb, hzb⟩ := hψs (max y 0)
      have ha : f () (min za (min y 0)) ≤ y := by
        have h1 : ψ (min za (min y 0)) ≤ y := (hψm.monotone (min_le_left _ _)).trans (hza ▸ min_le_left _ _)
        have h2 : min za (min y 0) ≤ y := (min_le_right _ _).trans (min_le_left _ _)
        dsimp only [f]; nlinarith [hs.1, hs.2]
      have hb : y ≤ f () (max zb (max y 0)) := by
        have h1 : y ≤ ψ (max zb (max y 0)) := (hzb ▸ le_max_left _ _).trans (hψm.monotone (le_max_left _ _))
        have h2 : y ≤ max zb (max y 0) := (le_max_left _ _).trans (le_max_right _ _)
        dsimp only [f]; nlinarith [hs.1, hs.2]
      have hab : min za (min y 0) ≤ max zb (max y 0) := le_of_not_gt fun hgt => by have := hfm () hgt; linarith
      obtain ⟨z, _, hz⟩ := intermediate_value_Icc hab (hfc.comp ((continuous_const (y := ())).prodMk continuous_id)).continuousOn ⟨ha, hb⟩
      exact ⟨z, hz⟩
  obtain ⟨g, hgc, hgl, hgr⟩ := continuous_param_inv hfc hfm hfs
  exact ⟨fun p => mkPt (p 0) (p 1) (g () (p 2)),
    continuous_toLp3 (continuous_proj3 0) (continuous_proj3 1) (hgc.comp (continuous_const.prodMk (continuous_proj3 2))),
    fun p => by ext i; fin_cases i <;> simp [H]; exact hgl () (p 2),
    fun p => by ext i; fin_cases i <;> simp [H]; exact hgr () (p 2)⟩

end TightKnotC22b
