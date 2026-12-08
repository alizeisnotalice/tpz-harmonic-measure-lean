module
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology

namespace Codimension

/-- Differentiate the entropy integral on a finite measure space when the
positive heat profile and its time derivative are uniformly bounded on a
neighborhood. This pins down the required domination independently of the
subsequent spatial integration by parts. -/
theorem entropy_integral_hasDerivAt_of_positive_bounds {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (F DF : ℝ → X → ℝ)
    {t lo hi B : ℝ} (hlo : 0 < lo) (hlohi : lo ≤ hi) {S : Set ℝ} (hS : S ∈ 𝓝 t)
    (hF : ∀ s ∈ S, Measurable (F s)) (hDF : Measurable (DF t))
    (hbounds : ∀ s ∈ S, ∀ x, F s x ∈ Icc lo hi ∧ ‖DF s x‖ ≤ B)
    (hderiv : ∀ s ∈ S, ∀ x, HasDerivAt (fun u => F u x) (DF s x) s) :
    HasDerivAt (fun s => ∫ x, F s x * Real.log (F s x) ∂ν)
      (∫ x, DF t x * (Real.log (F t x)+1) ∂ν) t := by
  have ht := mem_of_mem_nhds hS
  have hlhp : 0 < hi := hlo.trans_le hlohi
  let C := max |Real.log lo| |Real.log hi|
  have hlog (s : ℝ) (hs : s ∈ S) (x : X) : ‖Real.log (F s x)‖ ≤ C := by
    obtain ⟨⟨h₀,h₁⟩,_⟩ := hbounds s hs x
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨(neg_le.mpr ((neg_le_abs _).trans (le_max_left _ _))).trans
      (Real.log_le_log hlo h₀),
      (Real.log_le_log (hlo.trans_le h₀) h₁).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hpos (s : ℝ) (hs : s ∈ S) (x : X) : 0 < F s x := hlo.trans_le (hbounds s hs x).1.1
  have hm (s : ℝ) (hs : s ∈ S) : Measurable (fun x => F s x * Real.log (F s x)) :=
    (hF s hs).mul (Real.measurable_log.comp (hF s hs))
  have hi' : Integrable (fun x => F t x * Real.log (F t x)) ν := by
    refine (integrable_const (hi*C)).mono' (hm t ht).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      rw [norm_mul,Real.norm_of_nonneg (hpos t ht x).le]
      exact mul_le_mul (hbounds t ht x).1.2 (hlog t ht x) (norm_nonneg _) hlhp.le
  have hmeas : AEStronglyMeasurable (fun x => DF t x * (Real.log (F t x)+1)) ν :=
    (hDF.mul ((Real.measurable_log.comp (hF t ht)).add_const 1)).aestronglyMeasurable
  have hdom : ∀ᵐ x ∂ν, ∀ s ∈ S, ‖DF s x * (Real.log (F s x)+1)‖ ≤ B*(C+1) := by
    refine ae_of_all _ fun x s hs => ?_
    rw [norm_mul]
    exact mul_le_mul (hbounds s hs x).2
      ((norm_add_le _ _).trans (by simpa using add_le_add_right (hlog s hs x) (1:ℝ)))
      (norm_nonneg _) ((norm_nonneg _).trans (hbounds s hs x).2)
  have hd : ∀ᵐ x ∂ν, ∀ s ∈ S, HasDerivAt (fun u => F u x * Real.log (F u x))
      (DF s x * (Real.log (F s x)+1)) s := by
    refine ae_of_all _ fun x s hs => ?_
    have h := hderiv s hs x
    convert h.mul (h.log (hpos s hs x).ne') using 1
    field_simp [(hpos s hs x).ne']
  have hSe : ∀ᶠ s in 𝓝 t, s ∈ S := hS
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hS
    (hSe.mono (fun s hs => (hm s hs).aestronglyMeasurable)) hi' hmeas hdom
    (integrable_const _) hd).2

end Codimension
