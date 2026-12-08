module

public import Codimension.NewtonHeatTail
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Codimension

theorem lintegral_gaussianHeatKernel_mul_translate {n : ℕ} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (x : Ambient n) :
    (∫⁻ y : Ambient n, ENNReal.ofReal (gaussianHeatKernel n t y) *
      ENNReal.ofReal (gaussianHeatKernel n s (x - y))) =
      ENNReal.ofReal (gaussianHeatKernel n (s + t) x) := by
  let v : ℝ≥0 := ⟨s, hs.le⟩
  have hi : Integrable (fun y : Ambient n => gaussianHeatKernel n s (x - y)) :=
    (integrable_gaussianHeatKernel (n := n) (v := v)).comp_sub_left x
  have hprod : Integrable (fun y : Ambient n =>
      gaussianHeatKernel n t y * gaussianHeatKernel n s (x - y)) := by
    refine hi.bdd_mul (f := gaussianHeatKernel n t) (c := (2 * Real.pi * t)^(-((n : ℝ)/2))) (by
      unfold gaussianHeatKernel; fun_prop) ?_
    exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (gaussianHeatKernel_pos ht y)]
      exact gaussianHeatKernel_le_prefactor ht y
  simp_rw [← ENNReal.ofReal_mul (gaussianHeatKernel_pos ht _).le]
  rw [← ofReal_integral_eq_lintegral_ofReal hprod
    (Eventually.of_forall fun y => mul_nonneg (gaussianHeatKernel_pos ht y).le
      (gaussianHeatKernel_pos hs (x-y)).le)]
  exact congrArg ENNReal.ofReal (integral_gaussianHeatKernel_mul_translate hs ht x)

theorem lintegral_gaussianHeatKernel_shift_time {n : ℕ} (t : ℝ) (x : Ambient n) :
    (∫⁻ u : ℝ in Ioi 0, ENNReal.ofReal (gaussianHeatKernel n (u + t) x)) =
      ∫⁻ u : ℝ in Ioi t, ENNReal.ofReal (gaussianHeatKernel n u x) := by
  let f := fun u : ℝ => ENNReal.ofReal (gaussianHeatKernel n u x)
  have hi : (fun u : ℝ => ((Ioi t).indicator f) (u+t)) =
      (Ioi 0).indicator (fun u => f (u+t)) := by
    funext u
    have hmem : u+t ∈ Ioi t ↔ u ∈ Ioi (0 : ℝ) := by simp
    by_cases hu : u ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem (hmem.mpr hu), indicator_of_mem hu]
    · rw [indicator_of_notMem (mt hmem.mp hu), indicator_of_notMem hu]
  change (∫⁻ u : ℝ in Ioi 0, f (u+t)) = ∫⁻ u : ℝ in Ioi t, f u
  rw [← lintegral_indicator measurableSet_Ioi, ← hi, lintegral_add_right_eq_self,
    lintegral_indicator measurableSet_Ioi]

/-- Smoothing a Newtonian kernel removes exactly the first (t) units of its
Gaussian time representation. The singular value on the diagonal has no
effect on the Lebesgue integral. -/
theorem lintegral_gaussian_mul_two_newton_eq_tail {n : ℕ} (hn : 3 ≤ n) {t : ℝ}
    (ht : 0 < t) (x : Ambient n) :
    (∫⁻ y : Ambient n, ENNReal.ofReal (gaussianHeatKernel n t y) *
      ENNReal.ofReal (2 * newtonKernel n (x-y))) =
      ∫⁻ u : ℝ in Ioi t, ENNReal.ofReal (gaussianHeatKernel n u x) := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let M := (volume : Measure ℝ).restrict (Ioi 0)
  let g := fun y : Ambient n => ENNReal.ofReal (gaussianHeatKernel n t y)
  let h := fun (u : ℝ) (y : Ambient n) => ENNReal.ofReal (gaussianHeatKernel n u (x-y))
  have hmeas : Measurable (Function.uncurry h) := by unfold h gaussianHeatKernel; fun_prop
  have hg : Measurable g := by unfold g gaussianHeatKernel; fun_prop
  calc
    _ = ∫⁻ y : Ambient n, ∫⁻ u : ℝ, g y * h u y ∂M := by
      apply lintegral_congr_ae
      have hnull : ∀ᵐ y : Ambient n ∂volume, y ≠ x := by
        rw [ae_iff, show {y : Ambient n | ¬ y ≠ x} = {x} by ext y; simp]
        exact measure_singleton x
      filter_upwards [hnull] with y hy
      have hm : Measurable (fun u => h u y) :=
        hmeas.comp (measurable_id.prodMk measurable_const)
      rw [lintegral_const_mul _ hm,
        lintegral_gaussianHeatKernel_time_eq_ofReal_two_newton hn (sub_ne_zero.mpr (Ne.symm hy))]
    _ = ∫⁻ u : ℝ, (∫⁻ y : Ambient n, g y * h u y) ∂M := by
      apply lintegral_lintegral_swap
      exact ((hg.comp measurable_fst).mul (hmeas.comp measurable_swap)).aemeasurable
    _ = ∫⁻ u : ℝ, ENNReal.ofReal (gaussianHeatKernel n (u+t) x) ∂M := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
      exact lintegral_gaussianHeatKernel_mul_translate hu ht x
    _ = _ := lintegral_gaussianHeatKernel_shift_time t x

end Codimension
