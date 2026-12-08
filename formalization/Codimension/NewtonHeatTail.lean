module

public import Codimension.GaussianSemigroup
public import Codimension.FreePotential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Codimension

/-- Omit the positive times up to (t) in the free occupation kernel. -/
noncomputable def newtonHeatTail {n : ℕ} (t : ℝ) (x : Ambient n) : ℝ :=
  (1 / 2) * ∫ u : ℝ in Ioi t, gaussianHeatKernel n u x

theorem newtonHeatTail_bounds {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht : 0 ≤ t)
    {x : Ambient n} (hx : x ≠ 0) :
    0 ≤ newtonHeatTail t x ∧ newtonHeatTail t x ≤ newtonKernel n x := by
  have hpos (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :=
    (gaussianHeatKernel_pos hu x).le
  have hi := integrableOn_gaussianHeatKernel_time hn hx
  have hsub : Ioi t ⊆ Ioi (0 : ℝ) := fun _ hu => lt_of_le_of_lt ht hu
  constructor
  · unfold newtonHeatTail
    exact mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioi
      fun u hu => hpos u (hsub hu))
  · unfold newtonHeatTail
    rw [newtonKernel_eq_half_integral_heat hn hx]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hi (ae_restrict_of_forall_mem measurableSet_Ioi hpos)
        (Eventually.of_forall hsub)) (by norm_num)

theorem tendsto_newtonHeatTail_zero {n : ℕ} (hn : 3 ≤ n) {x : Ambient n}
    (hx : x ≠ 0) :
    Tendsto (fun t => newtonHeatTail t x) (𝓝[>] 0) (𝓝 (newtonKernel n x)) := by
  have hInt := integrableOn_gaussianHeatKernel_time hn hx
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  let f := fun u : ℝ => gaussianHeatKernel n u x
  have hm : Measurable f := by dsimp [f, gaussianHeatKernel]; fun_prop
  have hconv : Tendsto (fun t : ℝ => ∫ u : ℝ in Ioi 0, (Ioi t).indicator f u)
      (𝓝[>] 0) (𝓝 (∫ u : ℝ in Ioi 0, f u)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u => ‖f u‖)
    · exact Eventually.of_forall fun t => (hm.indicator measurableSet_Ioi).aestronglyMeasurable
    · exact Eventually.of_forall fun t => Eventually.of_forall fun u => by
        by_cases hu : u ∈ Ioi t <;> simp [hu]
    · exact hInt.norm
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
      have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < u :=
        (gt_mem_nhds hu).filter_mono nhdsWithin_le_nhds
      exact tendsto_const_nhds.congr' (hlt.mono fun t ht => (indicator_of_mem ht f).symm)
  rw [newtonKernel_eq_half_integral_heat hn hx]
  refine (hconv.const_mul (1/2 : ℝ)).congr' (hp.mono fun t ht => ?_)
  unfold newtonHeatTail
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (show Ioi t ⊆ Ioi (0 : ℝ) from fun _ hu => lt_trans ht hu)]

end Codimension
