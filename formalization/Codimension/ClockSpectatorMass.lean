module
public import Codimension.ClockHeightSeparation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Tactic

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Codimension

theorem tendsto_clockSpectator_mass_zero {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] {F : Set (Ambient n)} (hF : IsClosed F) :
    Tendsto (fun h : ℝ => μ.real (Metric.thickening h F \ F)) (𝓝[>] 0) (𝓝 0) := by
  have ht := tendsto_measure_thickening_of_isClosed (μ := μ)
    ⟨1,zero_lt_one,measure_ne_top _ _⟩ hF
  have ht' := (ENNReal.tendsto_toReal (measure_ne_top μ F)).comp ht
  have hu : Tendsto (fun h : ℝ => μ.real (Metric.thickening h F) - μ.real F) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self,measureReal_def,Function.comp_apply] using ht'.sub (tendsto_const_nhds (x := (μ F).toReal))
  apply hu.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with h hh
  have hh' : 0 < h := hh
  rw [show μ.real (Metric.thickening h F \ F) = (μ (Metric.thickening h F \ F)).toReal from rfl,measure_sdiff (Metric.self_subset_thickening hh' _)
    hF.measurableSet.nullMeasurableSet (measure_ne_top _ _),ENNReal.toReal_sub_of_le
    (measure_mono (Metric.self_subset_thickening hh' _)) (measure_ne_top _ _)]
  rfl

end Codimension
