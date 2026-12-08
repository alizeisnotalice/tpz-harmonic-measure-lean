module

public import Harmonic.EuclideanWiener

/-!
# Coarea-to-height domination

This isolates the measure-theoretic conclusion of the coarea step in TPZ
v1.0, Section 2.3.  A level-flux estimate says that the pushforward of the
energy measure by the height function is dominated by a reference height
measure.  Consequently every nonnegative measurable height weight satisfies
the corresponding integrated-flux bound.
-/

open MeasureTheory Set
open scoped ENNReal

public section

namespace Codimension

/-- A level-set flux bound is exactly domination of the height pushforward. -/
theorem height_pushforward_le_of_level_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (energy : Measure X) (height : X → Y) (reference : Measure Y)
    (hheight : Measurable height)
    (hlevel : ∀ s : Set Y, MeasurableSet s → energy (height ⁻¹' s) ≤ reference s) :
    Measure.map height energy ≤ reference := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [Measure.map_apply hheight hs]
  exact hlevel s hs

/-- Pushforward domination of an energy measure by a reference height measure
controls every nonnegative measurable height weight. -/
theorem weighted_flux_le_of_height_pushforward_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (energy : Measure X) (height : X → Y) (reference : Measure Y)
    (hheight : Measurable height) (f : Y → ℝ≥0∞) (hf : Measurable f)
    (hpush : Measure.map height energy ≤ reference) :
    ∫⁻ x, f (height x) ∂energy ≤ ∫⁻ u, f u ∂reference := by
  rw [← lintegral_map hf hheight]
  exact lintegral_mono' hpush le_rfl

/-- The packaged coarea-to-height estimate: it takes only a level-set flux
bound and returns the weighted integrated-flux inequality. -/
theorem weighted_flux_le_of_level_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (energy : Measure X) (height : X → Y) (reference : Measure Y)
    (hheight : Measurable height)
    (hlevel : ∀ s : Set Y, MeasurableSet s → energy (height ⁻¹' s) ≤ reference s)
    (f : Y → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f (height x) ∂energy ≤ ∫⁻ u, f u ∂reference :=
  weighted_flux_le_of_height_pushforward_le energy height reference hheight f hf
    (height_pushforward_le_of_level_bound energy height reference hheight hlevel)

/-- The real-height form of the integrated flux estimate (TPZ Lemma 2.3).
The supplied `hlevel` is the exact coarea/divergence output: the energy of
every measurable height slice is at most its positive-Lebesgue height mass. -/
theorem integrated_flux_le_of_coarea_level_bound
    {X : Type*} [MeasurableSpace X]
    (energy : Measure X) (height : X → ℝ) (hheight : Measurable height)
    (hlevel : ∀ s : Set ℝ, MeasurableSet s →
      energy (height ⁻¹' s) ≤ (volume.restrict (Ioi 0)) s)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f (height x) ∂energy ≤ ∫⁻ u in Ioi (0 : ℝ), f u :=
  weighted_flux_le_of_level_bound energy height (volume.restrict (Ioi 0))
    hheight hlevel f hf

end Codimension
