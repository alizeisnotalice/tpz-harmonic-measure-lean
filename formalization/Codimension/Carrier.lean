module

public import Harmonic.MeasureDimension
import Mathlib.Topology.Order.IsLUB

@[expose] public section

/-! Attainment of the upper Hausdorff dimension by a full Borel carrier. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Codimension

theorem exists_full_carrier_dimH_eq {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) :
    ∃ s : Set X, MeasurableSet s ∧ μ sᶜ = 0 ∧ dimH s = Harmonic.upperHausdorffDimension μ := by
  classical
  let dims : Set ℝ≥0∞ := {d | ∃ s : Set X, MeasurableSet s ∧ μ sᶜ = 0 ∧ dimH s = d}
  have hne : dims.Nonempty := ⟨dimH (univ : Set X), univ, MeasurableSet.univ, by simp, rfl⟩
  obtain ⟨d, _, hlim, hd⟩ := exists_seq_tendsto_sInf hne (OrderBot.bddBelow dims)
  have he (k : ℕ) : ∃ s : Set X, MeasurableSet s ∧ μ sᶜ = 0 ∧ dimH s = d k := hd k
  choose s hs hfull hdim using he
  let carrier := ⋂ k, s k
  have hmeas : MeasurableSet carrier := MeasurableSet.iInter hs
  have hnull : μ carrierᶜ = 0 := by
    change μ (⋂ k, s k)ᶜ = 0
    rw [compl_iInter]
    exact measure_iUnion_null hfull
  refine ⟨carrier, hmeas, hnull, le_antisymm ?_ (Harmonic.upperHausdorffDimension_le_dimH hmeas hnull)⟩
  exact ge_of_tendsto hlim (Eventually.of_forall fun k =>
    (dimH_mono (iInter_subset s k)).trans_eq (hdim k))

end Codimension
