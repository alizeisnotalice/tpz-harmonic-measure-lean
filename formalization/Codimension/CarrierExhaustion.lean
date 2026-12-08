module

public import Mathlib.MeasureTheory.Measure.Map

public section

/-!
# Carrier transfer through pathwise stabilization

For the exhaustion in Section 2 of the TPZ manuscript, a finite-exit path and
its endpoint eventually agree with the corresponding path and endpoint for a
bounded pole-component truncation.  This file formalizes the measure-theoretic
consequence of that fact.  The `stage` maps are instantiated by the bounded
first-exit point maps, and `f` by the original first-exit point map.
-/

open Filter MeasureTheory Set

namespace Codimension

/-- If stage maps agree with a limiting map on events which cover almost every
point, then the countable union of full carriers for the stage pushforwards is
a full carrier for the limiting pushforward. -/
theorem map_iUnion_full_of_stabilizing
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (f : X → Y) (stage : ℕ → X → Y)
    (A : ℕ → Set X) (C : ℕ → Set Y)
    (hf : Measurable f) (hstage : ∀ j, Measurable (stage j))
    (hC : ∀ j, MeasurableSet (C j))
    (hcover : μ (⋃ j, A j)ᶜ = 0)
    (hagree : ∀ j x, x ∈ A j → f x = stage j x)
    (hfull : ∀ j, μ.map (stage j) (C j)ᶜ = 0) :
    μ.map f (⋃ j, C j)ᶜ = 0 := by
  rw [Measure.map_apply hf (MeasurableSet.iUnion hC).compl]
  let N : ℕ → Set X := fun j ↦ stage j ⁻¹' (C j)ᶜ
  have hNnull : ∀ j, μ (N j) = 0 := by
    intro j
    rw [show N j = stage j ⁻¹' (C j)ᶜ by rfl, ← Measure.map_apply (hstage j) (hC j).compl]
    exact hfull j
  have hbad : f ⁻¹' (⋃ j, C j)ᶜ ⊆ (⋃ j, A j)ᶜ ∪ ⋃ j, N j := by
    intro x hx
    by_cases hxA : x ∈ ⋃ j, A j
    · obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxA
      right
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      change stage j x ∈ (C j)ᶜ
      rw [← hagree j x hxj]
      intro hCj
      apply hx
      exact Set.mem_iUnion.mpr ⟨j, hCj⟩
    · left
      exact hxA
  apply measure_mono_null hbad
  rw [measure_union_null hcover]
  exact measure_iUnion_null hNnull

end Codimension
