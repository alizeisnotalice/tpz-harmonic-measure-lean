module

public import Harmonic.PathExit
import Codimension.CarrierExhaustion

public section

/-!
# Full carriers through bounded first-exit truncations

This is the concrete `firstExitLaw` version of the path-stabilization step in
the unbounded-domain part of Section 2.  It is separate from weak convergence:
the conclusion follows from eventual equality of the individual exit points.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace Codimension

/-- Let `domain` be an open domain and `stages j` bounded open truncations.
On the finite-exit part of a path law, suppose that every path lies in a stage
where the two exit points agree.  The countable union of full carriers for the
bounded-stage first-exit laws is then a full carrier for the finite-exit law of
`domain`.

The boundedness of a stage is used externally to supply `hstagefinite`, for
example by `Harmonic.euclideanWiener_ae_finiteExit` for Euclidean Wiener law. -/
theorem firstExitLaw_iUnion_full_of_stabilizing
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (Harmonic.Path E)) (domain : Set E) (stages : ℕ → Set E)
    (A : ℕ → Set (Harmonic.Path E)) (C : ℕ → Set E)
    (hdomain : IsOpen domain) (hstage : ∀ j, IsOpen (stages j))
    (hC : ∀ j, MeasurableSet (C j))
    (hstagefinite : ∀ j, ∀ᵐ path ∂μ, Harmonic.exitTime (stages j) path ≠ ⊤)
    (hcover : (μ.restrict {path | Harmonic.exitTime domain path ≠ ⊤}) (⋃ j, A j)ᶜ = 0)
    (hagree : ∀ j path, path ∈ A j →
      Harmonic.exitPoint domain path = Harmonic.exitPoint (stages j) path)
    (hfull : ∀ j, Harmonic.firstExitLaw (stages j) μ (C j)ᶜ = 0) :
    Harmonic.firstExitLaw domain μ (⋃ j, C j)ᶜ = 0 := by
  let μ₀ := μ.restrict {path | Harmonic.exitTime domain path ≠ ⊤}
  have hstageMap (j : ℕ) : Harmonic.firstExitLaw (stages j) μ =
      μ.map (Harmonic.exitPoint (stages j)) := by
    rw [Harmonic.firstExitLaw,
      Measure.restrict_eq_self_of_ae_mem (hstagefinite j)]
  have hNnull (j : ℕ) :
      μ₀.map (Harmonic.exitPoint (stages j)) (C j)ᶜ = 0 := by
    refine le_antisymm ?_ bot_le
    calc
      Measure.map (Harmonic.exitPoint (stages j)) μ₀ (C j)ᶜ ≤
          Measure.map (Harmonic.exitPoint (stages j)) μ (C j)ᶜ :=
        Measure.map_mono (Measure.restrict_le_self : μ₀ ≤ μ)
          (Harmonic.measurable_exitPoint (hstage j)) _
      _ = 0 := by
        rw [← hstageMap j]
        exact hfull j
  exact map_iUnion_full_of_stabilizing μ₀ (Harmonic.exitPoint domain)
    (fun j => Harmonic.exitPoint (stages j)) A C (Harmonic.measurable_exitPoint hdomain)
    (fun j => Harmonic.measurable_exitPoint (hstage j)) hC hcover hagree hNnull

end Codimension
