module

public import Codimension.Carrier
public import Codimension.FirstExitExhaustion
public import Harmonic.MeasureDimension
public import Harmonic.EuclideanWiener

public section

/-!
# From bounded truncations to the general finite-exit law

This file combines pathwise stabilization of first-exit points with the
countable-union formula for Hausdorff dimension.  It is the dimension part of
the unbounded-domain reduction and makes no claim about weak convergence.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace Codimension

/-- A common upper Hausdorff-dimension bound for stabilizing bounded
first-exit laws passes to the finite-exit law of the general domain. -/
theorem upperHausdorffDimension_firstExitLaw_le_of_stabilizing
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (Harmonic.Path E)) (domain : Set E) (stages : ℕ → Set E)
    (A : ℕ → Set (Harmonic.Path E)) (q : ℝ≥0∞)
    (hdomain : IsOpen domain) (hstage : ∀ j, IsOpen (stages j))
    (hstagefinite : ∀ j, ∀ᵐ path ∂μ, Harmonic.exitTime (stages j) path ≠ ⊤)
    (hcover : (μ.restrict {path | Harmonic.exitTime domain path ≠ ⊤}) (⋃ j, A j)ᶜ = 0)
    (hagree : ∀ j path, path ∈ A j →
      Harmonic.exitPoint domain path = Harmonic.exitPoint (stages j) path)
    (hbound : ∀ j,
      Harmonic.upperHausdorffDimension (Harmonic.firstExitLaw (stages j) μ) ≤ q) :
    Harmonic.upperHausdorffDimension (Harmonic.firstExitLaw domain μ) ≤ q := by
  choose C hC hfull hdim using fun j ↦
    exists_full_carrier_dimH_eq (Harmonic.firstExitLaw (stages j) μ)
  have hgeneral : Harmonic.firstExitLaw domain μ (⋃ j, C j)ᶜ = 0 :=
    firstExitLaw_iUnion_full_of_stabilizing μ domain stages A C hdomain hstage hC
      hstagefinite hcover hagree hfull
  calc
    Harmonic.upperHausdorffDimension (Harmonic.firstExitLaw domain μ) ≤ dimH (⋃ j, C j) :=
      Harmonic.upperHausdorffDimension_le_dimH (MeasurableSet.iUnion hC) hgeneral
    _ = ⨆ j, dimH (C j) := dimH_iUnion C
    _ ≤ q := iSup_le fun j ↦ (hdim j).le.trans (hbound j)

/-- Euclidean Brownian specialization.  Boundedness of each stage supplies
the stage finite-exit hypothesis automatically. -/
theorem upperHausdorffDimension_harmonicMeasure_le_of_stabilizing
    {n : ℕ} (hn : 0 < n) (p : Harmonic.Ambient n)
    (domain : Set (Harmonic.Ambient n)) (stages : ℕ → Set (Harmonic.Ambient n))
    (A : ℕ → Set (Harmonic.Path (Harmonic.Ambient n))) (q : ℝ≥0∞)
    (hdomain : IsOpen domain) (hstage : ∀ j, IsOpen (stages j))
    (hbounded : ∀ j, Bornology.IsBounded (stages j))
    (hcover : ((Harmonic.euclideanWiener n p).restrict
      {path | Harmonic.exitTime domain path ≠ ⊤}) (⋃ j, A j)ᶜ = 0)
    (hagree : ∀ j path, path ∈ A j →
      Harmonic.exitPoint domain path = Harmonic.exitPoint (stages j) path)
    (hbound : ∀ j,
      Harmonic.upperHausdorffDimension (Harmonic.harmonicMeasure (stages j) p) ≤ q) :
    Harmonic.upperHausdorffDimension (Harmonic.harmonicMeasure domain p) ≤ q := by
  exact upperHausdorffDimension_firstExitLaw_le_of_stabilizing
    (Harmonic.euclideanWiener n p) domain stages A q hdomain hstage
    (fun j ↦ Harmonic.euclideanWiener_ae_finiteExit hn p (hbounded j)) hcover hagree hbound

end Codimension
