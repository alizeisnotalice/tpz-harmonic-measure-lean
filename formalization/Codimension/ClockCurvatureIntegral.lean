module

public import Codimension.ClockCurvatureTransfer
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory Filter Function InnerProductSpace ContinuousLinearMap
open scoped Laplacian Gradient Topology RealInnerProductSpace

namespace Codimension

theorem integrable_of_continuous_bound_on_compact {n : ℕ} {f B : Ambient n → ℝ}
    {K : Set (Ambient n)} (hK : IsCompact K) (hf : Measurable f) (hB : Continuous B)
    (hz : ∀ x ∉ K, f x = 0) (hb : ∀ x ∈ K, ‖f x‖ ≤ B x) : Integrable f := by
  have hKm := hK.isClosed.measurableSet
  have hBi : IntegrableOn B K := hB.continuousOn.integrableOn_compact hK
  have hfi : IntegrableOn f K := by
    apply hBi.mono' hf.aestronglyMeasurable
    exact (ae_restrict_mem hKm).mono hb
  refine ((integrable_indicator_iff hKm).2 hfi).congr (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ K
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx,hz x hx]

/-- Integration of the pointwise transfer costs only the positive curvature,
the derivative cost of the fixed spatial cutoff, and a finite-volume term.
The three terms from integration by parts cancel exactly. -/
theorem integral_clock_curvature_transfer_assemble {n : ℕ}
    {E A B D R F J : Ambient n → ℝ}
    (hE : Integrable E) (hA : Integrable A) (hB : Integrable B) (hD : Integrable D)
    (hR : Integrable R) (hF : Integrable F) (hJ : Integrable J)
    (hidentity : (∫ x,A x) = -(∫ x,B x) - (∫ x,D x))
    (hpoint : ∀ x, E x ≤ A x+B x+D x+R x+F x+J x) :
    (∫ x,E x) ≤ (∫ x,R x)+(∫ x,F x)+(∫ x,J x) := by
  have h := integral_mono hE (((((hA.add hB).add hD).add hR).add hF).add hJ) hpoint
  change (∫ x,E x) ≤ ∫ x,A x+B x+D x+R x+F x+J x at h
  have h₁ := integral_add ((((hA.add hB).add hD).add hR).add hF) hJ
  have h₂ := integral_add (((hA.add hB).add hD).add hR) hF
  have h₃ := integral_add ((hA.add hB).add hD) hR
  have h₄ := integral_add (hA.add hB) hD
  have h₅ := integral_add hA hB
  simp only [Pi.add_apply] at h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₂,h₃,h₄,h₅] at h
  linarith

end Codimension
