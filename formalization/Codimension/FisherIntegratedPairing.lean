module
public import Codimension.CenteredFisherSlab
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Filter InnerProductSpace
open scoped RealInnerProductSpace ENNReal

namespace Codimension

theorem centered_pairing_fisher_bound_integrated
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (μ : Measure X) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 3 ≤ n) (u : E) (hu : ‖u‖ = 1)
    (P A : X → E) (hP : MemLp P 2 μ) (hA : MemLp A 2 μ)
    {c d q δ η : ℝ}
    (hPcoord : (∫ x, ⟪P x,u⟫_ℝ ∂μ) = c/Real.sqrt n)
    (hAcoord : (∫ x, ⟪A x,u⟫_ℝ ∂μ) = d/Real.sqrt n)
    (hPnorm : (∫ x, ‖P x‖^2 ∂μ) ≤ c) (hAnorm : (∫ x, ‖A x‖^2 ∂μ) ≤ q)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hd₀ : 0 ≤ d) (hd : d ≤ δ+η)
    (hη : 0 ≤ η) (hδ₁ : δ+η ≤ 1) (hqd : q ≤ d+η) :
    (∫ x, ⟪P x,A x⟫_ℝ ∂μ) ≤ fisherCoefficient n (δ+η) + Real.sqrt η := by
  let p := hP.toLp P
  let a := hA.toLp A
  let U := Lp.const 2 μ u
  have hU : ‖U‖ = 1 := by
    rw [show U = Lp.const 2 μ u from rfl,Lp.norm_const _ _ _ (by simp)]
    simp [hu,measureReal_def]
  have hinner (f g : Lp E 2 μ) (F G : X → E)
      (hf : (f : X → E) =ᵐ[μ] F) (hg : (g : X → E) =ᵐ[μ] G) :
      ⟪f,g⟫_ℝ = ∫ x, ⟪F x,G x⟫_ℝ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf,hg] with x hx hy
    rw [hx,hy]
  have hp : (p : X → E) =ᵐ[μ] P := hP.coeFn_toLp
  have ha : (a : X → E) =ᵐ[μ] A := hA.coeFn_toLp
  have huc : (U : X → E) =ᵐ[μ] fun _ => u := Lp.coeFn_const _ _ _
  have hp₁ := (hinner p U P _ hp huc).trans hPcoord
  have ha₁ := (hinner a U A _ ha huc).trans hAcoord
  have hp₂ : ⟪p,p⟫_ℝ ≤ c := by
    rw [hinner p p P P hp hp]
    simpa only [real_inner_self_eq_norm_sq] using hPnorm
  have ha₂ : ⟪a,a⟫_ℝ ≤ q := by
    rw [hinner a a A A ha ha]
    simpa only [real_inner_self_eq_norm_sq] using hAnorm
  rw [← hinner p a P A hp ha]
  exact centered_pairing_fisher_bound_slab n hn U p a hU hp₁ ha₁ hp₂ ha₂
    hc₀ hc₁ hd₀ hd hη hδ₁ hqd

end Codimension
