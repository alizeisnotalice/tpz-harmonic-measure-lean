module

public import Codimension.GaussianConvolutionHeat
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section

/-! Pointwise entropy-chain identities used before integrating the finite
Gaussian-source heat equation. -/

namespace Codimension

open scoped Laplacian

/-- The exact scalar de Bruijn chain rule: differentiating `u log u` at a
positive heat density introduces the factor `log u + 1`. -/
theorem hasDerivAt_mul_log {u : ℝ → ℝ} {v : ℝ} (hu : HasDerivAt u (u' : ℝ) v)
    (hpos : 0 < u v) :
    HasDerivAt (fun t ↦ u t * Real.log (u t)) (u' * (Real.log (u v) + 1)) v := by
  have hlog := hu.log hpos.ne'
  convert hu.mul hlog using 1
  field_simp [hpos.ne']

/-- Pointwise finite-source entropy evolution at a fixed spatial point.  The
right side uses the already formalized exact Gaussian-convolution heat PDE. -/
theorem hasDerivAt_gaussianConvolution_mul_log
    {n : ℕ} (μ : MeasureTheory.Measure (Ambient n)) [MeasureTheory.IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {v : ℝ} (hv : 0 < v) (x : Ambient n) :
    HasDerivAt (fun t ↦ gaussianConvolution μ t x * Real.log (gaussianConvolution μ t x))
      (((Δ (gaussianConvolution μ v)) x / 2) *
        (Real.log (gaussianConvolution μ v x) + 1)) v := by
  apply hasDerivAt_mul_log (gaussianConvolution_heat_equation μ hv x)
  exact gaussianConvolution_pos μ hμ hv x

end Codimension
