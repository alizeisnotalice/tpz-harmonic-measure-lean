module
public import Codimension.TorusGreenSmoothConvolution
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set Filter ContinuousLinearMap

namespace Codimension

theorem torusGreenLiftConvolution_affine {d : Type*} [Fintype d]
    (F : EuclideanSpace ℝ d → ℂ) (hF : Continuous F) (B : ℝ) (hB : ∀ z, ‖F z‖ ≤ B)
    (a b : ℂ) (x : EuclideanSpace ℝ d) :
    torusGreenLiftConvolution (fun z => a*F z+b) x =
      a*torusGreenLiftConvolution F x + b*(∫ y, torusGreenDensityOnCube y ∂unitCubeMeasure d) := by
  unfold torusGreenLiftConvolution
  let ν := unitCubeMeasure d
  let K := torusGreenDensityOnCube (d:=d)
  let L (y : d → ℝ) := K y * F (x-WithLp.toLp 2 y)
  have hK : Integrable K ν := torusGreenDensityOnCube_integrable
  have hC : Continuous (fun y : d → ℝ => F (x-WithLp.toLp 2 y)) :=
    hF.comp (continuous_const.sub (PiLp.continuous_toLp 2 _))
  have hL : Integrable L ν := by
    refine (hK.norm.mul_const B).mono' (hK.aestronglyMeasurable.mul hC.aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
  have h : (fun y : d → ℝ => K y * (a*F (x-WithLp.toLp 2 y)+b)) =
      fun y => a*L y+b*K y := by funext y; dsimp [L]; ring
  change (∫ y, K y * (a*F (x-WithLp.toLp 2 y)+b) ∂ν) = _
  rw [h,integral_add (hL.const_mul a) (hK.const_mul b),integral_const_mul,integral_const_mul]

theorem torusGreenLiftConvolution_realHessian_affine {d : Type*} [Fintype d]
    (F : EuclideanSpace ℝ d → ℂ) (hF : Continuous F) (B : ℝ) (hB : ∀ z, ‖F z‖ ≤ B)
    (a b : ℝ) (x : EuclideanSpace ℝ d) :
    fderiv ℝ (fderiv ℝ (fun z => (torusGreenLiftConvolution
      (fun w => (a:ℂ)*F w+(b:ℂ)) z).re)) x =
      a • fderiv ℝ (fderiv ℝ (fun z => (torusGreenLiftConvolution F z).re)) x := by
  let G (z : EuclideanSpace ℝ d) := (torusGreenLiftConvolution F z).re
  let c := b*(∫ y, torusGreenDensityOnCube y ∂unitCubeMeasure d).re
  have h : (fun z => (torusGreenLiftConvolution
      (fun w => (a:ℂ)*F w+(b:ℂ)) z).re) = fun z => (a • G) z + c := by
    funext z
    simp [torusGreenLiftConvolution_affine F hF B hB,G,c,Complex.mul_re]
  rw [h]
  have h₁ : fderiv ℝ (fun z => (a • G) z+c) = fderiv ℝ (a • G) :=
    funext fun z => fderiv_add_const c
  rw [h₁,fderiv_const_smul_field (𝕜:=ℝ) (f:=G) a,
    fderiv_const_smul_field (𝕜:=ℝ) (f:=fderiv ℝ G) a]
  rfl

end Codimension
