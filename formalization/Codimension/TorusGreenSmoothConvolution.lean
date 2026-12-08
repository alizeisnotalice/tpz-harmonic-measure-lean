module
public import Codimension.TorusGreenHessianSpectral
public import Codimension.TorusGreenImageDifferential
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Topology

namespace Codimension

noncomputable def torusGreenLiftConvolution {d : Type*} [Fintype d]
    (F : EuclideanSpace ℝ d → ℂ) (x : EuclideanSpace ℝ d) : ℂ :=
  ∫ y, torusGreenDensityOnCube y * F (x-WithLp.toLp 2 y) ∂unitCubeMeasure d

local notation "HessianC" d => (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d →L[ℝ] ℂ)
noncomputable local instance torusGreenSmoothConvolutionHessianGroup {d : Type*} [Fintype d] :
    NormedAddCommGroup (HessianC d) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance torusGreenSmoothConvolutionHessianSpaceC {d : Type*} [Fintype d] :
    NormedSpace ℂ (HessianC d) := ContinuousLinearMap.toNormedSpace

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Move derivatives onto a smooth bounded periodic input, without
differentiating the singular Green density on the diagonal. -/
theorem torusGreenLiftConvolution_hasFDerivAt_twice {d : Type*} [Fintype d]
    (F : EuclideanSpace ℝ d → ℂ) (hF : ContDiff ℝ 2 F)
    (C : ℝ) (hb : ∀ z, ‖F z‖ ≤ C ∧ ‖fderiv ℝ F z‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ C) (x : EuclideanSpace ℝ d) :
    HasFDerivAt (torusGreenLiftConvolution F)
      (∫ y, torusGreenDensityOnCube y • fderiv ℝ F (x-WithLp.toLp 2 y) ∂unitCubeMeasure d) x ∧
    HasFDerivAt (fderiv ℝ (torusGreenLiftConvolution F))
      (∫ y, torusGreenDensityOnCube y • fderiv ℝ (fderiv ℝ F) (x-WithLp.toLp 2 y)
         ∂unitCubeMeasure d) x := by
  let ν := unitCubeMeasure d
  let K := torusGreenDensityOnCube (d := d)
  let z (x : EuclideanSpace ℝ d) (y : d → ℝ) := x-WithLp.toLp 2 y
  have hK : Integrable K ν := torusGreenDensityOnCube_integrable
  have hZ (x : EuclideanSpace ℝ d) : Continuous (z x) := continuous_const.sub (PiLp.continuous_toLp 2 _)
  have hDF : ContDiff ℝ 1 (fderiv ℝ F) := ((contDiff_succ_iff_fderiv (n := 1)).mp hF).2.2
  have hD2F : Continuous (fderiv ℝ (fderiv ℝ F)) := hDF.continuous_fderiv (by norm_num)
  have hF' := hF.differentiable (by norm_num)
  have hDF' := hDF.differentiable (by norm_num)
  exact hasFDerivAt_integral_and_fderiv_of_local_bounds isOpen_univ
    (fun x y => K y * F (z x y))
    (fun x y => K y • fderiv ℝ F (z x y))
    (fun x y => K y • fderiv ℝ (fderiv ℝ F) (z x y))
    (fun y => ‖K y‖*C) (hK.norm.mul_const C)
    (fun x _ => hK.aestronglyMeasurable.mul ((hF.continuous.comp (hZ x)).aestronglyMeasurable))
    (fun x _ => hK.aestronglyMeasurable.smul ((hDF.continuous.comp (hZ x)).aestronglyMeasurable))
    (fun x _ => hK.aestronglyMeasurable.smul ((hD2F.comp (hZ x)).aestronglyMeasurable))
    (ae_of_all _ fun y x _ => by
      have h := (((hF' (z x y)).hasFDerivAt).comp x
        ((hasFDerivAt_id x).sub_const (WithLp.toLp 2 y))).const_smul (K y)
      rw [ContinuousLinearMap.comp_id] at h
      exact h)
    (ae_of_all _ fun y x _ => by
      have h := (((hDF' (z x y)).hasFDerivAt).comp x
        ((hasFDerivAt_id x).sub_const (WithLp.toLp 2 y))).const_smul (K y)
      rw [ContinuousLinearMap.comp_id] at h
      exact h)
    (ae_of_all _ fun y x _ => by
      refine ⟨?_,?_,?_⟩
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hb _).1 (norm_nonneg _)
      · exact (opNorm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hb _).2.1 (norm_nonneg _))
      · exact (opNorm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hb _).2.2 (norm_nonneg _)))
    (show x ∈ (univ : Set (EuclideanSpace ℝ d)) from mem_univ _)

end Codimension
