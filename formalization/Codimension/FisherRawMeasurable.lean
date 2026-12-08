module
public import Codimension.FisherMainSlab
public import Codimension.FisherHeatTailTransfer
public import Codimension.HeatNewtonHessian
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace

namespace Codimension

local notation "HessianOp" n => (Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ)
noncomputable local instance {n : ℕ} : NormedAddCommGroup (HessianOp n) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance {n : ℕ} : NormedSpace ℝ (HessianOp n) :=
  ContinuousLinearMap.toNormedSpace

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in

/-- Scalar evaluation of the actual convolution Hessian is jointly
measurable, including when the direction is a measurable observer field. -/
theorem measurable_fisherConvolutionHessian_direction {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (e : Ambient n → Ambient n)
    (he : Measurable e) :
    Measurable (fun p : ℝ × Ambient n =>
      if 0 < p.1 then fisherConvolutionHessian μ p (e p.2) (e p.2) else 0) := by
  let F (q : (ℝ × Ambient n) × Ambient n) :=
    gaussianHeatKernelHessian q.1.1 (q.1.2-q.2) (e q.1.2) (e q.1.2)
  have hF : Measurable F := by
    simp only [F,gaussianHeatKernelHessian_apply_apply]
    have hG : Measurable (fun q : (ℝ × Ambient n) × Ambient n =>
        gaussianHeatKernel n q.1.1 (q.1.2-q.2)) := by
      unfold gaussianHeatKernel
      fun_prop
    have he' : Measurable (fun q : (ℝ × Ambient n) × Ambient n => e q.1.2) :=
      he.comp (measurable_snd.comp measurable_fst)
    fun_prop
  have hI : Measurable (fun p : ℝ × Ambient n => ∫ y, F (p,y) ∂μ) :=
    hF.stronglyMeasurable.integral_prod_right.measurable
  have hIt : Measurable (fun p : ℝ × Ambient n => if 0 < p.1 then ∫ y, F (p,y) ∂μ else 0) :=
    hI.ite ((measurableSet_Ioi (a := (0:ℝ))).preimage (measurable_fst :
    Measurable (Prod.fst : ℝ × Ambient n → ℝ))) (measurable_const (a := (0:ℝ)))
  convert hIt using 1
  funext p
  obtain ⟨t,x⟩ := p
  let H (y : Ambient n) := gaussianHeatKernelHessian t (x-y)
  by_cases ht : 0 < t
  · simp only [ite_eq_left ht]
    change (∫ y, H y ∂μ) (e x) (e x) = ∫ y, H y (e x) (e x) ∂μ
    have h : Integrable H μ := integrable_gaussianHeatKernelHessian μ ht x
    let ev : (HessianOp n) →L[ℝ] (Ambient n →L[ℝ] ℝ) :=
      ContinuousLinearMap.apply ℝ (Ambient n →L[ℝ] ℝ) (e x)
    have h' : Integrable (fun y => H y (e x)) μ := ev.integrable_comp h
    rw [ContinuousLinearMap.integral_apply h (e x),ContinuousLinearMap.integral_apply h' (e x)]
  · simp [ht]

end Codimension
