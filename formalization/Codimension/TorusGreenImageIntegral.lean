module
public import Codimension.TorusGreenDensity
public import Codimension.FisherHeatTailTransfer
import Mathlib.Tactic

@[expose] public section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace Topology

namespace Codimension

local notation "HessianOp" n => (Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ)
noncomputable local instance imageTimeHessianNormedGroup {n : ℕ} : NormedAddCommGroup (HessianOp n) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance imageTimeHessianNormedSpace {n : ℕ} : NormedSpace ℝ (HessianOp n) :=
  ContinuousLinearMap.toNormedSpace

noncomputable def torusShortImageCorrection (x : Ambient 3) : ℝ :=
  ∫ t, ∑' m : Fin 3 → ℤ, torusShortImageKernel m t x ∂unitShortTimeLaw

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
theorem aestronglyMeasurable_torusShortImage_fields (m : Fin 3 → ℤ) (x : Ambient 3) :
    AEStronglyMeasurable (fun t => torusShortImageKernel m t x) unitShortTimeLaw ∧
    AEStronglyMeasurable (fun t => torusShortImageDerivative m t x) unitShortTimeLaw ∧
    AEStronglyMeasurable (fun t => torusShortImageHessian m t x) unitShortTimeLaw := by
  classical
  by_cases hm : m = 0
  · simp only [torusShortImageKernel,torusShortImageDerivative,torusShortImageHessian,if_pos hm]
    exact ⟨aestronglyMeasurable_const,aestronglyMeasurable_const,aestronglyMeasurable_const⟩
  · let z := torusLatticeVec m+x
    have hG : Measurable (fun t => gaussianHeatKernel 3 t z) := by
      unfold gaussianHeatKernel
      fun_prop
    let L : HessianOp 3 := innerSL ℝ
    let Q : HessianOp 3 := (L z).smulRight (L z)
    have hH₁ : Measurable (fun t : ℝ => (-gaussianHeatKernel 3 t z/t) • L) :=
      (hG.neg.div measurable_id).smul measurable_const
    have hH₂ : Measurable (fun t : ℝ => (gaussianHeatKernel 3 t z/t^2) • Q) :=
      (hG.div (measurable_id.pow_const 2)).smul measurable_const
    have hH : Measurable (fun t : ℝ => gaussianHeatKernelHessian t z) := hH₁.add hH₂
    have hD : Measurable (fun t => (-gaussianHeatKernel 3 t z/t) • innerSL ℝ z) :=
      (hG.neg.div measurable_id).smul measurable_const
    simp only [torusShortImageKernel,torusShortImageDerivative,torusShortImageHessian,if_neg hm]
    refine ⟨hG.aestronglyMeasurable,hD.aestronglyMeasurable.congr ?_,hH.aestronglyMeasurable⟩
    have ha : ∀ᵐ t ∂unitShortTimeLaw, t ∈ Ioc (0:ℝ) 1 :=
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc
    filter_upwards [ha] with t ht
    exact (hasFDerivAt_gaussianHeatKernel ht.1 z).fderiv.symm

/-- Integrating in short Brownian time preserves the exact image gradient
and image Hessian. The correction has no pole on the central open ball. -/
theorem torusShortImageCorrection_hasFDerivAt_twice
    (x : Ambient 3) (hx : x ∈ Metric.ball 0 (1/2:ℝ)) :
    HasFDerivAt torusShortImageCorrection
      (∫ t, ∑' m : Fin 3 → ℤ, torusShortImageDerivative m t x ∂unitShortTimeLaw) x ∧
    HasFDerivAt (fderiv ℝ torusShortImageCorrection)
      (∫ t, ∑' m : Fin 3 → ℤ, torusShortImageHessian m t x ∂unitShortTimeLaw) x := by
  classical
  obtain ⟨B,hB,hB₀,hBb⟩ := exists_torusGreen_image_majorant
  have ha : ∀ᵐ t ∂unitShortTimeLaw, t ∈ Ioc (0:ℝ) 1 :=
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc
  have hb (m : Fin 3 → ℤ) (y : Ambient 3) (hy : y ∈ Metric.ball 0 (1/2:ℝ))
      (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      ‖torusShortImageKernel m t y‖ ≤ B m ∧ ‖torusShortImageDerivative m t y‖ ≤ B m ∧
        ‖torusShortImageHessian m t y‖ ≤ B m := by
    by_cases hm : m = 0
    · simpa only [torusShortImageKernel,torusShortImageDerivative,torusShortImageHessian,
        if_pos hm,norm_zero,and_self] using hB₀ m
    · simpa only [torusShortImageKernel,torusShortImageDerivative,torusShortImageHessian,
        if_neg hm] using hBb m hm y (central_ball_coord_le y hy) t ht.1 ht.2
  have hsum {Z : Type} [NormedAddCommGroup Z] [CompleteSpace Z] (g : (Fin 3 → ℤ) → Z)
      (h : ∀ m, ‖g m‖ ≤ B m) : ‖∑' m, g m‖ ≤ ∑' m, B m := by
    have h₁ : Summable (fun m => ‖g m‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h hB
    exact (norm_tsum_le_tsum_norm h₁).trans (h₁.tsum_le_tsum h hB)
  exact hasFDerivAt_integral_and_fderiv_of_local_bounds Metric.isOpen_ball
    (fun y t => ∑' m, torusShortImageKernel m t y)
    (fun y t => ∑' m, torusShortImageDerivative m t y)
    (fun y t => ∑' m, torusShortImageHessian m t y)
    (fun _ => ∑' m, B m) (integrable_const _)
    (fun y _ => AEStronglyMeasurable.tsum fun m => (aestronglyMeasurable_torusShortImage_fields m y).1)
    (fun y _ => AEStronglyMeasurable.tsum fun m => (aestronglyMeasurable_torusShortImage_fields m y).2.1)
    (fun y _ => AEStronglyMeasurable.tsum fun m => (aestronglyMeasurable_torusShortImage_fields m y).2.2)
    (ha.mono fun t ht y hy => (torusShortImageSum_hasFDerivAt_twice ht.1 ht.2 y hy).1)
    (ha.mono fun t ht y hy => by
      have h := (torusShortImageSum_hasFDerivAt_twice ht.1 ht.2 y hy).2
      have he : fderiv ℝ (fun z => ∑' m, torusShortImageKernel m t z) =ᶠ[𝓝 y]
        fun z => ∑' m, torusShortImageDerivative m t z :=
        (show ∀ᶠ z in 𝓝 y, z ∈ Metric.ball 0 (1/2:ℝ) from Metric.isOpen_ball.mem_nhds hy).mono
          fun z hz => (torusShortImageSum_hasFDerivAt_twice ht.1 ht.2 z hz).1.fderiv
      exact h.congr_of_eventuallyEq he.symm)
    (ha.mono fun t ht y hy => ⟨hsum _ (fun m => (hb m y hy t ht).1),
      hsum _ (fun m => (hb m y hy t ht).2.1),hsum _ (fun m => (hb m y hy t ht).2.2)⟩) hx

theorem torusShortImageCorrection_hessian_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.ball (0 : Ambient 3) (1/2:ℝ),
      ‖fderiv ℝ (fderiv ℝ torusShortImageCorrection) x‖ ≤ C := by
  classical
  obtain ⟨B,hB,hB₀,hBb⟩ := exists_torusGreen_image_majorant
  refine ⟨∑' m, B m,tsum_nonneg hB₀,?_⟩
  intro x hx
  rw [(torusShortImageCorrection_hasFDerivAt_twice x hx).2.fderiv]
  have hn := norm_integral_le_of_norm_le_const
    (μ := unitShortTimeLaw) (f := fun t => ∑' m, torusShortImageHessian m t x)
    (C := ∑' m, B m)
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,mul_one] at hn
  apply hn
  have ha : ∀ᵐ t ∂unitShortTimeLaw, t ∈ Ioc (0:ℝ) 1 :=
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc
  filter_upwards [ha] with t ht
  have hb (m : Fin 3 → ℤ) : ‖torusShortImageHessian m t x‖ ≤ B m := by
    by_cases hm : m = 0
    · simpa only [torusShortImageHessian,if_pos hm,norm_zero] using hB₀ m
    · simpa only [torusShortImageHessian,if_neg hm] using
        (hBb m hm x (central_ball_coord_le x hx) t ht.1 ht.2).2.2
  have hS : Summable (fun m => ‖torusShortImageHessian m t x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hB
  exact (norm_tsum_le_tsum_norm hS).trans (hS.tsum_le_tsum hb hB)

end Codimension
