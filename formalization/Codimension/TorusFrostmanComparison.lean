module
public import Codimension.TorusGreenKernelDescent
public import Codimension.TorusGreenCorrectionSource
public import Codimension.FrostmanNewtonSmoothing
public import Codimension.TorusFrostmanSource
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Filter Set ContinuousLinearMap
open scoped Topology ENNReal

namespace Codimension

local notation "SourceHessian" => (Ambient 3 →L[ℝ] Ambient 3 →L[ℝ] ℝ)
noncomputable local instance torusFrostmanComparisonHessGroup : NormedAddCommGroup SourceHessian :=
  ContinuousLinearMap.toNormedAddCommGroup

theorem torusFrostmanComparison_aux {F : Ambient 3 → ℝ} (hF : Continuous F)
    (hFn : ∀ y, 0 ≤ F y) (hFI : Integrable F) (hMass : (∫ y, F y) = 1)
    {R : ℝ} (hR : ∀ y, R < ‖y‖ → F y = 0) :
    let ν := volume.withDensity (ENNReal.ofReal ∘ F)
    IsProbabilityMeasure ν ∧ (∀ᵐ y ∂ν, ‖y‖ ≤ R) ∧
      (∀ x, (∫ y, torusGreenMeasurableCorrection (x-y) ∂ν) =
        ∫ y, F y * torusGreenMeasurableCorrection (x-y)) := by
  dsimp only
  let ν := volume.withDensity (ENNReal.ofReal ∘ F)
  have hm : Measurable (ENNReal.ofReal ∘ F) := hF.measurable.ennreal_ofReal
  refine ⟨?_,?_,?_⟩
  · constructor
    change ν univ = 1
    unfold ν
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    change (∫⁻ y, ENNReal.ofReal (F y)) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal hFI (ae_of_all _ hFn),hMass,ENNReal.ofReal_one]
  · apply ae_iff.mpr
    change ν {x | ¬‖x‖ ≤ R} = 0
    have hs : MeasurableSet {x : Ambient 3 | ¬‖x‖ ≤ R} :=
      (measurableSet_le continuous_norm.measurable measurable_const).compl
    unfold ν
    rw [withDensity_apply _ hs]
    have hh : ∀ᵐ x ∂volume.restrict {x : Ambient 3 | ¬‖x‖ ≤ R}, (ENNReal.ofReal ∘ F) x = 0 := by
      filter_upwards [ae_restrict_mem (μ := volume) hs] with y hy
      simp [hR y (lt_of_not_ge hy)]
    rw [lintegral_congr_ae hh,lintegral_zero]
  · intro x
    change (∫ y, torusGreenMeasurableCorrection (x-y) ∂ν) = _
    unfold ν
    rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by change (ENNReal.ofReal (F y)).toReal • _ = _; rw [ENNReal.toReal_ofReal (hFn y)]; rfl

set_option backward.isDefEq.respectTransparency false in
theorem torusFrostmanComparison_pointwise {F : Ambient 3 → ℝ} (hF : ContDiff ℝ 0 F)
    {A R B : ℝ} (hAR : A+R < 1/2) (hR : ∀ y, R < ‖y‖ → F y = 0)
    (hB : ∀ y, ‖torusPeriodizedSource F y‖ ≤ B) (x : Ambient 3)
    (hx : x ∈ Metric.ball (0 : Ambient 3) A) :
    (torusGreenConvolution (fun u => (torusPeriodizedSource F u : ℂ))
      (unitTorusQuotient _ (WithLp.ofLp x))).re =
      (∫ y, F y * newtonKernel 3 (x-y)) +
      ∫ y, F y * torusGreenMeasurableCorrection (x-y) := by
  let S : Set (Ambient 3) := Metric.closedBall 0 R
  let G (y : Ambient 3) := (torusGreenDensityOnCube (WithLp.ofLp (x-y))).re
  let N (y : Ambient 3) := newtonKernel 3 (x-y)
  let L (y : Ambient 3) := torusGreenMeasurableCorrection (x-y)
  have hc := hF.continuous
  have hs : MeasurableSet S := measurableSet_closedBall
  have hSupp : ∀ y ∉ S, F y = 0 := by
    intro y hy
    apply hR
    simpa [S,Metric.mem_closedBall,dist_zero_right] using hy
  have hsmall (y : Ambient 3) (hy : y ∈ S) : x-y ∈ Metric.ball (0 : Ambient 3) (1/2:ℝ) := by
    have h₁ : ‖x‖ < A := by simpa [Metric.mem_ball,dist_zero_right] using hx
    have h₂ : ‖y‖ ≤ R := by simpa [S,Metric.mem_closedBall,dist_zero_right] using hy
    simpa only [Metric.mem_ball,dist_zero_right] using
      ((norm_sub_le x y).trans_lt ((add_lt_add_of_lt_of_le h₁ h₂).trans hAR))
  have hE : (fun y => F y * G y) =ᵐ[volume] (fun y => F y * (N y+L y)) := by
    have hne : ∀ᵐ y : Ambient 3 ∂volume, y ≠ x := by
      apply ae_iff.mpr
      simpa using (measure_singleton (μ := volume) x)
    filter_upwards [hne] with y hy
    by_cases hys : y ∈ S
    · have hsmall' := hsmall y hys
      have hG := torusGreenDensity_real_eq_newton_add_correction (x-y) hsmall' (sub_ne_zero.mpr hy.symm)
      apply congrArg (F y * ·)
      change G y = N y + (Metric.ball 0 (1/2:ℝ)).indicator torusGreenLocalCorrection (x-y)
      rw [indicator_of_mem hsmall']
      exact hG
    · simp [hSupp y hys]
  have hN : IntegrableOn N S := by
    convert (newtonPotential_integrableOn_isBounded (by decide : 3 ≤ 3)
      (Measure.dirac x) (isCompact_closedBall 0 R).isBounded) using 1
    funext y
    simp only [N,newtonPotential,integral_dirac]
    unfold newtonKernel
    rw [norm_sub_rev]
  have hL : IntegrableOn L S := by
    have hC : ContinuousOn L S := fun y hy =>
      (((torusGreenMeasurableCorrection_twice (x-y) (hsmall y hy)).1.continuousAt).comp
        ((continuous_const.sub continuous_id : Continuous (fun z : Ambient 3 => x-z)).continuousAt)).continuousWithinAt
    exact hC.integrableOn_compact (isCompact_closedBall 0 R)
  obtain ⟨M,hM⟩ := (isCompact_closedBall 0 R).exists_bound_of_continuousOn hc.continuousOn
  have hMultiply (f : Ambient 3 → ℝ) (hf : IntegrableOn f S) :
      Integrable (fun y => F y*f y) := by
    have hBR : ∀ᵐ y ∂volume.restrict S, ‖F y‖ ≤ M := (ae_restrict_mem hs).mono fun y hy => hM y hy
    have hIF : IntegrableOn (fun y => F y*f y) S := by
      change Integrable (fun y => F y*f y) (volume.restrict S)
      exact hf.bdd_mul hc.aestronglyMeasurable hBR
    have hEq : (fun y => F y*f y) = S.indicator (fun y => F y*f y) := by
      funext y
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy,hSupp y hy,zero_mul]
    rw [hEq,integrable_indicator_iff hs]
    exact hIF
  have hIN := hMultiply N hN
  have hIL := hMultiply L hL
  have hI : Integrable (fun y => F y * (N y + L y)) := by
    have h := hIN.add hIL
    change Integrable (fun y => F y*N y + F y*L y) at h
    simp_rw [mul_add]
    exact h
  rw [torusGreenConvolution_re_periodizedSource F hF R B hR hB x (hI.congr hE.symm),
    integral_congr_ae hE]
  simp_rw [mul_add]
  exact integral_add hIN hIL

set_option backward.isDefEq.respectTransparency false in
/-- For the normalized source in a sufficiently small box, the actual
periodic Green convolution has the Euclidean smoothed Hessian plus a
uniformly bounded error, even on the singular source's support. -/
theorem torusFrostmanComparison_Hessian :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Measure (Ambient 3)) [IsProbabilityMeasure μ]
      (A R r : ℝ), 0 < r → A+R+r < 1/2 → (∀ᵐ y ∂μ, ‖y‖ ≤ R) →
      ∀ B : ℝ, (∀ u, ‖torusPeriodizedSource (frostmanRadialDensity μ r) u‖ ≤ B) →
      ∀ x ∈ Metric.ball (0 : Ambient 3) A,
        let G := fun z : Ambient 3 => (torusGreenConvolution
          (fun u => (torusPeriodizedSource (frostmanRadialDensity μ r) u : ℂ))
          (unitTorusQuotient _ (WithLp.ofLp z))).re
        ‖fderiv ℝ (fderiv ℝ G) x -
          fderiv ℝ (fderiv ℝ (clockMollifiedNewtonSource μ r)) x‖ ≤ C := by
  obtain ⟨C,hC,hCorr⟩ := torusGreenMeasurableCorrection_source_Hessian_bounded
  refine ⟨C,hC,?_⟩
  intro μ _ A R r hr hsmall hμ B hB x hx
  let F := frostmanRadialDensity μ r
  let G (z : Ambient 3) := (torusGreenConvolution (fun u => (torusPeriodizedSource F u : ℂ))
    (unitTorusQuotient _ (WithLp.ofLp z))).re
  let N := clockMollifiedNewtonSource μ r
  let ν := volume.withDensity (ENNReal.ofReal ∘ F)
  let L (z : Ambient 3) := ∫ y, torusGreenMeasurableCorrection (z-y) ∂ν
  let U := Metric.ball (0 : Ambient 3) A
  have hR (z : Ambient 3) (hz : R+r < ‖z‖) : F z = 0 :=
    frostmanRadialDensity_zero_outside hr hμ hz.le
  have hF := contDiff_frostmanRadialDensity μ hr
  have hF₀ : ContDiff ℝ 0 F := hF.of_le (by simp)
  obtain ⟨hI,hM⟩ := frostmanRadialDensity_integral_mass μ hr
  have hM' : (∫ y, F y) = 1 := by simpa using hM
  obtain ⟨hν,hSupport,hIntegr⟩ := torusFrostmanComparison_aux hF.continuous
    (frostmanRadialDensity_nonneg μ hr) hI hM' hR
  letI : IsProbabilityMeasure ν := hν
  have hL (z : Ambient 3) (hz : z ∈ U) := hCorr ν A (R+r) (by linarith) hSupport z hz
  have hN := contDiff_clockMollifiedNewtonSource (by decide : 3 ≤ 3) μ hr
  have hND : Differentiable ℝ N := hN.differentiable (by simp)
  have hN₂ : ContDiff ℝ 2 N := hN.of_le (by simp)
  have hNDD : Differentiable ℝ (fderiv ℝ N) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hN₂).2.2.differentiable (by norm_num)
  have he (z : Ambient 3) (hz : z ∈ U) : G z = (N+L) z := by
    unfold G
    rw [torusFrostmanComparison_pointwise hF₀ (by linarith : A+(R+r)<1/2) hR hB z hz,
      integral_frostmanRadialDensity_newton (by decide : 3 ≤ 3) μ hr hμ z]
    change N z + _ = N z + L z
    exact congrArg (N z + ·) (hIntegr z).symm
  have hU : ∀ᶠ z in 𝓝 x, z ∈ U := Metric.isOpen_ball.mem_nhds hx
  have hE : G =ᶠ[𝓝 x] N+L := hU.mono he
  have hD : fderiv ℝ (N+L) =ᶠ[𝓝 x] fderiv ℝ N+fderiv ℝ L := by
    filter_upwards [hU] with z hz
    exact (((hND z).hasFDerivAt).add (hL z hz).1.hasFDerivAt).fderiv
  change ‖fderiv ℝ (fderiv ℝ G) x - fderiv ℝ (fderiv ℝ N) x‖ ≤ C
  rw [(hE.fderiv.trans hD).fderiv_eq (𝕜:=ℝ),
    ((hNDD x).hasFDerivAt.add (hL x hx).2.1.hasFDerivAt).fderiv,add_sub_cancel_left]
  exact (hL x hx).2.2

end Codimension
