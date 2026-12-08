module

public import Codimension.FisherDensityHeat
public import Codimension.IntegrableLaplacian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section

/-! Integrating the local Fisher heat identity for a compact Gaussian source. -/

open MeasureTheory Filter Set
open scoped Laplacian Topology

namespace Codimension

noncomputable def fisherDensity {n : ℕ} (ρ : Ambient n → ℝ) (x : Ambient n) : ℝ :=
  ‖gradient ρ x‖ ^ 2 / ρ x

theorem fisherDensity_eq_sum {n : ℕ} (ρ : Ambient n → ℝ) (x : Ambient n) :
    fisherDensity ρ x = ∑ i : Fin n,
      ((fderiv ℝ ρ x) (EuclideanSpace.basisFun (Fin n) ℝ i))^2 / ρ x := by
  have hn : ‖gradient ρ x‖ = ‖fderiv ℝ ρ x‖ := by
    rw [← toDual_gradient (𝕜 := ℝ), (InnerProductSpace.toDual ℝ (Ambient n)).norm_map]
  rw [fisherDensity, hn, (EuclideanSpace.basisFun (Fin n) ℝ).norm_dual, Finset.sum_div]

theorem contDiff_two_gaussianFisherDensity {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {v R : ℝ} (hv : 0 < v) (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    ContDiff ℝ 2 (fisherDensity (gaussianConvolution μ v)) := by
  have heq : fisherDensity (gaussianConvolution μ v) = fun z =>
      ∑ i : Fin n, ((fderiv ℝ (gaussianConvolution μ v) z)
        (EuclideanSpace.basisFun (Fin n) ℝ i))^2 / gaussianConvolution μ v z :=
    funext (fisherDensity_eq_sum (gaussianConvolution μ v))
  rw [heq]
  exact ContDiff.sum fun i _ =>
    ((contDiff_fderiv_gaussianConvolution_apply_of_closedBall_compl_eq_zero μ hv
      (EuclideanSpace.basisFun (Fin n) ℝ i) hsupp).pow 2).div
        (contDiff_two_gaussianConvolution μ hv) (fun z => (gaussianConvolution_pos μ hμ hv z).ne')

theorem continuous_logHessianEnergy {n : ℕ} {ρ : Ambient n → ℝ}
    (hρ : ContDiff ℝ 2 ρ) (hpos : ∀ x, 0 < ρ x) : Continuous (logHessianEnergy ρ) := by
  let f (z : Ambient n) := Real.log (ρ z)
  have hf : ContDiff ℝ 2 f := hρ.log fun z => (hpos z).ne'
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := ((contDiff_succ_iff_fderiv (n := 1)).mp hf).2.2
  unfold logHessianEnergy
  refine continuous_finsetSum _ fun i _ => ?_
  let b := EuclideanSpace.basisFun (Fin n) ℝ i
  let eval := ContinuousLinearMap.apply ℝ ℝ b
  have hC : ContDiff ℝ 1 (fun z => fderiv ℝ f z b) := eval.contDiff.comp hDf
  exact (contDiff_one_iff_fderiv.mp hC).2.norm.pow 2

/-- The compact Gaussian source has the integrated Fisher dissipation
identity once its spatial Fisher gradient and log-Hessian energy are
integrable and its time derivative has an integrable time-window bound. -/
theorem hasDerivAt_integratedGaussianFisher_eq_neg_hessianEnergy_of_dominated
    {n : ℕ} (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {v R : ℝ} (hv : 0 < v) (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0)
    (hgrad : Integrable (fun x : Ambient n =>
      ‖fderiv ℝ (fisherDensity (gaussianConvolution μ v)) x‖))
    (henergy : Integrable (fun x : Ambient n =>
      gaussianConvolution μ v x * logHessianEnergy (gaussianConvolution μ v) x))
    {bound : Ambient n → ℝ} (hbound_int : Integrable bound)
    (hbound : ∀ᵐ x : Ambient n ∂volume, ∀ t ∈ Ioo (v/2) (2*v),
      |Δ (fisherDensity (gaussianConvolution μ t)) x / 2 -
        gaussianConvolution μ t x * logHessianEnergy (gaussianConvolution μ t) x| ≤ bound x) :
    HasDerivAt (fun t => ∫ x : Ambient n, fisherDensity (gaussianConvolution μ t) x)
      (-(∫ x : Ambient n, gaussianConvolution μ v x *
        logHessianEnergy (gaussianConvolution μ v) x)) v := by
  let ρ := gaussianConvolution μ
  let F (t : ℝ) := fisherDensity (ρ t)
  let J (t : ℝ) (x : Ambient n) := ρ t x * logHessianEnergy (ρ t) x
  let G (t : ℝ) (x : Ambient n) := Δ (F t) x / 2 - J t x
  have hF (t : ℝ) (ht : 0 < t) : ContDiff ℝ 2 (F t) :=
    contDiff_two_gaussianFisherDensity μ hμ ht hsupp
  have hFv : Integrable (F v) :=
    (gaussianEntropy_integrability_and_derivative_of_compactSource μ hμ hv hR hsupp).2.2.2.1
  have hnear : ∀ᶠ t in 𝓝 v, AEStronglyMeasurable (F t) volume := by
    filter_upwards [Ioi_mem_nhds hv] with t ht
    exact (hF t ht).continuous.aestronglyMeasurable
  have hJcont : Continuous (J v) :=
    (contDiff_two_gaussianConvolution μ hv).continuous.mul
      (continuous_logHessianEnergy (contDiff_two_gaussianConvolution μ hv)
        (gaussianConvolution_pos μ hμ hv))
  have hGmeas : AEStronglyMeasurable (G v) volume :=
    (((continuous_laplacian_of_contDiff_two (hF v hv)).div_const 2).sub hJcont).aestronglyMeasurable
  have hs : Ioo (v/2) (2*v) ∈ 𝓝 v := Ioo_mem_nhds (by linarith) (by linarith)
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    hnear hFv hGmeas hbound hbound_int (ae_of_all _ fun x t ht =>
      gaussianFisherDensity_heat_identity μ hμ (by linarith [ht.1] : 0 < t) x hsupp)
  have hL : Δ (F v) = fun x => 2 * (G v x + J v x) := by
    funext x
    dsimp only [G]
    ring
  have hJi : Integrable (J v) := henergy
  have hLi : Integrable (Δ (F v)) := by
    rw [hL]
    exact (hdiff.1.add hJi).const_mul _
  have hz := integral_laplacian_eq_zero_of_integrable (hF v hv) hFv hgrad hLi
  rw [hL, integral_const_mul, integral_add hdiff.1 hJi] at hz
  have he : (∫ x, G v x) = -(∫ x, J v x) := by linarith only [hz]
  change HasDerivAt (fun t => ∫ x, F t x) (-(∫ x, J v x)) v
  rw [← he]
  exact hdiff.2

end Codimension
