module

public import Codimension.CompactEntropyDerivative
public import Codimension.IntegrableLaplacian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section

/-! The integrated first de Bruijn identity for a compact finite source. -/

open MeasureTheory
open scoped Laplacian

namespace Codimension

theorem mul_laplacian_log_eq_laplacian_sub_fisher {n : ℕ} {f : Ambient n → ℝ}
    (hf : ContDiff ℝ 2 f) (hpos : ∀ x, 0 < f x) (x : Ambient n) :
    f x * Δ (fun y => Real.log (f y)) x = Δ f x - ‖gradient f x‖ ^ 2 / f x := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let df := fderiv ℝ f x
  have hlog : ContDiff ℝ 2 (fun y => Real.log (f y)) := hf.log fun y => (hpos y).ne'
  have hD (y : Ambient n) : HasFDerivAt f (fderiv ℝ f y) y :=
    (hf.differentiable (by norm_num) y).hasFDerivAt
  have hD₂ : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hf).2.2.differentiable
      (by norm_num) x |>.hasFDerivAt
  have he := laplacian_mul_log (Filter.Eventually.of_forall fun y => (hD y).differentiableAt)
    (hD x) hD₂ (hpos x)
  have hp := laplacian_mul_l2 f (fun y => Real.log (f y)) (x := x) hf hlog
  have hlogD := ((hD x).log (hpos x).ne').fderiv
  change Δ (fun y => f y * Real.log (f y)) x =
    f x * Δ (fun y => Real.log (f y)) x + Real.log (f x) * Δ f x +
      2 * (∑ i, df (b i) * fderiv ℝ (fun y => Real.log (f y)) x (b i)) at hp
  rw [hlogD] at hp
  have hsum :
      (∑ i, df (b i) * ((f x)⁻¹ • df) (b i)) = (f x)⁻¹ * ‖df‖ ^ 2 := by
    rw [b.norm_dual, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_apply, smul_eq_mul]; ring
  have hnorm : ‖gradient f x‖ = ‖df‖ := by
    simp only [df, ← toDual_gradient (𝕜 := ℝ), (InnerProductSpace.toDual ℝ (Ambient n)).norm_map]
  rw [hsum] at hp
  rw [hnorm] at he ⊢
  rw [div_eq_mul_inv] at he ⊢
  linear_combination he - hp

/-- The mean trace of the negative log-Hessian equals the Fisher information
for the compact finite Gaussian source. -/
theorem integral_gaussianConvolution_mul_neg_laplacian_log_eq_fisher
    {n : ℕ} (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {v R : ℝ} (hv : 0 < v) (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    (∫ x : Ambient n, gaussianConvolution μ v x *
      (-(Δ (fun y => Real.log (gaussianConvolution μ v y))) x)) =
      ∫ x : Ambient n, ‖gradient (gaussianConvolution μ v) x‖ ^ 2 /
        gaussianConvolution μ v x := by
  let ρ := gaussianConvolution μ v
  let F (x : Ambient n) := ‖gradient ρ x‖ ^ 2 / ρ x
  have hρ := contDiff_two_gaussianConvolution μ hv
  obtain ⟨⟨hDensity, hGrad, hLap⟩, _, _, hF, _, _⟩ :=
    gaussianEntropy_integrability_and_derivative_of_compactSource μ hμ hv hR hsupp
  have hζ : (fun x => ρ x * (-(Δ (fun y => Real.log (ρ y))) x)) =
      fun x => F x - Δ ρ x := by
    funext x
    have h := mul_laplacian_log_eq_laplacian_sub_fisher hρ (gaussianConvolution_pos μ hμ hv) x
    change ρ x * (-(Δ (fun y => Real.log (ρ y)) x)) = _
    rw [mul_neg, h]
    ring
  change (∫ x, ρ x * (-(Δ (fun y => Real.log (ρ y))) x)) = ∫ x, F x
  have hF' : Integrable F := hF
  have hLap' : Integrable (Δ ρ) := hLap
  rw [hζ, integral_sub hF' hLap', integral_laplacian_eq_zero_of_integrable hρ hDensity hGrad hLap',
    sub_zero]

/-- At every positive time for a nonzero finite source carried by a closed
ball, the derivative of `∫ ρ log ρ` is minus half the Fisher information. -/
theorem hasDerivAt_gaussianEntropyIntegral_eq_neg_half_fisher_of_compactSource
    {n : ℕ} (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {v R : ℝ} (hv : 0 < v) (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    HasDerivAt (fun t => ∫ x : Ambient n,
      gaussianConvolution μ t x * Real.log (gaussianConvolution μ t x))
      (-(∫ x : Ambient n, ‖gradient (gaussianConvolution μ v) x‖ ^ 2 /
        gaussianConvolution μ v x) / 2) v := by
  let ρ := gaussianConvolution μ v
  let H (x : Ambient n) := ρ x * Real.log (ρ x)
  let G (x : Ambient n) := ((Δ ρ) x / 2) * (Real.log (ρ x) + 1)
  let F (x : Ambient n) := ‖gradient ρ x‖ ^ 2 / ρ x
  obtain ⟨_, hH, hDH, hF, hG, hderiv⟩ :=
    gaussianEntropy_integrability_and_derivative_of_compactSource μ hμ hv hR hsupp
  have hρ := contDiff_two_gaussianConvolution μ hv
  have hs : ContDiff ℝ 2 H := hρ.mul (hρ.log fun x => (gaussianConvolution_pos μ hμ hv x).ne')
  have hform : Δ H = fun x => 2 * G x + F x := by
    funext x
    have hpoint : G x = ((Δ H) x - F x) / 2 :=
      (hasDerivAt_gaussianConvolution_mul_log μ hμ hv x).unique
        (gaussianConvolution_entropy_heat_identity μ hμ hv x)
    have hx : (Δ H) x = 2 * G x + F x := by linarith only [hpoint]
    exact hx
  have hG' : Integrable G := hG
  have hLap : Integrable (Δ H) := by
    rw [hform]
    exact (hG'.const_mul 2).add hF
  have hzero := integral_laplacian_eq_zero_of_integrable hs hH hDH hLap
  rw [hform, integral_add (hG'.const_mul 2) hF, integral_const_mul] at hzero
  have hvalue : (∫ x, G x) = -(∫ x, F x) / 2 := by linarith only [hzero]
  change HasDerivAt _ (-(∫ x, F x) / 2) v
  rw [← hvalue]
  exact hderiv

end Codimension
