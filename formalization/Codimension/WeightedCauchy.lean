module

public import Codimension.GaussianKernel
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic

public section

/-!
Weighted Cauchy--Schwarz for the posterior score calculation in Section 3.
The weighting measure is literally `μ.withDensity w`, allowing a positive
Gaussian heat density to be substituted without replacing the integral by a
finite approximation.
-/

open MeasureTheory
open scoped ENNReal

namespace Codimension

theorem posterior_score_cauchy {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (w : α → ℝ≥0∞) (score : α → ℝ) (disp : α → ℝ)
    (hscore : MemLp score 2 (μ.withDensity w))
    (hdisp : MemLp disp 2 (μ.withDensity w)) :
    |∫ x, score x * disp x ∂(μ.withDensity w)| ≤
      (∫ x, ‖score x‖ ^ (2 : ℝ) ∂(μ.withDensity w)) ^ ((1 : ℝ) / 2) *
        (∫ x, ‖disp x‖ ^ (2 : ℝ) ∂(μ.withDensity w)) ^ ((1 : ℝ) / 2) := by
  calc
    |∫ x, score x * disp x ∂(μ.withDensity w)| =
        ‖∫ x, score x * disp x ∂(μ.withDensity w)‖ := Real.norm_eq_abs _ |>.symm
    _ ≤ ∫ x, ‖score x * disp x‖ ∂(μ.withDensity w) := norm_integral_le_integral_norm _
    _ = ∫ x, ‖score x‖ * ‖disp x‖ ∂(μ.withDensity w) := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [norm_mul]
    _ ≤ _ := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (by simpa using hscore) (by simpa using hdisp)

/-- A version with explicit weighted-measure notation for Gaussian posterior use. -/
theorem gaussian_posterior_score_cauchy {α : Type*} [MeasurableSpace α]
    (base : Measure α) (heatDensity : α → ℝ≥0∞) (score : α → ℝ) (disp : α → ℝ)
    (hscore : MemLp score 2 (base.withDensity heatDensity))
    (hdisp : MemLp disp 2 (base.withDensity heatDensity)) :
    |∫ x, score x * disp x ∂(base.withDensity heatDensity)| ≤
      (∫ x, ‖score x‖ ^ (2 : ℝ) ∂(base.withDensity heatDensity)) ^ ((1 : ℝ) / 2) *
        (∫ x, ‖disp x‖ ^ (2 : ℝ) ∂(base.withDensity heatDensity)) ^ ((1 : ℝ) / 2) :=
  posterior_score_cauchy base heatDensity score disp hscore hdisp

/--
The normalized posterior-score form.  Choosing `heatDensity` with total mass
one turns the first factor into one, which is the Jensen/Cauchy step used for
the score of a Gaussian convolution.
-/
theorem posterior_score_mean_cauchy {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (w : α → ℝ≥0∞) (score : α → ℝ)
    (hscore : MemLp score 2 (μ.withDensity w))
    (hone : MemLp (fun _ : α ↦ (1 : ℝ)) 2 (μ.withDensity w)) :
    |∫ x, score x ∂(μ.withDensity w)| ≤
      ((μ.withDensity w).real Set.univ) ^ ((1 : ℝ) / 2) *
        (∫ x, ‖score x‖ ^ (2 : ℝ) ∂(μ.withDensity w)) ^ ((1 : ℝ) / 2) := by
  have h := posterior_score_cauchy μ w score (fun _ : α ↦ (1 : ℝ)) hscore hone
  simpa [mul_comm] using h

/-- The preceding bound when the weighted Gaussian posterior has been normalized to mass one. -/
theorem posterior_score_mean_cauchy_probability {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (score : α → ℝ)
    (hscore : MemLp score 2 ν) (hone : MemLp (fun _ : α ↦ (1 : ℝ)) 2 ν) :
    |∫ x, score x ∂ν| ≤ (∫ x, ‖score x‖ ^ (2 : ℝ) ∂ν) ^ ((1 : ℝ) / 2) := by
  have h := posterior_score_cauchy ν (fun _ : α ↦ 1) score (fun _ : α ↦ (1 : ℝ))
    (by simpa using hscore) (by simpa using hone)
  simpa [mul_comm] using h

end Codimension
