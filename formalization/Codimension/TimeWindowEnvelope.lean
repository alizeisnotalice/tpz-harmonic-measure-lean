module

public import Codimension.CompactGaussianBounds
public import Codimension.GaussianTimeDerivative
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Filter Set

namespace Codimension

/-- The compact-source radial tail has a fixed Gaussian decay after losing a factor two. -/
theorem sq_max_sub_nonneg_ge_half_sub_sq {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) :
    r ^ 2 / 2 - R ^ 2 ≤ (max (r - R) 0) ^ 2 := by
  by_cases h : r ≤ R
  · rw [max_eq_right (by linarith)]
    nlinarith
  · rw [max_eq_left (by linarith)]
    nlinarith [sq_nonneg (r - 2 * R)]

/-- The radial exponential tail is uniformly Gaussian on the time window
`[v/2, 2v]`. -/
theorem exp_neg_sq_max_sub_div_le_timeWindow {v t R r : ℝ} (hv : 0 < v)
    (ht₀ : v / 2 ≤ t) (ht₁ : t ≤ 2 * v) (hR : 0 ≤ R) (hr : 0 ≤ r) :
    Real.exp (-((max (r - R) 0) ^ 2 / 2) / t) ≤
      Real.exp (R ^ 2 / (4 * v)) * Real.exp (-(r ^ 2 / (8 * v))) := by
  let a := max (r - R) 0
  have ht : 0 < t := by linarith
  have hrad : r ^ 2 / 2 - R ^ 2 ≤ a ^ 2 :=
    sq_max_sub_nonneg_ge_half_sub_sq hr hR
  have hrad' : r ^ 2 - 2 * R ^ 2 ≤ 2 * a ^ 2 := by linarith
  have hstep₁ : t * (r ^ 2 - 2 * R ^ 2) ≤ t * (2 * a ^ 2) :=
    mul_le_mul_of_nonneg_left hrad' ht.le
  have hstep₂ : t * (2 * a ^ 2) ≤ (2 * v) * (2 * a ^ 2) :=
    mul_le_mul_of_nonneg_right ht₁ (by positivity)
  have harg : -((a ^ 2 / 2) / t) ≤ R ^ 2 / (4 * v) - r ^ 2 / (8 * v) := by
    field_simp [hv.ne', ht.ne']
    nlinarith [hstep₁.trans hstep₂]
  calc
    Real.exp (-((max (r - R) 0) ^ 2 / 2) / t) = Real.exp (-(a ^ 2 / 2) / t) := by rfl
    _ ≤ Real.exp (R ^ 2 / (4 * v) - r ^ 2 / (8 * v)) := by
      apply Real.exp_le_exp.mpr
      convert harg using 1 <;> ring
    _ = Real.exp (R ^ 2 / (4 * v)) * Real.exp (-(r ^ 2 / (8 * v))) := by
      rw [Real.exp_sub, Real.exp_neg, div_eq_mul_inv]

set_option maxHeartbeats 800000 in
/-- A compact finite source is dominated, uniformly for `t ∈ [v/2,2v]`, by
an explicit fixed Gaussian in the spatial variable. -/
theorem gaussianConvolution_le_timeWindow_envelope {n : ℕ} (μ : Measure (Ambient n))
    [IsFiniteMeasure μ] {v t R : ℝ} (hv : 0 < v) (ht₀ : v / 2 ≤ t)
    (ht₁ : t ≤ 2 * v) (hR : 0 ≤ R)
    {x : Ambient n} (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    gaussianConvolution μ t x ≤
      (Real.pi * v) ^ (-((n : ℝ) / 2)) * Real.exp (R ^ 2 / (4 * v)) * μ.real univ *
        Real.exp (-(‖x‖ ^ 2 / (8 * v))) := by
  have ht : 0 < t := by linarith
  have hraw := gaussianConvolution_upper_of_closedBall_compl_eq_zero μ ht (x := x) hsupp
  have hP : (2 * Real.pi * t) ^ (-((n : ℝ) / 2)) ≤
      (Real.pi * v) ^ (-((n : ℝ) / 2)) := gaussian_prefactor_le_of_half_le hv ht₀
  have hE : Real.exp (-((max (‖x‖ - R) 0) ^ 2 / 2) / t) ≤
      Real.exp (R ^ 2 / (4 * v)) * Real.exp (-(‖x‖ ^ 2 / (8 * v))) :=
    exp_neg_sq_max_sub_div_le_timeWindow hv ht₀ ht₁ hR (norm_nonneg x)
  have hPt : 0 ≤ (2 * Real.pi * t) ^ (-((n : ℝ) / 2)) :=
    Real.rpow_nonneg (by positivity) _
  have hPv : 0 ≤ (Real.pi * v) ^ (-((n : ℝ) / 2)) :=
    Real.rpow_nonneg (by positivity) _
  have hEt : 0 ≤ Real.exp (-((max (‖x‖ - R) 0) ^ 2 / 2) / t) := (Real.exp_pos _).le
  have hm : 0 ≤ μ.real univ := measureReal_nonneg
  have hPE :
      (2 * Real.pi * t) ^ (-((n : ℝ) / 2)) *
          Real.exp (-((max (‖x‖ - R) 0) ^ 2 / 2) / t) ≤
        (Real.pi * v) ^ (-((n : ℝ) / 2)) *
          (Real.exp (R ^ 2 / (4 * v)) * Real.exp (-(‖x‖ ^ 2 / (8 * v)))) := by
    calc
      _ ≤ (Real.pi * v) ^ (-((n : ℝ) / 2)) *
          Real.exp (-((max (‖x‖ - R) 0) ^ 2 / 2) / t) :=
        mul_le_mul_of_nonneg_right hP hEt
      _ ≤ _ := mul_le_mul_of_nonneg_left hE hPv
  calc
    gaussianConvolution μ t x ≤
        (2 * Real.pi * t) ^ (-((n : ℝ) / 2)) *
          Real.exp (-((max (‖x‖ - R) 0) ^ 2 / 2) / t) * μ.real univ := hraw
    _ ≤ ((Real.pi * v) ^ (-((n : ℝ) / 2)) *
          (Real.exp (R ^ 2 / (4 * v)) * Real.exp (-(‖x‖ ^ 2 / (8 * v)))) * μ.real univ) :=
      mul_le_mul_of_nonneg_right hPE hm
    _ = _ := by ring

/-- The real radial Gaussian on a finite-dimensional Euclidean space is integrable. -/
theorem integrable_exp_neg_mul_norm_sq {n : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Ambient n => Real.exp (-a * ‖x‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := Ambient n) (b := (a : ℂ)) (by simpa using ha) 0 (0 : Ambient n)
  have hn := h.norm
  simp only [← Complex.ofReal_pow] at hn
  simpa only [Complex.norm_exp, Complex.add_re, Complex.neg_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, inner_zero_left, mul_zero, sub_zero, zero_mul, add_zero]
    using hn

/-- The explicit time-window density envelope is integrable with respect to volume. -/
theorem integrable_timeWindow_gaussian_envelope {n : ℕ} {v R : ℝ} (hv : 0 < v)
    (mass : ℝ) :
    Integrable (fun x : Ambient n =>
      (Real.pi * v) ^ (-((n : ℝ) / 2)) * Real.exp (R ^ 2 / (4 * v)) * mass *
        Real.exp (-(‖x‖ ^ 2 / (8 * v)))) := by
  have h := (integrable_exp_neg_mul_norm_sq (n := n) (show 0 < 1 / (8 * v) by positivity)).const_mul
    ((Real.pi * v) ^ (-((n : ℝ) / 2)) * Real.exp (R ^ 2 / (4 * v)) * mass)
  convert h using 1
  funext x
  congr 1 <;> ring

end Codimension
