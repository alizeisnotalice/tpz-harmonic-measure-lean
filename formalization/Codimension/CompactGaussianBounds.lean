module

public import Codimension.GaussianConvolution
import Mathlib.Tactic

@[expose] public section

/-! Compact-source radial Gaussian bounds, the pointwise input to tail control. -/

open MeasureTheory Set

namespace Codimension

/-- A support point in the radius-`R` ball gives the lower Gaussian tail bound. -/
theorem gaussianHeatKernel_lower_of_norm_le {n : ℕ} {v R : ℝ} (hv : 0 < v)
    {x y : Ambient n} (hy : ‖y‖ ≤ R) :
    (2 * Real.pi * v) ^ (-((n : ℝ) / 2)) *
      Real.exp (-((‖x‖ + R) ^ 2 / 2) / v) ≤ gaussianHeatKernel n v (x - y) := by
  have hsum : ‖x‖ + ‖y‖ ≤ ‖x‖ + R := by linarith
  have hnorm : ‖x - y‖ ≤ ‖x‖ + R := (norm_sub_le _ _).trans hsum
  have hR : 0 ≤ R := (norm_nonneg y).trans hy
  have hsq : ‖x - y‖ ^ 2 ≤ (‖x‖ + R) ^ 2 := by
    exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) hR)).mpr hnorm
  have harg : -((‖x‖ + R) ^ 2 / 2) / v ≤ -(‖x - y‖ ^ 2 / 2) / v := by
    apply div_le_div_of_nonneg_right _ hv.le
    linarith
  unfold gaussianHeatKernel
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg)
    (Real.rpow_nonneg (by positivity) _)

/-- The reverse triangle inequality gives the matching radial upper tail bound. -/
theorem gaussianHeatKernel_upper_of_norm_le {n : ℕ} {v R : ℝ} (hv : 0 < v)
    {x y : Ambient n} (hy : ‖y‖ ≤ R) :
    gaussianHeatKernel n v (x - y) ≤
      (2 * Real.pi * v) ^ (-((n : ℝ) / 2)) *
        Real.exp (-((max (‖x‖ - R) 0) ^ 2 / 2) / v) := by
  have hrad : max (‖x‖ - R) 0 ≤ ‖x - y‖ := by
    apply max_le
    · have hx : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
        calc
          ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
          _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
      linarith
    · exact norm_nonneg _
  have hsq : (max (‖x‖ - R) 0) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    exact (sq_le_sq₀ (le_max_right _ _) (norm_nonneg _)).mpr hrad
  have harg : -(‖x - y‖ ^ 2 / 2) / v ≤ -((max (‖x‖ - R) 0) ^ 2 / 2) / v := by
    apply div_le_div_of_nonneg_right _ hv.le
    linarith
  unfold gaussianHeatKernel
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg)
    (Real.rpow_nonneg (by positivity) _)

/-- Integrating the pointwise lower tail estimate over a finite compactly supported source. -/
theorem gaussianConvolution_lower_of_ae_norm_le {n : ℕ} (μ : Measure (Ambient n))
    [IsFiniteMeasure μ] {v R : ℝ} (hv : 0 < v) {x : Ambient n}
    (hsupp : ∀ᵐ y ∂μ, ‖y‖ ≤ R) :
    (2 * Real.pi * v) ^ (-((n : ℝ) / 2)) *
        Real.exp (-((‖x‖ + R) ^ 2 / 2) / v) * μ.real univ ≤
      gaussianConvolution μ v x := by
  let c : ℝ := (2 * Real.pi * v) ^ (-((n : ℝ) / 2)) *
    Real.exp (-((‖x‖ + R) ^ 2 / 2) / v)
  have hc : Integrable (fun _ : Ambient n => c) μ := integrable_const c
  have hk : Integrable (fun y => gaussianHeatKernel n v (x - y)) μ :=
    gaussianHeatKernel_translate_integrable μ hv x
  have hpoint : (fun _ : Ambient n => c) ≤ᵐ[μ]
      fun y => gaussianHeatKernel n v (x - y) :=
    hsupp.mono fun y hy => gaussianHeatKernel_lower_of_norm_le hv hy
  have h := integral_mono_ae hc hk hpoint
  rw [integral_const] at h
  simp only [smul_eq_mul] at h
  simpa [c, gaussianConvolution, mul_comm] using h

/-- The lower convolution tail bound with compact support stated as a null complement. -/
theorem gaussianConvolution_lower_of_closedBall_compl_eq_zero {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] {v R : ℝ} (hv : 0 < v)
    {x : Ambient n} (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    (2 * Real.pi * v) ^ (-((n : ℝ) / 2)) *
        Real.exp (-((‖x‖ + R) ^ 2 / 2) / v) * μ.real univ ≤
      gaussianConvolution μ v x := by
  apply gaussianConvolution_lower_of_ae_norm_le μ hv
  filter_upwards [mem_ae_iff.mpr hsupp] with y hy
  simpa [Metric.mem_closedBall, dist_zero_right] using hy

set_option maxHeartbeats 800000 in
/-- Integrating the pointwise upper tail estimate over a finite compactly supported source. -/
theorem gaussianConvolution_upper_of_ae_norm_le {n : ℕ} (μ : Measure (Ambient n))
    [IsFiniteMeasure μ] {v R : ℝ} (hv : 0 < v) {x : Ambient n}
    (hsupp : ∀ᵐ y ∂μ, ‖y‖ ≤ R) :
    gaussianConvolution μ v x ≤
      (2 * Real.pi * v) ^ (-((n : ℝ) / 2)) *
        Real.exp (-((max (‖x‖ - R) 0) ^ 2 / 2) / v) * μ.real univ := by
  let c : ℝ := (2 * Real.pi * v) ^ (-((n : ℝ) / 2)) *
    Real.exp (-((max (‖x‖ - R) 0) ^ 2 / 2) / v)
  have hk : Integrable (fun y => gaussianHeatKernel n v (x - y)) μ :=
    gaussianHeatKernel_translate_integrable μ hv x
  have hc : Integrable (fun _ : Ambient n => c) μ := integrable_const c
  have hpoint : (fun y => gaussianHeatKernel n v (x - y)) ≤ᵐ[μ]
      (fun _ : Ambient n => c) :=
    hsupp.mono fun y hy => gaussianHeatKernel_upper_of_norm_le hv hy
  have h := integral_mono_ae hk hc hpoint
  rw [integral_const] at h
  simp only [smul_eq_mul] at h
  simpa [c, gaussianConvolution, mul_comm] using h

set_option maxHeartbeats 800000 in
/-- The upper convolution tail bound with compact support stated as a null complement. -/
theorem gaussianConvolution_upper_of_closedBall_compl_eq_zero {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] {v R : ℝ} (hv : 0 < v)
    {x : Ambient n} (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    gaussianConvolution μ v x ≤
      (2 * Real.pi * v) ^ (-((n : ℝ) / 2)) *
        Real.exp (-((max (‖x‖ - R) 0) ^ 2 / 2) / v) * μ.real univ := by
  apply gaussianConvolution_upper_of_ae_norm_le μ hv
  filter_upwards [mem_ae_iff.mpr hsupp] with y hy
  simpa [Metric.mem_closedBall, dist_zero_right] using hy

/-- A positive quantity bounded below by `c exp(-q)` and above by `c` has quadratic log growth. -/
theorem abs_log_le_of_mul_exp_neg_le_le {c q r : ℝ} (hc : 0 < c) (hq : 0 ≤ q)
    (hr : 0 < r) (hlower : c * Real.exp (-q) ≤ r) (hupper : r ≤ c) :
    |Real.log r| ≤ |Real.log c| + q := by
  have hce : 0 < c * Real.exp (-q) := mul_pos hc (Real.exp_pos _)
  have hloglower : Real.log c - q ≤ Real.log r := by
    have h := Real.strictMonoOn_log.monotoneOn (show c * Real.exp (-q) ∈ Ioi 0 from hce)
      (show r ∈ Ioi 0 from hr) hlower
    rwa [Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp] at h
  have hlogupper : Real.log r ≤ Real.log c :=
    Real.strictMonoOn_log.monotoneOn (show r ∈ Ioi 0 from hr)
      (show c ∈ Ioi 0 from hc) hupper
  apply abs_le.mpr
  constructor
  · calc
      -(|Real.log c| + q) ≤ Real.log c - q := by linarith [neg_abs_le (Real.log c)]
      _ ≤ Real.log r := hloglower
  · calc
      Real.log r ≤ Real.log c := hlogupper
      _ ≤ |Real.log c| + q := by linarith [le_abs_self (Real.log c)]

set_option maxHeartbeats 800000 in
/-- A nonzero finite source in a radius-`R` ball has a Gaussian-quadratic logarithmic tail. -/
theorem gaussianConvolution_abs_log_le_of_closedBall_compl_eq_zero {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {v R : ℝ} (hv : 0 < v)
    {x : Ambient n} (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    |Real.log (gaussianConvolution μ v x)| ≤
      |Real.log ((2 * Real.pi * v) ^ (-((n : ℝ) / 2)) * μ.real univ)| +
        ((‖x‖ + R) ^ 2 / 2) / v := by
  let c : ℝ := (2 * Real.pi * v) ^ (-((n : ℝ) / 2)) * μ.real univ
  let q : ℝ := ((‖x‖ + R) ^ 2 / 2) / v
  have hp : 0 < (2 * Real.pi * v) ^ (-((n : ℝ) / 2)) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hm : 0 < μ.real univ := by
    change 0 < (μ univ).toReal
    exact ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hμ).ne' (measure_lt_top μ univ).ne
  have hc : 0 < c := mul_pos hp hm
  have hq : 0 ≤ q := by
    dsimp [q]
    exact div_nonneg (by positivity) hv.le
  have hlower : c * Real.exp (-q) ≤ gaussianConvolution μ v x := by
    calc
      c * Real.exp (-q) =
          (2 * Real.pi * v) ^ (-((n : ℝ) / 2)) *
            Real.exp (-((‖x‖ + R) ^ 2 / 2) / v) * μ.real univ := by
          simp only [c, q]
          ring_nf
      _ ≤ gaussianConvolution μ v x :=
        gaussianConvolution_lower_of_closedBall_compl_eq_zero μ hv hsupp
  have hu : 0 ≤ ((max (‖x‖ - R) 0) ^ 2 / 2) / v := by
    exact div_nonneg (by positivity) hv.le
  have hexp : Real.exp (-(((max (‖x‖ - R) 0) ^ 2 / 2) / v)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  have hupper : gaussianConvolution μ v x ≤ c := by
    calc
      gaussianConvolution μ v x ≤
          (2 * Real.pi * v) ^ (-((n : ℝ) / 2)) *
            Real.exp (-((max (‖x‖ - R) 0) ^ 2 / 2) / v) * μ.real univ :=
        gaussianConvolution_upper_of_closedBall_compl_eq_zero μ hv hsupp
      _ = c * Real.exp (-(((max (‖x‖ - R) 0) ^ 2 / 2) / v)) := by
        simp only [c]
        ring_nf
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left hexp hc.le
      _ = c := mul_one _
  have hr : 0 < gaussianConvolution μ v x := gaussianConvolution_pos μ hμ hv x
  simpa [c, q] using abs_log_le_of_mul_exp_neg_le_le hc hq hr hlower hupper

end Codimension
