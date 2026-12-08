module

public import Codimension.RetainedHeightPowers
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Filter Function
open scoped Topology Laplacian Convolution

namespace Codimension

noncomputable def clockRadialProfile (s : ℝ) : ℝ := Real.smoothTransition (1-s)

noncomputable def clockUnitKernel (n : ℕ) (z : Ambient n) : ℝ :=
  clockRadialProfile (‖z‖^2)

noncomputable def clockKernelMass (n : ℕ) : ℝ := ∫ z, clockUnitKernel n z

noncomputable def clockRadialKernel (n : ℕ) (r : ℝ) (z : Ambient n) : ℝ :=
  ((r^n * clockKernelMass n)⁻¹) * clockUnitKernel n (r⁻¹ • z)

theorem clockRadialProfile_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) clockRadialProfile :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem clockRadialProfile_zero {s : ℝ} (hs : 1 ≤ s) : clockRadialProfile s = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)

theorem clockUnitKernel_contDiff (n : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (clockUnitKernel n) :=
  clockRadialProfile_contDiff.comp (contDiff_norm_sq ℝ)

theorem clockUnitKernel_tsupport (n : ℕ) :
    tsupport (clockUnitKernel n) ⊆ Metric.closedBall (0 : Ambient n) 1 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  by_contra hf
  have hnorm : 1 < ‖z‖ := by simpa using hf
  exact (mem_support.mp hz) (clockRadialProfile_zero (by nlinarith [norm_nonneg z]))

theorem clockUnitKernel_hasCompactSupport (n : ℕ) : HasCompactSupport (clockUnitKernel n) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (clockUnitKernel_tsupport n)

theorem clockKernelMass_pos (n : ℕ) : 0 < clockKernelMass n := by
  have hc := (clockUnitKernel_contDiff n).continuous
  apply integral_pos_of_integrable_nonneg_ne_zero (x := (0:Ambient n)) hc
    (hc.integrable_of_hasCompactSupport (clockUnitKernel_hasCompactSupport n))
  · exact fun _ => Real.smoothTransition.nonneg _
  · have h : clockUnitKernel n (0 : Ambient n) = 1 := by
      change Real.smoothTransition (1 - ‖(0 : Ambient n)‖^2) = 1
      simp only [norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),sub_zero]
      exact Real.smoothTransition.one_of_one_le le_rfl
    rw [h]
    norm_num

theorem clockRadialKernel_contDiff (n : ℕ) (r : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (clockRadialKernel n r) :=
  contDiff_const.mul ((clockUnitKernel_contDiff n).comp (by fun_prop))

theorem clockRadialKernel_nonneg (n : ℕ) {r : ℝ} (hr : 0 < r) (z : Ambient n) :
    0 ≤ clockRadialKernel n r z :=
  mul_nonneg (inv_nonneg.mpr (mul_nonneg (pow_nonneg hr.le _) (clockKernelMass_pos n).le))
    (Real.smoothTransition.nonneg _)

theorem clockRadialKernel_zero_of_le_norm {n : ℕ} {r : ℝ} (hr : 0 < r)
    {z : Ambient n} (hz : r ≤ ‖z‖) : clockRadialKernel n r z = 0 := by
  have hnorm : 1 ≤ ‖r⁻¹ • z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    simpa only [div_eq_mul_inv,mul_comm] using (one_le_div hr).mpr hz
  have hk : clockUnitKernel n (r⁻¹ • z) = 0 :=
    clockRadialProfile_zero (by nlinarith)
  rw [clockRadialKernel,hk,mul_zero]

theorem clockRadialKernel_hasCompactSupport {n : ℕ} {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (clockRadialKernel n r) := by
  apply (isCompact_closedBall (0:Ambient n) r).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  by_contra hzb
  have hNorm : r ≤ ‖z‖ := le_of_lt (by simpa using hzb)
  exact (mem_support.mp hz) (clockRadialKernel_zero_of_le_norm hr hNorm)

theorem clockRadialKernel_integral_one {n : ℕ} {r : ℝ} (hr : 0 < r) :
    (∫ z, clockRadialKernel n r z) = 1 := by
  rw [show (fun z => clockRadialKernel n r z) = fun z =>
    (r^n*clockKernelMass n)⁻¹ * clockUnitKernel n (r⁻¹ • z) from rfl,
    integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume (clockUnitKernel n) hr.le]
  simp only [finrank_euclideanSpace_fin,smul_eq_mul]
  change (r^n*clockKernelMass n)⁻¹ * (r^n*clockKernelMass n) = 1
  exact inv_mul_cancel₀ (mul_pos (pow_pos hr _) (clockKernelMass_pos n)).ne'

/-- Convolution in a harmonic ball reproduces the unsmoothed value.
The radius is compared to a strictly larger closed ball for localization. -/
theorem integral_clockRadialKernel_mul_harmonic {n : ℕ} {f : Ambient n → ℝ}
    {U : Set (Ambient n)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U)
    {x : Ambient n} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hBall : Metric.closedBall x R ⊆ U)
    (hH : ∀ y ∈ U, Δ f y = 0) :
    (∫ y, clockRadialKernel n r (x-y) * f y) = f x := by
  let R₀ := (r+R)/2
  have hr₀ : r < R₀ := by dsimp [R₀]; linarith
  have hr₀R : R₀ < R := by dsimp [R₀]; linarith
  let R₁ := (R₀+R)/2
  have hR₀₁ : R₀ < R₁ := by dsimp [R₁]; linarith
  have hR₁R : R₁ < R := by dsimp [R₁]; linarith
  have hr₁ := hr₀.trans hR₀₁
  obtain ⟨g,hg,hgc,hge⟩ := exists_smooth_compact_eqOn_closedBall (hr.trans hr₁) hR₁R hU hBall hf
  have hgH (y : Ambient n) (hy : y ∈ Metric.closedBall x R₀) : Δ g y = 0 := by
    have hy' := Metric.closedBall_subset_ball hR₀₁ hy
    have heq : g =ᶠ[𝓝 y] f := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy'] with z hz
      exact hge (Metric.ball_subset_closedBall hz)
    exact (InnerProductSpace.laplacian_congr_nhds heq).eq_of_nhds.trans
      (hH y (hBall (Metric.closedBall_subset_closedBall hr₀R.le hy)))
  have hAvg := integral_radial_profile_harmonic (hg.of_le (by simp)) hgc hr hr₀ hgH
    (clockRadialProfile_contDiff.of_le (by simp)) (fun _ hs => clockRadialProfile_zero hs)
  have hpoint : g x = f x := hge (Metric.mem_closedBall_self ((hr.trans hr₁).le))
  let J := fun z : Ambient n => clockRadialKernel n r (-z) * f (x+z)
  have hJ : (∫ y, clockRadialKernel n r (x-y)*f y) = ∫ z, J z := by
    rw [← integral_add_left_eq_self x (μ := volume)
      (f := fun y : Ambient n => clockRadialKernel n r (x-y)*f y)]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by dsimp [J]; rw [sub_add_eq_sub_sub,sub_self,zero_sub]
  have hscale : r^n * (∫ z, J (r • z)) = ∫ z, J z := by
    have h := Measure.integral_comp_smul_of_nonneg volume J r (hR := hr.le)
    rw [finrank_euclideanSpace_fin,smul_eq_mul] at h
    rw [h,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),one_mul]
  have hJscale (z : Ambient n) :
      J (r • z) = (r^n*clockKernelMass n)⁻¹ * (clockUnitKernel n z * g (x+r • z)) := by
    have heven : clockUnitKernel n (-(z)) = clockUnitKernel n z := by
      simp only [clockUnitKernel,norm_neg]
    have hbase : clockUnitKernel n (r⁻¹ • -(r • z)) = clockUnitKernel n z := by
      rwa [smul_neg,inv_smul_smul₀ hr.ne']
    simp only [J,clockRadialKernel,hbase,mul_assoc]
    by_cases hz : ‖z‖ ≤ 1
    · have hy : x+r • z ∈ Metric.closedBall x R₁ := by
        rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
          Real.norm_eq_abs,abs_of_pos hr]
        exact (mul_le_of_le_one_right hr.le hz).trans hr₁.le
      rw [hge hy]
    · have hk : clockUnitKernel n z = 0 :=
        clockRadialProfile_zero (by nlinarith [lt_of_not_ge hz,norm_nonneg z])
      rw [hk,zero_mul,zero_mul]
  simp_rw [hJscale] at hscale
  rw [integral_const_mul] at hscale
  change (∫ z, clockUnitKernel n z * g (x+r • z)) =
    clockKernelMass n * g x at hAvg
  rw [hAvg,hpoint] at hscale
  rw [hJ,← hscale]
  field_simp [hr.ne',(clockKernelMass_pos n).ne']

end Codimension
