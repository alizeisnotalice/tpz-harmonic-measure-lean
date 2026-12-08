module

public import Codimension.ClockGradientIBP
import Codimension.IntegrableLaplacian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory Filter Function ContinuousLinearMap
open scoped Laplacian Gradient Topology Interval

namespace Codimension

theorem clockSmoothPos_close {ε s : ℝ} (hε : 0 < ε) :
    max 0 s - ε ≤ clockSmoothPos ε s := by
  by_cases hs : s ≤ ε
  · exact le_trans (sub_nonpos.mpr (max_le hε.le hs)) (clockSmoothPos_bounds (s := s) hε).1
  · have hεs : ε ≤ s := (lt_of_not_ge hs).le
    have hi : Continuous (fun u : ℝ => Real.smoothTransition (u/ε)) :=
      Real.smoothTransition.continuous.comp (continuous_id.div_const ε)
    have he : (∫ u in ε..s, Real.smoothTransition (u/ε)) = s-ε := by
      calc
        _ = ∫ _ in ε..s, (1:ℝ) := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [uIcc_of_le hεs] at hu
          exact Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr hu.1)
        _ = _ := by simp
    rw [max_eq_right (hε.le.trans hεs),clockSmoothPos,
      ← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable 0 ε)
        (hi.intervalIntegrable ε s),he]
    have hz := (clockSmoothPos_bounds (s := ε) hε).1
    change 0 ≤ ∫ u in 0..ε, Real.smoothTransition (u/ε) at hz
    linarith

theorem tendsto_clockSmoothPos (s : ℝ) :
    Tendsto (fun ε : ℝ => clockSmoothPos ε s) (𝓝[>] 0) (𝓝 (max 0 s)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun ε : ℝ => max 0 s-ε)
    (h := fun _ : ℝ => max 0 s)
  · have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := max 0 s)).sub ht
  · exact tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with ε hε
    exact clockSmoothPos_close hε
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with ε hε
    exact (clockSmoothPos_bounds hε).2

theorem integral_clockSmoothPos_tendsto {n : ℕ} {L k : Ambient n → ℝ}
    (hL : Continuous L) (hk : Continuous k) (hkc : HasCompactSupport k) :
    Tendsto (fun ε : ℝ => ∫ x, clockSmoothPos ε (L x) * k x) (𝓝[>] 0)
      (𝓝 (∫ x, max 0 (L x) * k x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun x => max 0 (L x)*‖k x‖)
  · exact Eventually.of_forall fun ε =>
      (((contDiff_clockSmoothPos ε).continuous.comp hL).mul hk).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with ε hε
    exact ae_of_all _ fun x => by
      simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (clockSmoothPos_bounds (s := L x) hε).1]
      exact mul_le_mul_of_nonneg_right (clockSmoothPos_bounds hε).2 (abs_nonneg _)
  · exact (((continuous_const.max hL).mul hk.norm).integrable_of_hasCompactSupport
      ((hkc.comp_left (g := norm) (norm_zero : ‖(0:ℝ)‖ = 0)).mul_left))
  · exact ae_of_all _ fun x => (tendsto_clockSmoothPos (L x)).mul tendsto_const_nhds

/-- Compact testing turns the smooth positive-part derivatives into the exact strict
indicator, including on the zero level of the logarithm. -/
theorem integral_clockSmoothPos_deriv_tendsto {n : ℕ} {L k : Ambient n → ℝ}
    (hL : Continuous L) (hk : Continuous k) (hkc : HasCompactSupport k) :
    Tendsto (fun ε : ℝ => ∫ x, Real.smoothTransition (L x/ε) * k x) (𝓝[>] 0)
      (𝓝 (∫ x, (if 0 < L x then 1 else 0) * k x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun x => ‖k x‖)
  · exact Eventually.of_forall fun ε =>
      ((Real.smoothTransition.continuous.comp (hL.div_const ε)).mul hk).aestronglyMeasurable
  · exact Eventually.of_forall fun ε => ae_of_all _ fun x => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  · exact hk.integrable_of_hasCompactSupport hkc |>.norm
  · exact ae_of_all _ fun x => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_deriv_clockSmoothPos_eq_indicator (L x)] with ε hε
      rw [(hasDerivAt_clockSmoothPos ε (L x)).deriv] at hε
      rw [hε])

/-- Positive-part integration by parts, with all three compactly
supported pairings obtained by dominated convergence. -/
theorem integral_positivePart_fderiv_gradient {n : ℕ} {L W V : Ambient n → ℝ}
    (hL : ContDiff ℝ 1 L) (hW : ContDiff ℝ 1 W) (hV : ContDiff ℝ 2 V)
    (hWc : HasCompactSupport W) (hVc : HasCompactSupport V) :
    (∫ x, (if 0 < L x then 1 else 0) * (W x * fderiv ℝ L x (gradient V x))) =
      -(∫ x, max 0 (L x) * (fderiv ℝ W x (gradient V x))) -
       (∫ x, max 0 (L x) * (W x * Δ V x)) := by
  let A := fun x => W x * fderiv ℝ L x (gradient V x)
  let B := fun x => fderiv ℝ W x (gradient V x)
  let C := fun x => W x * Δ V x
  have hG : Continuous (gradient V) :=
    (InnerProductSpace.toDual ℝ (Ambient n)).symm.continuous.comp
      (hV.continuous_fderiv (by norm_num))
  have hA : Continuous A :=
    hW.continuous.mul ((hL.continuous_fderiv (by norm_num)).clm_apply hG)
  have hB : Continuous B := (hW.continuous_fderiv (by norm_num)).clm_apply hG
  have hC : Continuous C := hW.continuous.mul (continuous_laplacian_of_contDiff_two hV)
  have hAc : HasCompactSupport A := hWc.mul_right
  have hBc : HasCompactSupport B := (hWc.fderiv (𝕜 := ℝ)).mono fun x hx =>
    fun hz => hx (by change (fderiv ℝ W x) (gradient V x) = 0; rw [hz, zero_apply])
  have hCc : HasCompactSupport C := hWc.mul_right
  have htA := integral_clockSmoothPos_deriv_tendsto hL.continuous hA hAc
  have htB := integral_clockSmoothPos_tendsto hL.continuous hB hBc
  have htC := integral_clockSmoothPos_tendsto hL.continuous hC hCc
  have htR := htB.neg.sub htC
  apply tendsto_nhds_unique htA
  apply htR.congr'
  apply Eventually.of_forall
  intro ε
  let P := fun x => clockSmoothPos ε (L x)
  have hP : ContDiff ℝ 1 P := ((contDiff_clockSmoothPos ε).of_le (by simp)).comp hL
  have hpair := integral_fderiv_gradient_eq_neg_laplacian_mul (hW.mul hP) hV hWc.mul_right hVc
  have hE (x : Ambient n) :
      fderiv ℝ (fun y => W y * P y) x (gradient V x) =
        Real.smoothTransition (L x/ε) * A x + P x * B x := by
    have dW := ((hW.differentiable (by norm_num)) x).hasFDerivAt
    have dL := ((hL.differentiable (by norm_num)) x).hasFDerivAt
    have dP := (hasDerivAt_clockSmoothPos ε (L x)).comp_hasFDerivAt x dL
    change fderiv ℝ (fun y => W y * clockSmoothPos ε (L y)) x (gradient V x) = _
    have hh := (dW.mul dP).fderiv
    change fderiv ℝ (fun y => W y * clockSmoothPos ε (L y)) x = _ at hh
    rw [hh]
    simp only [add_apply,smul_apply,smul_eq_mul,A,B,P,Function.comp_apply]
    ring
  change (∫ x, fderiv ℝ (fun y => W y * P y) x (gradient V x)) =
    -(∫ x, W x * P x * Δ V x) at hpair
  simp_rw [hE] at hpair
  have hSA : Integrable (fun x => Real.smoothTransition (L x/ε)*A x) :=
    ((Real.smoothTransition.continuous.comp (hL.continuous.div_const ε)).mul hA
      ).integrable_of_hasCompactSupport hAc.mul_left
  have hPB : Integrable (fun x => P x*B x) :=
    (hP.continuous.mul hB).integrable_of_hasCompactSupport hBc.mul_left
  rw [integral_add hSA hPB] at hpair
  have heq : (∫ x, W x * P x * Δ V x) = ∫ x, P x * C x :=
    integral_congr_ae (ae_of_all _ fun x => by dsimp only [C]; ring)
  rw [heq] at hpair
  change -(∫ x, P x * B x) - (∫ x, P x * C x) =
    ∫ x, Real.smoothTransition (L x/ε)*A x
  linarith

end Codimension
