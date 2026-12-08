module

public import Codimension.NewtonPotentialHarmonic
public import Codimension.StoppedDynkin
import Codimension.SmoothLocalization
import Mathlib.Tactic

@[expose] public section

/-! Harmonic mean identity at the center of a ball for the concrete exit law. -/

open MeasureTheory Set Filter Harmonic InnerProductSpace
open scoped ENNReal Laplacian Topology

namespace Codimension

/-- The centered Brownian exit distribution averages a locally smooth
harmonic function to its value at the center. The larger ball provides
a smooth compactly supported localization of the test function. -/
theorem integral_harmonicMeasure_ball_eq_of_harmonic {n : ℕ} (hn : 0 < n)
    {x : Ambient n} {r R : ℝ} (hr : 0 < r) (hrR : r < R) {U : Set (Ambient n)}
    (hU : IsOpen U) (hball : Metric.closedBall x R ⊆ U) {f : Ambient n → ℝ}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U)
    (hh : HarmonicOnNhd f (Metric.ball x r)) :
    (∫ y, f y ∂harmonicMeasure (Metric.ball x r) x) = f x := by
  let B := Metric.ball x r
  have hB : IsOpen B := Metric.isOpen_ball
  have hb : Bornology.IsBounded B := Metric.isBounded_ball
  have hx : x ∈ B := Metric.mem_ball_self hr
  obtain ⟨g, hg, hc, heq⟩ := exists_smooth_compact_eqOn_closedBall hr hrR hU hball hf
  have hzero (y : Ambient n) (hy : y ∈ B) : Δ g y = 0 := by
    have he : g =ᶠ[𝓝 y] f := by
      filter_upwards [hB.mem_nhds hy] with z hz
      exact heq (Metric.ball_subset_closedBall hz)
    exact (laplacian_congr_nhds he).eq_of_nhds.trans (hh y hy).2.eq_of_nhds
  have hleft : (∫ y, occupationGreenDensity B x y * (Δ g) y) = 0 := by
    have hG := ae_imp_of_ae_restrict
      (occupationGreenDensity_eq_zero_ae_off hn x hB hb)
    apply integral_eq_zero_of_ae
    filter_upwards [hG] with y hy
    change occupationGreenDensity B x y * (Δ g) y = (0 : ℝ)
    by_cases hy' : y ∈ B
    · rw [hzero y hy', mul_zero]
    · have hG0 : occupationGreenDensity B x y = (0 : ℝ) := hy hy'
      rw [hG0, zero_mul]
  have hright : (∫ y, g y ∂harmonicMeasure B x) =
      ∫ y, f y ∂harmonicMeasure B x := by
    apply integral_congr_ae
    filter_upwards [ae_iff.mpr (harmonicMeasure_frontier_compl hB hx)] with y hy
    apply heq
    exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall (frontier_subset_closure hy)
  have hDynkin := occupationGreenDensity_distribution hn x hB hb g hg hc
  rw [hleft, hright, heq (Metric.ball_subset_closedBall hx), eq_comm, sub_eq_zero] at hDynkin
  exact hDynkin

end Codimension
