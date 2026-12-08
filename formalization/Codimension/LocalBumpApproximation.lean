module

public import Codimension.SmoothLocalization
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic

@[expose] public section

/-! A normalized bump converges to a locally smooth height and its gradient. -/

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Convolution Topology

namespace Codimension

private theorem normedBump_convolution_eq_of_closedBall {n : ℕ}
    (φ : ContDiffBump (0 : Ambient n)) {x z : Ambient n} {r : ℝ}
    {f g : Ambient n → ℝ} (hfg : EqOn g f (Metric.closedBall x r))
    (hφ : φ.rOut ≤ r / 2) (hz : z ∈ Metric.ball x (r / 2)) :
    (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) z =
      (φ.normed volume ⋆[lsmul ℝ ℝ, volume] g) z := by
  rw [convolution_def, convolution_def]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change φ.normed volume y * f (z - y) = φ.normed volume y * g (z - y)
    by_cases hy : y ∈ Metric.ball 0 φ.rOut
    · have htri := dist_triangle (z - y) z x
      have hd : dist (z - y) z = ‖y‖ := by rw [dist_eq_norm]; simp
      have hy' : ‖y‖ < φ.rOut := by simpa [Metric.mem_ball, dist_zero_right] using hy
      have hz' : dist z x < r / 2 := hz
      have hmem : z - y ∈ Metric.closedBall x r := by
        apply Metric.mem_closedBall.mpr
        linarith
      rw [hfg hmem]
    · have hz : φ.normed volume y = 0 := by
        have h := φ.support_normed_eq (μ := (volume : Measure (Ambient n)))
        exact Function.notMem_support.mp (h.symm ▸ hy)
      simp [hz]

/-- Local approximation of a smooth function and its Fréchet derivative by a
shrinking family of normalized compactly supported bumps. -/
theorem tendsto_normedBump_convolution_and_fderiv {ι : Type*} {n : ℕ}
    {l : Filter ι} (φ : ι → ContDiffBump (0 : Ambient n))
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0))
    {U : Set (Ambient n)} (hU : IsOpen U) {f : Ambient n → ℝ}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U) {x : Ambient n} (hx : x ∈ U) :
    Tendsto (fun i => ((φ i).normed volume ⋆[lsmul ℝ ℝ, volume] f) x) l (𝓝 (f x)) ∧
      Tendsto (fun i => fderiv ℝ ((φ i).normed volume ⋆[lsmul ℝ ℝ, volume] f) x)
        l (𝓝 (fderiv ℝ f x)) := by
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp hU x hx
  let r := R / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r < R / 2 := by dsimp [r]; linarith
  have hcball : Metric.closedBall x (R / 2) ⊆ U :=
    fun z hz => hRsub (Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hR)))
  obtain ⟨g, hg, hgc, hfg⟩ := exists_smooth_compact_eqOn_closedBall hr hrR hU hcball hf
  have h₀ : g x = f x := hfg (Metric.mem_closedBall_self hr.le)
  have hdf : fderiv ℝ g x = fderiv ℝ f x := by
    have he : g =ᶠ[𝓝 x] f := by
      filter_upwards [Metric.ball_mem_nhds x hr] with z hz
      exact hfg (Metric.ball_subset_closedBall hz)
    exact he.fderiv_eq
  have hsmall : ∀ᶠ i in l, (φ i).rOut ≤ r / 2 :=
    (hφ.eventually (Iio_mem_nhds (half_pos hr))).mono fun _ hi => le_of_lt hi
  have hmoll (i : ι) (hi : (φ i).rOut ≤ r / 2) :
      ((φ i).normed volume ⋆[lsmul ℝ ℝ, volume] f) =ᶠ[𝓝 x]
        ((φ i).normed volume ⋆[lsmul ℝ ℝ, volume] g) := by
    filter_upwards [Metric.ball_mem_nhds x (half_pos hr)] with z hz
    exact normedBump_convolution_eq_of_closedBall (φ i) hfg hi hz
  have hG := ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := (volume : Measure (Ambient n))) hφ hg.continuous x
  have hGderiv := ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := (volume : Measure (Ambient n))) hφ (hg.continuous_fderiv (by simp)) x
  have hformula (i : ι) :
      fderiv ℝ ((φ i).normed volume ⋆[lsmul ℝ ℝ, volume] g) x =
        ((φ i).normed volume ⋆[lsmul ℝ ℝ, volume] fderiv ℝ g) x := by
    have hι : LocallyIntegrable ((φ i).normed (volume : Measure (Ambient n))) volume :=
      ((φ i).contDiff_normed (n := 1)).continuous.locallyIntegrable
    have h := hgc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hι (hg.of_le (by simp)) x
    rw [h.fderiv]
    rw [convolution_def, convolution_def]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      ext v
      rfl
  constructor
  · rw [h₀] at hG
    exact hG.congr' (hsmall.mono fun i hi => (hmoll i hi).eq_of_nhds.symm)
  · rw [hdf] at hGderiv
    exact hGderiv.congr' (hsmall.mono fun i hi => ((hmoll i hi).fderiv_eq.trans (hformula i)).symm)

end Codimension
