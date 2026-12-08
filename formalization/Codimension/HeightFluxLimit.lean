module

public import Codimension.SmoothHeightFlux
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic

@[expose] public section

/-! Passing the continuous-weight flux bound through a locally smooth limit. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Codimension

/-- Fatou's lemma transfers a uniform continuous-weight bound to any
region where the smooth approximations and their first derivatives converge. -/
theorem height_flux_le_of_pointwise_limit {n : ℕ}
    (V : ℕ → Ambient n → ℝ) (G : Ambient n → ℝ)
    (hV : ∀ j, ContDiff ℝ 2 (V j)) {U : Set (Ambient n)}
    (hU : MeasurableSet U)
    (hc : ∀ x ∈ U, Tendsto (fun j => V j x) atTop (𝓝 (G x)))
    (hd : ∀ x ∈ U, Tendsto (fun j => fderiv ℝ (V j) x) atTop (𝓝 (fderiv ℝ G x)))
    (w : ℝ → ℝ) (hw : Continuous w) (M : ℝ≥0∞)
    (hbound : ∀ j, (∫⁻ x, ENNReal.ofReal (w (V j x) * ‖fderiv ℝ (V j) x‖ ^ 2)) ≤ M) :
    (∫⁻ x in U, ENNReal.ofReal (w (G x) * ‖fderiv ℝ G x‖ ^ 2)) ≤ M := by
  let A (j : ℕ) (x : Ambient n) := ENNReal.ofReal (w (V j x) * ‖fderiv ℝ (V j) x‖ ^ 2)
  have hA (j : ℕ) : Measurable (A j) := by
    have hcont : Continuous (fderiv ℝ (V j)) := (hV j).continuous_fderiv (by norm_num)
    exact ENNReal.continuous_ofReal.measurable.comp
      (((hw.comp (hV j).continuous).mul (hcont.norm.pow 2)).measurable)
  have heq (x : Ambient n) (hx : x ∈ U) :
      ENNReal.ofReal (w (G x) * ‖fderiv ℝ G x‖ ^ 2) =
        liminf (fun j => A j x) atTop := by
    have ht := (ENNReal.continuous_ofReal.tendsto _).comp
      (((hw.tendsto _).comp (hc x hx)).mul ((hd x hx).norm.pow 2))
    exact ht.liminf_eq.symm
  calc
    _ = ∫⁻ x in U, liminf (fun j => A j x) atTop :=
      lintegral_congr_ae ((ae_restrict_mem hU).mono heq)
    _ ≤ liminf (fun j => ∫⁻ x in U, A j x) atTop :=
      lintegral_liminf_le hA
    _ ≤ liminf (fun _ : ℕ => M) atTop :=
      liminf_le_liminf (Eventually.of_forall fun j =>
        (lintegral_mono' Measure.restrict_le_self le_rfl).trans (hbound j))
    _ = M := liminf_const M

end Codimension
