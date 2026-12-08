module

public import Codimension.ExitAfterDeterministicShift
public import Codimension.ClosedCoreGridLimit
import Mathlib.Tactic

@[expose] public section

open Set Filter MeasureTheory Harmonic
open scoped NNReal ENNReal Topology

namespace Codimension

theorem coreMesh_tendsto_zero (T : Time) : Tendsto (coreMesh T) atTop (𝓝 0) := by
  apply NNReal.tendsto_coe.mp
  simpa only [coreMesh, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
    NNReal.coe_zero] using (mesh_tendsto_zero (T := (T : ℝ)))

/-- A path starting at the origin remains in any neighborhood of the origin
for a strictly positive initial time. -/
theorem exitTime_ball_pos_of_start {n : ℕ} {R : ℝ} (hR : 0 < R)
    {path : Path (Ambient n)} (h0 : path 0 = 0) :
    0 < exitTime (Metric.ball 0 R) path := by
  by_contra! h
  obtain ⟨r, hr, hout⟩ := (exitTime_le_iff_exists Metric.isOpen_ball path 0).mp (by simpa using h)
  have hr' : r = 0 := le_antisymm hr zero_le
  subst r
  exact hout (h0.symm ▸ Metric.mem_ball_self hR)

/-- A small deterministic waiting time has vanishing early exit probability
from the centered ball under standard Wiener measure. -/
theorem tendsto_wiener_ball_earlyExit_zero {n : ℕ} {R : ℝ} (hR : 0 < R) :
    Tendsto (fun j : ℕ => euclideanWiener n 0
      {path | exitTime (Metric.ball (0 : Ambient n) R) path ≤ (coreMesh 1 j : ℝ≥0∞)})
      atTop (𝓝 0) := by
  let μ := euclideanWiener n (0 : Ambient n)
  let E (j : ℕ) := {path : Path (Ambient n) |
    exitTime (Metric.ball 0 R) path ≤ (coreMesh 1 j : ℝ≥0∞)}
  have hm (j : ℕ) : MeasurableSet (E j) :=
    (isClosed_exitTime_le Metric.isOpen_ball (coreMesh 1 j)).measurableSet
  change Tendsto (fun j => μ (E j)) atTop (𝓝 0)
  simp_rw [← lintegral_indicator_one (hm _)]
  rw [← lintegral_zero (μ := μ)]
  apply tendsto_lintegral_of_dominated_convergence (fun _ => 1)
  · exact fun j => measurable_const.indicator (hm j)
  · exact fun j => Eventually.of_forall fun path => indicator_le_self' (fun _ _ => zero_le) _
  · simp
  · filter_upwards [euclideanWiener_ae_start (0 : Ambient n)] with path hp
    have hpos := exitTime_ball_pos_of_start hR hp
    have ht : Tendsto (fun j => (coreMesh 1 j : ℝ≥0∞)) atTop (𝓝 0) := by
      exact ENNReal.continuous_coe.continuousAt.tendsto.comp (coreMesh_tendsto_zero 1)
    refine tendsto_const_nhds.congr' ((ht.eventually (gt_mem_nhds hpos)).mono fun j hj => ?_)
    change 0 = (E j).indicator (1 : Path (Ambient n) → ℝ≥0∞) path
    rw [indicator_of_notMem (show path ∉ E j from not_le_of_gt hj)]

/-- Uniform early-exit domination for a pole in the half-ball: the same
centered Wiener event controls every translated start. -/
theorem wiener_earlyExit_le_ball {n : ℕ} {D : Set (Ambient n)} (hD : IsOpen D)
    {p x : Ambient n} {R : ℝ} (hR : 0 < R) (hball : Metric.ball p (2*R) ⊆ D)
    (hx : x ∈ Metric.ball p R) (t : Time) :
    euclideanWiener n x {path | exitTime D path ≤ (t : ℝ≥0∞)} ≤
      euclideanWiener n 0 {path | exitTime (Metric.ball (0 : Ambient n) R) path ≤ (t : ℝ≥0∞)} := by
  have hm : Measurable (translateWienerPath x) :=
    measurable_joint_translateWienerPath.comp
      (show Measurable (fun p : Path (Ambient n) => (x,p)) from measurable_const.prodMk measurable_id)
  rw [← euclideanWiener_map_translateWienerPath x,
    Measure.map_apply hm (isClosed_exitTime_le hD t).measurableSet]
  apply measure_mono
  intro path hp
  have hleave := (exitTime_le_iff_exists hD (translateWienerPath x path) t).mp hp
  obtain ⟨r, hr, hnot⟩ := hleave
  refine (exitTime_le_iff_exists Metric.isOpen_ball path t).mpr ⟨r, hr, ?_⟩
  intro hrB
  apply hnot
  apply hball
  rw [Metric.mem_ball, dist_eq_norm]
  change ‖x + path r - p‖ < 2 * R
  have hxp : ‖x-p‖ < R := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have hrp : ‖path r‖ < R := by simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hrB
  have hab : x + path r - p = x - p + path r := by abel
  rw [hab]
  exact (norm_add_le _ _).trans_lt (by linarith)

end Codimension
