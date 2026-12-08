module

public import Codimension.SmallEarlyExit
public import Codimension.GaussianBoundedSmoothing
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Harmonic
open scoped NNReal ENNReal Topology

namespace Codimension

theorem integral_harmonicMeasure_eq_exitPoint {n : ℕ} (hn : 0 < n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (x : Ambient n) {f : Ambient n → ℝ} (hf : Measurable f) :
    (∫ y, f y ∂harmonicMeasure D x) =
      ∫ path, f (exitPoint D path) ∂euclideanWiener n x := by
  change (∫ y, f y ∂firstExitLaw D (euclideanWiener n x)) = _
  rw [firstExitLaw,
    Measure.restrict_eq_self_of_ae_mem (euclideanWiener_ae_finiteExit hn x hDb),
    integral_map (measurable_exitPoint hD).aemeasurable hf.aestronglyMeasurable]

theorem exitPoint_test_error_le_earlyExit {n : ℕ} (hn : 0 < n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (x : Ambient n) (t : Time) {f : Ambient n → ℝ} (hf : Measurable f)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x, ‖f x‖ ≤ M) :
    ‖(∫ path, f (exitPoint D path) ∂euclideanWiener n x) -
      ∫ path, f (exitPoint D (absoluteFuture t path)) ∂euclideanWiener n x‖ ≤
      2*M * (euclideanWiener n x {path | exitTime D path ≤ (t : ℝ≥0∞)}).toReal := by
  let μ := euclideanWiener n x
  let F := fun path : Path (Ambient n) => f (exitPoint D path)
  let G := fun path : Path (Ambient n) => f (exitPoint D (absoluteFuture t path))
  let E := {path : Path (Ambient n) | exitTime D path ≤ (t : ℝ≥0∞)}
  have hF : Measurable F := hf.comp (measurable_exitPoint hD)
  have hG : Measurable G := by
    apply hF.comp
    exact ContinuousMap.measurable_iff_eval.mpr fun r => ContinuousMap.measurable_eval (t+r)
  have hiF : Integrable F μ := (integrable_const M).mono' hF.aestronglyMeasurable
    (Eventually.of_forall fun _ => hb _)
  have hiG : Integrable G μ := (integrable_const M).mono' hG.aestronglyMeasurable
    (Eventually.of_forall fun _ => hb _)
  have hE : MeasurableSet E := (isClosed_exitTime_le hD t).measurableSet
  change ‖(∫ path, F path ∂μ) - ∫ path, G path ∂μ‖ ≤ _
  rw [← integral_sub hiF hiG]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ path, E.indicator (fun _ => 2*M) path ∂μ := by
      apply integral_mono_ae (hiF.sub hiG).norm ((integrable_const _).indicator hE)
      filter_upwards [euclideanWiener_ae_finiteExit hn x hDb] with path hfin
      by_cases h : path ∈ E
      · rw [indicator_of_mem h]
        exact (norm_sub_le _ _).trans ((add_le_add (hb (exitPoint D path))
          (hb (exitPoint D (absoluteFuture t path)))).trans_eq (by ring))
      · rw [indicator_of_notMem h]
        change ‖f (exitPoint D path) - f (exitPoint D (absoluteFuture t path))‖ ≤ 0
        rw [exitPoint_absoluteFuture_eq hD path t hfin (lt_of_not_ge h), sub_self, norm_zero]
    _ = _ := by
      rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_comm]
      rfl

/-- A bounded Borel boundary test depends continuously on the interior pole.
The proof does not assume a regular boundary. -/
theorem continuousOn_integral_harmonicMeasure_bounded {n : ℕ} (hn : 0 < n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {f : Ambient n → ℝ} (hf : Measurable f)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x, ‖f x‖ ≤ M) :
    ContinuousOn (fun x => ∫ y, f y ∂harmonicMeasure D x) D := by
  let F := fun path : Path (Ambient n) => f (exitPoint D path)
  have hF : Measurable F := hf.comp (measurable_exitPoint hD)
  let u := fun x => ∫ path, F path ∂euclideanWiener n x
  have hu : Measurable u := by
    have he : u = fun x => ∫ path, F (translateWienerPath x path) ∂euclideanWiener n 0 := by
      funext x
      change (∫ path, F path ∂euclideanWiener n x) = _
      have ht : Measurable (translateWienerPath x) := measurable_joint_translateWienerPath.comp
        (show Measurable (fun q : Path (Ambient n) => (x,q)) from measurable_const.prodMk measurable_id)
      rw [← euclideanWiener_map_translateWienerPath x, integral_map ht.aemeasurable hF.aestronglyMeasurable]
    rw [he]
    exact (hF.comp measurable_joint_translateWienerPath).stronglyMeasurable.integral_prod_right' (ν := euclideanWiener n 0) |>.measurable
  have huM (x : Ambient n) : ‖u x‖ ≤ M := by
    have h := norm_integral_le_of_norm_le_const (μ := euclideanWiener n x) (f := F)
      (Eventually.of_forall fun path => hb (exitPoint D path))
    simpa [u] using h
  let U (j : ℕ) := wienerTransition (coreMesh 1 j) u
  have hUc (j : ℕ) : Continuous (U j) := by
    have hj : coreMesh 1 j ≠ 0 := coreMesh_ne_zero one_ne_zero j
    have he : U j = fun x => ∫ y, gaussianHeatKernel n (coreMesh 1 j) (y-x) * u y :=
      funext (wienerTransition_eq_gaussian_integral hj hu)
    rw [he]
    exact continuous_integral_gaussianHeatKernel_bounded hj hu M hM huM
  have heq (x : Ambient n) (j : ℕ) :
      U j x = ∫ path, F (absoluteFuture (coreMesh 1 j) path) ∂euclideanWiener n x := by
    rw [integral_absoluteFuture_wiener x (coreMesh 1 j) hF M (fun _ => hb _)]
    change _ = ∫ path, u (path (coreMesh 1 j)) ∂euclideanWiener n x
    have hEval := euclideanWiener_eval_hasLaw_scaled_stdGaussian x (coreMesh 1 j)
    rw [← integral_map hEval.aemeasurable hu.aestronglyMeasurable, hEval.map_eq,
      integral_map (by fun_prop : Measurable (fun z : Ambient n =>
        x + Real.sqrt (coreMesh 1 j : ℝ) • z)).aemeasurable hu.aestronglyMeasurable]
    rfl
  simp_rw [integral_harmonicMeasure_eq_exitPoint hn hD hDb _ hf]
  change ContinuousOn u D
  intro p hp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD p hp
  let R := r/2
  have hR : 0 < R := by dsimp [R]; linarith
  have hball' : Metric.ball p (2*R) ⊆ D := by rw [show 2*R = r by dsimp [R]; ring]; exact hball
  have hUnif : TendstoUniformlyOn U u atTop (Metric.ball p R) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hprob := tendsto_wiener_ball_earlyExit_zero (n := n) hR
    have hreal := (ENNReal.continuousAt_toReal (by exact ENNReal.zero_ne_top)).tendsto.comp hprob
    have hsmall := ((hreal.const_mul (2*M)).eventually (gt_mem_nhds (show ε > 2*M * (0 : ℝ≥0∞).toReal by simpa using hε)))
    filter_upwards [hsmall] with j hj x hx
    rw [dist_eq_norm, heq]
    refine (exitPoint_test_error_le_earlyExit hn hD hDb x (coreMesh 1 j) hf M hM hb).trans_lt ?_
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) ?_)
      (by positivity)) hj
    exact wiener_earlyExit_le_ball hD hR hball' hx _
  have hc := hUnif.continuousOn ((Eventually.of_forall fun j => (hUc j).continuousOn).frequently)
  exact (hc p (Metric.mem_ball_self hR)).continuousAt (Metric.ball_mem_nhds p hR)
    |>.continuousWithinAt

end Codimension
