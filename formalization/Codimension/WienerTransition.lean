module

public import Codimension.EuclideanIncrement
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Harmonic

/-- The Gaussian transition applied to a real-valued test. -/
noncomputable def wienerTransition {n : ℕ} (h : Time) (f : Ambient n → ℝ)
    (x : Ambient n) : ℝ :=
  ∫ z : Ambient n, f (x + Real.sqrt (h : ℝ) • z) ∂stdGaussian (Ambient n)

theorem wienerTransition_norm_le {n : ℕ} (h : Time) (f : Ambient n → ℝ)
    (M : ℝ) (hbound : ∀ x, ‖f x‖ ≤ M) (x : Ambient n) :
    ‖wienerTransition h f x‖ ≤ M := by
  unfold wienerTransition
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun z => hbound _)).trans_eq (by simp)

theorem measurable_wienerTransition {n : ℕ} (h : Time) {f : Ambient n → ℝ}
    (hf : Measurable f) : Measurable (wienerTransition h f) := by
  unfold wienerTransition
  exact (show StronglyMeasurable (fun q : Ambient n × Ambient n => f (q.1 + Real.sqrt (h : ℝ) • q.2))
    from (hf.comp (by fun_prop)).stronglyMeasurable).integral_prod_right'.measurable

theorem continuous_wienerTransition {n : ℕ} (h : Time) {f : Ambient n → ℝ}
    (hf : Continuous f) (M : ℝ) (hbound : ∀ x, ‖f x‖ ≤ M) :
    Continuous (wienerTransition h f) := by
  rw [continuous_iff_continuousAt]
  intro x
  unfold ContinuousAt wienerTransition
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · exact Filter.Eventually.of_forall fun w =>
      (hf.measurable.comp (by fun_prop)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun w => ae_of_all _ fun z => hbound _
  · exact integrable_const _
  · refine ae_of_all _ fun z => ?_
    exact (hf.comp (continuous_id.add continuous_const)).tendsto x

open Classical in
/-- The Gaussian transition on an event measurable in the sampled past. -/
theorem euclideanWiener_integral_future_on_past {n : ℕ}
    (pole : Ambient n) (t h : Time) (S : Set (Iic t → Ambient n)) (hS : MeasurableSet S)
    (f : Ambient n → ℝ) (hf : Measurable f)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, ‖f x‖ ≤ M) :
    let μ := euclideanWiener n pole
    (∫ path, if pastValues t path ∈ S then f (path (t + h)) else 0 ∂μ) =
      ∫ path, if pastValues t path ∈ S then wienerTransition h f (path t) else 0 ∂μ := by
  let μ := euclideanWiener n pole
  let W : Set (Path (Ambient n)) := pastValues t ⁻¹' S
  let A := W.indicator (fun path => f (path (t + h)))
  let B := W.indicator (fun path => f (path t))
  let F := W.indicator (fun path => wienerTransition h f (path t))
  have hpast : Measurable (pastValues (E := Ambient n) t) :=
    Measurable.of_eval fun s => ContinuousMap.measurable_eval (s : Time)
  have hW : MeasurableSet W := hpast hS
  have hI (k : Ambient n → ℝ) (hk : Measurable k) (hb : ∀ x, ‖k x‖ ≤ M) (s : Time) :
      Integrable (W.indicator (fun path : Path (Ambient n) => k (path s))) μ := by
    apply Integrable.indicator _ hW
    exact (integrable_const M).mono' (hk.comp (ContinuousMap.measurable_eval s)).aestronglyMeasurable
      (ae_of_all _ fun path => hb _)
  have hA : Integrable A μ := hI f hf hbound (t + h)
  have hB : Integrable B μ := hI f hf hbound t
  have hF : Integrable F μ :=
    hI (wienerTransition h f) (measurable_wienerTransition h hf)
      (wienerTransition_norm_le h f M hbound) t
  have hstep := euclideanWiener_integral_step_on_past pole t h S hS f hf M hM hbound
  have eA : (fun path : Path (Ambient n) => if (fun s : Iic t => path s) ∈ S then
      f (path (t + h)) - f (path t) else 0) = fun path => A path - B path := by
    funext path
    change (if pastValues t path ∈ S then f (path (t + h)) - f (path t) else 0) = _
    by_cases hp : pastValues t path ∈ S
    · have hw : path ∈ W := hp
      dsimp only [A, B]
      rw [ite_eq_left hp, indicator_of_mem hw, indicator_of_mem hw]
    · have hw : path ∉ W := hp
      dsimp only [A, B]
      rw [ite_eq_right hp, indicator_of_notMem hw, indicator_of_notMem hw, sub_self]
  dsimp only at hstep
  rw [eA, integral_sub hA hB, (euclideanWiener_increment_hasLaw pole t h).map_eq] at hstep
  have eF : (fun path : Path (Ambient n) =>
    ∫ z, if (fun s : Iic t => path s) ∈ S then f (path t + z) - f (path t) else 0
      ∂(stdGaussian (Ambient n)).map (fun z => Real.sqrt (h : ℝ) • z)) =
      fun path => F path - B path := by
    funext path
    have hpEq : (fun s : Iic t => path s) = pastValues t path := rfl
    rw [hpEq]
    by_cases hp : pastValues t path ∈ S
    · have hw : path ∈ W := hp
      dsimp only [F, B]
      rw [indicator_of_mem hw, indicator_of_mem hw]
      simp only [ite_eq_left hp]
      have hmeas : Measurable (fun z : Ambient n => f (path t + z) - f (path t)) :=
        (hf.comp (measurable_const.add measurable_id)).sub measurable_const
      rw [integral_map (by fun_prop : Measurable (fun z : Ambient n => Real.sqrt (h : ℝ) • z)).aemeasurable
        hmeas.aestronglyMeasurable]
      have hi : Integrable (fun z : Ambient n => f (path t + Real.sqrt (h : ℝ) • z))
          (stdGaussian (Ambient n)) :=
        (integrable_const M).mono' (hf.comp (by fun_prop)).aestronglyMeasurable
          (ae_of_all _ fun z => hbound _)
      rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, wienerTransition]
    · have hw : path ∉ W := hp
      dsimp only [F, B]
      rw [indicator_of_notMem hw, indicator_of_notMem hw]
      simp [hp]
  rw [eF, integral_sub hF hB] at hstep
  have htest : (∫ path, A path ∂μ) = ∫ path, F path ∂μ := sub_left_inj.mp hstep
  simpa only [A, F, W, indicator_apply, mem_preimage] using htest

end Harmonic
