module
public import Codimension.ClockCurvatureSourcePoint
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory Function ContinuousLinearMap

namespace Codimension

set_option backward.isDefEq.respectTransparency false in
theorem continuous_clock_hessian_norm {n : ℕ} {f : Ambient n → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fun x => ‖fderiv ℝ (fderiv ℝ f) x‖) := by
  let : NormedAddCommGroup (Ambient n →L[ℝ] ℝ) := inferInstance
  let : NormedAddCommGroup (Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ) := inferInstance
  exact (((contDiff_succ_iff_fderiv (n := 1)).mp hf).2.2.continuous_fderiv (by norm_num)).norm

set_option backward.isDefEq.respectTransparency false in
theorem integrableOn_clock_directional_hessian {n : ℕ}
    {H : Ambient n → Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ} (hH : Continuous H)
    {A : Set (Ambient n)} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A)
    {e : Ambient n → Ambient n} (he : Measurable e)
    (he₁ : ∀ x ∈ A, ‖e x‖ ≤ 1) :
    IntegrableOn (fun x => H x (e x) (e x)) A := by
  let : NormedAddCommGroup (Ambient n →L[ℝ] ℝ) := inferInstance
  let : NormedAddCommGroup (Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ) := inferInstance
  have ev : Continuous (fun z : ((Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ) × Ambient n) =>
      z.1 z.2) := continuous_fst.clm_apply continuous_snd
  have ev' : Continuous (fun z : ((Ambient n →L[ℝ] ℝ) × Ambient n) =>
      z.1 z.2) := continuous_fst.clm_apply continuous_snd
  have hm : Measurable (fun x => H x (e x) (e x)) :=
    ev'.measurable.comp ((ev.measurable.comp (hH.measurable.prodMk he)).prodMk he)
  have hN : IntegrableOn (fun x => ‖H x‖) A :=
    (hH.norm.continuousOn.integrableOn_compact hAb.isCompact_closure).mono_set subset_closure
  apply hN.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem hA] with x hx
  calc
    _ ≤ ‖H x (e x)‖ * ‖e x‖ := (H x (e x)).le_opNorm _
    _ ≤ ‖H x (e x)‖ := mul_le_of_le_one_right (norm_nonneg _) (he₁ x hx)
    _ ≤ ‖H x‖ * ‖e x‖ := (H x).le_opNorm _
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (he₁ x hx)

end Codimension
