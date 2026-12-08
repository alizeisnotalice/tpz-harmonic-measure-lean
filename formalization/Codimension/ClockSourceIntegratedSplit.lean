module
public import Codimension.ClockSourceIntegrability
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory Filter Function ContinuousLinearMap
open scoped Topology

namespace Codimension

set_option backward.isDefEq.respectTransparency false in
theorem integral_clockMollifiedGreen_split_curvature {n : ℕ} (hn : 3 ≤ n)
    {U F N A : Set (Ambient n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hF : IsCompact F) (hN : MeasurableSet N) (hFN : F ⊆ N)
    (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) (p : Ambient n)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hsep : ∀ x ∈ A, Metric.closedBall x R ⊆ Fᶜ)
    (e : Ambient n → Ambient n) (he : Measurable e) (he₁ : ∀ x ∈ A, ‖e x‖ ≤ 1) :
    let μ := harmonicMeasure U p
    let H (f : Ambient n → ℝ) := fderiv ℝ (fderiv ℝ f)
    (∫ x in A,max 0 (H (clockMollifiedGreen U p r) x (e x) (e x))) ≤
      (∫ x in A,max 0 (-(H (newtonPotential (μ.restrict F)) x (e x) (e x)))) +
        (∫ x in A,‖H (clockMollifiedNewtonSource (Measure.dirac p) r) x‖) +
        (∫ x in A,‖H (clockMollifiedNewtonSource (μ.restrict (N \ F)) r) x‖) +
        (∫ x in A,‖H (clockMollifiedNewtonSource (μ.restrict Nᶜ) r) x‖) := by
  let μ := harmonicMeasure U p
  letI : IsFiniteMeasure μ :=
    ⟨(harmonicMeasure_apply_le_one U univ p hU).trans_lt (by simp)⟩
  let H (f : Ambient n → ℝ) := fderiv ℝ (fderiv ℝ f)
  let P := clockMollifiedNewtonSource (Measure.dirac p) r
  let M := clockMollifiedNewtonSource (μ.restrict F) r
  let B := clockMollifiedNewtonSource (μ.restrict (N \ F)) r
  let Q := clockMollifiedNewtonSource (μ.restrict Nᶜ) r
  have hd (σ : Measure (Ambient n)) [IsFiniteMeasure σ] :
      ContDiff ℝ 2 (clockMollifiedNewtonSource σ r) :=
    (contDiff_clockMollifiedNewtonSource hn σ hr).of_le (by simp)
  have hc (f : Ambient n → ℝ) (hf : ContDiff ℝ 2 f) : Continuous (H f) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hf).2.2.continuous_fderiv (by norm_num)
  have hi (f : Ambient n → ℝ) (hf : ContDiff ℝ 2 f) : IntegrableOn (fun x => ‖H f x‖) A :=
    ((continuous_clock_hessian_norm hf).continuousOn.integrableOn_compact
      hAb.isCompact_closure).mono_set subset_closure
  have hdP : ContDiff ℝ 2 P := hd _
  have hdM : ContDiff ℝ 2 M := hd _
  have hdB : ContDiff ℝ 2 B := hd _
  have hdQ : ContDiff ℝ 2 Q := hd _
  have hs (x : Ambient n) : H (clockMollifiedGreen U p r) x =
      H P x - (H M x + H B x + H Q x) :=
    clockMollifiedGreen_source_Hessian_split hn hU hUb hF.isClosed.measurableSet hN hFN p x hr
  have hh : Continuous (fun x => H P x - (H M x + H B x + H Q x)) :=
    (hc P hdP).sub (((hc M hdM).add (hc B hdB)).add (hc Q hdQ))
  have hz : Integrable (fun _ : Ambient n => (0:ℝ)) (volume.restrict A)  := integrable_zero _ _ _
  have hl := Integrable.sup hz (integrableOn_clock_directional_hessian hh hA hAb he he₁)
  have hm := (integrableOn_clock_directional_hessian (hc M hdM) hA hAb he he₁).neg
  have hm' := Integrable.sup hz hm
  have hbound := integral_clock_positive_curvature_four_sources hA he₁ hl hm'
    (hi P hdP) (hi B hdB) (hi Q hdQ)
  have hμF : (μ.restrict F) Fᶜ = 0 := by
    rw [Measure.restrict_apply hF.isClosed.measurableSet.compl,compl_inter_self,measure_empty]
  have hM : EqOn (H M) (H (newtonPotential (μ.restrict F))) A :=
    fun x hx => clockMollifiedNewtonSource_eq_hessian _ hF hμF hr hrR (hsep x hx)
  simp_rw [← hs] at hbound
  rw [setIntegral_congr_fun hA (fun x hx => show max 0 (-(H M x (e x) (e x))) =
      max 0 (-(H (newtonPotential (μ.restrict F)) x (e x) (e x))) from by rw [hM hx])] at hbound
  exact hbound

end Codimension
