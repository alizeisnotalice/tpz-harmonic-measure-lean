module
public import Codimension.FisherPositiveObserver
public import Codimension.ClockGeometricImplication
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace Codimension

theorem tendsto_sq_nhdsGT_zero :
    Tendsto (fun r : ℝ => r^2) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  have hc : Continuous (fun r : ℝ => r^2) := continuous_id.pow 2
  have ht : Tendsto (fun r : ℝ => r^2) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using (hc.continuousAt (x := 0)).tendsto
  refine ⟨ht.mono_left nhdsWithin_le_nhds,?_⟩
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
  exact hr.mono (fun r hr => sq_pos_of_pos hr)

/-- Manuscript Lemma 3.1: unconditional all-dimensional Fisher fixed-source estimate. -/
theorem fisherFixedSourceBound_proved : FisherFixedSourceBound := by
  intro n hn δ hδ
  have hn' : (3:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hc : 0 ≤ fisherCoefficient n δ := by
    unfold fisherCoefficient
    exact add_nonneg (div_nonneg hδ.1.le (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  apply fixedSourceBound_of_probability hc
  intro μ _ hK hFrost W _ hW E e hE
  obtain ⟨R₀,hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0:Ambient n)).mp hK.isBounded
  let R := max 0 R₀
  have hR : 0 ≤ R := le_max_left _ _
  have hRsub : μ.support ⊆ Metric.closedBall (0 : Ambient n) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_right _ _))
  have hball : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hRsub) Measure.measure_compl_support
  obtain ⟨C,hC,hErr⟩ := compactProbability_fisher_slab_uniform_errors μ
    (show 0 ≤ (n:ℝ)-δ by linarith [hδ.2]) hFrost hR hball
  let B : ℝ := 10*(n:ℝ)*(2:ℝ)^((n:ℝ)/2) +
    ((6/(n:ℝ))*(2*Real.pi)^(-((n:ℝ)/2))) * (volume W).toReal
  have hWf : volume W < ∞ := hW.measure_lt_top
  have hδ₁ : δ < 1 := hδ.2
  have hSmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
  let η (r : ℝ) := C/fisherSlabLength (r^2)
  have hηlim : Tendsto η (𝓝[>] 0) (𝓝 0) := by
    simpa only [η,div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_const_nhds (x := C)).mul
        (tendsto_inverse_fisherSlabLength.comp tendsto_sq_nhdsGT_zero)
  have hδηlim : Tendsto (fun r => δ+η r) (𝓝[>] 0) (𝓝 δ) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := δ)).add hηlim
  have hηsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, δ+η r < 1 := hδηlim.eventually (Iio_mem_nhds hδ₁)
  let coef (r : ℝ) := fisherCoefficient n (δ+η r) + Real.sqrt (η r) + B/fisherSlabLength (r^2)
  have hcoef : Tendsto coef (𝓝[>] 0) (𝓝 (fisherCoefficient n δ)) := by
    have h := (tendsto_fisher_slab_upper_expression n δ C).comp tendsto_sq_nhdsGT_zero
    have hBlim := (tendsto_const_nhds (x := B)).mul
      (tendsto_inverse_fisherSlabLength.comp tendsto_sq_nhdsGT_zero)
    simpa only [coef,η,Function.comp_def,div_eq_mul_inv,mul_zero,add_zero] using h.add hBlim
  have hRwise : ∀ᶠ r : ℝ in 𝓝[>] 0,
      normalizedCurvature μ (E r) (e r) r ≤ ENNReal.ofReal (coef r) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),hSmall,hηsmall] with r hr hr1 hη1
    have ha : 0 < r^2 := sq_pos_of_pos hr
    have ha1 : r^2 < 1 := by nlinarith only [(show 0 < r from hr),hr1,mul_pos (sub_pos.mpr hr1) (add_pos one_pos (show 0 < r from hr))]
    have hL : 0 < fisherSlabLength (r^2) := Real.log_pos (one_lt_one_div ha ha1)
    obtain ⟨hEm,hEW,hSep,hem,hUnit⟩ := hE r ⟨hr,hr1⟩
    have hvol : volume (E r) ≤ volume W := measure_mono hEW
    obtain ⟨hd,hq⟩ := hErr ha ha1
    have hd' : fisherSlabAverage μ (r^2) ≤ δ+η r := by dsimp [η]; linarith
    have hη : 0 ≤ η r := div_nonneg hC hL.le
    refine (fisher_normalizedCurvature_le hn μ hK hR hr hr1 hball hEm
      (hvol.trans_lt hWf) hem hUnit hSep hd' hq hη hη1.le).trans ?_
    apply ENNReal.ofReal_le_ofReal
    dsimp only [coef,B]
    gcongr
    exact hWf.ne
  exact (Filter.limsup_le_limsup hRwise).trans_eq (ENNReal.tendsto_ofReal hcoef).limsup_eq

/-- Manuscript Theorem 1.1, with no fixed-source assumption. -/
theorem theorem11_fisher_unconditional : Theorem11 :=
  theorem11_of_fixedSource geometricImplication_proved fisherFixedSourceBound_proved

end Codimension
