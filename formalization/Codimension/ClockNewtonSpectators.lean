module
public import Codimension.ClockNewtonFubini
public import Codimension.ClockNewtonLogIntegral
import Mathlib.Tactic

@[expose] public section

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped Topology

namespace Codimension

theorem integral_clipped_newton_hessian_weight_translate {n : ℕ} (hn : 0 < n)
    (z : Ambient n) {r L : ℝ} (hr : 0 < r) (hrL : r ≤ L) :
    (∫ x in Metric.closedBall z L, (max r ‖x-z‖)^(-(n:ℝ))) =
      (n:ℝ) * volume.real (Metric.ball (0:Ambient n) 1) *
        ((n:ℝ)⁻¹+Real.log (L/r)) := by
  let f := (Metric.closedBall (0:Ambient n) L).indicator (fun y => (max r ‖y‖)^(-(n:ℝ)))
  have he : (Metric.closedBall z L).indicator (fun x => (max r ‖x-z‖)^(-(n:ℝ))) =
      fun x => f (x-z) := by
    funext x
    have h : x-z ∈ Metric.closedBall (0:Ambient n) L ↔ x ∈ Metric.closedBall z L := by
      simp only [Metric.mem_closedBall,dist_eq_norm,sub_zero]
    by_cases hx : x ∈ Metric.closedBall z L
    · dsimp only [f]; rw [indicator_of_mem hx,indicator_of_mem (h.mpr hx)]
    · dsimp only [f]; rw [indicator_of_notMem hx,indicator_of_notMem (fun h' => hx (h.mp h'))]
  rw [←integral_indicator measurableSet_closedBall,he,integral_sub_right_eq_self]
  unfold f
  rw [integral_indicator measurableSet_closedBall,integral_clipped_newton_hessian_weight hn hr hrL]

set_option backward.isDefEq.respectTransparency false in
theorem exists_clockMollifiedNewtonSource_spectator_integral_bound {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : Measure (Ambient n)) [IsFiniteMeasure σ]
      {K A : Set (Ambient n)}, IsCompact K → σ Kᶜ = 0 → IsCompact A →
      ∀ {r L : ℝ}, 0 < r → r ≤ L → (∀ z ∈ K, A ⊆ Metric.closedBall z L) →
      (∫ x in A, ‖fderiv ℝ (fderiv ℝ (clockMollifiedNewtonSource σ r)) x‖) ≤
        C*((n:ℝ)⁻¹ + Real.log (L/r))*σ.real univ := by
  obtain ⟨C,hC,hker⟩ := exists_clockSmoothedKernel_Hessian_bound hn
  let v := (n:ℝ)*volume.real (Metric.ball (0:Ambient n) 1)
  refine ⟨C*v,by dsimp [v]; positivity,?_⟩
  intro σ _ K A hK hσ hA r L hr hrL hAL
  let q := fun x z : Ambient n => C*(max r ‖x-z‖)^(-(n:ℝ))
  have hQ : Continuous (Function.uncurry q) := by
    exact continuous_const.mul ((continuous_const.max
      ((continuous_fst.sub continuous_snd).norm)).rpow_const (fun x => Or.inl
        (hr.trans_le (le_max_left r ‖x.1-x.2‖)).ne'))
  have hq₀ (x z : Ambient n) : 0 ≤ q x z :=
    mul_nonneg hC (Real.rpow_nonneg (hr.le.trans (le_max_left _ _)) _)
  have hres : σ.restrict K = σ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hσ)
  have hqi : Integrable (Function.uncurry q) ((volume.restrict A).prod σ) := by
    rw [←hres,Measure.prod_restrict]
    exact hQ.continuousOn.integrableOn_compact (hA.prod hK)
  have hiq : ∀ x, Integrable (q x) σ := by
    intro x
    rw [←hres]
    exact ((continuous_const.mul ((continuous_const.max
      ((continuous_const.sub continuous_id).norm)).rpow_const (fun y => Or.inl
        (hr.trans_le (le_max_left r ‖x-y‖)).ne'))).continuousOn.integrableOn_compact hK)
  let : NormedAddCommGroup (Ambient n →L[ℝ] ℝ) := inferInstance
  let : NormedAddCommGroup (Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ) := inferInstance
  let H := fderiv ℝ (fderiv ℝ (clockMollifiedNewtonSource σ r))
  have h₂ : ContDiff ℝ 2 (clockMollifiedNewtonSource σ r) :=
    (contDiff_clockMollifiedNewtonSource hn σ hr).of_le (by simp)
  have hH : Continuous H :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp h₂).2.2.continuous_fderiv (by norm_num)
  have hHn : Continuous (fun x => ‖H x‖) := hH.norm
  have hnorm (x : Ambient n) : ‖H x‖ ≤ ∫ z, q x z ∂σ := by
    change ‖fderiv ℝ (fderiv ℝ (clockMollifiedNewtonSource σ r)) x‖ ≤ _
    rw [clockMollifiedNewtonSource_hessian_integral_smoothedKernel hn σ hK hσ x hr]
    exact norm_integral_le_of_norm_le (hiq x) (ae_of_all _ fun z => hker hr (x-z))
  have hconst (z : Ambient n) (hz : z ∈ K) :
      (∫ x in A,q x z) ≤ (C*v)*((n:ℝ)⁻¹+Real.log (L/r)) := by
    have hci : IntegrableOn (fun x => q x z) (Metric.closedBall z L) := by
      exact ((continuous_const.mul ((continuous_const.max
        ((continuous_id.sub continuous_const).norm)).rpow_const (fun x => Or.inl
          (hr.trans_le (le_max_left r ‖x-z‖)).ne'))).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _))
    calc
      _ ≤ ∫ x in Metric.closedBall z L,q x z :=
        setIntegral_mono_set hci (ae_of_all _ fun x => hq₀ x z)
          (ae_of_all _ (hAL z hz))
      _ = _ := by
        dsimp only [q,v]
        rw [integral_const_mul,integral_clipped_newton_hessian_weight_translate (by omega) z hr hrL]
        ring
  calc
    _ ≤ ∫ x in A, ∫ z, q x z ∂σ :=
      integral_mono (hHn.continuousOn.integrableOn_compact hA) hqi.integral_prod_left hnorm
    _ = (∫ z, (∫ x in A, q x z) ∂σ) := by
      exact integral_integral_swap hqi
    _ ≤ ∫ _z, (C*v)*((n:ℝ)⁻¹+Real.log (L/r)) ∂σ :=
      integral_mono_ae hqi.integral_prod_right (integrable_const _)
        ((ae_iff.mpr hσ).mono hconst)
    _ = _ := by rw [integral_const,smul_eq_mul,mul_comm]

set_option backward.isDefEq.respectTransparency false in
/-- Log-normalized near-source error is bounded by a dimensional
constant times its mass, uniformly over bounded observation windows. -/
theorem exists_clockMollifiedNewtonSource_spectator_eventually_bound {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : Measure (Ambient n)) [IsFiniteMeasure σ]
      {K : Set (Ambient n)}, IsCompact K → σ Kᶜ = 0 →
      ∀ (A : ℝ → Set (Ambient n)) (L : ℝ), 0 < L →
      (∀ t, Bornology.IsBounded (A t)) →
      (∀ t z, z ∈ K → A t ⊆ Metric.closedBall z L) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0,
        (∫ x in A t, ‖fderiv ℝ (fderiv ℝ (clockMollifiedNewtonSource σ (t^2))) x‖) /
          Real.log (1/t) ≤ C*σ.real univ+ε := by
  obtain ⟨C,hC,hest⟩ := exists_clockMollifiedNewtonSource_spectator_integral_bound hn
  refine ⟨2*C,by positivity,?_⟩
  intro σ _ K hK hσ A L hL hAb hAL ε hε
  let d := C*((n:ℝ)⁻¹+Real.log L)*σ.real univ
  have hd : Tendsto (fun t : ℝ => d/Real.log (1/t)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => Real.log (1/t)) (𝓝[>] 0) atTop := by
      simpa only [one_div, Function.comp_def] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_const_nhds (x := d)).mul (tendsto_inv_atTop_zero.comp ht)
  have ht : Tendsto (fun t : ℝ => Real.log (1/t)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Function.comp_def] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hpow : ∀ᶠ t : ℝ in 𝓝[>] 0, t^2 < L := by
    apply mem_nhdsWithin_of_mem_nhds
    have hc : Continuous (fun t : ℝ => t^2) := continuous_id.pow 2
    exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa using hL))
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)), hpow,
    tendsto_atTop.mp ht 1, hd.eventually (Iio_mem_nhds hε)] with t htp htL hlog herr
  have ht₀ : 0 < t := htp
  have hr : 0 < t^2 := by positivity
  have hlog₀ := zero_lt_one.trans_le hlog
  have hlocal := hest σ hK hσ (hAb t).isCompact_closure hr htL.le
    (fun z hz => closure_minimal (hAL t z hz) Metric.isClosed_closedBall)
  let : NormedAddCommGroup (Ambient n →L[ℝ] ℝ) := inferInstance
  let : NormedAddCommGroup (Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ) := inferInstance
  have hV : ContDiff ℝ 2 (clockMollifiedNewtonSource σ (t^2)) :=
    (contDiff_clockMollifiedNewtonSource hn σ hr).of_le (by simp)
  have hH : Continuous (fderiv ℝ (fderiv ℝ (clockMollifiedNewtonSource σ (t^2)))) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hV).2.2.continuous_fderiv (by norm_num)
  have hnorm := (hH.norm.continuousOn.integrableOn_compact (μ := volume) (hAb t).isCompact_closure)
  have hmono := setIntegral_mono_set hnorm (ae_of_all _ fun x => norm_nonneg _)
    (ae_of_all _ (subset_closure (s := A t)))
  have h := div_le_div_of_nonneg_right (hmono.trans hlocal) hlog₀.le
  have he : C*((n:ℝ)⁻¹+Real.log (L/t^2))*σ.real univ / Real.log (1/t) =
      2*C*σ.real univ+d/Real.log (1/t) := by
    rw [Real.log_div hL.ne' hr.ne',Real.log_pow,one_div,Real.log_inv]
    dsimp only [d]
    field_simp [show Real.log t ≠ 0 from fun h => hlog₀.ne' (by simp [h,one_div,Real.log_inv])]
    <;> ring
  exact h.trans (he.trans_le (add_le_add_right (le_of_lt herr) _))

end Codimension
