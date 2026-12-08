module

public import Codimension.NewtonHeatSmooth
public import Codimension.NewtonLocalIntegral
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Codimension

private theorem measurable_newtonHeatTail {n : ℕ} (t : ℝ) :
    Measurable (@newtonHeatTail n t) := by
  unfold newtonHeatTail
  apply Measurable.const_mul
  have hm : Measurable (fun q : Ambient n × ℝ => gaussianHeatKernel n q.2 q.1) := by
    unfold gaussianHeatKernel
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi t))).measurable

private theorem lintegral_heat_eq_ofReal_tail {n : ℕ} (hn : 3 ≤ n)
    {t : ℝ} (ht : 0 ≤ t) {x : Ambient n} (hx : x ≠ 0) :
    (∫⁻ u : ℝ in Ioi t, ENNReal.ofReal (gaussianHeatKernel n u x)) =
      ENNReal.ofReal (2 * newtonHeatTail t x) := by
  have hsub : Ioi t ⊆ Ioi (0 : ℝ) := fun _ h => lt_of_le_of_lt ht h
  have hi := (integrableOn_gaussianHeatKernel_time hn hx).mono_set hsub
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => (gaussianHeatKernel_pos (hsub hu) x).le)]
  congr 1
  unfold newtonHeatTail
  ring

set_option maxHeartbeats 750000 in
/-- Exact centered smoothing as a truncated Newtonian potential. -/
theorem gaussianSmooth_newtonPotential_eq_heatTail {n : ℕ} (hn : 3 ≤ n)
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (z : Ambient n)
    (hno : μ {z} = 0) (hK : Integrable (fun y => newtonKernel n (z-y)) μ)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : Ambient n => gaussianHeatKernel n t (x-z) *
      newtonPotential μ x) ∧
    (∫ x : Ambient n, gaussianHeatKernel n t (x-z) * newtonPotential μ x) =
      ∫ y, newtonHeatTail t (z-y) ∂μ := by
  have hne : ∀ᵐ y ∂μ, y ≠ z := by
    rwa [ae_iff, show {y : Ambient n | ¬ y ≠ z} = {z} by ext y; simp]
  let g := fun (t : ℝ) (y : Ambient n) => newtonHeatTail t (z-y)
  have hm (t : ℝ) : Measurable (g t) :=
    (measurable_newtonHeatTail t).comp (measurable_const.sub measurable_id)
  have hbound (t : ℝ) (ht : 0 < t) : ∀ᵐ y ∂μ, 0 ≤ g t y ∧ g t y ≤ newtonKernel n (z-y) := by
    filter_upwards [hne] with y hy
    exact newtonHeatTail_bounds hn ht.le (sub_ne_zero.mpr hy.symm)
  have hi (t : ℝ) (ht : 0 < t) : Integrable (g t) μ :=
    hK.mono' (hm t).aestronglyMeasurable ((hbound t ht).mono fun _ hy => by
      rw [Real.norm_eq_abs, abs_of_nonneg hy.1]; exact hy.2)
  let G : Ambient n → ℝ≥0∞ := fun x => ENNReal.ofReal (gaussianHeatKernel n t (x-z))
  let K : Ambient n → Ambient n → ℝ≥0∞ := fun x y => ENNReal.ofReal (2 * newtonKernel n (x-y))
  have hG : Measurable G := by unfold G gaussianHeatKernel; fun_prop
  have hKm : Measurable (Function.uncurry K) :=
    (((measurable_newtonKernel n).comp (measurable_fst.sub measurable_snd)).const_mul 2).ennreal_ofReal
  have hF : ∀ᵐ x : Ambient n ∂volume, Integrable (fun y => newtonKernel n (x-y)) μ := by
    have hballs (k : ℕ) : ∀ᵐ x : Ambient n ∂volume, x ∈ Metric.ball 0 (k : ℝ) →
        Integrable (fun y => newtonKernel n (x-y)) μ :=
      (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp
        (ae_integrable_newtonKernel_translate_of_isBounded hn μ Metric.isBounded_ball)
    filter_upwards [ae_all_iff.mpr hballs] with x hx
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact hx k (by simpa [Metric.mem_ball] using hk)
  have hscale (x : Ambient n) (hx : Integrable (fun y => newtonKernel n (x-y)) μ) :
      (∫⁻ y, K x y ∂μ) = ENNReal.ofReal (2 * newtonPotential μ x) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hx.const_mul 2)
      (Eventually.of_forall fun y => mul_nonneg (by norm_num) (newtonKernel_nonneg hn _)),
      integral_const_mul]
    rfl
  have hscalar (y : Ambient n) (hy : y ≠ z) :
      (∫⁻ x : Ambient n, G x * K x y) = ENNReal.ofReal (2 * g t y) := by
    have hshift := lintegral_sub_left_eq_self (μ := (volume : Measure (Ambient n)))
      (fun x : Ambient n => G x * K x y) z
    rw [← hshift]
    have heq (x : Ambient n) : G (z-x) * K (z-x) y =
        ENNReal.ofReal (gaussianHeatKernel n t x) *
          ENNReal.ofReal (2 * newtonKernel n ((z-y)-x)) := by
      have h₁ : z - x - z = -x := by abel
      have h₂ : z - x - y = z - y - x := by abel
      simp [G, K, h₁, h₂, gaussianHeatKernel]
    simp_rw [heq]
    rw [lintegral_gaussian_mul_two_newton_eq_tail hn ht, lintegral_heat_eq_ofReal_tail hn ht.le
      (sub_ne_zero.mpr hy.symm)]
  let F := fun x : Ambient n => gaussianHeatKernel n t (x-z) * (2 * newtonPotential μ x)
  have hnon : ∀ᵐ x ∂(volume : Measure (Ambient n)), 0 ≤ F x :=
    Eventually.of_forall fun x => mul_nonneg (gaussianHeatKernel_pos ht _).le
      (mul_nonneg (by norm_num) (integral_nonneg (fun _ => newtonKernel_nonneg hn _)))
  have hpoint : (fun x : Ambient n => ENNReal.ofReal (F x)) =ᵐ[volume]
      (fun x : Ambient n => ∫⁻ y, G x * K x y ∂μ) := by
    refine hF.mono fun x hx => ?_
    have hkm : Measurable (K x) := by
      change Measurable (fun y : Ambient n => ENNReal.ofReal (2 * newtonKernel n (x-y)))
      exact (((measurable_newtonKernel n).comp (measurable_const.sub measurable_id)).const_mul 2).ennreal_ofReal
    change ENNReal.ofReal (F x) = ∫⁻ y, G x * K x y ∂μ
    rw [lintegral_const_mul _ hkm, hscale x hx]
    unfold F G
    exact ENNReal.ofReal_mul (gaussianHeatKernel_pos ht (x-z)).le
  have htrans : (∫⁻ x, ENNReal.ofReal (F x)) = ENNReal.ofReal (∫ y, 2 * g t y ∂μ) := by
    calc
      _ = ∫⁻ x : Ambient n, (∫⁻ y, G x * K x y ∂μ) := lintegral_congr_ae hpoint
      _ = ∫⁻ y, (∫⁻ x : Ambient n, G x * K x y) ∂μ :=
        lintegral_lintegral_swap ((hG.comp measurable_fst).mul hKm).aemeasurable
      _ = ∫⁻ y, ENNReal.ofReal (2 * g t y) ∂μ :=
        lintegral_congr_ae (hne.mono fun y hy => hscalar y hy)
      _ = _ := (ofReal_integral_eq_lintegral_ofReal ((hi t ht).const_mul 2)
        ((hbound t ht).mono fun _ hy => mul_nonneg (by norm_num) hy.1)).symm
  have hFm : Measurable F := by
    apply Measurable.mul
    · unfold gaussianHeatKernel; fun_prop
    · have hmK : Measurable (fun q : Ambient n × Ambient n => newtonKernel n (q.1-q.2)) :=
        (measurable_newtonKernel n).comp (measurable_fst.sub measurable_snd)
      exact (hmK.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.const_mul 2
  have hFi := (lintegral_ofReal_ne_top_iff_integrable hFm.aestronglyMeasurable hnon).mp
    (htrans.trans_ne ENNReal.ofReal_ne_top)
  rw [← ofReal_integral_eq_lintegral_ofReal hFi hnon] at htrans
  have hreal := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnon)
    (integral_nonneg_of_ae ((hbound t ht).mono fun _ hy => mul_nonneg (by norm_num) hy.1))).mp htrans
  have hFalg : F = fun x => 2 * (gaussianHeatKernel n t (x-z) * newtonPotential μ x) := by
    funext x; dsimp [F]; ring
  rw [hFalg] at hFi
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)) _).mp hFi, ?_⟩
  rw [hFalg, integral_const_mul, integral_const_mul] at hreal
  change _ = ∫ y, g t y ∂μ
  linarith only [hreal]

/-- At an atom-free point where the centered Newtonian potential is integrable,
its Gaussian averages converge to its actual representative. No continuity of
the potential in a neighborhood of the point is required. -/
theorem tendsto_gaussianSmooth_newtonPotential {n : ℕ} (hn : 3 ≤ n)
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (z : Ambient n)
    (hno : μ {z} = 0) (hK : Integrable (fun y => newtonKernel n (z-y)) μ) :
    Tendsto (fun t : ℝ => ∫ x : Ambient n, gaussianHeatKernel n t (x-z) *
      newtonPotential μ x) (𝓝[>] 0) (𝓝 (newtonPotential μ z)) := by
  have hne : ∀ᵐ y ∂μ, y ≠ z := by
    rwa [ae_iff, show {y : Ambient n | ¬ y ≠ z} = {z} by ext y; simp]
  let g := fun (t : ℝ) (y : Ambient n) => newtonHeatTail t (z-y)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hm (t : ℝ) : Measurable (g t) :=
    (measurable_newtonHeatTail t).comp (measurable_const.sub measurable_id)
  have hbound (t : ℝ) (ht : 0 < t) : ∀ᵐ y ∂μ, 0 ≤ g t y ∧ g t y ≤ newtonKernel n (z-y) := by
    filter_upwards [hne] with y hy
    exact newtonHeatTail_bounds hn ht.le (sub_ne_zero.mpr hy.symm)
  have hi (t : ℝ) (ht : 0 < t) : Integrable (g t) μ :=
    hK.mono' (hm t).aestronglyMeasurable ((hbound t ht).mono fun _ hy => by
      rw [Real.norm_eq_abs, abs_of_nonneg hy.1]; exact hy.2)
  have hlim : Tendsto (fun t : ℝ => ∫ y, g t y ∂μ) (𝓝[>] 0) (𝓝 (newtonPotential μ z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => newtonKernel n (z-y))
    · exact Eventually.of_forall fun t => (hm t).aestronglyMeasurable
    · exact hpos.mono fun t ht => (hbound t ht).mono fun _ hy => by
        rw [Real.norm_eq_abs, abs_of_nonneg hy.1]; exact hy.2
    · exact hK
    · filter_upwards [hne] with y hy
      exact tendsto_newtonHeatTail_zero hn (sub_ne_zero.mpr hy.symm)
  refine hlim.congr' (hpos.mono fun t ht => ?_)
  exact (gaussianSmooth_newtonPotential_eq_heatTail hn μ z hno hK ht).2.symm

end Codimension
