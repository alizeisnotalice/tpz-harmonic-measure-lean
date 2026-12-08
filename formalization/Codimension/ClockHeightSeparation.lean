module
public import Codimension.ClockMollifiedGreen
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory Filter Harmonic Function ContinuousLinearMap
open scoped Topology Convolution

namespace Codimension

theorem clockMollifiedGreen_height_decay {n : ℕ} (hn : 3 ≤ n)
    {U F : Set (Ambient n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {p x : Ambient n} {r ρ C α : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hx : Metric.infDist x F + r < ρ)
    (hdec : ∀ y ∈ U, Metric.infDist y F < ρ →
      greenNewton U p y ≤ C*(Metric.infDist y F)^α) :
    clockMollifiedGreen U p r x ≤ C*(Metric.infDist x F+r)^α := by
  let φ := fun y => clockRadialKernel n r (x-y)
  let D := occupationGreenDensity U p
  let B := C*(Metric.infDist x F+r)^α
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg hC (Real.rpow_nonneg (add_nonneg Metric.infDist_nonneg hr.le) _)
  have hφ₀ (y : Ambient n) : 0 ≤ φ y := clockRadialKernel_nonneg n hr _
  have hc := (clockRadialKernel_contDiff n r).continuous
  have hφc : Continuous φ := hc.comp (by fun_prop)
  have hφi : Integrable φ := by
    have hI := hc.integrable_of_hasCompactSupport (μ := volume) (clockRadialKernel_hasCompactSupport hr)
    exact (volume.measurePreserving_sub_left x).integrable_comp_of_integrable hI
  have hD : Integrable D := by
    letI := killedOccupation_isFiniteMeasure (by omega : 0 < n) p hU hUb
    exact (Measure.integrable_toReal_rnDeriv (μ := killedOccupation U p) (ν := volume)).div_const (2:ℝ)
  obtain ⟨M,hM⟩ := (clockRadialKernel_hasCompactSupport (n := n) hr).exists_bound_of_continuous hc
  have hI := hD.bdd_mul hφc.aestronglyMeasurable (ae_of_all _ fun y => hM (x-y))
  have hR := hφi.mul_const B
  have hle : ∀ᵐ y, φ y * D y ≤ φ y * B := by
    have hz := ae_imp_of_ae_restrict (occupationGreenDensity_eq_zero_ae_off
      (by omega : 0 < n) p hU hUb)
    filter_upwards [occupationGreenDensity_eq_newton_ae hn p hU hUb,hz] with y he hzero
    by_cases hdist : r ≤ ‖x-y‖
    · simp [φ,clockRadialKernel_zero_of_le_norm hr hdist]
    · have hdyx : dist y x < r := by rwa [dist_comm,dist_eq_norm,← not_le]
      by_cases hy : y ∈ U
      · have hyb : Metric.infDist y F ≤ Metric.infDist x F + r :=
          (Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := F)).trans
            (add_le_add_right hdyx.le _)
        have hyb' := Real.rpow_le_rpow Metric.infDist_nonneg hyb hα
        exact mul_le_mul_of_nonneg_left
          (he.le.trans ((hdec y hy (hyb.trans_lt hx)).trans
            (mul_le_mul_of_nonneg_left hyb' hC))) (hφ₀ y)
      · exact mul_le_mul_of_nonneg_left ((hzero hy).le.trans hB) (hφ₀ y)
  have h := integral_mono_ae hI hR hle
  rw [integral_mul_const] at h
  have hf : (∫ y, φ y) = 1 := by
    change (∫ y,clockRadialKernel n r (x-y)) = 1
    rw [integral_sub_left_eq_self,clockRadialKernel_integral_one hr]
  rw [hf,one_mul] at h
  rw [clockMollifiedGreen,← convolution_flip,convolution_def]
  simp only [flip_apply,lsmul_apply,smul_eq_mul]
  exact h

theorem eventually_clock_height_separation {n : ℕ} (hn : 3 ≤ n)
    {U F : Set (Ambient n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {p : Ambient n} {ρ C α : ℝ} (hC : 0 < C) (hα : 1 < α)
    (hdec : ∀ y ∈ U, Metric.infDist y F < ρ →
      greenNewton U p y ≤ C*(Metric.infDist y F)^α) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      t^2 < c*t^(1/α) ∧ ∀ x : Ambient n, Metric.infDist x F + t^2 < ρ →
        t < clockMollifiedGreen U p (t^2) x → c*t^(1/α) < Metric.infDist x F := by
  let q := (1/C)^(1/α)
  let c := q/2
  have hq : 0 < q := by dsimp [q]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hα' : 1/α < 1 := (div_lt_one hα₀).mpr hα
  have hpow : 0 < 2-1/α := by linarith
  have hlim : Tendsto (fun t : ℝ => t^(2-1/α)) (𝓝[>] 0) (𝓝 0) := by
    have hl : Tendsto (fun t : ℝ => t^(2-1/α)) (𝓝[>] 0) (𝓝 ((0:ℝ)^(2-1/α))) :=
      (Real.continuousAt_rpow_const 0 (2-1/α) (.inr hpow.le)).continuousWithinAt
    simpa only [Real.zero_rpow hpow.ne'] using hl
  refine ⟨c,hc,?_⟩
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),hlim.eventually (Iio_mem_nhds hc)]
    with t ht ht'
  have ht₀ : 0 < t := ht
  have htp : 0 < t^(1/α) := Real.rpow_pos_of_pos ht₀ _
  have hsmall : t^2 < c*t^(1/α) := by
    calc
      t^2 = t^(2-1/α)*t^(1/α) := by rw [←Real.rpow_add ht₀,sub_add_cancel,Real.rpow_two]
      _ < c*t^(1/α) := mul_lt_mul_of_pos_right ht' htp
  refine ⟨hsmall,fun x hx hv => ?_⟩
  have h1 := hv.trans_le (clockMollifiedGreen_height_decay hn hU hUb
    (by positivity : 0 < t^2) hC.le hα₀.le hx hdec)
  have h2 : t/C < (Metric.infDist x F+t^2)^α := (div_lt_iff₀ hC).mpr (by linarith)
  have he : (q*t^(1/α))^α = t/C := by
    dsimp [q]
    rw [Real.mul_rpow (by positivity : 0 ≤ (1/C) ^ (1/α)) htp.le] <;> try positivity
    have he' : 1/α*α = 1 := by field_simp
    rw [←Real.rpow_mul (by positivity : 0 ≤ 1/C),←Real.rpow_mul ht₀.le,he',Real.rpow_one,Real.rpow_one]
    ring
  rw [←he] at h2
  have h3 := (Real.rpow_lt_rpow_iff (by positivity : 0 ≤ q*t^(1/α))
    (add_nonneg Metric.infDist_nonneg (sq_nonneg t)) hα₀).mp h2
  dsimp [c] at hsmall ⊢
  linarith

end Codimension
