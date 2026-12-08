module

public import Codimension.GreenRepresentation
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

/-! Local integrability of Newtonian potentials of finite measures. -/

open MeasureTheory Set
open scoped ENNReal

namespace Codimension

/-- The Newton kernel is Lebesgue integrable on every ball centered at zero. -/
theorem newtonKernel_integrableOn_ball {n : ℕ} (hn : 3 ≤ n) (R : ℝ) :
    IntegrableOn (newtonKernel n) (Metric.ball 0 R) := by
  refine integrableOn_ball_of_norm_le_rpow (E := Ambient n) (F := ℝ)
    (hd := ?_) (hα := ?_) (C := (((n : ℝ) - 2) * unitSphereArea n)⁻¹)
    (α := (n : ℝ) - 2) (h_decay := ?_) (h_meas := ?_)
  · simp only [finrank_euclideanSpace_fin]
    omega
  · have h : (n : ℝ) - 2 < (n : ℝ) := by linarith
    simpa only [finrank_euclideanSpace_fin] using h
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (newtonKernel_nonneg hn x)]
    unfold newtonKernel
    rw [show 2 - (n : ℝ) = -((n : ℝ) - 2) by ring]
    exact (div_eq_inv_mul _ _).le
  · exact (measurable_newtonKernel n).aestronglyMeasurable

private theorem newtonKernel_le_at_unit {n : ℕ} (hn : 3 ≤ n) {x : Ambient n}
    (hx : 1 ≤ ‖x‖) :
    newtonKernel n x ≤ (((n : ℝ) - 2) * unitSphereArea n)⁻¹ := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hΓ := Real.Gamma_pos_of_pos (show 0 < (n : ℝ) / 2 by linarith)
  let c := ((n : ℝ) - 2) * unitSphereArea n
  have hc : 0 ≤ c := by
    unfold c unitSphereArea
    exact mul_nonneg (by linarith) (by positivity)
  have hp := Real.rpow_le_rpow_of_nonpos zero_lt_one hx (show 2 - (n : ℝ) ≤ 0 by linarith)
  rw [Real.one_rpow] at hp
  change ‖x‖ ^ (2 - (n : ℝ)) / c ≤ c⁻¹
  exact (div_le_div_of_nonneg_right hp hc).trans_eq (one_div c)

private theorem lintegral_newtonKernel_translate_le {n : ℕ} (hn : 3 ≤ n)
    (A : Set (Ambient n)) (y : Ambient n) :
    (∫⁻ x in A, ENNReal.ofReal (newtonKernel n (x - y))) ≤
      (∫⁻ x in Metric.ball 0 1, ENNReal.ofReal (newtonKernel n x)) +
        ENNReal.ofReal ((((n : ℝ) - 2) * unitSphereArea n)⁻¹) * volume A := by
  let K (x : Ambient n) := ENNReal.ofReal (newtonKernel n x)
  let B := Metric.ball (0 : Ambient n) 1
  let C := ENNReal.ofReal ((((n : ℝ) - 2) * unitSphereArea n)⁻¹)
  let J : Ambient n → ℝ≥0∞ := B.indicator K
  have hJ : Measurable J := (measurable_newtonKernel n).ennreal_ofReal.indicator measurableSet_ball
  have hbound (x : Ambient n) : K (x - y) ≤ J (x - y) + C := by
    by_cases hx : x - y ∈ B
    · change K (x - y) ≤ B.indicator K (x - y) + C
      rw [indicator_of_mem hx]
      exact le_self_add
    · change K (x - y) ≤ B.indicator K (x - y) + C
      rw [indicator_of_notMem hx, zero_add]
      apply ENNReal.ofReal_le_ofReal
      apply newtonKernel_le_at_unit hn
      simpa [B, Metric.mem_ball, dist_zero_right] using hx
  have hshift : MeasurePreserving (fun x : Ambient n => x - y) volume volume := by
    simpa only [sub_eq_add_neg, add_comm] using
      (measurePreserving_add_left (volume : Measure (Ambient n)) (-y))
  have hJy : Measurable (fun x => J (x - y)) := hJ.comp hshift.measurable
  change (∫⁻ x in A, K (x - y)) ≤ (∫⁻ x in B, K x) + C * volume A
  calc
    _ ≤ ∫⁻ x in A, J (x - y) + C := lintegral_mono hbound
    _ = (∫⁻ x in A, J (x - y)) + C * volume A := by
      rw [lintegral_add_left hJy, setLIntegral_const]
    _ ≤ (∫⁻ x, J (x - y)) + C * volume A :=
      add_le_add (lintegral_mono' Measure.restrict_le_self le_rfl) le_rfl
    _ = _ := by rw [hshift.lintegral_comp hJ, lintegral_indicator measurableSet_ball]

theorem integrable_newtonKernel_prod_restrict_of_isBounded {n : ℕ} (hn : 3 ≤ n)
    (σ : Measure (Ambient n)) [IsFiniteMeasure σ] {A : Set (Ambient n)}
    (hAb : Bornology.IsBounded A) :
    Integrable (fun z : Ambient n × Ambient n => newtonKernel n (z.1-z.2))
      ((volume.restrict A).prod σ) := by
  let ν : Measure (Ambient n) := volume.restrict A
  let F := fun z : Ambient n × Ambient n => newtonKernel n (z.1 - z.2)
  let M := (∫⁻ x in Metric.ball 0 1, ENNReal.ofReal (newtonKernel n x)) +
        ENNReal.ofReal ((((n : ℝ) - 2) * unitSphereArea n)⁻¹) * volume A
  have hM : M < ∞ := by
    apply ENNReal.add_lt_top.mpr
    refine ⟨?_, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_⟩
    · rw [← ofReal_integral_eq_lintegral_ofReal (newtonKernel_integrableOn_ball hn 1)
        (ae_of_all _ (newtonKernel_nonneg hn))]
      exact ENNReal.ofReal_lt_top
    · exact lt_of_le_of_lt (measure_mono subset_closure) hAb.isCompact_closure.measure_lt_top
  have hF : Measurable F := (measurable_newtonKernel n).comp (measurable_fst.sub measurable_snd)
  show Integrable F (ν.prod σ)
  have hI : Integrable F (ν.prod σ) := by
    refine ⟨hF.aestronglyMeasurable, ?_⟩
    change ∫⁻ z, ‖F z‖ₑ ∂ν.prod σ < ∞
    have hEq (z : Ambient n × Ambient n) : ‖F z‖ₑ = ENNReal.ofReal (F z) := by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (newtonKernel_nonneg hn _)]
    simp_rw [hEq]
    rw [lintegral_prod_symm _ hF.ennreal_ofReal.aemeasurable]
    refine (lintegral_mono (fun y => lintegral_newtonKernel_translate_le hn A y)).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top hM (measure_lt_top σ Set.univ)
  exact hI

/-- The potential of any finite positive measure is integrable on bounded
observer sets. -/
theorem newtonPotential_integrableOn_isBounded {n : ℕ} (hn : 3 ≤ n)
    (σ : Measure (Ambient n)) [IsFiniteMeasure σ] {A : Set (Ambient n)}
    (hAb : Bornology.IsBounded A) :
    IntegrableOn (newtonPotential σ) A :=
  (integrable_newtonKernel_prod_restrict_of_isBounded hn σ hAb).integral_prod_left

/-- At almost every observer in a bounded set, the Newton kernel is
integrable against the source. -/
theorem ae_integrable_newtonKernel_translate_of_isBounded {n : ℕ} (hn : 3 ≤ n)
    (σ : Measure (Ambient n)) [IsFiniteMeasure σ] {A : Set (Ambient n)}
    (hAb : Bornology.IsBounded A) :
    ∀ᵐ x ∂volume.restrict A, Integrable (fun y => newtonKernel n (x-y)) σ :=
  (integrable_newtonKernel_prod_restrict_of_isBounded hn σ hAb).prod_right_ae

end Codimension
