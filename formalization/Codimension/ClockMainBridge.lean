module
public import Codimension.ClockSourceGeometry
public import Codimension.ClockSourceLimit
import Mathlib.Tactic

@[expose] public section
open Set Filter MeasureTheory InnerProductSpace Function
open scoped ENNReal Topology Gradient

namespace Codimension

noncomputable def clockDirection {n : ℕ} (V : Ambient n → ℝ) (e₀ : Ambient n)
    (x : Ambient n) : Ambient n :=
  if gradient V x = 0 then e₀ else ‖gradient V x‖⁻¹ • gradient V x

theorem measurable_clockDirection {n : ℕ} {V : Ambient n → ℝ}
    (hV : ContDiff ℝ 1 V) (e₀ : Ambient n) : Measurable (clockDirection V e₀) := by
  have hg : Continuous (gradient V) := (InnerProductSpace.toDual ℝ (Ambient n)).symm.continuous.comp
    (hV.continuous_fderiv (by norm_num))
  exact measurable_const.ite (measurableSet_eq_fun hg.measurable measurable_const)
      (hg.norm.measurable.inv.smul hg.measurable)

theorem norm_clockDirection {n : ℕ} {V : Ambient n → ℝ}
    {e₀ : Ambient n} (he₀ : ‖e₀‖ = 1) (x : Ambient n) : ‖clockDirection V e₀ x‖ = 1 := by
  unfold clockDirection
  by_cases h : gradient V x = 0
  · rw [ite_eq_left h,he₀]
  · rw [ite_eq_right h,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem integrableOn_clock_separated_main_curvature {n : ℕ} (hn : 3 ≤ n)
    (σ : Measure (Ambient n)) [IsFiniteMeasure σ] {K A : Set (Ambient n)}
    (hK : IsCompact K) (hσ : σ Kᶜ = 0)
    (hA : MeasurableSet A) (hAb : Bornology.IsBounded A)
    (e : Ambient n → Ambient n) (he : Measurable e) (he₁ : ∀ x ∈ A, ‖e x‖ ≤ 1)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hsep : ∀ x ∈ A, Metric.closedBall x R ⊆ Kᶜ) :
    IntegrableOn (fun x => max 0 (-(fderiv ℝ (fderiv ℝ (newtonPotential σ)) x (e x) (e x)))) A := by
  have h₂ : ContDiff ℝ 2 (clockMollifiedNewtonSource σ r) :=
    (contDiff_clockMollifiedNewtonSource hn σ hr).of_le (by simp)
  have hH := ((contDiff_succ_iff_fderiv (n := 1)).mp h₂).2.2.continuous_fderiv (by norm_num)
  have hi := (integrableOn_clock_directional_hessian hH hA hAb he he₁).neg
  have hz : Integrable (fun _ : Ambient n => (0:ℝ)) (volume.restrict A) := integrable_zero _ _ _
  apply (Integrable.sup hz hi).congr
  filter_upwards [ae_restrict_mem hA] with x hx
  have h := clockMollifiedNewtonSource_eq_hessian σ hK hσ hr hrR (hsep x hx)
  change max 0 (-(fderiv ℝ (fderiv ℝ (clockMollifiedNewtonSource σ r)) x (e x) (e x))) = _
  rw [h]

theorem ofReal_clock_main_curvature_integral {n : ℕ}
    (σ : Measure (Ambient n)) (E : Set (Ambient n)) (e : Ambient n → Ambient n)
    (hi : IntegrableOn (fun x => max 0 (-(fderiv ℝ (fderiv ℝ (newtonPotential σ))
      x (e x) (e x)))) E) :
    ENNReal.ofReal (∫ x in E,max 0 (-(fderiv ℝ (fderiv ℝ (newtonPotential σ))
      x (e x) (e x)))) = ∫⁻ x in E, positiveDirectionalCurvature σ x (e x) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => le_max_left _ _)]
  simp only [positiveDirectionalCurvature,ENNReal.ofReal_max,ENNReal.ofReal_zero,zero_sup]

theorem clock_main_integral_le_of_normalized {n : ℕ}
    (σ : Measure (Ambient n)) (E : Set (Ambient n)) (e : Ambient n → Ambient n)
    {r B : ℝ} (hr : 0 < r) (hr₁ : r < 1) (hB : 0 ≤ B)
    (hi : IntegrableOn (fun x => max 0 (-(fderiv ℝ (fderiv ℝ (newtonPotential σ))
      x (e x) (e x)))) E)
    (h : normalizedCurvature σ E e r ≤ ENNReal.ofReal B) :
    (∫ x in E,max 0 (-(fderiv ℝ (fderiv ℝ (newtonPotential σ)) x (e x) (e x)))) ≤
      B*Real.log (1/r) := by
  have hlog : 0 < Real.log (1/r) := Real.log_pos ((one_lt_div hr).mpr hr₁)
  rw [normalizedCurvature,← ofReal_clock_main_curvature_integral σ E e hi] at h
  have h' := (ENNReal.div_le_iff
    (ENNReal.ofReal_pos.mpr hlog).ne'
    (ENNReal.ofReal_ne_top)).mp h
  rw [← ENNReal.ofReal_mul hB] at h'
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB hlog.le)).mp h'

end Codimension
