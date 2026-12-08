module
public import Codimension.FourierHeat
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory ENNReal

namespace Codimension

/-- Integration of the mixed pairing over all positive times can be
interchanged with the frequency sum under the natural L² coefficient
majorant. The zero frequency contributes exactly zero. -/
theorem spectral_time_pairing_exchange {ι : Type*} [Countable ι]
    (q : ι → ℝ) (a : ι → ℂ) (b : ι → ℝ)
    (hq : ∀ k, 0 ≤ q k) (hb : ∀ k, 0 ≤ b k) (hbs : Summable b)
    (hab : ∀ k, ‖a k‖ ≤ q k * b k) :
    (∫ t : ℝ in Ioi 0, ∑' k, (Real.exp (-t*q k):ℂ)*a k) =
      ∑' k, (a k / (q k : ℂ)) := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let F (k : ι) (t : ℝ) := (Real.exp (-t*q k):ℂ)*a k
  have hzero (k : ι) (hz : q k = 0) : a k = 0 := by
    have h := hab k
    rw [hz,zero_mul] at h
    exact norm_le_zero_iff.mp h
  have hEi (k : ι) (hk : 0 < q k) : Integrable (fun t => Real.exp (-t*q k)) ν := by
    change IntegrableOn (fun t => Real.exp (-t*q k)) (Ioi (0:ℝ))
    have heq (t : ℝ) : -t*q k = -q k*t := by ring
    simpa only [heq] using (integrableOn_exp_mul_Ioi (a := -q k) (neg_neg_of_pos hk) 0)
  have hI (k : ι) : Integrable (F k) ν := by
    rcases (hq k).eq_or_lt with hk|hk
    · simp [F,hzero k hk.symm]
    · exact ((hEi k hk).ofReal).mul_const _
  have hN (k : ι) : (∫ t, ‖F k t‖ ∂ν) ≤ b k := by
    rcases (hq k).eq_or_lt with hk|hk
    · simpa [F,hzero k hk.symm] using hb k
    · simp only [F,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _),
        integral_mul_const]
      rw [show (∫ t, Real.exp (-t*q k) ∂ν) = (q k)⁻¹ from heat_mode_integral hk]
      exact (mul_le_mul_of_nonneg_left (hab k) (inv_nonneg.mpr hk.le)).trans_eq
        (by rw [← mul_assoc,inv_mul_cancel₀ hk.ne',one_mul])
  have hSN : Summable (fun k => ∫ t, ‖F k t‖ ∂ν) :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg (fun _ => norm_nonneg _)) hN hbs
  change (∫ t, ∑' k, F k t ∂ν) = _
  rw [← integral_tsum_of_summable_integral_norm hI hSN]
  apply tsum_congr
  intro k
  rcases (hq k).eq_or_lt with hk|hk
  · simp [F,hzero k hk.symm]
  · simp only [F,integral_mul_const]
    have hv := Complex.ofRealCLM.integral_comp_comm (hEi k hk)
    change (∫ t, (Real.exp (-t*q k):ℂ) ∂ν) =
      ((↑((∫ t, Real.exp (-t*q k) ∂ν) : ℝ)) : ℂ) at hv
    rw [hv,show (∫ t, Real.exp (-t*q k) ∂ν) = (q k)⁻¹ from heat_mode_integral hk,
      Complex.ofReal_inv,div_eq_mul_inv,mul_comm]

/-- The positive-time Fourier pairing has finite absolute time integral. -/
theorem spectral_time_pairing_integrable {ι : Type*} [Countable ι]
    (q : ι → ℝ) (a : ι → ℂ) (b : ι → ℝ)
    (hq : ∀ k, 0 ≤ q k) (hb : ∀ k, 0 ≤ b k) (hbs : Summable b)
    (hab : ∀ k, ‖a k‖ ≤ q k * b k) :
    IntegrableOn (fun t : ℝ => ∑' k, (Real.exp (-t*q k):ℂ)*a k) (Ioi 0) := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let F (k : ι) (t : ℝ) := (Real.exp (-t*q k):ℂ)*a k
  have hm (k : ι) : Measurable (F k) := by dsimp [F]; fun_prop
  have hzero (k : ι) (hz : q k = 0) : a k = 0 := by
    have h := hab k
    rw [hz,zero_mul] at h
    exact norm_le_zero_iff.mp h
  have hinteg (k : ι) : Integrable (F k) ν ∧ (∫ t, ‖F k t‖ ∂ν) ≤ b k := by
    rcases (hq k).eq_or_lt with hk|hk
    · simpa [F,hzero k hk.symm] using hb k
    · have hEi : Integrable (fun t => Real.exp (-t*q k)) ν := by
        change IntegrableOn (fun t => Real.exp (-t*q k)) (Ioi (0:ℝ))
        have heq (t : ℝ) : -t*q k = -q k*t := by ring
        simpa only [heq] using (integrableOn_exp_mul_Ioi (a := -q k) (neg_neg_of_pos hk) 0)
      refine ⟨(hEi.ofReal).mul_const _,?_⟩
      simp only [F,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _),integral_mul_const]
      rw [show (∫ t, Real.exp (-t*q k) ∂ν) = (q k)⁻¹ from heat_mode_integral hk]
      exact (mul_le_mul_of_nonneg_left (hab k) (inv_nonneg.mpr hk.le)).trans_eq
        (by rw [← mul_assoc,inv_mul_cancel₀ hk.ne',one_mul])
  have hSN : Summable (fun k => ∫ t, ‖F k t‖ ∂ν) :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg (fun _ => norm_nonneg _))
      (fun k => (hinteg k).2) hbs
  have hline (k : ι) : ∫⁻ t, ‖F k t‖ₑ ∂ν = ‖∫ t, ‖F k t‖ ∂ν‖ₑ := by
    dsimp [eNorm]
    rw [lintegral_coe_eq_integral _ (hinteg k).1.norm, coe_nnreal_eq, coe_nnNorm,
      Real.norm_of_nonneg (integral_nonneg (fun t ↦ norm_nonneg (F k t)))]
    simp only [coe_nnNorm]
  refine ⟨(Measurable.tsum hm).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine (lintegral_mono (fun t => eNorm_tsum_le_tsum_eNorm)).trans_lt ?_
  rw [lintegral_tsum (fun k => (hm k).eNorm.aemeasurable),funext hline,lt_top_iff_ne_top]
  exact ENNReal.tsum_coe_ne_top_iff_summable.2 <| NNReal.summable_coe.1 hSN.abs

end Codimension
