module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

public section

/-! Time integration of the de Bruijn and Fisher dissipation identities.
The spatial differential identities are hypotheses here. -/

open MeasureTheory Set
open scoped Interval

namespace Codimension

theorem entropy_increment_from_fisher {a b : ℝ} {h I : ℝ → ℝ}
    (hderiv : ∀ v ∈ uIcc a b, HasDerivAt h (I v / 2) v)
    (hint : IntervalIntegrable I volume a b) :
    (∫ v in a..b, I v) = 2 * (h b - h a) := by
  have hhalf : IntervalIntegrable (fun v => I v / 2) volume a b := hint.div_const 2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hhalf
  rw [intervalIntegral.integral_div] at h
  linarith

/-- Integrating `I' = -J` with the time weight from Section 3. -/
theorem fisher_dissipation_time_identity {a b : ℝ} {I J : ℝ → ℝ}
    (hderiv : ∀ v ∈ uIcc a b, HasDerivAt I (-J v) v)
    (hI : IntervalIntegrable I volume a b)
    (hJ : IntervalIntegrable (fun v => v * J v) volume a b) :
    (∫ v in a..b, v * J v) = a * I a - b * I b + ∫ v in a..b, I v := by
  have hprod : ∀ v ∈ uIcc a b, HasDerivAt (fun v => v * I v) (I v - v * J v) v := by
    intro v hv
    simpa [Pi.mul_def, sub_eq_add_neg] using (hasDerivAt_id v).mul (hderiv v hv)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hI.sub hJ)
  rw [intervalIntegral.integral_sub hI hJ] at h
  linarith

/-- The estimate of the averaged Hessian energy before division by the
logarithmic time length. -/
theorem fisher_dissipation_time_bound {a N : ℝ} {I J : ℝ → ℝ}
    (hderiv : ∀ v ∈ uIcc a 1, HasDerivAt I (-J v) v)
    (hI : IntervalIntegrable I volume a 1)
    (hJ : IntervalIntegrable (fun v => v * J v) volume a 1)
    (ha : a * I a ≤ N) (hI₁ : 0 ≤ I 1) :
    (∫ v in a..1, v * J v) ≤ (∫ v in a..1, I v) + N := by
  rw [fisher_dissipation_time_identity hderiv hI hJ]
  linarith

end Codimension
