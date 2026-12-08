module

public import Codimension.TimeWindowEnvelope
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

@[expose] public section

/-! Absorption of polynomial growth by a Gaussian envelope. -/

open MeasureTheory

namespace Codimension

theorem one_add_sq_pow_mul_exp_neg_two_le {b : ℝ} (hb : 0 < b) (m : ℕ) (r : ℝ) :
    (1 + r^2)^m * Real.exp (-(2*b) * r^2) ≤
      ((m.factorial : ℝ) / b^m * Real.exp b) * Real.exp (-b * r^2) := by
  let q := b * (1 + r^2)
  let c := (m.factorial : ℝ) / b^m
  have hfact : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr m.factorial_pos
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hprod : q^m ≤ Real.exp q * (m.factorial : ℝ) :=
    (div_le_iff₀ hfact).mp (Real.pow_div_factorial_le_exp q hq m)
  have hbound : (1 + r^2)^m ≤ c * Real.exp q := by
    have hbpow : 0 < b^m := pow_pos hb _
    dsimp only [c]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hbpow).mpr
    simpa only [q, mul_pow, mul_comm] using hprod
  calc
    _ ≤ (c * Real.exp q) * Real.exp (-(2*b) * r^2) :=
      mul_le_mul_of_nonneg_right hbound (Real.exp_nonneg _)
    _ = c * Real.exp (q - (2*b)*r^2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ = _ := by
      rw [show q - (2*b)*r^2 = b + -b * r^2 by dsimp [q]; ring, Real.exp_add, ← mul_assoc]

theorem integrable_one_add_sq_pow_mul_exp_neg {n : ℕ} {b : ℝ} (hb : 0 < b) (m : ℕ) :
    Integrable (fun x : Ambient n => (1 + ‖x‖^2)^m * Real.exp (-(2*b) * ‖x‖^2)) := by
  refine ((integrable_exp_neg_mul_norm_sq (n := n) hb).const_mul
    ((m.factorial : ℝ) / b^m * Real.exp b)).mono'
    (show AEStronglyMeasurable (fun x : Ambient n =>
      (1 + ‖x‖^2)^m * Real.exp (-(2*b) * ‖x‖^2)) volume from
      (show Continuous _ by fun_prop).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact one_add_sq_pow_mul_exp_neg_two_le hb m ‖x‖

end Codimension
