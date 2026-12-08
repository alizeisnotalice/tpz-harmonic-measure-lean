module
public import Codimension.EulerianBellman
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public section
open Set Filter MeasureTheory
open scoped Interval Matrix

namespace Codimension

noncomputable def spectralFloorMask (ell : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :=
  ell • M + ((1-ell)/3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem spectralFloorMask_posDef {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.PosSemidef) {ell : ℝ} (hell₀ : 0 ≤ ell) (hell₁ : ell < 1) :
    (spectralFloorMask ell M).PosDef := by
  rw [spectralFloorMask,add_comm]
  exact ((Matrix.PosDef.one : (1 : Matrix (Fin 3) (Fin 3) ℝ).PosDef).smul
    (by linarith : 0 < (1-ell)/3)).add_posSemidef (hM.smul hell₀)

theorem spectralFloorMask_trace {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.trace = 1) (ell : ℝ) : (spectralFloorMask ell M).trace = 1 := by
  simp [spectralFloorMask,Matrix.trace_add,Matrix.trace_smul,hM]

theorem spectralFloorMask_lower {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.PosSemidef) {ell : ℝ} (hell : 0 ≤ ell) :
    (spectralFloorMask ell M - ((1-ell)/3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef := by
  simp only [spectralFloorMask,add_sub_cancel_right]
  exact hM.smul hell

/-- Temporal FTC of the integrated Eulerian inequality, with signs fixed to
the paper convention. The derivative inputs are separate spatial identities. -/
theorem spectral_entropy_time_bound {a b α : ℝ} (hab : a ≤ b)
    (P H E dH dE : ℝ → ℝ)
    (hH : ∀ t ∈ Icc a b, HasDerivAt H (dH t) t)
    (hE : ∀ t ∈ Icc a b, HasDerivAt E (dE t) t)
    (hPi : IntervalIntegrable P volume a b)
    (hHi : IntervalIntegrable dH volume a b)
    (hEi : IntervalIntegrable dE volume a b)
    (hineq : ∀ t ∈ Icc a b, α*P t + dE t ≤ -dH t) :
    α*(∫ t in a..b, P t) ≤ H a-H b + (E a-E b) := by
  have hHi' := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun t ht => hH t (by simpa only [uIcc_of_le hab] using ht)) hHi
  have hEi' := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun t ht => hE t (by simpa only [uIcc_of_le hab] using ht)) hEi
  have hh := intervalIntegral.integral_mono_on hab
    ((hPi.const_mul α).add hEi) hHi.neg hineq
  change (∫ t in a..b, α*P t+dE t) ≤ ∫ t in a..b, -dH t at hh
  rw [intervalIntegral.integral_add (hPi.const_mul α) hEi,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_neg,hHi',hEi'] at hh
  linarith

end Codimension
