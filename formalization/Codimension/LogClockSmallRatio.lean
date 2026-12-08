module

public import Codimension.LogClockSpatialCutoff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory Filter Harmonic Function
open scoped ENNReal Topology Interval

namespace Codimension

/-- The discarded small-G/U sector in Step 1 contributes at most
T^γ/γ, directly from the actual Green height-flux bound. -/
theorem green_log_clock_small_ratio_bound {n : ℕ} (hn : 3 ≤ n)
    {U E : Set (Ambient n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {p : Ambient n} (hp : p ∈ U) (hE : MeasurableSet E) (hEU : E ⊆ U \ {p})
    {G ψ : Ambient n → ℝ} {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hψ : ∀ x ∈ E, ψ x ∈ Icc 0 1)
    (hheight : ∀ x ∈ E, greenNewton U p x ∈ Ioc 0 T)
    (hG : ∀ x ∈ E, G x ≤ (greenNewton U p x)^(1+γ)) :
    let u := greenNewton U p
    (∫⁻ x in E, ENNReal.ofReal (G x * ψ x * ‖fderiv ℝ u x‖^2 /(u x)^2)) ≤
      ENNReal.ofReal (T^γ/γ) := by
  let u := greenNewton U p
  let w : ℝ → ℝ≥0∞ := (Ioc 0 T).indicator (fun z => ENNReal.ofReal (z^(γ-1)))
  have hw : Measurable w :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (γ-1))).indicator measurableSet_Ioc
  have hf := green_integrated_flux_borel hn hU hUb hp w hw
  dsimp only at hf
  have hI : IntegrableOn (fun z : ℝ => z^(γ-1)) (Ioc 0 T) := by
    have hh : IntervalIntegrable (fun z : ℝ => z^(γ-1)) volume 0 T :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact hh.1
  have hwint : (∫⁻ z in Ioi (0 : ℝ), w z) = ENNReal.ofReal (T^γ/γ) := by
    rw [show w = (Ioc 0 T).indicator (fun z => ENNReal.ofReal (z^(γ-1))) from rfl,
      lintegral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (show Ioc (0:ℝ) T ⊆ Ioi 0 from fun _ hz => hz.1),
      ← ofReal_integral_eq_lintegral_ofReal hI
        ((ae_restrict_mem measurableSet_Ioc).mono fun z hz => Real.rpow_nonneg hz.1.le _),
      ← intervalIntegral.integral_of_le hT.le,
      integral_rpow (Or.inl (by linarith : -1 < γ-1))]
    have hγeq : γ-1+1 = γ := by ring
    rw [hγeq,Real.zero_rpow hγ.ne',sub_zero]
  calc
    _ ≤ ∫⁻ x in E, w (u x) * ENNReal.ofReal (‖fderiv ℝ u x‖^2) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hE] with x hx
      have hu : 0 < u x := (hheight x hx).1
      rw [show w (u x) = ENNReal.ofReal ((u x)^(γ-1)) from indicator_of_mem (hheight x hx) _,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
      apply ENNReal.ofReal_le_ofReal
      have hGX : G x*ψ x ≤ (u x)^(1+γ) :=
        (mul_le_mul_of_nonneg_right (hG x hx) (hψ x hx).1).trans
          (mul_le_of_le_one_right (Real.rpow_nonneg hu.le _) (hψ x hx).2)
      calc
        _ = ((G x*ψ x)/(u x)^2)*‖fderiv ℝ u x‖^2 := by ring
        _ ≤ ((u x)^(1+γ)/(u x)^2)*‖fderiv ℝ u x‖^2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hGX (sq_nonneg _)) (sq_nonneg _)
        _ = _ := by
          rw [← Real.rpow_natCast (u x) 2, ← Real.rpow_sub hu]
          simp only [Nat.cast_ofNat]
          rw [show 1+γ-(2:ℝ) = γ-1 by ring]
    _ ≤ ∫⁻ x in U \ {p}, w (u x) * ENNReal.ofReal (‖fderiv ℝ u x‖^2) :=
      lintegral_mono_set hEU
    _ ≤ _ := hf.trans_eq hwint

end Codimension
