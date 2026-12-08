module

public import Codimension.FixedSource
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

@[expose] public section

/-! The Gaussian representation of the Newtonian kernel in Section 3. -/

open MeasureTheory Set

namespace Codimension

/-- The heat kernel for Brownian generator `Δ/2`. -/
noncomputable def gaussianHeatKernel (n : ℕ) (v : ℝ) (x : Ambient n) : ℝ :=
  (2 * Real.pi * v) ^ (-((n : ℝ) / 2)) * Real.exp (-(‖x‖ ^ 2 / 2) / v)

theorem integral_gaussian_scale {m a : ℝ} (hm : 1 < m) (ha : 0 < a) :
    (∫ v : ℝ in Ioi 0, v ^ (-m) * Real.exp (-a / v)) =
      (1 / a) ^ (m - 1) * Real.Gamma (m - 1) := by
  let g (t : ℝ) := t ^ (m - 1 - 1) * Real.exp (-(a * t))
  have hinv := integral_comp_rpow_Ioi g (p := -1) (by norm_num)
  calc
    _ = ∫ v : ℝ in Ioi 0, (|(-1 : ℝ)| * v ^ ((-1 : ℝ) - 1)) • g (v ^ (-1 : ℝ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v hv
      have hv' : 0 < v := hv
      simp only [g, abs_neg, abs_one, one_mul, smul_eq_mul]
      rw [← Real.rpow_mul hv'.le, show -(a * v ^ (-1 : ℝ)) = -a / v by
        rw [Real.rpow_neg_one]; ring]
      rw [← mul_assoc, ← Real.rpow_add hv']
      congr 2
      ring
    _ = ∫ t : ℝ in Ioi 0, g t := hinv
    _ = _ := Real.integral_rpow_mul_exp_neg_mul_Ioi (sub_pos.mpr hm) ha

theorem newtonKernel_eq_half_integral_heat {n : ℕ} (hn : 3 ≤ n) {x : Ambient n}
    (hx : x ≠ 0) :
    newtonKernel n x = (1 / 2) * ∫ v : ℝ in Ioi 0, gaussianHeatKernel n v x := by
  let r := ‖x‖
  let m := (n : ℝ) / 2
  let a := r ^ 2 / 2
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : 1 < m := by dsimp [m]; linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have hgamma : Real.Gamma m = (m - 1) * Real.Gamma (m - 1) := by
    simpa only [sub_add_cancel] using Real.Gamma_add_one (show m - 1 ≠ 0 by linarith)
  have hsplit : (∫ v : ℝ in Ioi 0, gaussianHeatKernel n v x) =
      (2 * Real.pi) ^ (-m) * ∫ v : ℝ in Ioi 0, v ^ (-m) * Real.exp (-a / v) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v hv
    unfold gaussianHeatKernel
    change (2 * Real.pi * v) ^ (-m) * Real.exp (-a / v) = _
    rw [Real.mul_rpow (by positivity) (le_of_lt hv), mul_assoc]
  have hrpow : (r ^ 2) ^ (m - 1) = r ^ (- (2 - (n : ℝ))) := by
    calc
      _ = r ^ ((2 : ℝ) * (m - 1)) := by rw [Real.rpow_mul hr.le, Real.rpow_ofNat]
      _ = _ := by congr 1; dsimp [m]; ring
  have hscale : (1 / a) ^ (m - 1) = (2 : ℝ) ^ m / 2 * r ^ (2 - (n : ℝ)) := by
    rw [show 1 / a = 2 / r ^ 2 by dsimp [a]; field_simp,
      Real.div_rpow (by norm_num) (sq_nonneg _), hrpow,
      Real.rpow_neg hr.le, div_inv_eq_mul]
    rw [Real.rpow_sub_one (by norm_num)]
  rw [hsplit, integral_gaussian_scale hm ha, hscale, Real.rpow_neg (by positivity),
    Real.mul_rpow (by norm_num) Real.pi_pos.le]
  unfold newtonKernel unitSphereArea
  change r ^ (2 - (n : ℝ)) / (((n : ℝ) - 2) * (2 * Real.pi ^ m / Real.Gamma m)) = _
  rw [hgamma]
  have hpow2 : (2 : ℝ) ^ m ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hpowpi : Real.pi ^ m ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  field_simp [hpow2, hpowpi, hgamma, (Real.Gamma_pos_of_pos (sub_pos.mpr hm)).ne',
    show (n : ℝ) - 2 ≠ 0 by linarith, show m - 1 ≠ 0 by linarith]
  dsimp [m] at *
  ring

end Codimension
