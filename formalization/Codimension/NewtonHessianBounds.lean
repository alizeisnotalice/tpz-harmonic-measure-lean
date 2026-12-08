module

public import Codimension.NewtonKernelRegularity
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic

@[expose] public section

/-! Off-pole derivative bounds for Newtonian kernels. -/

open Filter
open scoped Topology

namespace Codimension

/-- The radial Hessian before taking its trace. -/
theorem fderiv_fderiv_normSq_rpow_apply {n : ℕ} (x : Ambient n) (p : ℝ)
    (hx : x ≠ 0) (u v : Ambient n) :
    fderiv ℝ (fderiv ℝ (fun y : Ambient n => (‖y‖ ^ 2) ^ p)) x u v =
      (2 * p * (‖x‖ ^ 2) ^ (p - 1)) * inner ℝ u v +
        (4 * p * (p - 1) * (‖x‖ ^ 2) ^ (p - 2)) * inner ℝ x u * inner ℝ x v := by
  let f : Ambient n → ℝ := fun y => (‖y‖ ^ 2) ^ p
  let L : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ := innerSL ℝ
  let A (y : Ambient n) := 2 * p * (‖y‖ ^ 2) ^ (p - 1)
  have hD : fderiv ℝ f =ᶠ[𝓝 x] fun y => A y • L y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact (hasFDerivAt_normSq_rpow y p hy).fderiv
  have hA := (hasFDerivAt_normSq_rpow x (p - 1) hx).const_mul (2 * p)
  have h2 := hA.smul (L.hasFDerivAt (x := x))
  change HasFDerivAt (fun y => A y • L y) _ x at h2
  have h2' := (h2.congr_of_eventuallyEq hD).fderiv
  change fderiv ℝ (fderiv ℝ f) x u v = _
  rw [h2']
  simp only [L, add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [innerSL_apply_apply, innerSL_apply_apply]
  rw [show p - 1 - 1 = p - 2 by ring]
  ring

/-- A dimension-independent estimate in the squared radius. -/
theorem norm_fderiv_fderiv_normSq_rpow_le {n : ℕ} (x : Ambient n) (p : ℝ) (hx : x ≠ 0) :
    ‖fderiv ℝ (fderiv ℝ (fun y : Ambient n => (‖y‖ ^ 2) ^ p)) x‖ ≤
      (|2 * p| + |4 * p * (p - 1)|) * (‖x‖ ^ 2) ^ (p - 1) := by
  let r : ℝ := ‖x‖ ^ 2
  let a := 2 * p * r ^ (p - 1)
  let b := 4 * p * (p - 1) * r ^ (p - 2)
  have hr : 0 < r := pow_pos (norm_pos_iff.mpr hx) _
  have hp : r ^ (p - 2) * r = r ^ (p - 1) := by
    calc
      _ = r ^ (p - 2) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add hr]
        congr 1
        ring
  have hfactor₁ : ‖a‖ = |2 * p| * r ^ (p - 1) := by
    dsimp only [a]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.le _)]
  have hfactor₂ : ‖b‖ * r = |4 * p * (p - 1)| * r ^ (p - 1) := by
    dsimp only [b]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.le _), mul_assoc, hp]
  have hconstant : ‖a‖ + ‖b‖ * r = (|2 * p| + |4 * p * (p - 1)|) * r ^ (p - 1) := by
    rw [hfactor₁, hfactor₂, ← add_mul]
  change _ ≤ (|2 * p| + |4 * p * (p - 1)|) * r ^ (p - 1)
  rw [← hconstant]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [fderiv_fderiv_normSq_rpow_apply x p hx u v]
  change ‖a * inner ℝ u v + b * inner ℝ x u * inner ℝ x v‖ ≤
    (‖a‖ + ‖b‖ * r) * ‖u‖ * ‖v‖
  have hup (s t : Ambient n) : ‖inner ℝ s t‖ ≤ ‖s‖ * ‖t‖ := norm_inner_le_norm s t
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul]
  calc
    _ ≤ ‖a‖ * (‖u‖ * ‖v‖) + ‖b‖ * (‖x‖ * ‖u‖) * (‖x‖ * ‖v‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (hup u v) (norm_nonneg _))
        (mul_le_mul (mul_le_mul_of_nonneg_left (hup x u) (norm_nonneg _)) (hup x v)
          (norm_nonneg _) (by positivity))
    _ = _ := by dsimp [r]; ring

/-- The Newton Hessian is bounded by a multiple of the inverse nth power
of the distance to its pole. -/
theorem norm_fderiv_fderiv_newtonKernel_le {n : ℕ} (x : Ambient n) (hx : x ≠ 0) :
    ‖fderiv ℝ (fderiv ℝ (newtonKernel n)) x‖ ≤
      ‖(((n : ℝ) - 2) * unitSphereArea n)⁻¹‖ *
        (|2 - (n : ℝ)| + |(2 - (n : ℝ)) * (-(n : ℝ))|) *
        ‖x‖ ^ (-(n : ℝ)) := by
  let c : ℝ := (((n : ℝ) - 2) * unitSphereArea n)⁻¹
  let p : ℝ := (2 - (n : ℝ)) / 2
  let f (y : Ambient n) : ℝ := (‖y‖ ^ 2) ^ p
  have heq : newtonKernel n = c • f := by
    funext y
    simp only [newtonKernel, norm_rpow_newtonExponent_eq_normSq, f, p, c, Pi.smul_apply,
      smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hpower : (‖x‖ ^ 2) ^ (p - 1) = ‖x‖ ^ (-(n : ℝ)) := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    dsimp only [p]
    push_cast
    ring
  have hp₁ : 2 * p = 2 - (n : ℝ) := by dsimp [p]; ring
  have hp₂ : 4 * p * (p - 1) = (2 - (n : ℝ)) * (-(n : ℝ)) := by dsimp [p]; ring
  rw [heq, fderiv_const_smul_field (f := f) c,
    fderiv_const_smul_field (f := fderiv ℝ f) c, Pi.smul_apply]
  have h := norm_fderiv_fderiv_normSq_rpow_le x p hx
  rw [hp₁, hp₂, hpower] at h
  calc
    _ ≤ ‖c‖ * ‖fderiv ℝ (fderiv ℝ f) x‖ := ContinuousLinearMap.opNorm_smul_le c _
    _ ≤ ‖c‖ * ((|2 - (n : ℝ)| + |(2 - (n : ℝ)) * (-(n : ℝ))|) *
        ‖x‖ ^ (-(n : ℝ))) := mul_le_mul_of_nonneg_left h (norm_nonneg c)
    _ = _ := by change ‖c‖ * (_ * _) = ‖c‖ * _ * _; rw [mul_assoc]

end Codimension
