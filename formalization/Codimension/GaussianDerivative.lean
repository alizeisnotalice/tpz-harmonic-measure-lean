module

public import Codimension.GaussianConvolution
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

public section

/-! Spatial and time derivatives of the normalized Gaussian heat kernel. -/

namespace Codimension

open scoped Laplacian RealInnerProductSpace

theorem hasFDerivAt_gaussianHeatKernel {n : ℕ} {v : ℝ} (hv : 0 < v) (x : Ambient n) :
    HasFDerivAt (gaussianHeatKernel n v)
      ((-gaussianHeatKernel n v x / v) • innerSL ℝ x) x := by
  let c : ℝ := (-1) / (2 * v)
  let P : ℝ := (2 * Real.pi * v) ^ (-((n : ℝ) / 2))
  have hexp (z : Ambient n) : c * ‖z‖ ^ 2 = -(‖z‖ ^ 2 / 2) / v := by
    dsimp [c]
    field_simp [hv.ne']
  have hfun : (fun z : Ambient n => P * Real.exp (c * ‖z‖ ^ 2)) = gaussianHeatKernel n v := by
    funext z
    rw [hexp, gaussianHeatKernel]
  have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul c).exp).const_mul P
  rw [hfun] at h
  convert h using 1
  ext z
  simp only [smul_apply, smul_eq_mul, hexp, gaussianHeatKernel]
  dsimp [P, c]
  field_simp [hv.ne']
  ring

theorem hasDerivAt_gaussianHeatKernel_time {n : ℕ} {v : ℝ} (hv : 0 < v)
    (x : Ambient n) :
    HasDerivAt (fun t => gaussianHeatKernel n t x)
      (gaussianHeatKernel n v x * (‖x‖ ^ 2 / (2 * v ^ 2) - (n : ℝ) / (2 * v))) v := by
  let c := 2 * Real.pi
  let a := -(‖x‖ ^ 2 / 2)
  let p := -((n : ℝ) / 2)
  have hcv : 0 < c * v := mul_pos (by dsimp [c]; positivity) hv
  have hscale := ((hasDerivAt_id v).const_mul c).rpow_const (p := p) (Or.inl hcv.ne')
  have hexp := ((hasDerivAt_const v a).div (hasDerivAt_id v) hv.ne').exp
  have h := hscale.mul hexp
  have hderiv :
      (c * 1 * p * (c * v) ^ (p - 1)) * Real.exp (a / v) +
          (c * v) ^ p * (Real.exp (a / v) * ((0 * v - a * 1) / v ^ 2)) =
        gaussianHeatKernel n v x * (‖x‖ ^ 2 / (2 * v ^ 2) - (n : ℝ) / (2 * v)) := by
    rw [Real.rpow_sub_one hcv.ne']
    change _ = (c * v) ^ p * Real.exp (a / v) * (‖x‖ ^ 2 / (2 * v ^ 2) - (n : ℝ) / (2 * v))
    have hc : c ≠ 0 := by dsimp [c]; positivity
    dsimp [a, p]
    field_simp [hv.ne', hc]
    ring
  rw [← hderiv]
  change HasDerivAt ((fun t : ℝ => (c * t) ^ p) * fun t => Real.exp (a / t)) _ v
  simpa only [Pi.div_apply, id_eq] using h

theorem laplacian_gaussianHeatKernel {n : ℕ} {v : ℝ} (hv : 0 < v)
    (x : Ambient n) :
    (Δ (gaussianHeatKernel n v)) x =
      gaussianHeatKernel n v x * (‖x‖ ^ 2 / v ^ 2 - (n : ℝ) / v) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let p := gaussianHeatKernel n v
  let L : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ := innerSL ℝ
  have hderiv : fderiv ℝ p = fun z => (-p z * v⁻¹) • L z := by
    ext z y
    rw [(hasFDerivAt_gaussianHeatKernel hv z).fderiv, div_eq_mul_inv]
  have hsecond := ((hasFDerivAt_gaussianHeatKernel hv x).neg.mul_const v⁻¹).smul
    (L.hasFDerivAt (x := x))
  change HasFDerivAt (fun z => (-p z * v⁻¹) • L z) _ x at hsecond
  have hdiag (i : Fin n) :
      iteratedFDeriv ℝ 2 p x ![b i, b i] =
        p x * ((x.ofLp i) ^ 2 / v ^ 2 - 1 / v) := by
    rw [iteratedFDeriv_two_apply, hderiv, hsecond.fderiv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply,
      neg_apply, Pi.neg_apply, L, innerSL_apply_apply, b, EuclideanSpace.inner_basisFun_real]
    field_simp [hv.ne']
    change p x * (-(v * ⟪b i, b i⟫) + x.ofLp i * ⟪x, b i⟫) = p x * (x.ofLp i ^ 2 - v)
    rw [OrthonormalBasis.inner_eq_one, EuclideanSpace.inner_basisFun_real]
    ring
  change (Δ p) x = _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis p b]
  simp only [hdiag, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← EuclideanSpace.real_norm_sq_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

theorem gaussianHeatKernel_heat_equation {n : ℕ} {v : ℝ} (hv : 0 < v)
    (x : Ambient n) :
    HasDerivAt (fun t => gaussianHeatKernel n t x) ((Δ (gaussianHeatKernel n v)) x / 2) v := by
  rw [laplacian_gaussianHeatKernel hv]
  convert hasDerivAt_gaussianHeatKernel_time hv x using 1
  ring

end Codimension
