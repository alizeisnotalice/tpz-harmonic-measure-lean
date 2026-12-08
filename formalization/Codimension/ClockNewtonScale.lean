module
public import Codimension.ClockNewtonSource
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory InnerProductSpace ContinuousLinearMap

namespace Codimension

noncomputable def clockSmoothedKernel (n : ℕ) (r : ℝ) (x : Ambient n) : ℝ :=
  clockMollifiedNewtonSource (Measure.dirac (0 : Ambient n)) r x

theorem clockSmoothedKernel_eq_integral {n : ℕ} (r : ℝ) (x : Ambient n) :
    clockSmoothedKernel n r x = ∫ y, clockRadialKernel n r (x-y) * newtonKernel n y := by
  simp [clockSmoothedKernel,clockMollifiedNewtonSource,newtonPotential]

theorem clockRadialKernel_smul {n : ℕ} {r : ℝ} (hr : 0 < r) (z : Ambient n) :
    clockRadialKernel n r (r • z) = (r^n)⁻¹ * clockRadialKernel n 1 z := by
  simp only [clockRadialKernel,smul_smul,inv_mul_cancel₀ hr.ne',one_smul,one_pow,one_mul,
    mul_inv_rev,inv_one]
  ring

theorem newtonKernel_positive_smul {n : ℕ} {r : ℝ} (hr : 0 < r) (z : Ambient n) :
    newtonKernel n (r • z) = r^(2-(n:ℝ))*newtonKernel n z := by
  simp only [newtonKernel,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
    Real.mul_rpow hr.le (norm_nonneg _)]
  ring

theorem clockSmoothedKernel_smul {n : ℕ} {r : ℝ} (hr : 0 < r) (x : Ambient n) :
    clockSmoothedKernel n r (r • x) = r^(2-(n:ℝ))*clockSmoothedKernel n 1 x := by
  rw [clockSmoothedKernel_eq_integral,clockSmoothedKernel_eq_integral]
  let f := fun y : Ambient n => clockRadialKernel n r (r • x-y)*newtonKernel n y
  have h := Measure.integral_comp_smul_of_nonneg volume f r (hR := hr.le)
  simp only [finrank_euclideanSpace_fin,smul_eq_mul] at h
  have he (y : Ambient n) : f (r • y) =
      ((r^n)⁻¹ * r^(2-(n:ℝ))) * (clockRadialKernel n 1 (x-y)*newtonKernel n y) := by
    dsimp only [f]
    rw [←smul_sub,clockRadialKernel_smul hr,newtonKernel_positive_smul hr]
    ring
  simp_rw [he,integral_const_mul] at h
  change (∫ y,f y) = _
  apply (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero n hr.ne')))
  rw [←h]
  ring

theorem clockSmoothedKernel_Hessian_scale {n : ℕ} {r : ℝ} (hr : 0 < r) (x : Ambient n) :
    fderiv ℝ (fderiv ℝ (clockSmoothedKernel n r)) x =
      r^(-(n:ℝ)) • fderiv ℝ (fderiv ℝ (clockSmoothedKernel n 1)) (r⁻¹ • x) := by
  let f := clockSmoothedKernel n 1
  have he : clockSmoothedKernel n r = r^(2-(n:ℝ)) • (fun y => f (r⁻¹ • y)) := by
    funext y
    have h := clockSmoothedKernel_smul hr (r⁻¹ • y)
    simpa only [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,Pi.smul_apply,smul_eq_mul,f] using h
  have h₁ : fderiv ℝ (fun y => f (r⁻¹ • y)) =
      r⁻¹ • (fun y => fderiv ℝ f (r⁻¹ • y)) := by
    funext y
    exact fderiv_comp_smul (f := f) (x := y) r⁻¹
  rw [he,fderiv_const_smul_field,h₁]
  rw [smul_smul]
  let G : Ambient n → (Ambient n →L[ℝ] ℝ) := fun y => fderiv ℝ f (r⁻¹ • y)
  have hG : fderiv ℝ ((r^(2-(n:ℝ))*r⁻¹) • G) =
      (r^(2-(n:ℝ))*r⁻¹) • fderiv ℝ G :=
    fderiv_const_smul_field (𝕜 := ℝ) (f := G) (r^(2-(n:ℝ))*r⁻¹)
  change fderiv ℝ ((r^(2-(n:ℝ))*r⁻¹) • G) x = _
  rw [hG,Pi.smul_apply]
  have h₂ := fderiv_comp_smul (f := fderiv ℝ f) (x := x) r⁻¹
  change (r^(2-(n:ℝ))*r⁻¹) • fderiv ℝ (fun y => fderiv ℝ f (r⁻¹ • y)) x = _
  rw [h₂,smul_smul]
  have hc : r^(2-(n:ℝ))*r⁻¹*r⁻¹ = r^(-(n:ℝ)) := by
    rw [← Real.rpow_neg_one r,← Real.rpow_add hr,← Real.rpow_add hr]
    congr 1
    ring
  rw [hc]

end Codimension
