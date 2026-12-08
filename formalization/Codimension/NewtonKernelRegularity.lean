module

public import Codimension.FixedSource
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic

@[expose] public section

/-!
# Regularity of the Newton kernel away from its pole

The normalization factor in `newtonKernel` is constant.  Thus all local
regularity away from zero comes from the norm and the real power map.  This
file records that reduction at arbitrary finite differentiability order.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology Laplacian

namespace Codimension

/-- First derivative of a real power of the squared norm, at a nonzero point.
Unlike the global `norm_rpow` API, this permits negative powers because the
calculation is explicitly localized away from the pole. -/
theorem hasFDerivAt_normSq_rpow {n : ℕ} (x : Ambient n) (p : ℝ) (hx : x ≠ 0) :
    HasFDerivAt (fun y : Ambient n ↦ (‖y‖ ^ 2) ^ p)
      ((2 * p * (‖x‖ ^ 2) ^ (p - 1)) • innerSL ℝ x) x := by
  have hsq : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const (p := p)
    (Or.inl hsq) using 1
  ext y
  simp only [smul_apply, smul_eq_mul, mul_assoc]
  ring

/-- The radial Hessian trace formula, written using the squared radius. -/
theorem laplacian_normSq_rpow {n : ℕ} (x : Ambient n) (p : ℝ) (hx : x ≠ 0) :
    Δ (fun y : Ambient n ↦ (‖y‖ ^ 2) ^ p) x =
      (2 * p * ((n : ℝ) + 2 * (p - 1))) * (‖x‖ ^ 2) ^ (p - 1) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let f : Ambient n → ℝ := fun y ↦ (‖y‖ ^ 2) ^ p
  let L : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ := innerSL ℝ
  let A : Ambient n → ℝ := fun y ↦ 2 * p * (‖y‖ ^ 2) ^ (p - 1)
  have hderiv : fderiv ℝ f =ᶠ[𝓝 x] fun z ↦ A z • L z := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with z hz
    have hz0 : z ≠ 0 := by simpa using hz
    exact (hasFDerivAt_normSq_rpow z p hz0).fderiv
  have hA := (hasFDerivAt_normSq_rpow x (p - 1) hx).const_mul (2 * p)
  have hsecond := hA.smul (L.hasFDerivAt (x := x))
  change HasFDerivAt (fun z ↦ A z • L z) _ x at hsecond
  have hsecond' : HasFDerivAt (fderiv ℝ f) _ x := hsecond.congr_of_eventuallyEq hderiv
  have hdiag (i : Fin n) :
      iteratedFDeriv ℝ 2 f x ![b i, b i] =
        (4 * p * (p - 1) * (‖x‖ ^ 2) ^ (p - 2) * (x.ofLp i) ^ 2) +
          (2 * p * (‖x‖ ^ 2) ^ (p - 1)) := by
    rw [iteratedFDeriv_two_apply, hsecond'.fderiv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply,
      L, innerSL_apply_apply, b, EuclideanSpace.inner_basisFun_real]
    rw [innerSL_apply_apply, innerSL_apply_apply]
    rw [OrthonormalBasis.inner_eq_one, EuclideanSpace.inner_basisFun_real]
    have hsub : p - 1 - 1 = p - 2 := by ring
    rw [hsub]
    ring
  change (Δ f) x = _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  simp only [hdiag, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, ← EuclideanSpace.real_norm_sq_eq]
  have hbase : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) _
  have hpower : (‖x‖ ^ 2) ^ (p - 2) * (‖x‖ ^ 2) = (‖x‖ ^ 2) ^ (p - 1) := by
    calc
      (‖x‖ ^ 2) ^ (p - 2) * (‖x‖ ^ 2) =
          (‖x‖ ^ 2) ^ (p - 2) * (‖x‖ ^ 2) ^ 1 := by rw [Real.rpow_one]
      _ = (‖x‖ ^ 2) ^ ((p - 2) + 1) := (Real.rpow_add hbase _ _).symm
      _ = (‖x‖ ^ 2) ^ (p - 1) := by
        congr 1
        ring
  calc
    4 * p * (p - 1) * (‖x‖ ^ 2) ^ (p - 2) * ‖x‖ ^ 2 +
        2 * p * ((n : ℝ) * (‖x‖ ^ 2) ^ (p - 1)) =
      (4 * p * (p - 1) + 2 * p * (n : ℝ)) * (‖x‖ ^ 2) ^ (p - 1) := by
        rw [← hpower]
        ring
    _ = 2 * p * ((n : ℝ) + 2 * (p - 1)) * (‖x‖ ^ 2) ^ (p - 1) := by ring

/-- The Newton exponent may be written using the squared radius. -/
theorem norm_rpow_newtonExponent_eq_normSq {n : ℕ} (x : Ambient n) :
    ‖x‖ ^ (2 - (n : ℝ)) = (‖x‖ ^ 2) ^ ((2 - (n : ℝ)) / 2) := by
  calc
    ‖x‖ ^ (2 - (n : ℝ)) = ‖x‖ ^ ((2 : ℝ) * ((2 - (n : ℝ)) / 2)) := by
      congr 1
      ring
    _ = (‖x‖ ^ (2 : ℝ)) ^ ((2 - (n : ℝ)) / 2) :=
      Real.rpow_mul (norm_nonneg _) _ _
    _ = (‖x‖ ^ 2) ^ ((2 - (n : ℝ)) / 2) :=
      congrArg (fun r : ℝ ↦ r ^ ((2 - (n : ℝ)) / 2)) (Real.rpow_natCast ‖x‖ 2)

/-- The unnormalized Newton radial power is harmonic away from zero. -/
theorem laplacian_norm_rpow_newtonExponent {n : ℕ} (x : Ambient n) (hx : x ≠ 0) :
    Δ (fun y : Ambient n ↦ ‖y‖ ^ (2 - (n : ℝ))) x = 0 := by
  have hfun : (fun y : Ambient n ↦ ‖y‖ ^ (2 - (n : ℝ))) =
      (fun y : Ambient n ↦ (‖y‖ ^ 2) ^ ((2 - (n : ℝ)) / 2)) := by
    funext y
    exact norm_rpow_newtonExponent_eq_normSq y
  rw [hfun, laplacian_normSq_rpow x ((2 - (n : ℝ)) / 2) hx]
  ring

theorem contDiffAt_newtonKernel {n k : ℕ} {x : Ambient n} (hx : x ≠ 0) :
    ContDiffAt ℝ k (newtonKernel n) x := by
  unfold newtonKernel
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hpow : ContDiffAt ℝ k (fun r : ℝ ↦ r ^ (2 - (n : ℝ))) ‖x‖ :=
    Real.contDiffAt_rpow_const (Or.inl hnorm)
  have hradial : ContDiffAt ℝ k (fun y : Ambient n ↦ ‖y‖ ^ (2 - (n : ℝ))) x := by
    simpa only [Function.comp_def] using hpow.comp x (contDiffAt_norm ℝ hx)
  exact hradial.div_const _

theorem contDiffOn_newtonKernel {n k : ℕ} :
    ContDiffOn ℝ k (newtonKernel n) ({0}ᶜ : Set (Ambient n)) := by
  intro x hx
  exact (contDiffAt_newtonKernel (by simpa using hx)).contDiffWithinAt

/-- The pointwise Laplacian of the normalized kernel is the same constant
multiple of the radial-power Laplacian.  Thus the sole remaining analytic
calculation for harmonicity is the trace of the Hessian of `‖x‖^(2 - n)`. -/
theorem laplacian_newtonKernel_eq_radial {n : ℕ} {x : Ambient n} (hx : x ≠ 0) :
    Δ (newtonKernel n) x =
      (((n : ℝ) - 2) * unitSphereArea n)⁻¹ *
        Δ (fun y : Ambient n ↦ ‖y‖ ^ (2 - (n : ℝ))) x := by
  let c : ℝ := ((n : ℝ) - 2) * unitSphereArea n
  let radial : Ambient n → ℝ := fun y ↦ ‖y‖ ^ (2 - (n : ℝ))
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hpow : ContDiffAt ℝ 2 (fun r : ℝ ↦ r ^ (2 - (n : ℝ))) ‖x‖ :=
    Real.contDiffAt_rpow_const (Or.inl hnorm)
  have hradial : ContDiffAt ℝ 2 radial x := by
    dsimp only [radial]
    simpa only [Function.comp_def] using hpow.comp x (contDiffAt_norm ℝ hx)
  have hkernel : newtonKernel n = c⁻¹ • radial := by
    funext y
    simp only [c, radial, newtonKernel, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hkernel]
  simpa only [Pi.smul_apply, smul_eq_mul] using
    InnerProductSpace.laplacian_smul c⁻¹ hradial

/-- A direct harmonicity consequence once the radial Hessian trace is supplied. -/
theorem laplacian_newtonKernel_eq_zero_of_radial {n : ℕ} {x : Ambient n} (hx : x ≠ 0)
    (hradial : Δ (fun y : Ambient n ↦ ‖y‖ ^ (2 - (n : ℝ))) x = 0) :
    Δ (newtonKernel n) x = 0 := by
  rw [laplacian_newtonKernel_eq_radial hx, hradial, mul_zero]

/-- The paper-normalized Newton kernel is classically harmonic away from its pole. -/
theorem laplacian_newtonKernel_eq_zero {n : ℕ} {x : Ambient n} (hx : x ≠ 0) :
    Δ (newtonKernel n) x = 0 :=
  laplacian_newtonKernel_eq_zero_of_radial hx
    (laplacian_norm_rpow_newtonExponent x hx)

end Codimension
