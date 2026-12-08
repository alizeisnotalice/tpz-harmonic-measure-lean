module

public import Codimension.FisherDissipationPointwise
import Mathlib.Tactic

@[expose] public section

open Filter Set
open scoped Laplacian Topology

namespace Codimension

/-- The local Laplacian chain rule for a positive height, with no
positivity or smoothness requirement outside a neighborhood of the point. -/
theorem laplacian_log_height {n : ℕ} {f : Ambient n → ℝ} {x : Ambient n}
    (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hf : HasFDerivAt f (fderiv ℝ f x) x)
    (hH : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x)
    (hx : 0 < f x) :
    Δ (fun y => Real.log (f y)) x =
      (Δ f x) / f x - ‖fderiv ℝ f x‖ ^ 2 / (f x)^2 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let df := fderiv ℝ f x
  let H := fderiv ℝ (fderiv ℝ f) x
  have hpositive := hf.continuousAt.tendsto.eventually (Ioi_mem_nhds hx)
  have hfirst : fderiv ℝ (fun y => Real.log (f y)) =ᶠ[𝓝 x]
      fun y => (f y)⁻¹ • fderiv ℝ f y := by
    filter_upwards [hdiff,hpositive] with y hdy hpy
    exact (hdy.hasFDerivAt.log (ne_of_gt hpy)).fderiv
  have hInv : HasFDerivAt (fun y => (f y)⁻¹) (-(f x ^ 2)⁻¹ • df) x := by
    simpa only [Function.comp_def] using (hasDerivAt_inv hx.ne').comp_hasFDerivAt x hf
  have hsecond : HasFDerivAt (fderiv ℝ (fun y => Real.log (f y)))
      ((f x)⁻¹ • H + (-(f x ^ 2)⁻¹ • df).smulRight df) x :=
    (hInv.smul hH).congr_of_eventuallyEq hfirst
  have hdiag (i : Fin n) :
      iteratedFDeriv ℝ 2 (fun y => Real.log (f y)) x ![b i, b i] =
        (f x)⁻¹ * H (b i) (b i) - (f x ^ 2)⁻¹ * (df (b i))^2 := by
    rw [iteratedFDeriv_two_apply, hsecond.fderiv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply]
    ring
  have htrace : Δ f x = ∑ i, H (b i) (b i) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
    simp only [iteratedFDeriv_two_apply, H, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp_rw [hdiag]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← htrace, ← Finset.mul_sum, ← b.norm_dual df]
  unfold df
  ring

/-- Shifted log of a nonnegative harmonic height on an open set.
This is the interior generator for the deterministic replacement of the
logarithmic clock in Proposition 2.4. -/
theorem laplacian_log_shift_harmonic_height {n : ℕ} {U : Set (Ambient n)}
    (hU : IsOpen U) {f : Ambient n → ℝ}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U)
    {x : Ambient n} (hx : x ∈ U) (hxf : 0 ≤ f x)
    (hh : Δ f x = 0) {t : ℝ} (ht : 0 < t) :
    Δ (fun y => Real.log (f y + t)) x =
      - ‖fderiv ℝ f x‖ ^ 2 / (f x+t)^2 := by
  let F := fun y => f y + t
  have hF : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F U := hf.add contDiffOn_const
  have hFdiff (y : Ambient n) (hy : y ∈ U) : DifferentiableAt ℝ F y :=
    ((hF y hy).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hFD : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ F) U :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hF).2
  have hFDdiff : DifferentiableAt ℝ (fderiv ℝ F) x :=
    ((hFD x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F y :=
    Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hx)
      (fun y hy => hFdiff y hy)
  have h := laplacian_log_height hdiff (hFdiff x hx).hasFDerivAt hFDdiff.hasFDerivAt
    (show 0 < F x from add_pos_of_nonneg_of_pos hxf ht)
  have hcont : ContDiffAt ℝ 2 f x :=
    (((hf x hx).contDiffAt (hU.mem_nhds hx))).of_le (by simp)
  have hLap : Δ F x = 0 := by
    have hconst : ContDiffAt ℝ 2 (fun _ : Ambient n => t) x := contDiffAt_const
    have he := hcont.laplacian_add hconst
    simpa only [F,Pi.add_def,hh,InnerProductSpace.laplacian_const,zero_add,Pi.zero_apply] using he
  have heq : fderiv ℝ F x = fderiv ℝ f x := by
    exact ((hcont.differentiableAt (by norm_num)).hasFDerivAt.add_const t).fderiv
  rw [hLap,heq,zero_div,zero_sub] at h
  simpa only [F, neg_div] using h

end Codimension
