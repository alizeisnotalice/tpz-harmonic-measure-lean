module

public import Codimension.NewtonKernelRegularity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

@[expose] public section

/-! The Laplacian chain rule for a scalar function of a real height. -/

open Filter
open scoped Laplacian Topology

namespace Codimension

/-- At a twice differentiable height, the Laplacian of a scalar
composition is the linear Laplacian term plus the gradient energy. -/
theorem laplacian_scalar_comp {n : ℕ} (g : ℝ → ℝ) (f : Ambient n → ℝ)
    (hg : ContDiff ℝ 2 g) (hf : ContDiff ℝ 2 f) (x : Ambient n) :
    Δ (g ∘ f) x = deriv g (f x) * Δ f x +
      deriv (deriv g) (f x) * ‖fderiv ℝ f x‖ ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let df := fderiv ℝ f x
  let H := fderiv ℝ (fderiv ℝ f) x
  have hDf (z : Ambient n) : HasFDerivAt f (fderiv ℝ f z) z :=
    ((hf.differentiable (by norm_num)) z).hasFDerivAt
  have hDg (u : ℝ) : HasDerivAt g (deriv g u) u :=
    ((hg.differentiable (by norm_num)) u).hasDerivAt
  have hDg₂ : HasDerivAt (deriv g) (deriv (deriv g) (f x)) (f x) :=
    ((((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2.differentiable (by norm_num)) (f x)).hasDerivAt
  have hH : HasFDerivAt (fderiv ℝ f) H x :=
    ((((contDiff_succ_iff_fderiv (n := 1)).mp hf).2.2.differentiable (by norm_num)) x).hasFDerivAt
  have hfirst : fderiv ℝ (g ∘ f) = fun z => deriv g (f z) • fderiv ℝ f z := by
    funext z
    exact ((hDg (f z)).comp_hasFDerivAt z (hDf z)).fderiv
  have hprod := (hDg₂.comp_hasFDerivAt x (hDf x)).smul hH
  have hsecond : HasFDerivAt (fderiv ℝ (g ∘ f))
      (deriv g (f x) • H + (deriv (deriv g) (f x) • df).smulRight df) x := by
    rw [hfirst]
    exact hprod
  have hdiag (i : Fin n) :
      iteratedFDeriv ℝ 2 (g ∘ f) x ![b i, b i] =
        deriv g (f x) * H (b i) (b i) +
          deriv (deriv g) (f x) * (df (b i)) ^ 2 := by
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
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← htrace, ← Finset.mul_sum, ← b.norm_dual df]

end Codimension
