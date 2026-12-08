module

public import Codimension.LaplacianScalarChain
import Mathlib.Tactic

@[expose] public section

/-! The scalar product rule for the Laplacian. -/

open scoped Laplacian

namespace Codimension

theorem laplacian_mul_l2 {n : ℕ} (f g : Ambient n → ℝ) {x : Ambient n}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    Δ (fun z => f z * g z) x = f x * Δ g x + g x * Δ f x +
      2 * ∑ i, (fderiv ℝ f x) (b i) * (fderiv ℝ g x) (b i) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let F := fderiv ℝ f
  let G := fderiv ℝ g
  let Df := fderiv ℝ F x
  let Dg := fderiv ℝ G x
  have hF (z : Ambient n) : HasFDerivAt f (F z) z :=
    ((hf.differentiable (by norm_num)) z).hasFDerivAt
  have hG (z : Ambient n) : HasFDerivAt g (G z) z :=
    ((hg.differentiable (by norm_num)) z).hasFDerivAt
  have hDf : HasFDerivAt F Df x :=
    ((((contDiff_succ_iff_fderiv (n := 1)).mp hf).2.2.differentiable (by norm_num)) x).hasFDerivAt
  have hDg : HasFDerivAt G Dg x :=
    ((((contDiff_succ_iff_fderiv (n := 1)).mp hg).2.2.differentiable (by norm_num)) x).hasFDerivAt
  have hfirst : fderiv ℝ (fun z => f z * g z) = fun z => f z • G z + g z • F z := by
    funext z
    exact ((hF z).mul (hG z)).fderiv
  have hsecond : HasFDerivAt (fderiv ℝ (fun z => f z * g z))
      ((f x • Dg + (F x).smulRight (G x)) + (g x • Df + (G x).smulRight (F x))) x := by
    rw [hfirst]
    exact ((hF x).smul hDg).add ((hG x).smul hDf)
  have hdiag (i : Fin n) :
      iteratedFDeriv ℝ 2 (fun z => f z * g z) x ![b i, b i] =
        f x * Dg (b i) (b i) + g x * Df (b i) (b i) + 2 * (F x (b i) * G x (b i)) := by
    rw [iteratedFDeriv_two_apply, hsecond.fderiv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply]
    ring
  have htrace₁ : Δ f x = ∑ i, Df (b i) (b i) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
    simp only [iteratedFDeriv_two_apply, Df, F, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have htrace₂ : Δ g x = ∑ i, Dg (b i) (b i) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g b]
    simp only [iteratedFDeriv_two_apply, Dg, G, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  change Δ (fun z => f z * g z) x = f x * Δ g x + g x * Δ f x +
    2 * ∑ i, F x (b i) * G x (b i)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp_rw [hdiag]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← htrace₁, ← htrace₂]

end Codimension
