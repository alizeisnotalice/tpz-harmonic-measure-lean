module

public import Codimension.ClockSmoothPositivePart
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory InnerProductSpace ContinuousLinearMap Function
open scoped Laplacian RealInnerProductSpace Gradient

namespace Codimension

/-- Compact-support integration by parts in precisely the gradient
direction used for the curvature comparison. -/
theorem integral_fderiv_gradient_eq_neg_laplacian_mul {n : ℕ}
    {f g : Ambient n → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    (∫ x, fderiv ℝ f x (gradient g x)) = -(∫ x, f x * Δ g x) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let G (x : Ambient n) := fderiv ℝ g x
  let H (x : Ambient n) := fderiv ℝ G x
  let w (i : Fin n) (x : Ambient n) := G x (b i)
  have hG : ContDiff ℝ 1 G := ((contDiff_succ_iff_fderiv (n := 1)).mp hg).2.2
  have hw (i : Fin n) : ContDiff ℝ 1 (w i) := hG.clm_apply contDiff_const
  have hwc (i : Fin n) : HasCompactSupport (w i) := hgc.fderiv_apply (𝕜 := ℝ) (b i)
  have hdiag (i : Fin n) (x : Ambient n) : fderiv ℝ (w i) x (b i) = H x (b i) (b i) := by
    have h := (((hG.differentiable (by norm_num)) x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (b i) x)).fderiv
    change (fderiv ℝ (w i) x) (b i) = _
    rw [show fderiv ℝ (w i) x = _ from h]
    simp [H]
  have hsum (x : Ambient n) : fderiv ℝ f x (gradient g x) =
      ∑ i, fderiv ℝ f x (b i)*w i x := by
    calc
      _ = fderiv ℝ f x (∑ i, ⟪b i,gradient g x⟫_ℝ • b i) :=
        congrArg (fderiv ℝ f x) (b.sum_repr' (gradient g x)).symm
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [map_smul,smul_eq_mul]
          have hr : ⟪b i,gradient g x⟫_ℝ = w i x := by
            exact (real_inner_comm (gradient g x) (b i)).trans inner_gradient_left
          rw [hr,mul_comm]
  have htrace (x : Ambient n) : Δ g x = ∑ i, H x (b i) (b i) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g b]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,H,G]
  have hi (i : Fin n) : Integrable (fun x => fderiv ℝ f x (b i)*w i x) :=
    Continuous.integrable_of_hasCompactSupport
      (((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul (hw i).continuous)
      (hwc i).mul_left
  have hi' (i : Fin n) : Integrable (fun x => f x * H x (b i) (b i)) :=
    Continuous.integrable_of_hasCompactSupport
      (hf.continuous.mul (((hG.continuous_fderiv (by norm_num)).clm_apply
        (continuous_const (y := b i))).clm_apply (continuous_const (y := b i)))) hfc.mul_right
  have hs (i : Fin n) :
      (∫ x, fderiv ℝ f x (b i)*w i x) = -(∫ x, f x * H x (b i) (b i)) := by
    rw [integral_directional_fderiv_mul_eq_neg hf (hw i) hfc (hwc i) (b i)]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change f x * fderiv ℝ (w i) x (b i) = f x * H x (b i) (b i)
      rw [hdiag]
  calc
    _ = ∫ x, ∑ i, fderiv ℝ f x (b i)*w i x := by simp_rw [hsum]
    _ = ∑ i, ∫ x, fderiv ℝ f x (b i)*w i x := integral_finsetSum _ (fun i _ => hi i)
    _ = -(∑ i, ∫ x, f x * H x (b i) (b i)) := by simp_rw [hs,Finset.sum_neg_distrib]
    _ = _ := by
      rw [← integral_finsetSum _ (fun i _ => hi' i)]
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change (∑ i, f x*H x (b i) (b i)) = f x * Δ g x
        rw [htrace,Finset.mul_sum]

end Codimension
