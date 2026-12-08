module
public import Codimension.TorusLiftCoordinates
public import Codimension.ClockNewtonSource
public import Codimension.FisherMatrixField
public import Codimension.TorusSpectralMask
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set ContinuousLinearMap Filter
open scoped ENNReal Laplacian InnerProductSpace

namespace Codimension

theorem clockMollifiedNewtonSource_half_radius_Hessian {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (hμ : IsCompact μ.support)
    {r : ℝ} (hr : 0 < r) (x : Ambient n)
    (hsep : ∀ y ∈ μ.support, r ≤ dist x y) :
    fderiv ℝ (fderiv ℝ (clockMollifiedNewtonSource μ (r/2))) x =
      fderiv ℝ (fderiv ℝ (newtonPotential μ)) x := by
  apply clockMollifiedNewtonSource_eq_hessian μ hμ Measure.measure_compl_support
    (show 0 < r/2 by linarith) (show r/2 < 3*r/4 by linarith)
  intro y hy hys
  have hh : dist x y ≤ 3*r/4 := by
    rw [dist_comm]
    exact hy
  linarith [hsep y hys]

theorem sum_diagonal_newtonPotential_eq_zero_three
    (μ : Measure (Ambient 3)) [IsFiniteMeasure μ]
    (hμ : IsCompact μ.support) (x : Ambient 3) (hx : x ∉ μ.support) :
    ∑ i : Fin 3, fderiv ℝ (fderiv ℝ (newtonPotential μ)) x
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ i) = 0 := by
  have h := (harmonicOnNhd_newtonPotential_off_compact μ hμ Measure.measure_compl_support x hx).2.eq_of_nhds
  have he := laplacian_eq_sum_cubeCoordDerivTwo (n:=2) (newtonPotential μ) (WithLp.ofLp x)
  change Δ (newtonPotential μ) x = (∑ i : Fin 3, fderiv ℝ (fderiv ℝ (newtonPotential μ)) x (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ i)) at he
  rw [← he]
  exact h

theorem sum_rankOne_hessian_three (v : Ambient 3)
    (H : Ambient 3 →L[ℝ] Ambient 3 →L[ℝ] ℝ) :
    ∑ i : Fin 3, ∑ j : Fin 3, (v i*v j) *
      H (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) = H v v := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have he : ∑ i : Fin 3, v i • e i = v := e.sum_repr v
  conv_rhs => rw [← he]
  change ∑ i, ∑ j, (v i*v j) * H (e i) (e j) =
    H (∑ i, v i • e i) (∑ j, v j • e j)
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end Codimension
