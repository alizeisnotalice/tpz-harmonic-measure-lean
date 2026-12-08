module
public import Codimension.TorusGreenCorrectionDerivative
public import Codimension.NewtonHessianBounds
import Mathlib.Tactic

@[expose] public section
open Filter Set ContinuousLinearMap
open scoped Topology

namespace Codimension

local notation "HessianOp" n => (Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ)
noncomputable local instance torusGreenLocalHessianNormedGroup {n : ℕ} : NormedAddCommGroup (HessianOp n) :=
  ContinuousLinearMap.toNormedAddCommGroup

theorem contDiffAt_newtonKernel_of_ne_zero {n : ℕ} (x : Ambient n) (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (newtonKernel n) x := by
  let c : ℝ := (((n : ℝ) - 2) * unitSphereArea n)⁻¹
  let p : ℝ := (2 - (n : ℝ))/2
  let f (y : Ambient n) : ℝ := (‖y‖^2)^p
  have he : newtonKernel n = fun y => c*f y := by
    funext y
    simp only [newtonKernel,norm_rpow_newtonExponent_eq_normSq,f,p,c,div_eq_mul_inv,mul_comm]
  rw [he]
  have h : ContDiffAt ℝ 2 f x :=
    (contDiff_norm_sq ℝ).contDiffAt.rpow_const_of_ne
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
  exact contDiffAt_const.mul h

/-- The difference of actual Green and Newton Hessians is bounded on the
punctured comparison ball, by a constant independent of the source. -/
theorem torusGreenDensity_newton_hessian_difference_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.ball (0 : Ambient 3) (1/2:ℝ), x ≠ 0 →
      ‖fderiv ℝ (fderiv ℝ (fun z => (torusGreenDensityOnCube (WithLp.ofLp z)).re)) x -
        fderiv ℝ (fderiv ℝ (newtonKernel 3)) x‖ ≤ C := by
  obtain ⟨C,hC,hBound⟩ := torusGreenLocalCorrection_hessian_bounded
  refine ⟨C,hC,?_⟩
  intro x hx hx₀
  let G (z : Ambient 3) := (torusGreenDensityOnCube (WithLp.ofLp z)).re
  let Φ := newtonKernel 3
  let R := torusGreenLocalCorrection
  let S := Metric.ball (0 : Ambient 3) (1/2:ℝ) \ ({0} : Set (Ambient 3))
  have hS : IsOpen S := Metric.isOpen_ball.sdiff isClosed_singleton
  have hxs : x ∈ S := ⟨hx,hx₀⟩
  have hs : ∀ᶠ z in 𝓝 x, z ∈ S := hS.mem_nhds hxs
  have he : G =ᶠ[𝓝 x] Φ+R := hs.mono fun y hy =>
    torusGreenDensity_real_eq_newton_add_correction y hy.1 hy.2
  have hD : fderiv ℝ (Φ+R) =ᶠ[𝓝 x] fderiv ℝ Φ+fderiv ℝ R := by
    filter_upwards [hs] with y hy
    exact (((contDiffAt_newtonKernel_of_ne_zero y hy.2).differentiableAt (by norm_num)).hasFDerivAt.add
      ((torusGreenLocalCorrection_twice y hy.1).1.hasFDerivAt)).fderiv
  have hd := (he.fderiv.trans hD).fderiv_eq (𝕜 := ℝ)
  have hN : DifferentiableAt ℝ (fderiv ℝ Φ) x :=
    ((contDiffAt_newtonKernel_of_ne_zero x hx₀).fderiv_right (show (1:WithTop ℕ∞)+1≤2 by norm_num)).differentiableAt
      (by norm_num)
  have hR : DifferentiableAt ℝ (fderiv ℝ R) x := (torusGreenLocalCorrection_twice x hx).2
  change ‖fderiv ℝ (fderiv ℝ G) x - fderiv ℝ (fderiv ℝ Φ) x‖ ≤ C
  rw [hd,(hN.hasFDerivAt.add hR.hasFDerivAt).fderiv,add_sub_cancel_left]
  exact hBound x hx

end Codimension
