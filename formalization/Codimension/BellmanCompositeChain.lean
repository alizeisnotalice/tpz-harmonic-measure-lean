module
public import Codimension.SpectralPotentialBounds
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

@[expose] public section
open Set Filter
open scoped Topology

namespace Codimension

theorem contDiff_tracePotential : ContDiff ℝ 2 tracePotential := by
  unfold tracePotential tr2 tr3
  fun_prop

theorem contDiffAt_bellmanPotential {M : Mat3} (hL : 0 < tracePotential M) (γ : ℝ) :
    ContDiffAt ℝ 2 (bellmanPotential γ) M := by
  unfold bellmanPotential
  exact contDiffAt_const.mul ((Real.contDiffAt_log.mpr hL.ne').comp M contDiff_tracePotential.contDiffAt)

/-- Chain rule giving the extra quadratic term in Δψ(U); it is the
second derivative along a coordinate trajectory, not along a matrix line. -/
theorem deriv_deriv_composite_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : E → ℝ) (u : ℝ → E) {s : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ (u s)) (hu : ContDiffAt ℝ 2 u s) :
    deriv (deriv (fun v => ψ (u v))) s =
        fderiv ℝ (fderiv ℝ ψ) (u s) (deriv u s) (deriv u s) +
          fderiv ℝ ψ (u s) (deriv (deriv u) s) := by
  have hΨd : ContDiffAt ℝ 1 (fderiv ℝ ψ) (u s) := hψ.fderiv_right (by norm_num)
  have hΨ : DifferentiableAt ℝ (fderiv ℝ ψ) (u s) := hΨd.differentiableAt (by norm_num)
  have hu1 : DifferentiableAt ℝ u s := hu.differentiableAt (by norm_num)
  have hu2d : ContDiffAt ℝ 1 (deriv u) s := hu.derivWithin (by norm_num)
  have hu2 : DifferentiableAt ℝ (deriv u) s := hu2d.differentiableAt (by norm_num)
  have hcomp := hΨ.hasFDerivAt.comp_hasDerivAt s hu1.hasDerivAt
  have hd := hcomp.clm_apply hu2.hasDerivAt
  have hEq : deriv (fun v => ψ (u v)) =ᶠ[nhds s] fun v => fderiv ℝ ψ (u v) (deriv u v) := by
    have hU : ∀ᶠ v in nhds s, DifferentiableAt ℝ u v :=
      (hu.eventually (by norm_num)).mono fun _ hv => hv.differentiableAt (by norm_num)
    have hP : ∀ᶠ v in nhds s, DifferentiableAt ℝ ψ (u v) :=
      hu1.continuousAt (hψ.eventually (by norm_num) |>.mono fun _ hv => hv.differentiableAt (by norm_num))
    filter_upwards [hU,hP] with v hv hψv
    exact (hψv.hasFDerivAt.comp_hasDerivAt v hv.hasDerivAt).deriv
  exact (hd.congr_of_eventuallyEq hEq).deriv

/-- The Fréchet derivative contractions agree with the manuscript's
matrix-line derivatives, which are the quantities in the Bellman certificate. -/
theorem frechet_bellmanPotential_matrixLine (γ : ℝ) (M H : Mat3)
    (hL : 0 < tracePotential M) :
    fderiv ℝ (bellmanPotential γ) M H = deriv (fun t : ℝ => bellmanPotential γ (M+t•H)) 0 ∧
    fderiv ℝ (fderiv ℝ (bellmanPotential γ)) M H H =
      deriv (deriv (fun t : ℝ => bellmanPotential γ (M+t•H))) 0 := by
  let u : ℝ → Mat3 := fun t => M+t•H
  have h0 : u 0 = M := by simp [u]
  have hu : ContDiffAt ℝ 2 u 0 := by
    have hu' : ContDiff ℝ 2 u := by
      dsimp [u]
      fun_prop
    exact hu'.contDiffAt
  have hψ := contDiffAt_bellmanPotential hL γ
  have hψ' : ContDiffAt ℝ 2 (bellmanPotential γ) (u 0) := h0 ▸ hψ
  have hd (t : ℝ) : HasDerivAt u H t := by
    simpa only [u,id,one_smul] using ((hasDerivAt_id t).smul_const H).const_add M
  have hdu : deriv u = fun _ => H := funext (fun t => (hd t).deriv)
  constructor
  · have hp := (hψ'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 (hd 0)
    simpa only [Function.comp_def,u,h0] using hp.deriv.symm
  · have hp := deriv_deriv_composite_eq (bellmanPotential γ) u hψ' hu
    simpa only [h0,hdu,deriv_const,map_zero,add_zero] using hp.symm

end Codimension
