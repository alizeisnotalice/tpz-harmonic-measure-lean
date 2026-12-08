module

public import Codimension.Statements
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic

@[expose] public section

/-! A one-sided Taylor bound at a zero boundary value has no linear part. -/

open MeasureTheory Filter Set
open scoped Topology

namespace Codimension

/-- If a nonnegative density has a one-sided upper expansion with
zero constant term and remainder order larger than one, the linear term
must vanish. The bound may hold only Lebesgue almost everywhere. -/
theorem linear_eq_zero_of_ae_nonneg_upper_taylor {n : ℕ} {z : Ambient n} {r β C : ℝ}
    (hr : 0 < r) (hβ : 1 < β) (ℓ : Ambient n →L[ℝ] ℝ) (u : Ambient n → ℝ)
    (h : ∀ᵐ x ∂(volume.restrict (Metric.ball z r)),
      0 ≤ u x ∧ u x ≤ ℓ (x - z) + C * ‖x - z‖ ^ β) :
    ℓ = 0 := by
  let U := Metric.ball z r
  let F (x : Ambient n) := ℓ (x - z) + C * ‖x - z‖ ^ β
  have h₀ : F z = 0 := by
    simp [F, Real.zero_rpow (show β ≠ 0 by linarith)]
  have hF : Continuous F := by
    have hs : Continuous (fun x : Ambient n => x - z) := by fun_prop
    have hp : Continuous (fun x : Ambient n => ‖x - z‖ ^ β) :=
      hs.norm.rpow_const (fun _ => Or.inr (show 0 ≤ β by linarith))
    exact (ℓ.continuous.comp hs).add (hp.const_mul C)
  have hae : (fun x => max (F x) 0) =ᵐ[(volume : Measure (Ambient n)).restrict U] F :=
    h.mono fun _ hx => max_eq_left (hx.1.trans hx.2)
  have hp : ∀ x ∈ U, 0 ≤ F x := by
    have hmax : ContinuousOn (fun x => max (F x) 0) U :=
      hF.continuousOn.sup continuousOn_const
    intro x hx
    exact (le_max_right (F x) 0).trans_eq
      (Measure.eqOn_open_of_ae_eq hae Metric.isOpen_ball hmax hF.continuousOn hx)
  have hmin : IsLocalMin F z := by
    filter_upwards [Metric.ball_mem_nhds z hr] with x hx
    rw [h₀]
    exact hp x hx
  have hshift : HasFDerivAt (fun x : Ambient n => x - z) (ContinuousLinearMap.id ℝ _) z := by
    simpa only [sub_zero, Pi.sub_def, id_eq] using (hasFDerivAt_id z).sub (hasFDerivAt_const z z)
  have hlinear : HasFDerivAt (fun x : Ambient n => ℓ (x - z)) ℓ z := by
    have he := ℓ.hasFDerivAt.comp z hshift
    change HasFDerivAt (fun x : Ambient n => ℓ (x - z)) (ℓ.comp (ContinuousLinearMap.id ℝ _)) z at he
    have hEq : ℓ.comp (ContinuousLinearMap.id ℝ (Ambient n)) = ℓ := by ext v; rfl
    rwa [hEq] at he
  have hR : HasFDerivAt (fun x : Ambient n => ‖x - z‖ ^ β) (0 : Ambient n →L[ℝ] ℝ) z := by
    have hzero : HasFDerivAt (fun x : Ambient n => ‖x‖ ^ β) (0 : Ambient n →L[ℝ] ℝ) 0 := by
      simpa only [map_zero, smul_zero] using hasFDerivAt_norm_rpow (0 : Ambient n) hβ
    have hzero' : HasFDerivAt (fun x : Ambient n => ‖x‖ ^ β)
        (0 : Ambient n →L[ℝ] ℝ) (z - z) := by simpa only [sub_self] using hzero
    have hh := HasFDerivAt.comp (f := fun x : Ambient n => x - z) z hzero' hshift
    change HasFDerivAt (fun x : Ambient n => ‖x - z‖ ^ β)
      ((0 : Ambient n →L[ℝ] ℝ).comp (ContinuousLinearMap.id ℝ _)) z at hh
    have hEq : (0 : Ambient n →L[ℝ] ℝ).comp
        (ContinuousLinearMap.id ℝ (Ambient n)) = 0 := by ext v; rfl
    rwa [hEq] at hh
  have hd : HasFDerivAt F ℓ z := by
    simpa only [F, Pi.add_def, smul_zero, add_zero] using hlinear.add (hR.const_mul C)
  exact hd.fderiv.symm.trans hmin.fderiv_eq_zero

end Codimension
