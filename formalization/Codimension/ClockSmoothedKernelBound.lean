module
public import Codimension.ClockNewtonScale
import Codimension.NewtonHessianBounds
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory InnerProductSpace ContinuousLinearMap

namespace Codimension

set_option backward.isDefEq.respectTransparency false in
theorem exists_clockSmoothedKernel_Hessian_bound {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r → ∀ x : Ambient n,
      ‖fderiv ℝ (fderiv ℝ (clockSmoothedKernel n r)) x‖ ≤ C*(max r ‖x‖)^(-(n:ℝ)) := by
  let f := clockSmoothedKernel n 1
  have hf : ContDiff ℝ 2 f :=
    (contDiff_clockMollifiedNewtonSource hn (Measure.dirac (0 : Ambient n)) zero_lt_one).of_le (by simp)
  let : NormedAddCommGroup (Ambient n →L[ℝ] ℝ) := inferInstance
  let : NormedAddCommGroup (Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ) := inferInstance
  let H := fderiv ℝ (fderiv ℝ f)
  have hH : Continuous H :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hf).2.2.continuous_fderiv (by norm_num)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:Ambient n) 1).exists_bound_of_continuousOn hH.continuousOn
  let D := ‖(((n:ℝ)-2)*unitSphereArea n)⁻¹‖*(|2-(n:ℝ)|+|(2-(n:ℝ))*(-(n:ℝ))|)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let C := max M D
  refine ⟨C,hD.trans (le_max_right _ _),fun {r} hr x => ?_⟩
  by_cases hx : ‖x‖ ≤ r
  · have hy : r⁻¹ • x ∈ Metric.closedBall (0:Ambient n) 1 := by
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_eq_div]
      exact (div_le_one hr).mpr hx
    rw [clockSmoothedKernel_Hessian_scale hr,max_eq_left hx]
    have hs := ContinuousLinearMap.opNorm_smul_le (r^(-(n:ℝ))) (H (r⁻¹ • x))
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hr.le _)] at hs
    exact hs.trans ((mul_le_mul_of_nonneg_left ((hM _ hy).trans (le_max_left _ _))
      (Real.rpow_nonneg hr.le _)).trans_eq (mul_comm _ _))
  · have hrx : r < ‖x‖ := lt_of_not_ge hx
    let R := (r+‖x‖)/2
    have ⟨hrR,hRx⟩ : r < R ∧ R < ‖x‖ := by dsimp [R]; constructor <;> linarith
    have hB : Metric.closedBall x R ⊆ ({0}:Set (Ambient n))ᶜ := by
      intro y hy hy₀
      have hy' := Metric.mem_closedBall.mp hy
      have hz : y = 0 := mem_singleton_iff.mp hy₀
      rw [hz,dist_comm,dist_zero_right] at hy'
      exact hRx.not_ge hy'
    have hh := clockMollifiedNewtonSource_eq_hessian (Measure.dirac (0:Ambient n))
      isCompact_singleton (by simp) hr hrR hB
    have heq : newtonPotential (Measure.dirac (0:Ambient n)) = newtonKernel n := by
      funext y
      simp [newtonPotential]
    change ‖fderiv ℝ (fderiv ℝ (clockMollifiedNewtonSource (Measure.dirac (0:Ambient n)) r)) x‖ ≤ _
    rw [hh,heq,max_eq_right hrx.le]
    exact (norm_fderiv_fderiv_newtonKernel_le x (norm_pos_iff.mp (hr.trans hrx))).trans
      (mul_le_mul_of_nonneg_right (le_max_right M D) (Real.rpow_nonneg (norm_nonneg x) _))

end Codimension
