module
public import Codimension.ClockNewtonSource
import Codimension.NewtonHessianBounds
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory InnerProductSpace
open scoped Topology

namespace Codimension

/-- Far-source Hessian estimate independent of the smoothing radius. The
pole is obtained by taking a Dirac measure and a singleton carrier. -/
theorem clockMollifiedNewtonSource_far_hessian_le {n : ℕ}
    (σ : Measure (Ambient n)) [IsFiniteMeasure σ] {K : Set (Ambient n)}
    (hK : IsCompact K) (hσ : σ Kᶜ = 0) {x : Ambient n}
    {r d : ℝ} (hr : 0 < r) (hrd : r < d) (hsep : ∀ y ∈ K, d ≤ ‖x-y‖) :
    ‖fderiv ℝ (fderiv ℝ (clockMollifiedNewtonSource σ r)) x‖ ≤
      (‖(((n : ℝ)-2)*unitSphereArea n)⁻¹‖ *
        (|2-(n:ℝ)|+|(2-(n:ℝ))*(-(n:ℝ))|) * d^(-(n:ℝ))) * σ.real univ := by
  let R := (r+d)/2
  have hd := hr.trans hrd
  have ⟨hrR,hRd⟩ : r < R ∧ R < d := by dsimp [R]; constructor <;> linarith
  have hBall : Metric.closedBall x R ⊆ Kᶜ := by
    intro y hy hyK
    have hyR : ‖x-y‖ ≤ R := by
      rw [← dist_eq_norm,dist_comm]; exact Metric.mem_closedBall.mp hy
    exact hRd.not_ge ((hsep y hyK).trans hyR)
  have hx : x ∉ K := hBall (Metric.mem_closedBall_self (hr.le.trans hrR.le))
  rw [clockMollifiedNewtonSource_eq_hessian σ hK hσ hr hrR hBall,
    fderiv_fderiv_newtonPotential_eq_integral σ hK hσ hx]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [ae_iff.mpr hσ] with y hy
  have hnz : x-y ≠ 0 := norm_pos_iff.mp (hd.trans_le (hsep y hy))
  exact (norm_fderiv_fderiv_newtonKernel_le _ hnz).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hd (hsep y hy)
      (neg_nonpos.mpr (Nat.cast_nonneg n))) (by positivity))

end Codimension
