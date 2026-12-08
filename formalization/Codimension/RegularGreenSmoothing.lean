module

public import Codimension.GaussianSmoothingBoundary
public import Codimension.RegularGreenBoundary
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Tactic

@[expose] public section

/-! Gaussian smoothing of the Green extension at a regular point. -/

open MeasureTheory Filter Set
open scoped Topology

namespace Codimension

theorem integrable_greenNewton {n : ℕ} (hn : 3 ≤ n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) (p : Ambient n) :
    Integrable (greenNewton D p) := by
  have hn₀ : 0 < n := by omega
  letI := killedOccupation_isFiniteMeasure hn₀ p hD hDb
  have hi : Integrable (occupationGreenDensity D p) :=
    (Measure.integrable_toReal_rnDeriv (μ := killedOccupation D p) (ν := volume)).div_const 2
  exact hi.congr (occupationGreenDensity_eq_newton_ae hn p hD hDb)

/-- The Gaussian smoothing of the zero Green extension tends to zero
at a regular boundary point, assuming interior Green symmetry. -/
theorem tendsto_gaussianSmooth_greenNewton_zero_of_regular_of_symm {n : ℕ}
    (hn : 3 ≤ n) {D : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {p z : Ambient n} (hp : p ∈ D) (hz : z ∈ frontier D) (hreg : RegularExitAt D z)
    (hsymm : ∀ x ∈ D, x ≠ p → greenNewton D p x = greenNewton D x p) :
    Tendsto (fun t : ℝ =>
      ∫ x : Ambient n, gaussianHeatKernel n t (x-z) * greenNewton D p x) (𝓝[>] 0) (𝓝 0) := by
  have hn₀ : 0 < n := by omega
  have hlim := tendsto_greenNewton_boundary_of_regular_of_symm hD hp hz hreg hsymm
  have hrep : occupationGreenDensity D p =ᵐ[volume.restrict Dᶜ] greenNewton D p :=
    ae_restrict_of_ae (occupationGreenDensity_eq_newton_ae hn p hD hDb)
  have hoff : greenNewton D p =ᵐ[volume.restrict Dᶜ] 0 :=
    hrep.symm.trans (occupationGreenDensity_eq_zero_ae_off hn₀ p hD hDb)
  refine tendsto_gaussianSmooth_zero_of_ae_locally_small (integrable_greenNewton hn hD hDb p) z
    fun ε hε => ?_
  have hnear : ∀ᶠ x in 𝓝[D] z, ‖greenNewton D p x‖ < ε := by
    simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp hlim ε hε)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hnear)
  refine ⟨r, hr, ?_⟩
  apply (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr
  filter_upwards [(ae_restrict_iff' hD.isClosed_compl.measurableSet).mp hoff] with x hx hxB
  by_cases hd : x ∈ D
  · exact (hball x hxB hd).le
  · rw [hx hd]
    simpa using hε.le

end Codimension
