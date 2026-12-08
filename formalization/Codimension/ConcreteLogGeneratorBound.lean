module

public import Codimension.LogEnergyHeightCuts
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Harmonic Filter InnerProductSpace
open scoped ENNReal Topology Laplacian

namespace Codimension

/-- Use the classical Laplacian on the open domain, zero elsewhere.
No assertion about the distributional Laplacian of the zero extension
of a boundary-singular log test is needed. -/
noncomputable def greenLogGenerator {n : ℕ} (D U : Set (Ambient n))
    (p : Ambient n) (ψ : Ambient n → ℝ) (t : ℝ) : Ambient n → ℝ :=
  D.indicator (Δ (greenLogTest D U p ψ t))

theorem measurable_local_laplacian {n : ℕ} {D : Set (Ambient n)}
    (hD : IsOpen D) {f : Ambient n → ℝ}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f D) :
    Measurable (D.indicator (Δ f)) := by
  classical
  have hf₁ := ((contDiffOn_infty_iff_fderiv_of_isOpen hD).mp hf).2
  have hf₂ := ((contDiffOn_infty_iff_fderiv_of_isOpen hD).mp hf₁).2.continuousOn
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hc : ContinuousOn (Δ f) D := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
    apply continuousOn_finsetSum
    intro i _
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact ((hf₂.clm_apply continuousOn_const).clm_apply continuousOn_const)
  exact hc.measurable_piecewise continuousOn_const hD.measurableSet

/-- The actual stopped-generator upper bound for the concrete log of the
larger-domain Green function. The sole remaining analytic input here is
integrability of its localized generator. -/
theorem greenLogGenerator_integral_upper {n : ℕ} (hn : 3 ≤ n)
    {D U F : Set (Ambient n)} (hD : IsOpen D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hDb : Bornology.IsBounded D) (hUb : Bornology.IsBounded U)
    (hDc : Dᶜ.Nonempty) (hF : MeasurableSet F) {p : Ambient n} (hp : p ∈ D)
    {ψ : Ambient n → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hψ₀ : ∀ x, 0 ≤ ψ x) (hψ₁ : ∀ x, ψ x ≤ 1)
    (hψp : ψ =ᶠ[𝓝 p] fun _ => 0) (hψF : EqOn ψ (fun _ => 1) F)
    {A β C r t : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) (hr : 0 < r) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hheight : ∀ x ∈ D, ψ x ≠ 0 → greenNewton U p x ∈ Icc 0 A)
    (hdec : ∀ x ∈ U, Metric.infDist x F < r →
      greenNewton U p x ≤ C * (Metric.infDist x F)^β)
    (hgi : Integrable (greenLogGenerator D U p ψ t) (killedOccupation D p)) :
    (∫ x, greenNewton D p x * greenLogGenerator D U p ψ t x) ≤
      (harmonicMeasure D p F).toReal * Real.log t + max 0 (Real.log (A+1)) := by
  let g := greenLogGenerator D U p ψ t
  have hf := greenLogTest_contDiffOn hn hD hU hUb hDU hp hψ hψp ht
  have hmeas := greenLogTest_measurable hD hU p hψ.continuous t
  have hg : Measurable g := measurable_local_laplacian hD hf
  have hΔ : EqOn (Δ (greenLogTest D U p ψ t)) g D :=
    fun _ hx => (indicator_of_mem hx _).symm
  obtain ⟨hup,habs⟩ := greenLogTest_uniform_bounds (D := D) (U := U) (p := p)
    hψ₀ hψ₁ hA ht ht₁ hheight
  have hh := killedGenerator_le_of_innerCore_exit_trace (by omega : 0 < n) hD hDb
    hDc hF hp hf hmeas hΔ hg hgi (le_max_left _ _) hup habs
    (greenLogTest_has_exit_trace hn hD hU hUb hDU hDc hp hψ.continuous hψF hβ hr ht hdec)
  have hzero : greenLogTest D U p ψ t p = 0 := by
    rw [greenLogTest, indicator_of_mem hp, hψp.eq_of_nhds, zero_mul]
  rw [hzero, add_zero, integral_killedOccupation_eq_twice_greenDensity (by omega : 0 < n)
    p hD hDb] at hh
  have hEq :
      (∫ x, occupationGreenDensity D p x * g x) = ∫ x, greenNewton D p x * g x := by
    apply integral_congr_ae
    filter_upwards [occupationGreenDensity_eq_newton_ae hn p hD hDb] with x hx
    rw [hx,greenNewton]
  rw [hEq] at hh
  linarith

end Codimension
