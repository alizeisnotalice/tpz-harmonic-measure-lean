module

public import Codimension.DeterministicLogClock
public import Codimension.FrostmanShell
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory Filter Harmonic Function InnerProductSpace
open scoped ENNReal Topology Laplacian

namespace Codimension

/-- A concrete cutoff for the logarithmic comparison: one on the closed
half-neighborhood, zero off the full neighborhood, and uniformly separated
from the pole. Compactness supplies derivative bounds, and distance to the
pole gives the bounded Green height required by the generator proof. -/
theorem exists_greenLogClock_spatial_cutoff {n : ℕ} (hn : 3 ≤ n)
    {D U F : Set (Ambient n)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hDU : D ⊆ U)
    {p : Ambient n} (hp : p ∈ D) (hF : IsCompact F) (hFn : F.Nonempty)
    {h : ℝ} (hh : 0 < h) (hhp : 2*h < Metric.infDist p F) :
    ∃ (ψ : Ambient n → ℝ) (A P Q : ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
      (∀ x, ψ x ∈ Icc 0 1) ∧ EqOn ψ (fun _ => 1) (Metric.cthickening (h/2) F) ∧
      Function.support ψ = Metric.thickening h F ∧
      (ψ =ᶠ[𝓝 p] fun _ => 0) ∧
      0 ≤ A ∧ (∀ x ∈ (D \ {p}) ∩ tsupport ψ, greenNewton U p x ∈ Icc 0 A) ∧
      (∀ x, ‖fderiv ℝ ψ x‖ ≤ P) ∧ (∀ x, |Δ ψ x| ≤ Q) := by
  obtain ⟨ψ,hψ,hψ01,hsupp,hplateau⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) Metric.isOpen_thickening Metric.isClosed_cthickening
    (Metric.cthickening_subset_thickening' hh (half_lt_self hh) F)
  have hc : HasCompactSupport ψ := by
    rw [HasCompactSupport, tsupport, hsupp]
    exact hF.isBounded.thickening.isCompact_closure
  have hsep (x : Ambient n) (hx : x ∈ tsupport ψ) : h ≤ ‖x-p‖ := by
    have hclosed : IsClosed {y : Ambient n | Metric.infDist y F ≤ h} :=
      isClosed_le (Metric.continuous_infDist_pt F) continuous_const
    have hclosure : tsupport ψ ⊆ {y : Ambient n | Metric.infDist y F ≤ h} := by
      rw [tsupport, hsupp]
      apply closure_minimal _ hclosed
      exact fun _ hy => (Metric.mem_thickening_iff_infDist_lt hFn |>.mp hy).le
    have hi : Metric.infDist x F ≤ h := hclosure hx
    have hj : Metric.infDist p F ≤ Metric.infDist x F + dist p x :=
      Metric.infDist_le_infDist_add_dist
    rw [dist_comm p x, dist_eq_norm] at hj
    linarith
  have hψp : ψ =ᶠ[𝓝 p] fun _ => 0 := by
    have hpout : p ∈ (tsupport ψ)ᶜ := by
      intro hp'
      have hbad := hsep p hp'
      rw [sub_self,norm_zero] at hbad
      exact hh.not_ge hbad
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hpout] with x hx
    exact notMem_support.mp (fun h => hx (subset_closure h))
  let A := max 0 (h^(2-(n:ℝ))/(((n:ℝ)-2)*unitSphereArea n))
  have hA : 0 ≤ A := le_max_left _ _
  obtain ⟨M, hM, hbound⟩ := hc.exists_bound_iteratedFDeriv hψ 2
  refine ⟨ψ,A,M,n*M,hψ,fun x => hψ01 (mem_range_self x),
    fun x hx => (hplateau x).mp hx,hsupp,hψp,hA,?_,?_,?_⟩
  · intro x hx
    refine ⟨?_, (greenNewton_le_kernel hn U p x).trans
      ((newtonKernel_le_of_le_norm hn hh (hsep x hx.2)).trans (le_max_right _ _))⟩
    apply greenNewton_nonneg_off_frontier hn p hU hUb (hDU hp)
    rintro (hF' | hp')
    · exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hU) hF') (hDU hx.1.1)
    · exact hx.1.2 hp'
  · intro x
    have h1 := hbound 1 (by decide) x
    simpa only [norm_iteratedFDeriv_one] using h1
  · intro x
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis ψ b]
    calc
      _ ≤ ∑ i, |iteratedFDeriv ℝ 2 ψ x ![b i, b i]| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, M := by
        apply Finset.sum_le_sum
        intro i _
        have hnorm := b.orthonormal.norm_eq_one i
        have heval := (iteratedFDeriv ℝ 2 ψ x).le_opNorm ![b i, b i]
        have hh : |iteratedFDeriv ℝ 2 ψ x ![b i, b i]| ≤ ‖iteratedFDeriv ℝ 2 ψ x‖ := by
          simpa [Fin.prod_univ_two, hnorm,Real.norm_eq_abs] using heval
        exact hh.trans (hbound 2 (by decide) x)
      _ = _ := by simp [nsmul_eq_mul]

/-- The complete deterministic substitute for the logarithmic energy
lower limit in (2.10), on an admissible actual domain pair. It leaves the
subsequent trimming and curvature comparison of Proposition 2.4 separate. -/
theorem exists_green_log_clock_cutoff {n : ℕ} (hn : 3 ≤ n)
    {D U F : Set (Ambient n)} (hD : IsOpen D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hDb : Bornology.IsBounded D) (hUb : Bornology.IsBounded U)
    (hDc : Dᶜ.Nonempty) (hF : IsCompact F) (hFn : F.Nonempty)
    {p : Ambient n} (hp : p ∈ D)
    {h β C r T : ℝ} (hh : 0 < h) (hhp : 2*h < Metric.infDist p F)
    (hβ : 0 < β) (hr : 0 < r) (hT : 0 < T)
    (hdec : ∀ x ∈ U, Metric.infDist x F < r →
      greenNewton U p x ≤ C * (Metric.infDist x F)^β) :
    ∃ ψ : Ambient n → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
      (∀ x, ψ x ∈ Icc 0 1) ∧ EqOn ψ (fun _ => 1) (Metric.cthickening (h/2) F) ∧
      Function.support ψ = Metric.thickening h F ∧
      let E := (D \ {p}) ∩ tsupport ψ
      let u := greenNewton U p
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0,
        (harmonicMeasure D p F).toReal - ε ≤
          (∫ x in E ∩ u ⁻¹' Ioo (2*t) T,
            greenNewton D p x * ψ x * ‖fderiv ℝ u x‖^2 / (u x)^2) / Real.log (1/t) := by
  obtain ⟨ψ,A,P,Q,hψ,hψ01,hplateau,hsupp,hψp,hA,hheight,hP,hQ⟩ :=
    exists_greenLogClock_spatial_cutoff hn hU hUb hDU hp hF hFn hh hhp
  have hψF := hplateau.mono (Metric.self_subset_cthickening (δ := h/2) (E := F))
  obtain ⟨K,hK⟩ := green_log_clock_finite_error hn hD hU hDU hDb hUb hDc
    hF.measurableSet hp hψ hψ01 hψp hψF hA hβ hr hT hheight hP hQ hdec
  exact ⟨ψ,hψ,hψ01,hplateau,hsupp,eventually_ge_of_log_finite_error hT hK⟩

end Codimension
