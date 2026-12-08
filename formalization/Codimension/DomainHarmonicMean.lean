module

public import Codimension.NewtonPotentialHarmonic
public import Codimension.StoppedDynkin
public import Codimension.HarmonicExitContinuity
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Filter Harmonic InnerProductSpace Function
open scoped ENNReal Laplacian Topology

namespace Codimension

theorem exists_smooth_compact_eqOn_of_isCompact {n : ℕ}
    {K U : Set (Ambient n)} (hK : IsCompact K) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Uᶜ.Nonempty) (hKU : K ⊆ U)
    {f : Ambient n → ℝ} (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U) :
    ∃ g : Ambient n → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
      HasCompactSupport g ∧ EqOn g f K := by
  obtain ⟨j,hj⟩ := (eventually_compact_subset_innerCore hU hK hKU hUc).exists
  let V := innerCore U j
  have hv : IsOpen V := innerCore_isOpen U j
  have hcl : closure V ⊆ U := innerCore_closure_subset U j
  obtain ⟨b, hb, _, hbs, hb1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) hv hK.isClosed hj
  let g := fun x => b x * f x
  have hg : HasCompactSupport b := by
    rw [HasCompactSupport, tsupport, hbs]
    exact innerCore_isCompact_closure hUb j
  refine ⟨g, ?_, hg.mul_right, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact hb.contDiffAt.mul ((hf x hx).contDiffAt (hU.mem_nhds hx))
    · have hx' : x ∈ (closure V)ᶜ := fun hh => hx (hcl hh)
      have hz : g =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx'] with y hy
        have hbz : b y = 0 := by
          have hys : y ∉ support b := by rw [hbs]; exact fun h => hy (subset_closure h)
          exact notMem_support.mp hys
        simp [g, hbz]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  · intro x hx
    simp [g, (hb1 x).mp hx]

theorem integral_harmonicMeasure_eq_of_smooth_harmonic_closure {n : ℕ}
    (hn : 0 < n) {U D : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Uᶜ.Nonempty)
    (hDU : closure D ⊆ U) {p : Ambient n} (hp : p ∈ D)
    {f : Ambient n → ℝ} (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U)
    (hh : HarmonicOnNhd f D) :
    (∫ y, f y ∂harmonicMeasure D p) = f p := by
  obtain ⟨g,hg,hgc,heq⟩ := exists_smooth_compact_eqOn_of_isCompact
    hDb.isCompact_closure hU hUb hUc hDU hf
  have hzero (y : Ambient n) (hy : y ∈ D) : Δ g y = 0 := by
    have hgf : g =ᶠ[𝓝 y] f := by
      filter_upwards [hD.mem_nhds hy] with z hz
      exact heq (subset_closure hz)
    exact (laplacian_congr_nhds hgf).eq_of_nhds.trans (hh y hy).2.eq_of_nhds
  have hl : (∫ y, occupationGreenDensity D p y * (Δ g) y) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_imp_of_ae_restrict (occupationGreenDensity_eq_zero_ae_off hn p hD hDb)]
      with y hy
    change occupationGreenDensity D p y * (Δ g) y = (0 : ℝ)
    by_cases hz : y ∈ D
    · rw [hzero y hz, mul_zero]
    · rw [hy hz]
      change (0 : ℝ) * Δ g y = 0
      exact zero_mul _
  have hharm : (∫ y, g y ∂harmonicMeasure D p) = ∫ y, f y ∂harmonicMeasure D p := by
    apply integral_congr_ae
    filter_upwards [ae_iff.mpr (harmonicMeasure_frontier_compl hD hp)] with y hy
    exact heq (frontier_subset_closure hy)
  have h := occupationGreenDensity_distribution hn p hD hDb g hg hgc
  rw [hl,hharm,heq (subset_closure hp),eq_comm,sub_eq_zero] at h
  exact h

/-- Optional harmonic mean for bounded functions continuous up to exit,
smooth and harmonic at every interior point of an arbitrary bounded open set. -/
theorem integral_harmonicMeasure_eq_of_bounded_harmonic {n : ℕ}
    (hn : 0 < n) {D : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDc : Dᶜ.Nonempty) {p : Ambient n} (hp : p ∈ D) {f : Ambient n → ℝ}
    (hfc : Continuous f) (hfs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f D)
    (hh : HarmonicOnNhd f D) (M : ℝ) (hb : ∀ x, ‖f x‖ ≤ M) :
    (∫ y, f y ∂harmonicMeasure D p) = f p := by
  let μ := euclideanWiener n p
  have hlim : Tendsto (fun j : ℕ => ∫ path, f (exitPoint (innerCore D j) path) ∂μ) atTop
      (𝓝 (∫ path, f (exitPoint D path) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => M)
    · exact fun j => (hfc.measurable.comp (measurable_exitPoint (innerCore_isOpen D j))).aestronglyMeasurable
    · exact integrable_const _
    · exact fun _ => Eventually.of_forall fun _ => hb _
    · filter_upwards [euclideanWiener_ae_finiteExit hn p hDb] with path hfin
      exact (hfc.tendsto _).comp (tendsto_innerCore_exitPoint D path hD hfin hDc)
  have hev : ∀ᶠ j : ℕ in atTop, (∫ path, f (exitPoint (innerCore D j) path) ∂μ) = f p := by
    filter_upwards [eventually_mem_innerCore hD hDc hp] with j hj
    have hv := innerCore_isOpen D j
    have hvb := innerCore_isBounded hDb j
    rw [← integral_harmonicMeasure_eq_exitPoint hn hv hvb p hfc.measurable]
    exact integral_harmonicMeasure_eq_of_smooth_harmonic_closure hn hv hvb hD hDb hDc
      (innerCore_closure_subset D j) hj hfs (hh.mono (innerCore_subset D j))
  rw [integral_harmonicMeasure_eq_exitPoint hn hD hDb p hfc.measurable]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

end Codimension
