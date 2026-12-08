module

public import Codimension.DomainHarmonicMean
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Harmonic Filter
open scoped ENNReal Topology Laplacian

namespace Codimension

/-- Integrating an integrable measurable test against killed occupation of
inner cores converges to integration against killed occupation of the
actual domain. No spatial regularity of the test or of the boundary is
required. -/
theorem tendsto_killedOccupation_innerCore {n : ℕ} (hn : 0 < n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDc : Dᶜ.Nonempty) (p : Ambient n)
    {g : Ambient n → ℝ} (hg : Measurable g)
    (hgi : Integrable g (killedOccupation D p)) :
    Tendsto (fun j : ℕ => ∫ x, g x ∂killedOccupation (innerCore D j) p)
      atTop (𝓝 (∫ x, g x ∂killedOccupation D p)) := by
  let W := euclideanWiener n p
  let μ := W.prod (volume : Measure ℝ)
  let a (z : Path (Ambient n) × ℝ) := g (occupationEval z)
  have hbefore := measurableSet_beforeExit hD
  have hmeas : Measurable a := hg.comp measurable_occupationEval
  rw [killedOccupation_eq_map] at hgi
  have hi : IntegrableOn a (beforeExit D) μ :=
    (integrable_map_measure hg.aestronglyMeasurable measurable_occupationEval.aemeasurable).mp hgi
  let A := fun j : ℕ => beforeExit (innerCore D j)
  have hA (j : ℕ) : MeasurableSet (A j) := measurableSet_beforeExit (innerCore_isOpen D j)
  have hsub (j : ℕ) : A j ⊆ beforeExit D :=
    fun z hz => by
      have h := mem_beforeExit_iff.mp hz
      exact mem_beforeExit_iff.mpr ⟨h.1,h.2.trans_le (exitTime_mono_domain (innerCore_subset D j) z.1)⟩
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun j : ℕ => (A j).indicator a z) atTop
      (𝓝 ((beforeExit D).indicator a z)) := by
    have hfin : ∀ᵐ z ∂μ, exitTime D z.1 ≠ ⊤ :=
      (Measure.ae_prod_iff_ae_ae ((measurableSet_finiteExit hD).preimage
        measurable_fst)).mpr (by
          filter_upwards [euclideanWiener_ae_finiteExit hn p hDb] with path hp
          exact Eventually.of_forall fun _ => hp)
    filter_upwards [hfin] with z hzfin
    apply tendsto_const_nhds.congr'
    by_cases hz : z ∈ beforeExit D
    · have hm := mem_beforeExit_iff.mp hz
      rw [indicator_of_mem hz]
      have hzT : (ENNReal.ofReal z.2).toNNReal < (exitTime D z.1).toNNReal := by
        rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal ENNReal.ofReal_ne_top,
          ENNReal.coe_toNNReal hzfin]
        exact hm.2
      have hclock := tendsto_innerCore_exitTime D z.1 hD hzfin hDc
      filter_upwards [hclock.eventually (Ioi_mem_nhds hzT)] with j hj
      have hjfin : exitTime (innerCore D j) z.1 ≠ ⊤ :=
        ne_top_of_le_ne_top hzfin (exitTime_mono_domain (innerCore_subset D j) z.1)
      have hjlt : ENNReal.ofReal z.2 < exitTime (innerCore D j) z.1 := by
        rw [← ENNReal.coe_toNNReal ENNReal.ofReal_ne_top,
          ← ENNReal.coe_toNNReal hjfin, ENNReal.coe_lt_coe]
        exact hj
      exact (indicator_of_mem (show z ∈ A j from mem_beforeExit_iff.mpr ⟨hm.1,hjlt⟩) a).symm
    · exact Eventually.of_forall fun j => by
        change (beforeExit D).indicator a z = (A j).indicator a z
        rw [indicator_of_notMem hz, indicator_of_notMem (fun h => hz (hsub j h))]
  have ht := tendsto_integral_of_dominated_convergence
    (fun z => ‖(beforeExit D).indicator a z‖)
    (fun j => (hmeas.indicator (hA j)).aestronglyMeasurable)
    ((integrable_indicator_iff hbefore).mpr hi).norm
    (fun j => Eventually.of_forall fun z => by
      by_cases hz : z ∈ A j
      · rw [indicator_of_mem hz,indicator_of_mem (hsub j hz)]
      · rw [indicator_of_notMem hz,norm_zero]
        positivity)
    hlim
  have hEq (U : Set (Ambient n)) (hU : IsOpen U) :
      (∫ z, (beforeExit U).indicator a z ∂μ) = ∫ x, g x ∂killedOccupation U p := by
    rw [integral_indicator (measurableSet_beforeExit hU), killedOccupation_eq_map,
      integral_map measurable_occupationEval.aemeasurable hg.aestronglyMeasurable]
  simpa only [A, hEq _ hD, hEq _ (innerCore_isOpen D _)] using ht

/-- Local Dynkin identity on a compact inner core. The exit test need
be smooth only in the ambient domain and its Laplacian only has to agree
with the displayed test on the ambient domain. -/
theorem innerCore_dynkin_of_local_smooth {n : ℕ} (hn : 0 < n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDc : Dᶜ.Nonempty) {p : Ambient n} {j : ℕ} (hp : p ∈ innerCore D j)
    {f g : Ambient n → ℝ} (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f D)
    (hΔ : EqOn (Δ f) g D) :
    (∫ x, f x ∂harmonicMeasure (innerCore D j) p) - f p =
      (1 / 2 : ℝ) * ∫ x, g x ∂killedOccupation (innerCore D j) p := by
  let V := innerCore D j
  have hV : IsOpen V := innerCore_isOpen D j
  have hVb : Bornology.IsBounded V := innerCore_isBounded hDb j
  obtain ⟨q,hq,hqc,heq⟩ := exists_smooth_compact_eqOn_of_isCompact
    (innerCore_isCompact_closure hDb j) hD hDb hDc (innerCore_closure_subset D j) hf
  have hLap : EqOn (Δ q) g V := by
    intro x hx
    have hlocal : q =ᶠ[𝓝 x] f := by
      filter_upwards [hV.mem_nhds hx] with z hz
      exact heq (subset_closure hz)
    exact (InnerProductSpace.laplacian_congr_nhds hlocal).eq_of_nhds.trans
      (hΔ (innerCore_subset D j hx))
  have hleft : (∫ x, q x ∂harmonicMeasure V p) = ∫ x, f x ∂harmonicMeasure V p := by
    apply integral_congr_ae
    filter_upwards [ae_iff.mpr (harmonicMeasure_frontier_compl hV hp)] with x hx
    exact heq (frontier_subset_closure hx)
  have hright : (∫ x, (Δ q) x ∂killedOccupation V p) = ∫ x, g x ∂killedOccupation V p := by
    apply integral_congr_ae
    filter_upwards [ae_iff.mpr (killedOccupation_compl_domain p hV)] with x hx
    exact hLap hx
  have hid := occupationGreenDensity_distribution hn p hV hVb q hq hqc
  rw [hleft,heq (subset_closure hp)] at hid
  rw [← hright,integral_killedOccupation_eq_twice_greenDensity hn p hV hVb]
  linarith

/-- The interior generator part of the exhaustion limit. This leaves the
boundary limit to be established separately for each test. -/
theorem tendsto_innerCore_exitTest_sub_of_integrable_laplacian {n : ℕ} (hn : 0 < n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDc : Dᶜ.Nonempty) {p : Ambient n} (hp : p ∈ D)
    {f g : Ambient n → ℝ} (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f D)
    (hΔ : EqOn (Δ f) g D) (hg : Measurable g) (hgi : Integrable g (killedOccupation D p)) :
    Tendsto (fun j : ℕ => (∫ x, f x ∂harmonicMeasure (innerCore D j) p) - f p)
      atTop (𝓝 ((1/2 : ℝ) * ∫ x, g x ∂killedOccupation D p)) := by
  apply ((tendsto_killedOccupation_innerCore hn hD hDb hDc p hg hgi).const_mul
    (1/2 : ℝ)).congr'
  filter_upwards [eventually_mem_innerCore hD hDc hp] with j hj
  exact (innerCore_dynkin_of_local_smooth hn hD hDb hDc hj hf hΔ).symm

end Codimension
