module

public import Harmonic.PathExit


public section

/-!
# Pathwise stabilization for ball truncations

These lemmas provide the pathwise hypotheses used by
`firstExitLaw_iUnion_full_of_stabilizing`.  They concern eventual equality of
exit points and are independent of weak convergence of exit laws.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Codimension

section Clock

variable {E : Type*} [TopologicalSpace E]

/-- Enlarging a domain can only delay its first exit. -/
theorem exitTime_mono_domain {s u : Set E} (hsu : s ⊆ u) (path : Harmonic.Path E) :
    Harmonic.exitTime s path ≤ Harmonic.exitTime u path := by
  classical
  by_cases h : (Harmonic.outsideTimes u path).Nonempty
  · have hsub : Harmonic.outsideTimes u path ⊆ Harmonic.outsideTimes s path :=
      fun _ ht hu ↦ ht (hsu hu)
    have hs : (Harmonic.outsideTimes s path).Nonempty := h.mono hsub
    rw [Harmonic.exitTime, Harmonic.exitTime, ite_eq_left hs, ite_eq_left h,
      ENNReal.coe_le_coe]
    exact csInf_le_csInf (OrderBot.bddBelow _) h hsub
  · simp [Harmonic.exitTime, h]

/-- If a smaller open domain contains every point of a path strictly before
the finite exit from a larger open domain, both exit clocks agree. -/
theorem exitTime_eq_of_mem_before_exit
    {small large : Set E} (hsmall : IsOpen small)
    (hsub : small ⊆ large) (path : Harmonic.Path E)
    (hfinite : Harmonic.exitTime large path ≠ ⊤)
    (hbefore : ∀ t : Harmonic.Time,
      t < (Harmonic.exitTime large path).toNNReal → path t ∈ small) :
    Harmonic.exitTime small path = Harmonic.exitTime large path := by
  apply le_antisymm (exitTime_mono_domain hsub path)
  rw [← ENNReal.coe_toNNReal hfinite]
  by_contra hnot
  have hlt : Harmonic.exitTime small path <
      ((Harmonic.exitTime large path).toNNReal : ℝ≥0∞) := lt_of_not_ge hnot
  have hsmallfinite : Harmonic.exitTime small path ≠ ⊤ := ne_top_of_lt hlt
  let u : Harmonic.Time := (Harmonic.exitTime small path).toNNReal
  have hcoeu : (u : ℝ≥0∞) = Harmonic.exitTime small path := ENNReal.coe_toNNReal hsmallfinite
  have hu : u < (Harmonic.exitTime large path).toNNReal := by
    rw [← ENNReal.coe_lt_coe, hcoeu]
    exact hlt
  obtain ⟨s, hsu, hsout⟩ :=
    (Harmonic.exitTime_le_iff_exists hsmall path u).mp (by rw [hcoeu])
  exact hsout (hbefore s (hsu.trans_lt hu))

end Clock

section Metric

variable {E : Type*} [MetricSpace E]

/-- The trace of a continuous path on a finite time interval is bounded. -/
theorem path_trace_isBounded (path : Harmonic.Path E) (t : Harmonic.Time) :
    Bornology.IsBounded (path '' Icc 0 t) :=
  (isCompact_Icc.image path.continuous).isBounded

/-- Before a finite exit from `domain`, a path starting at `center` remains in
the pole component of every sufficiently large ball truncation. -/
theorem path_before_exit_mem_poleComponent_ball
    (domain : Set E) (center : E) (R : ℝ) (path : Harmonic.Path E)
    (hdomain : IsOpen domain) (hstart : path 0 = center)
    (hfinite : Harmonic.exitTime domain path ≠ ⊤)
    (htrace : path '' Icc 0 (Harmonic.exitTime domain path).toNNReal ⊆ closedBall center R)
    {s : Harmonic.Time} (hs : s < (Harmonic.exitTime domain path).toNNReal) :
    path s ∈ connectedComponentIn (domain ∩ ball center (R + 1)) center := by
  have hinDomain : ∀ r : Harmonic.Time,
      r < (Harmonic.exitTime domain path).toNNReal → path r ∈ domain := by
    intro r hr
    by_contra hrout
    have hle : Harmonic.exitTime domain path ≤ (r : ℝ≥0∞) :=
      (Harmonic.exitTime_le_iff_exists hdomain path r).mpr ⟨r, le_rfl, hrout⟩
    have ht : ((Harmonic.exitTime domain path).toNNReal : ℝ≥0∞) ≤ (r : ℝ≥0∞) := by
      rw [ENNReal.coe_toNNReal hfinite]
      exact hle
    exact (not_le_of_gt hr) (ENNReal.coe_le_coe.mp ht)
  have hpre : IsPreconnected (path '' Icc 0 s) :=
    isPreconnected_Icc.image path path.continuous.continuousOn
  have hcenter : center ∈ path '' Icc 0 s := by
    refine ⟨(0 : Harmonic.Time), ⟨le_rfl, zero_le⟩, hstart⟩
  have himage : path '' Icc 0 s ⊆ domain ∩ ball center (R + 1) := by
    rintro x ⟨r, hr, rfl⟩
    refine ⟨hinDomain r (hr.2.trans_lt hs), ?_⟩
    apply closedBall_subset_ball (by linarith)
    apply htrace
    exact ⟨r, ⟨hr.1, hr.2.trans hs.le⟩, rfl⟩
  apply hpre.subset_connectedComponentIn (x := center) hcenter himage
  exact ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩

end Metric

end Codimension
