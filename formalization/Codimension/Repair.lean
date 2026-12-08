module

public import Harmonic.EuclideanWiener
public import Codimension.PathStabilization

public section


/-!
# Retained-exit domination for a repaired domain

The first step of the nested compact repair in Section 2.2 is purely
measure-theoretic.  If every old finite exit in a retained measurable set has
the same finite exit point for the repaired domain, the old exit law restricted
to that set is dominated by the repaired exit law.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Codimension

/-- If `old` is contained in the open repaired domain and its finite exit point
already lies outside that repair, both exit clocks agree. -/
theorem exitTime_eq_of_subset_and_exitPoint_outside
    {E : Type*} [TopologicalSpace E] {old repaired : Set E}
    (hrepaired : IsOpen repaired) (hsub : old ⊆ repaired)
    (path : Harmonic.Path E) (hfinite : Harmonic.exitTime old path ≠ ⊤)
    (hout : Harmonic.exitPoint old path ∉ repaired) :
    Harmonic.exitTime old path = Harmonic.exitTime repaired path := by
  apply le_antisymm (exitTime_mono_domain hsub path)
  rw [← ENNReal.coe_toNNReal hfinite]
  exact (Harmonic.exitTime_le_iff_exists hrepaired path _).mpr
    ⟨_, le_rfl, by simpa only [Harmonic.exitPoint] using hout⟩

/-- The exit-point consequence of
`exitTime_eq_of_subset_and_exitPoint_outside`. -/
theorem exitPoint_eq_of_subset_and_exitPoint_outside
    {E : Type*} [TopologicalSpace E] {old repaired : Set E}
    (hrepaired : IsOpen repaired) (hsub : old ⊆ repaired)
    (path : Harmonic.Path E) (hfinite : Harmonic.exitTime old path ≠ ⊤)
    (hout : Harmonic.exitPoint old path ∉ repaired) :
    Harmonic.exitPoint repaired path = Harmonic.exitPoint old path := by
  have hclock := exitTime_eq_of_subset_and_exitPoint_outside
    hrepaired hsub path hfinite hout
  simp only [Harmonic.exitPoint, hclock]

/-- Let `D` be the component at `pole` of the deletion of a compact retained
set `K` from an open ambient set `B`.  A path which exits a connected open
domain `old ⊆ B` through `K` exits `D` at precisely the same point. -/
theorem exitPoint_eq_repairedComponent_of_mem_retained
    {n : ℕ} (old B K : Set (Harmonic.Ambient n)) (pole : Harmonic.Ambient n)
    (hold : IsOpen old) (hconn : IsConnected old) (hpole : pole ∈ old)
    (hOldB : old ⊆ B) (hBopen : IsOpen B)
    (hKcompact : IsCompact K) (hKfrontier : K ⊆ frontier old)
    (path : Harmonic.Path (Harmonic.Ambient n))
    (hfinite : Harmonic.exitTime old path ≠ ⊤)
    (hexit : Harmonic.exitPoint old path ∈ K) :
    Harmonic.exitPoint (connectedComponentIn (B \ K) pole) path =
      Harmonic.exitPoint old path := by
  have hOldRepair : old ⊆ connectedComponentIn (B \ K) pole := by
    apply hconn.isPreconnected.subset_connectedComponentIn hpole
    intro x hx
    refine ⟨hOldB hx, ?_⟩
    intro hxK
    have hxfront : x ∈ frontier old := hKfrontier hxK
    rw [frontier, hold.interior_eq] at hxfront
    exact hxfront.2 hx
  have hrepairOpen : IsOpen (connectedComponentIn (B \ K) pole) := by
    apply (hBopen.inter (isOpen_compl_iff.2 hKcompact.isClosed)).connectedComponentIn
  apply exitPoint_eq_of_subset_and_exitPoint_outside hrepairOpen hOldRepair path hfinite
  intro hmem
  have hmemDiff : Harmonic.exitPoint old path ∈ B \ K :=
    connectedComponentIn_subset _ _ hmem
  exact hmemDiff.2 hexit

/-- Same-point retention of old exits on `K` yields domination of the old
first-exit law restricted to `K` by the repaired first-exit law. -/
theorem firstExitLaw_restrict_le_of_sameExitOn
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (Harmonic.Path E)) (old repaired K : Set E)
    (hold : IsOpen old) (hrepaired : IsOpen repaired) (hK : MeasurableSet K)
    (hretain : ∀ path : Harmonic.Path E,
      Harmonic.exitTime old path ≠ ⊤ → Harmonic.exitPoint old path ∈ K →
        Harmonic.exitTime repaired path ≠ ⊤ ∧
          Harmonic.exitPoint repaired path = Harmonic.exitPoint old path) :
    (Harmonic.firstExitLaw old μ).restrict K ≤ Harmonic.firstExitLaw repaired μ := by
  refine Measure.le_iff.2 fun S hS ↦ ?_
  rw [Harmonic.firstExitLaw, Measure.restrict_apply hS,
    Measure.map_apply (Harmonic.measurable_exitPoint hold) (hS.inter hK),
    Measure.restrict_apply ((Harmonic.measurable_exitPoint hold) (hS.inter hK)),
    Harmonic.firstExitLaw, Measure.map_apply (Harmonic.measurable_exitPoint hrepaired) hS,
    Measure.restrict_apply ((Harmonic.measurable_exitPoint hrepaired) hS)]
  apply measure_mono
  rintro path ⟨hleft, hfinite⟩
  obtain ⟨hSpath, hKpath⟩ := hleft
  obtain ⟨hfinite', hsame⟩ := hretain path hfinite hKpath
  refine ⟨?_, hfinite'⟩
  change Harmonic.exitPoint repaired path ∈ S
  rw [hsame]
  exact hSpath

/-- The retained-exit domination lemma for Euclidean harmonic measure. -/
theorem harmonicMeasure_restrict_le_of_sameExitOn
    {n : ℕ} (old repaired K : Set (Harmonic.Ambient n)) (pole : Harmonic.Ambient n)
    (hold : IsOpen old) (hrepaired : IsOpen repaired) (hK : MeasurableSet K)
    (hretain : ∀ path : Harmonic.Path (Harmonic.Ambient n),
      Harmonic.exitTime old path ≠ ⊤ → Harmonic.exitPoint old path ∈ K →
        Harmonic.exitTime repaired path ≠ ⊤ ∧
          Harmonic.exitPoint repaired path = Harmonic.exitPoint old path) :
    (Harmonic.harmonicMeasure old pole).restrict K ≤
      Harmonic.harmonicMeasure repaired pole :=
  firstExitLaw_restrict_le_of_sameExitOn (Harmonic.euclideanWiener n pole)
    old repaired K hold hrepaired hK hretain

/-- In the compact-retained-set repair, the harmonic measure carried by `K`
in the old domain is dominated by harmonic measure of the repaired pole
component.  This is the measure inequality used in the nested repair step. -/
theorem harmonicMeasure_restrict_le_repairedComponent
    {n : ℕ} (old B K : Set (Harmonic.Ambient n)) (pole : Harmonic.Ambient n)
    (hold : IsOpen old) (hconn : IsConnected old) (hpole : pole ∈ old)
    (hOldB : old ⊆ B) (hBopen : IsOpen B)
    (hKcompact : IsCompact K) (hKfrontier : K ⊆ frontier old) :
    (Harmonic.harmonicMeasure old pole).restrict K ≤
      Harmonic.harmonicMeasure (connectedComponentIn (B \ K) pole) pole := by
  apply harmonicMeasure_restrict_le_of_sameExitOn old
    (connectedComponentIn (B \ K) pole) K pole hold
  · exact (hBopen.inter (isOpen_compl_iff.2 hKcompact.isClosed)).connectedComponentIn
  · exact hKcompact.measurableSet
  · intro path hfinite hexit
    have hrepairOpen : IsOpen (connectedComponentIn (B \ K) pole) := by
      apply (hBopen.inter (isOpen_compl_iff.2 hKcompact.isClosed)).connectedComponentIn
    have hOldRepair : old ⊆ connectedComponentIn (B \ K) pole := by
      apply hconn.isPreconnected.subset_connectedComponentIn hpole
      intro x hx
      refine ⟨hOldB hx, ?_⟩
      intro hxK
      have hxfront : x ∈ frontier old := hKfrontier hxK
      rw [frontier, hold.interior_eq] at hxfront
      exact hxfront.2 hx
    have hout : Harmonic.exitPoint old path ∉ connectedComponentIn (B \ K) pole := by
      intro hmem
      have hmemDiff : Harmonic.exitPoint old path ∈ B \ K :=
        connectedComponentIn_subset _ _ hmem
      exact hmemDiff.2 hexit
    have hclock : Harmonic.exitTime old path =
        Harmonic.exitTime (connectedComponentIn (B \ K) pole) path :=
      exitTime_eq_of_subset_and_exitPoint_outside hrepairOpen hOldRepair path hfinite hout
    refine ⟨?_, exitPoint_eq_repairedComponent_of_mem_retained old B K pole
      hold hconn hpole hOldB hBopen hKcompact hKfrontier path hfinite hexit⟩
    rw [← hclock]
    exact hfinite

end Codimension
