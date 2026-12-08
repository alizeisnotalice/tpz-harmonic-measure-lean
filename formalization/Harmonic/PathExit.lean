module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Order.Monotone

/-!
# First exits of continuous paths

The clock takes values in the extended nonnegative reals. The measure pushes
forward the restriction of the path law to finite exits by the stopped path.
The proofs below are independent of the law assigned to the paths.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

@[expose] public section

namespace Harmonic

abbrev Time := ℝ≥0

abbrev Path (E : Type*) [TopologicalSpace E] := C(Time, E)

section Clock

variable {E : Type*} [TopologicalSpace E]

/-- The times at which a path lies outside the domain. -/
def outsideTimes (domain : Set E) (path : Path E) : Set Time :=
  {t | path t ∉ domain}

/-- The first time a continuous path reaches the complement of the domain. -/
noncomputable def exitTime (domain : Set E) (path : Path E) : ℝ≥0∞ := by
  classical
  exact if (outsideTimes domain path).Nonempty then ↑(sInf (outsideTimes domain path)) else ⊤

theorem exitTime_ne_top_iff (domain : Set E) (path : Path E) :
    exitTime domain path ≠ ⊤ ↔ (outsideTimes domain path).Nonempty := by
  classical
  by_cases h : (outsideTimes domain path).Nonempty <;> simp [exitTime, h]

theorem exitTime_le_iff_exists {domain : Set E} (hOpen : IsOpen domain)
    (path : Path E) (t : Time) :
    exitTime domain path ≤ (t : ℝ≥0∞) ↔ ∃ s ≤ t, path s ∉ domain := by
  classical
  by_cases h : (outsideTimes domain path).Nonempty
  · have hClosed : IsClosed (outsideTimes domain path) :=
      hOpen.isClosed_compl.preimage path.continuous
    rw [exitTime, ite_eq_left h, ENNReal.coe_le_coe]
    constructor
    · exact fun ht ↦ ⟨sInf (outsideTimes domain path), ht,
        hClosed.csInf_mem h (OrderBot.bddBelow _)⟩
    · rintro ⟨s, hst, hs⟩
      exact (csInf_le (OrderBot.bddBelow _) hs).trans hst
  · constructor
    · simp [exitTime, h]
    · rintro ⟨s, _, hs⟩
      exact (h ⟨s, hs⟩).elim

/-- Sublevel sets of this clock are closed in the topology of compact convergence. -/
theorem isClosed_exitTime_le {domain : Set E} (hOpen : IsOpen domain) (t : Time) :
    IsClosed {path : Path E | exitTime domain path ≤ (t : ℝ≥0∞)} := by
  have hInterval : Iic t = Icc 0 t := by ext s; simp
  have hCompact : IsCompact (Iic t) := hInterval ▸ isCompact_Icc
  have : CompactSpace (Iic t) := isCompact_iff_compactSpace.mp hCompact
  let evaluate : Path E × Iic t → E := fun p ↦ p.1 p.2.1
  have hEval : Continuous evaluate := by
    unfold evaluate
    exact continuous_eval.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hImage := isClosedMap_fst_of_compactSpace _ (hOpen.isClosed_compl.preimage hEval)
  convert hImage using 1
  ext path
  constructor
  · intro hp
    obtain ⟨s, hst, hs⟩ := (exitTime_le_iff_exists hOpen path t).mp hp
    exact ⟨(path, ⟨s, hst⟩), hs, rfl⟩
  · rintro ⟨⟨path, s⟩, hs, rfl⟩
    exact (exitTime_le_iff_exists hOpen path t).mpr ⟨s.1, s.2, hs⟩

theorem measurable_exitTime {domain : Set E} (hOpen : IsOpen domain) :
    Measurable (exitTime domain : Path E → ℝ≥0∞) := by
  apply measurable_of_Iic
  intro t
  by_cases htop : t = ⊤
  · simp [htop]
  · lift t to ℝ≥0 using htop
    exact (isClosed_exitTime_le hOpen t).measurableSet

/-- The value assigned on a path with infinite lifetime is irrelevant to the
first-exit law, which restricts to finite lifetimes before pushing forward. -/
noncomputable def exitPoint (domain : Set E) (path : Path E) : E :=
  path (exitTime domain path).toNNReal

theorem exitPoint_mem_frontier {domain : Set E} (hOpen : IsOpen domain) {path : Path E}
    (hstart : path 0 ∈ domain) (hfinite : exitTime domain path ≠ ⊤) :
    exitPoint domain path ∈ frontier domain := by
  classical
  have h := (exitTime_ne_top_iff domain path).mp hfinite
  let t := sInf (outsideTimes domain path)
  have hClosed : IsClosed (outsideTimes domain path) :=
    hOpen.isClosed_compl.preimage path.continuous
  have hHit : path t ∉ domain := hClosed.csInf_mem h (OrderBot.bddBelow _)
  have ht : 0 < t := by
    apply pos_of_ne_zero
    intro hzero
    exact hHit (hzero ▸ hstart)
  have hEarlier : Iio t ⊆ path ⁻¹' closure domain := by
    intro s hs
    apply subset_closure
    by_contra hOutside
    have hle : t ≤ s :=
      csInf_le (s := outsideTimes domain path) (OrderBot.bddBelow _) hOutside
    exact (not_lt_of_ge hle) hs
  have hClosure : closure (Iio t) ⊆ path ⁻¹' closure domain :=
    closure_minimal hEarlier (isClosed_closure.preimage path.continuous)
  have hEnd : t ∈ closure (Iio t) := by
    have hNonempty : (Iio t).Nonempty := ⟨0, ht⟩
    rw [closure_Iio' hNonempty]
    exact mem_Iic.2 (le_refl t)
  rw [exitPoint, exitTime, ite_eq_left h, ENNReal.toNNReal_coe, frontier, hOpen.interior_eq]
  exact ⟨hClosure hEnd, hHit⟩

end Clock

section ExitLaw

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

theorem measurable_exitPoint {domain : Set E} (hOpen : IsOpen domain) :
    Measurable (exitPoint domain : Path E → E) := by
  have hEval : Continuous (fun pair : Path E × Time ↦ pair.1 pair.2) := continuous_eval
  exact hEval.measurable.comp
    (measurable_id.prodMk (ENNReal.measurable_toNNReal.comp (measurable_exitTime hOpen)))

/-- First-exit measure from the given path law, using only the finite exits. -/
noncomputable def firstExitLaw (domain : Set E) (μ : Measure (Path E)) : Measure E :=
  Measure.map (exitPoint domain) (μ.restrict {path | exitTime domain path ≠ ⊤})

omit [MeasurableSpace E] [BorelSpace E] in
theorem measurableSet_finiteExit {domain : Set E} (hOpen : IsOpen domain) :
    MeasurableSet {path : Path E | exitTime domain path ≠ ⊤} :=
  measurableSet_singleton (⊤ : ℝ≥0∞) |>.compl.preimage (measurable_exitTime hOpen)

theorem firstExitLaw_univ {domain : Set E} (hOpen : IsOpen domain) (μ : Measure (Path E)) :
    firstExitLaw domain μ univ = μ {path | exitTime domain path ≠ ⊤} := by
  rw [firstExitLaw, Measure.map_apply (measurable_exitPoint hOpen) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]

/-- The exit law is a probability when the input law is a probability and the
paths leave the domain almost surely. -/
theorem firstExitLaw_isProbabilityMeasure {domain : Set E} (hOpen : IsOpen domain)
    (μ : Measure (Path E)) [IsProbabilityMeasure μ]
    (hfinite : ∀ᵐ path ∂μ, exitTime domain path ≠ ⊤) :
    IsProbabilityMeasure (firstExitLaw domain μ) := by
  constructor
  rw [firstExitLaw_univ hOpen]
  have hfull : {path | exitTime domain path ≠ ⊤} =ᵐ[μ] univ := by
    filter_upwards [hfinite] with path hp
    simp [hp]
  exact (measure_congr hfull).trans measure_univ

theorem firstExitLaw_frontier_compl {domain : Set E} (hOpen : IsOpen domain)
    (μ : Measure (Path E)) (hstart : ∀ᵐ path ∂μ, path 0 ∈ domain) :
    firstExitLaw domain μ (frontier domain)ᶜ = 0 := by
  rw [firstExitLaw, Measure.map_apply (measurable_exitPoint hOpen)
    isClosed_frontier.measurableSet.compl,
    Measure.restrict_apply ((measurable_exitPoint hOpen) isClosed_frontier.measurableSet.compl)]
  apply measure_mono_null _ (ae_iff.mp hstart)
  rintro path ⟨hout, hfinite⟩ hPath
  exact hout (exitPoint_mem_frontier hOpen hPath hfinite)

omit [MeasurableSpace E] [BorelSpace E] in
/-- A one-time marginal bound tending to zero suffices for almost-sure
finiteness of the first exit. -/
theorem ae_finiteExit_of_marginals {domain : Set E} (μ : Measure (Path E))
    (times : ℕ → Time)
    (hvanish : Tendsto (fun j ↦ μ {path | path (times j) ∈ domain}) atTop (𝓝 0)) :
    ∀ᵐ path ∂μ, exitTime domain path ≠ ⊤ := by
  refine ae_iff.mpr (le_antisymm ?_ bot_le)
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hvanish ?_
  filter_upwards with j
  refine measure_mono fun path hpath ↦ ?_
  by_contra hOutside
  exact hpath ((exitTime_ne_top_iff domain path).mpr ⟨times j, hOutside⟩)

end ExitLaw

end Harmonic
