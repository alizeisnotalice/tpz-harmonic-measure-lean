module

public import Codimension.PathStabilization
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Compactly contained inner exhaustion

For a bounded open domain, the positive distance-to-the-complement cores form
an open, precompact exhaustion.  A continuous path trace on a time interval
strictly before exit has a uniform positive distance to the complement and is
therefore contained in all sufficiently late cores.
-/

open Filter Metric Set
open scoped ENNReal NNReal Topology

public section

namespace Codimension

variable {E : Type*} [MetricSpace E]

/-- The `j`th open inner core, at boundary distance greater than `1/(j+1)`. -/
def innerCore (domain : Set E) (j : ℕ) : Set E :=
  {x | 1 / ((j : ℝ) + 1) < Metric.infDist x domainᶜ}

theorem innerCore_isOpen (domain : Set E) (j : ℕ) : IsOpen (innerCore domain j) := by
  exact isOpen_Ioi.preimage (Metric.continuous_infDist_pt domainᶜ)

theorem innerCore_subset (domain : Set E) (j : ℕ) : innerCore domain j ⊆ domain := by
  intro x hx
  by_contra hnot
  have hzero : Metric.infDist x domainᶜ = 0 := Metric.infDist_zero_of_mem hnot
  have hpos : 0 < 1 / ((j : ℝ) + 1) := by positivity
  change 1 / ((j : ℝ) + 1) < Metric.infDist x domainᶜ at hx
  rw [hzero] at hx
  exact (not_lt_of_ge hpos.le) hx

theorem innerCore_closure_subset (domain : Set E) (j : ℕ) :
    closure (innerCore domain j) ⊆ domain := by
  have hclosed : IsClosed {x | 1 / ((j : ℝ) + 1) ≤ Metric.infDist x domainᶜ} :=
    isClosed_Ici.preimage (Metric.continuous_infDist_pt domainᶜ)
  have hle : innerCore domain j ⊆ {x | 1 / ((j : ℝ) + 1) ≤ Metric.infDist x domainᶜ} :=
    fun x hx ↦ by
      change 1 / ((j : ℝ) + 1) < Metric.infDist x domainᶜ at hx
      exact hx.le
  have hclosure := closure_minimal hle hclosed
  intro x hx
  by_contra hnot
  have hzero : Metric.infDist x domainᶜ = 0 := Metric.infDist_zero_of_mem hnot
  have hpos : 0 < 1 / ((j : ℝ) + 1) := by positivity
  exact (not_le_of_gt hpos) (by simpa [hzero] using hclosure hx)

theorem innerCore_isBounded {domain : Set E} (hbounded : Bornology.IsBounded domain) (j : ℕ) :
    Bornology.IsBounded (innerCore domain j) :=
  hbounded.subset (innerCore_subset domain j)

theorem innerCore_isCompact_closure [ProperSpace E] {domain : Set E} (hbounded : Bornology.IsBounded domain)
    (j : ℕ) : IsCompact (closure (innerCore domain j)) :=
  (innerCore_isBounded hbounded j).isCompact_closure

/-- The inner cores increase with the index. -/
theorem innerCore_mono (domain : Set E) {i j : ℕ} (hij : i ≤ j) :
    innerCore domain i ⊆ innerCore domain j := by
  intro x hx
  change 1 / ((i : ℝ) + 1) < Metric.infDist x domainᶜ at hx
  change 1 / ((j : ℝ) + 1) < Metric.infDist x domainᶜ
  have hrad : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
    apply one_div_le_one_div_of_le
    · positivity
    · exact_mod_cast Nat.add_le_add_right hij 1
  exact hrad.trans_lt hx

/-- A compact subset of an open set lies in a sufficiently late inner core. -/
theorem eventually_compact_subset_innerCore
    {domain K : Set E} (hopen : IsOpen domain) (hKcompact : IsCompact K)
    (hKsub : K ⊆ domain) (hcompne : domainᶜ.Nonempty) :
    ∀ᶠ j in atTop, K ⊆ innerCore domain j := by
  classical
  by_cases hKempty : K = ∅
  · subst K
    simp
  have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.2 hKempty
  obtain ⟨x0, hx0, hmin⟩ := hKcompact.exists_isMinOn hKne
    (Metric.continuous_infDist_pt domainᶜ).continuousOn
  have hminpos : 0 < Metric.infDist x0 domainᶜ :=
    (hopen.isClosed_compl.notMem_iff_infDist_pos hcompne).1
      (fun hx ↦ hx (hKsub hx0))
  let ε : ℝ := Metric.infDist x0 domainᶜ / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_atTop.2 ⟨N, fun j hj ↦ hj⟩] with j hj x hx
  have hminle : Metric.infDist x0 domainᶜ ≤ Metric.infDist x domainᶜ := hmin hx
  have hrad : 1 / ((j : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    apply one_div_le_one_div_of_le
    · positivity
    · exact_mod_cast Nat.add_le_add_right hj 1
  have hNε : 1 / ((N : ℝ) + 1) < Metric.infDist x0 domainᶜ := by
    dsimp [ε] at hN
    linarith
  exact (hrad.trans_lt hNε).trans_le hminle

/-- Every point of a nontrivial open domain eventually belongs to the inner
cores. -/
theorem eventually_mem_innerCore
    {domain : Set E} (hopen : IsOpen domain) (hcompne : domainᶜ.Nonempty)
    {x : E} (hx : x ∈ domain) : ∀ᶠ j in atTop, x ∈ innerCore domain j := by
  simpa only [singleton_subset_iff] using
    (eventually_compact_subset_innerCore hopen isCompact_singleton
      (singleton_subset_iff.2 hx) hcompne)

/-- The increasing inner cores exhaust an open domain with nonempty
complement. -/
theorem iUnion_innerCore_eq
    {domain : Set E} (hopen : IsOpen domain) (hcompne : domainᶜ.Nonempty) :
    ⋃ j, innerCore domain j = domain := by
  apply Subset.antisymm
  · exact iUnion_subset fun j ↦ innerCore_subset domain j
  · intro x hx
    obtain ⟨j, hj⟩ := (eventually_mem_innerCore hopen hcompne hx).exists
    exact mem_iUnion.2 ⟨j, hj⟩

/-- A continuous path trace strictly before a finite exit lies in all
sufficiently late inner cores. -/
theorem eventually_trace_subset_innerCore_before_exit
    (domain : Set E) (path : Harmonic.Path E) (hopen : IsOpen domain)
    (hfinite : Harmonic.exitTime domain path ≠ ⊤) (hcompne : domainᶜ.Nonempty)
    {t : Harmonic.Time} (ht : t < (Harmonic.exitTime domain path).toNNReal) :
    ∀ᶠ j in atTop, path '' Icc 0 t ⊆ innerCore domain j := by
  refine eventually_compact_subset_innerCore hopen
    (isCompact_Icc.image path.continuous) ?_ hcompne
  rintro x ⟨s, hs, rfl⟩
  by_contra hsout
  have hle : Harmonic.exitTime domain path ≤ (s : ℝ≥0∞) :=
    (Harmonic.exitTime_le_iff_exists hopen path s).mpr ⟨s, le_rfl, hsout⟩
  have htime : ((Harmonic.exitTime domain path).toNNReal : ℝ≥0∞) ≤ (s : ℝ≥0∞) := by
    rw [ENNReal.coe_toNNReal hfinite]
    exact hle
  exact (not_le_of_gt (hs.2.trans_lt ht)) (ENNReal.coe_le_coe.mp htime)

/-- Before the finite exit from the original domain, late inner-core exit
clocks lie between any prescribed earlier time and the original exit clock. -/
theorem eventually_exitTime_sandwich_innerCore_before_exit
    (domain : Set E) (path : Harmonic.Path E) (hopen : IsOpen domain)
    (hfinite : Harmonic.exitTime domain path ≠ ⊤) (hcompne : domainᶜ.Nonempty)
    {t : Harmonic.Time} (ht : t < (Harmonic.exitTime domain path).toNNReal) :
    ∀ᶠ j in atTop,
      (t : ℝ≥0∞) ≤ Harmonic.exitTime (innerCore domain j) path ∧
        Harmonic.exitTime (innerCore domain j) path ≤ Harmonic.exitTime domain path := by
  filter_upwards [eventually_trace_subset_innerCore_before_exit domain path hopen hfinite
    hcompne ht] with j htrace
  constructor
  · by_contra hnot
    have hlt : Harmonic.exitTime (innerCore domain j) path < (t : ℝ≥0∞) :=
      lt_of_not_ge hnot
    obtain ⟨s, hs, hsout⟩ :=
      (Harmonic.exitTime_le_iff_exists (innerCore_isOpen domain j) path t).mp hlt.le
    exact hsout (htrace ⟨s, ⟨zero_le, hs⟩, rfl⟩)
  · exact exitTime_mono_domain (innerCore_subset domain j) path

/-- The finite inner-core exit clocks converge to the original finite exit
clock. -/
theorem tendsto_innerCore_exitTime
    (domain : Set E) (path : Harmonic.Path E) (hopen : IsOpen domain)
    (hfinite : Harmonic.exitTime domain path ≠ ⊤) (hcompne : domainᶜ.Nonempty) :
    Tendsto (fun j ↦ (Harmonic.exitTime (innerCore domain j) path).toNNReal)
      atTop (𝓝 (Harmonic.exitTime domain path).toNNReal) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨t, hat, ht⟩ := exists_between ha
    filter_upwards [eventually_exitTime_sandwich_innerCore_before_exit domain path
      hopen hfinite hcompne ht] with j hj
    have hstagefinite : Harmonic.exitTime (innerCore domain j) path ≠ ⊤ :=
      ne_top_of_le_ne_top hfinite hj.2
    have htcore : t ≤ (Harmonic.exitTime (innerCore domain j) path).toNNReal := by
      apply ENNReal.coe_le_coe.mp
      rw [ENNReal.coe_toNNReal hstagefinite]
      exact hj.1
    exact hat.trans_le htcore
  · intro a ha
    filter_upwards with j
    have hj : Harmonic.exitTime (innerCore domain j) path ≤
        Harmonic.exitTime domain path :=
      exitTime_mono_domain (innerCore_subset domain j) path
    have hstagefinite : Harmonic.exitTime (innerCore domain j) path ≠ ⊤ :=
      ne_top_of_le_ne_top hfinite hj
    have hcore : (Harmonic.exitTime (innerCore domain j) path).toNNReal ≤
        (Harmonic.exitTime domain path).toNNReal := by
      apply ENNReal.coe_le_coe.mp
      rw [ENNReal.coe_toNNReal hstagefinite, ENNReal.coe_toNNReal hfinite]
      exact hj
    exact hcore.trans_lt ha

/-- Exit points of the compactly contained inner cores converge to the exit
point of the original domain along every finite-exit continuous path. -/
theorem tendsto_innerCore_exitPoint
    (domain : Set E) (path : Harmonic.Path E) (hopen : IsOpen domain)
    (hfinite : Harmonic.exitTime domain path ≠ ⊤) (hcompne : domainᶜ.Nonempty) :
    Tendsto (fun j ↦ Harmonic.exitPoint (innerCore domain j) path)
      atTop (𝓝 (Harmonic.exitPoint domain path)) := by
  convert (path.continuous.tendsto (Harmonic.exitTime domain path).toNNReal).comp
    (tendsto_innerCore_exitTime domain path hopen hfinite hcompne) using 1
  · funext j
    rfl
  · rw [Harmonic.exitPoint]

end Codimension
