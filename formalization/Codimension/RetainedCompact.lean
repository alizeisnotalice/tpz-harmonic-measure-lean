module

public import Harmonic.EuclideanWiener

public section


/-!
# Positive mass retained by nested compact selection

The compact-selection part of Section 2.2 removes summably small pieces from
a decreasing sequence of compact sets.  This file records the purely
measure-theoretic consequence: the limiting retained compact has positive
mass.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Codimension

/-- Every point removed from a decreasing sequence is removed at a successive
stage. -/
theorem sdiff_iInter_subset_iUnion_sdiff_succ
    {E : Type*} (K : ℕ → Set E) (_hanti : Antitone K) :
    K 0 \ (⋂ j, K j) ⊆ ⋃ j, K j \ K (j + 1) := by
  classical
  rintro x ⟨hx0, hxnot⟩
  simp only [mem_iInter, not_forall] at hxnot
  let j : ℕ := Nat.find hxnot
  have hj : x ∉ K j := Nat.find_spec hxnot
  have hjmin : ∀ m < j, x ∈ K m := by
    intro m hm
    by_contra hmnot
    exact (not_le_of_gt hm) (by simpa [j] using Nat.find_min' hxnot hmnot)
  have hj0 : j ≠ 0 := by
    intro hzero
    have hj' : x ∉ K 0 := by simpa [hzero] using hj
    exact hj' hx0
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  refine mem_iUnion.2 ⟨i, ?_⟩
  refine ⟨hjmin i (by rw [hi]; exact Nat.lt_succ_self i), ?_⟩
  simpa [hi] using hj

/-- A decreasing compact sequence with a strict summable bound on its
successive losses retains a compact set of positive measure. -/
theorem exists_compact_iInter_pos_of_summable_losses
    {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (K : ℕ → Set E)
    (hcompact : ∀ j, IsCompact (K j)) (hanti : Antitone K)
    (hbudget : (∑' j, μ (K j \ K (j + 1))) < μ (K 0)) :
    IsCompact (⋂ j, K j) ∧ 0 < μ (⋂ j, K j) := by
  let F : Set E := ⋂ j, K j
  have hFmeas : MeasurableSet F := by
    exact MeasurableSet.iInter fun j ↦ (hcompact j).measurableSet
  have hFcompact : IsCompact F := by
    apply (hcompact 0).of_isClosed_subset
    · exact isClosed_iInter fun j ↦ (hcompact j).isClosed
    · exact iInter_subset K 0
  refine ⟨hFcompact, pos_iff_ne_zero.2 fun hzero ↦ ?_⟩
  have hinter : μ (K 0 ∩ F) = 0 :=
    measure_mono_null inter_subset_right hzero
  have hsplit : μ (K 0 \ F) = μ (K 0) := by
    simpa only [hinter, add_zero] using (measure_sdiff_add_inter (μ := μ) (K 0) hFmeas)
  have hle : μ (K 0 \ F) ≤ ∑' j, μ (K j \ K (j + 1)) :=
    (measure_mono (sdiff_iInter_subset_iUnion_sdiff_succ K hanti)).trans
      (measure_iUnion_le _)
  exact (not_lt_of_ge (hsplit ▸ hle)) hbudget

/-- The exact geometric budget appearing in the manuscript. -/
theorem tsum_inv_two_pow_add_two :
    (∑' j : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (j + 2)) = (2 : ℝ≥0∞)⁻¹ := by
  calc
    (∑' j : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (j + 2)) =
        ∑' j : ℕ, (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ (j + 1) := by
      apply tsum_congr
      intro j
      rw [show j + 2 = 1 + (j + 1) by omega, pow_add, pow_one]
    _ = (2 : ℝ≥0∞)⁻¹ * ∑' j : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (j + 1) :=
      ENNReal.tsum_mul_left
    _ = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

/-- The manuscript's dyadic successive-loss bounds leave a positive compact
intersection.  The `j`th allowed loss is `m₀ · 2^(-j-2)`, whose total is
exactly `m₀ / 2`. -/
theorem exists_compact_iInter_pos_of_dyadic_losses
    {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (K : ℕ → Set E) (m0 : ℝ≥0∞)
    (hcompact : ∀ j, IsCompact (K j)) (hanti : Antitone K)
    (hm0pos : 0 < m0) (hm0top : m0 ≠ ∞) (hbase : μ (K 0) = m0)
    (hloss : ∀ j, μ (K j \ K (j + 1)) <
      m0 * ((2 : ℝ≥0∞)⁻¹) ^ (j + 2)) :
    IsCompact (⋂ j, K j) ∧ 0 < μ (⋂ j, K j) := by
  apply exists_compact_iInter_pos_of_summable_losses μ K hcompact hanti
  rw [hbase]
  calc
    (∑' j, μ (K j \ K (j + 1))) ≤
        ∑' j, m0 * ((2 : ℝ≥0∞)⁻¹) ^ (j + 2) :=
      tsum_le_tsum fun j ↦ (hloss j).le
    _ = m0 * (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.tsum_mul_left, tsum_inv_two_pow_add_two]
    _ < m0 := by
      have hhalf : (2 : ℝ≥0∞)⁻¹ < 1 := by norm_num
      calc
        m0 * (2 : ℝ≥0∞)⁻¹ < m0 * 1 :=
          (ENNReal.mul_lt_mul_iff_right (a := m0) hm0pos.ne' hm0top).2 hhalf
        _ = m0 := mul_one _

/-- Restriction domination on a set containing `F` supplies a lower bound for
the dominating measure on the retained set itself. -/
theorem retained_mass_le_of_restrict_le
    {E : Type*} [MeasurableSpace E] (ν μ : Measure E) (F K : Set E)
    (hFmeas : MeasurableSet F) (hFK : F ⊆ K) (hdom : ν.restrict K ≤ μ) :
    ν F ≤ μ F := by
  have hEval := hdom F
  rw [Measure.restrict_apply hFmeas] at hEval
  simpa only [inter_eq_left.mpr hFK] using hEval

end Codimension
