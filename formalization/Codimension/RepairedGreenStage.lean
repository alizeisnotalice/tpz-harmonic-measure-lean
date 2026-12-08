module

public import Codimension.FrostmanZeroCenters
public import Codimension.Repair
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Filter Harmonic
open scoped ENNReal Topology

namespace Codimension

/-- One compact-set repair stage with a uniform zero-trace Frostman core.
The reference measure only needs to be dominated by the original harmonic
measure and to satisfy the global Frostman bound. -/
theorem exists_repaired_green_stage {n : ℕ} (hn : 3 ≤ n)
    {Ω B K : Set (Ambient n)} (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (hB : IsOpen B) (hBb : Bornology.IsBounded B) (hΩB : Ω ⊆ B)
    (hK : IsCompact K) (hKfront : K ⊆ frontier Ω)
    {p : Ambient n} (hp : p ∈ Ω) (ν : Measure (Ambient n)) [IsFiniteMeasure ν]
    (hdom : ν ≤ harmonicMeasure Ω p) {s : ℝ} (hs₀ : (n : ℝ)-1 < s) (hs₁ : s < n)
    (hF : IsFrostman s ν) {b : ℝ≥0∞} (hb : b < ν K) :
    let D := connectedComponentIn (B \ K) p
    ∃ E : Set (Ambient n), E ⊆ K ∩ frontier D ∧ IsCompact E ∧ b < ν E ∧
      (∀ z ∈ E, greenNewton D p z = 0) ∧
      ∃ C R r : ℝ, 0 ≤ C ∧ 0 < R ∧ 0 < r ∧
        (∀ z ∈ E, ∀ t : ℝ, 0 < t → t ≤ R →
          harmonicMeasure D p (Metric.closedBall z t) ≤ ENNReal.ofReal (C * t^s)) ∧
        (∀ᵐ x : Ambient n ∂volume, Metric.infDist x E < r →
          greenNewton D p x ≤ C * (Metric.infDist x E)^(s+2-(n : ℝ))) ∧
        ∀ x ∈ D, Metric.infDist x E < r →
          greenNewton D p x ≤ C * (Metric.infDist x E)^(s+2-(n : ℝ)) := by
  dsimp only
  let D := connectedComponentIn (B \ K) p
  have hD : IsOpen D := (hB.inter hK.isClosed.isOpen_compl).connectedComponentIn
  have hDb : Bornology.IsBounded D :=
    hBb.subset ((connectedComponentIn_subset (B \ K) p).trans diff_subset)
  have hpk : p ∉ K :=
    fun h => (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hΩ) (hKfront h)) hp
  have hpD : p ∈ D := mem_connectedComponentIn (show p ∈ B \ K from ⟨hΩB hp,hpk⟩)
  have hKD : K ⊆ Dᶜ := fun _ hx hy => (connectedComponentIn_subset (B \ K) p hy).2 hx
  let νK := ν.restrict K
  have hνK : νK Kᶜ = 0 := by simp [νK, Measure.restrict_apply hK.measurableSet.compl]
  have hνKF : IsFrostman s νK := by
    obtain ⟨C,hC,hCb⟩ := hF
    exact ⟨C,hC, fun z r hr hr₁ => (Measure.restrict_le_self _).trans
      (hCb z r hr hr₁)⟩
  have hνdom : νK ≤ harmonicMeasure D p :=
    (Measure.restrict_mono_measure hdom K).trans
      (harmonicMeasure_restrict_le_repairedComponent Ω B K p
        hΩ hconn hp hΩB hB hK hKfront)
  have hνfront : νK (frontier D)ᶜ = 0 :=
    le_antisymm ((hνdom _).trans_eq (harmonicMeasure_frontier_compl hD hpD)) bot_le
  let L := K ∩ frontier D
  have hL : IsCompact L := hK.inter_right isClosed_frontier
  have hLD : L ⊆ Dᶜ := fun _ h => hKD h.1
  have hνKL : νK Lᶜ = 0 := by
    rw [show Lᶜ = Kᶜ ∪ (frontier D)ᶜ by simp [L]]
    exact le_antisymm ((measure_union_le _ _).trans_eq (by rw [hνK, hνfront, zero_add])) bot_le
  have hνKLmass : νK L = ν K := by
    have he : L =ᵐ[νK] K := by
      filter_upwards [ae_iff.mpr hνfront] with z hz
      change (z ∈ K ∧ z ∈ frontier D) ↔ z ∈ K
      exact and_iff_left hz
    rw [measure_congr he, Measure.restrict_apply hK.measurableSet, inter_self]
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hKn : K.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, measure_empty] at hb
    exact (not_lt_of_ge bot_le) hb
  obtain ⟨z,hz⟩ := hKn
  obtain ⟨E,hEL,hE,hEm,hE0,C,R,hC,hR,hbound⟩ :=
    exists_large_compact_frostman_zero_centers hn hD hDb ⟨z,hKD hz⟩ hL hLD hpD νK hνKL
      (by linarith) hνKF (by rwa [hνKLmass])
  have hEv : b < ν E := hEm.trans_le (Measure.restrict_le_self _)
  have hEn : E.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hEv
    exact (not_lt_of_ge bot_le) hEv
  obtain ⟨δ,hδ,hδD⟩ := Metric.isOpen_iff.mp hD p hpD
  let r := min 1 (min (R/4) (δ/2))
  have hr : 0 < r := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hsep (z : Ambient n) (hz : z ∈ E) : 2*r ≤ ‖z-p‖ := by
    have ht : δ ≤ ‖z-p‖ := by
      rw [← dist_eq_norm]
      exact le_of_not_gt (fun h => hKD (hEL hz).1 (hδD h))
    have hrd : r ≤ δ/2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨C',hC',hdec⟩ :=
    exists_greenNewton_decay_infDist_of_compact_center_zero hn hD hDb hE hEn hpD
      hs₀ hs₁ hC hR hr (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
      hsep (fun z hz t ht htR => (measure_mono Metric.ball_subset_closedBall).trans
        (hbound z hz t ht htR)) hE0
  refine ⟨E,hEL,hE,hEv,hE0,max C C',R,r,hC.trans (le_max_left _ _),hR,hr, ?_, ?_, ?_⟩
  · intro z hz t ht htR
    exact (hbound z hz t ht htR).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · filter_upwards [hdec.1] with x hx
    exact fun h => (hx h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg Metric.infDist_nonneg _))
  · exact fun x hx h => (hdec.2 x hx h).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg Metric.infDist_nonneg _))

end Codimension
