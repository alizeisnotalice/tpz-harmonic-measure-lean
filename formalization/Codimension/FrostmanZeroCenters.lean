module

public import Codimension.GlobalFrostmanPotential
public import Codimension.RegularSelectionRatio
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Filter Harmonic
open scoped ENNReal Topology

namespace Codimension

theorem measurable_greenNewton {n : ℕ} (D : Set (Ambient n)) (p : Ambient n)
    [IsFiniteMeasure (harmonicMeasure D p)] :
    Measurable (greenNewton D p) := by
  let μ := harmonicMeasure D p
  have hI : Measurable (fun x => newtonPotential μ x) := by
    have hK : Measurable (fun q : Ambient n × Ambient n => newtonKernel n (q.1-q.2)) :=
      (measurable_newtonKernel n).comp (measurable_fst.sub measurable_snd)
    exact hK.stronglyMeasurable.integral_prod_right'.measurable
  exact ((measurable_newtonKernel n).comp (measurable_id.sub measurable_const)).sub hI

/-- Exterior Frostman mass has a zero Green trace almost everywhere.
The localized bounds for the repaired exit law come from measure differentiation. -/
theorem ae_greenNewton_eq_zero_of_exterior_frostman {n : ℕ}
    (hn : 3 ≤ n) {D E : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDc : Dᶜ.Nonempty) (hE : IsCompact E) (hED : E ⊆ Dᶜ)
    {p : Ambient n} (hp : p ∈ D) (ν : Measure (Ambient n)) [IsFiniteMeasure ν]
    (hν : ν Eᶜ = 0) {s : ℝ} (hs : (n : ℝ)-2 < s) (hF : IsFrostman s ν) :
    greenNewton D p =ᵐ[ν] 0 := by
  let μ := harmonicMeasure D p
  letI : IsProbabilityMeasure μ := harmonicMeasure_isProbabilityMeasure (by omega) p hD hDb
  obtain ⟨hI,hc,M,hb⟩ := bounded_continuous_newtonPotential_of_frostman hn ν hs hF
  refine ae_greenNewton_eq_zero_of_exterior_source hn hD hDb hDc hE hED hp ν hν
    hI hc M hb hs ?_
  filter_upwards [ae_eventually_repaired_closedBall_power_bound μ ν hF] with z hz
  obtain ⟨K,hK,hbound⟩ := hz
  obtain ⟨δ,hδ,hδs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hbound
  refine ⟨K,δ/2,hK,half_pos hδ,?_⟩
  intro r hr hrδ
  exact (measure_mono Metric.ball_subset_closedBall).trans (hδs ⟨hr, by linarith⟩)

/-- Compact selection with uniform local exit-mass bounds and pointwise
zero Green trace, without requiring Kellogg's theorem as an assumption. -/
theorem exists_large_compact_frostman_zero_centers {n : ℕ}
    (hn : 3 ≤ n) {D E : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDc : Dᶜ.Nonempty) (hE : IsCompact E) (hED : E ⊆ Dᶜ)
    {p : Ambient n} (hp : p ∈ D) (ν : Measure (Ambient n)) [IsFiniteMeasure ν]
    (hν : ν Eᶜ = 0) {s : ℝ} (hs : (n : ℝ)-2 < s) (hF : IsFrostman s ν)
    {b : ℝ≥0∞} (hb : b < ν E) :
    ∃ K : Set (Ambient n), K ⊆ E ∧ IsCompact K ∧ b < ν K ∧
      (∀ z ∈ K, greenNewton D p z = 0) ∧
      ∃ B r₀ : ℝ, 0 ≤ B ∧ 0 < r₀ ∧ ∀ z ∈ K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
        harmonicMeasure D p (Metric.closedBall z r) ≤ ENNReal.ofReal (B * r ^ s) := by
  let μ := harmonicMeasure D p
  letI : IsProbabilityMeasure μ := harmonicMeasure_isProbabilityMeasure (by omega) p hD hDb
  let S := E ∩ {z | greenNewton D p z = 0}
  have hS : MeasurableSet S :=
    hE.isClosed.measurableSet.inter (measurableSet_eq_fun (measurable_greenNewton D p) measurable_const)
  have hzero := ae_greenNewton_eq_zero_of_exterior_frostman hn hD hDb hDc hE hED hp ν hν hs hF
  have hSe : S =ᵐ[ν] E := by
    filter_upwards [hzero] with z hz
    change (z ∈ E ∧ greenNewton D p z = 0) ↔ z ∈ E
    exact and_iff_left hz
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨K,hKS,hK,hKb,hdata⟩ := exists_large_compact_repaired_power_bound μ ν hF
    (by linarith) hS (by simpa only [measure_congr hSe] using hb)
  exact ⟨K,fun _ h => (hKS h).1,hK,hKb,fun _ h => (hKS h).2,hdata⟩

end Codimension
