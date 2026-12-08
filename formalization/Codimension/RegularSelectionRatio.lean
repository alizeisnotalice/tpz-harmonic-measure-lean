module

public import Codimension.FrostmanSelection
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Covering.Differentiation

@[expose] public section

/-! The Besicovitch comparison of repaired and retained measures in
TPZ v1.0 §2.2. The reference measure may be a restriction. No absolute
continuity of the repaired measure is required. -/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Codimension

theorem ae_eventually_closedBall_measure_le_mul_of_finite
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [HasBesicovitchCovering X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∀ᵐ x ∂ν, ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, μ (closedBall x r) ≤ C * ν (closedBall x r) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ ν, Measure.rnDeriv_lt_top μ ν,
    (Besicovitch.vitaliFamily ν).ae_eventually_measure_pos] with x hratio hfinite hpos
  obtain ⟨C, hlt, hC⟩ := exists_between hfinite
  refine ⟨C, hC, ?_⟩
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0,
      μ (closedBall x r) / ν (closedBall x r) < C :=
    hratio.eventually (Iio_mem_nhds hlt)
  have hpositive : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < ν (closedBall x r) :=
    (Besicovitch.tendsto_filterAt ν x).eventually hpos
  filter_upwards [hsmall, hpositive] with r hr hp
  exact (ENNReal.div_le_iff hp.ne' (measure_lt_top ν _).ne).1 hr.le

/-- At almost every point of a Frostman reference measure, the repaired
measure satisfies an eventual centered power estimate of the same exponent. -/
theorem ae_eventually_repaired_closedBall_power_bound {n : ℕ} {s : ℝ}
    (μ ν : Measure (Ambient n)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hν : IsFrostman s ν) :
    ∀ᵐ x ∂ν, ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, μ (closedBall x r) ≤ ENNReal.ofReal (B * r ^ s) := by
  obtain ⟨K, hK, hpow⟩ := hν
  filter_upwards [ae_eventually_closedBall_measure_le_mul_of_finite μ ν] with x hx
  obtain ⟨C, hC, hclose⟩ := hx
  refine ⟨C.toReal * (K * (2 : ℝ) ^ s), by positivity, ?_⟩
  have hscale : Ioc (0 : ℝ) (1 / 2) ∈ 𝓝[>] 0 :=
    Ioc_mem_nhdsGT (by norm_num)
  filter_upwards [hclose, hscale] with r hr hs
  have hr₀ : 0 < r := hs.1
  have hball : closedBall x r ⊆ ball x (2 * r) :=
    closedBall_subset_ball (by linarith)
  calc
    μ (closedBall x r) ≤ C * ν (closedBall x r) := hr
    _ ≤ C * ENNReal.ofReal (K * (2 * r) ^ s) := by
      have hbound := (measure_mono hball).trans
        (hpow x (2 * r) (by positivity) (by linarith [hs.2]))
      gcongr
    _ = ENNReal.ofReal (C.toReal * (K * (2 : ℝ) ^ s) * r ^ s) := by
      rw [← ENNReal.ofReal_toReal hC.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr₀.le]
      simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      ring_nf

/-- Uniformize the local comparison on a compact subset of any Borel set of
good centers, losing arbitrarily little reference mass. This does not claim
that the regular boundary points already have full reference mass. -/
theorem exists_large_compact_repaired_power_bound {n : ℕ} {s : ℝ}
    (μ ν : Measure (Ambient n)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hν : IsFrostman s ν) (hs : 0 ≤ s) {E : Set (Ambient n)}
    (hE : MeasurableSet E) {b : ℝ≥0∞} (hb : b < ν E) :
    ∃ K : Set (Ambient n), K ⊆ E ∧ IsCompact K ∧ b < ν K ∧
      ∃ B r₀ : ℝ, 0 ≤ B ∧ 0 < r₀ ∧ ∀ x ∈ K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
        μ (closedBall x r) ≤ ENNReal.ofReal (B * r ^ s) := by
  let R (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)
  let S (N : ℕ) : Set (Ambient n) :=
    E ∩ ⋂ k : {k : ℕ // N ≤ k}, {x | μ (closedBall x (R k)) ≤
      ENNReal.ofReal ((N : ℝ) * (R k) ^ s)}
  have hmono : Monotone S := by
    intro N M hNM x hx
    refine ⟨hx.1, mem_iInter.mpr ?_⟩
    intro k
    have h := mem_iInter.mp hx.2 (⟨k.1, hNM.trans k.2⟩ : {k : ℕ // N ≤ k})
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hNM) (by positivity [R])
  have hR : Tendsto R atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [R, one_div, Function.comp_def] using
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
    · exact Eventually.of_forall (fun k => by change 0 < R k; positivity [R])
  have heq : (⋃ N, S N) =ᵐ[ν] E := by
    filter_upwards [ae_eventually_repaired_closedBall_power_bound μ ν hν] with x hx
    constructor
    · intro h
      obtain ⟨N, hN⟩ := mem_iUnion.mp h
      exact hN.1
    · intro hxe
      obtain ⟨B, _, hB⟩ := hx
      obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hR.eventually hB)
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt B
      let N := max k₀ N₀
      refine mem_iUnion.mpr ⟨N, hxe, mem_iInter.mpr ?_⟩
      intro k
      have h := hk₀ k.1 ((le_max_left _ _).trans k.2)
      have hB' : B ≤ (N : ℝ) := hN₀.le.trans (by exact_mod_cast le_max_right k₀ N₀)
      exact h.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hB' (by positivity [R])))
  have hSsup : b < ⨆ N, ν (S N) := by
    rw [← hmono.measure_iUnion, measure_congr heq]
    exact hb
  obtain ⟨N, hN⟩ := lt_iSup_iff.mp hSsup
  have hSN : MeasurableSet (S N) := hE.inter <| MeasurableSet.iInter fun k =>
    measurableSet_le (measurable_measure_closedBall_center (μ := μ) (R k)) measurable_const
  obtain ⟨K, hKS, hK, hKb⟩ := hSN.exists_lt_isCompact_of_ne_top (measure_ne_top ν _) hN
  let r₀ := min (1 / 2 : ℝ) (R N)
  have hRpos : 0 < r₀ := lt_min (by norm_num) (by positivity [R])
  refine ⟨K, fun x hx => (hKS hx).1, hK, hKb,
    (N : ℝ) * (2 : ℝ) ^ s, r₀, by positivity, hRpos, ?_⟩
  intro x hx r hr hrle
  obtain ⟨m, hm, hrm, hmr⟩ := exists_nat_reciprocal_bracket_ge N hr
    (hrle.trans (min_le_left _ _)) (hrle.trans (min_le_right _ _))
  have hmone : 1 ≤ m := by omega
  let k : {k : ℕ // N ≤ k} := ⟨m - 1, Nat.le_sub_of_add_le hm⟩
  have hmesh := mem_iInter.mp (hKS hx).2 k
  have hRk : R k = 1 / (m : ℝ) := by simp [R, k, Nat.cast_sub hmone]
  change μ (closedBall x (R k)) ≤ ENNReal.ofReal ((N : ℝ) * (R k) ^ s) at hmesh
  rw [hRk] at hmesh
  calc
    _ ≤ μ (closedBall x (1 / (m : ℝ))) := measure_mono (closedBall_subset_closedBall hrm)
    _ ≤ _ := hmesh
    _ ≤ ENNReal.ofReal ((N : ℝ) * (2 : ℝ) ^ s * r ^ s) := by
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hmr hs) (by positivity)

end Codimension
