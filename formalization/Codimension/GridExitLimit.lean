module

public import Codimension.DiscreteDynkin
public import Harmonic.EuclideanWiener
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

public section

/-! Deterministic approximation facts for the upward-rounded grid exit clock. -/

namespace Codimension

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

@[expose] def ceilGrid (r h : ℝ) : ℝ := h * (Nat.ceil (r / h) : ℕ)

theorem ceilGrid_eq_mul_ceil (r h : ℝ) : ceilGrid r h = h * (Nat.ceil (r / h) : ℕ) := rfl

/-- Upward rounding to a positive grid has an error in `[0,h)`. -/
theorem ceilGrid_error {r h : ℝ} (hr : 0 ≤ r) (hh : 0 < h) :
    0 ≤ ceilGrid r h - r ∧ ceilGrid r h - r < h := by
  have hratio : 0 ≤ r / h := div_nonneg hr hh.le
  have hceil : r / h ≤ (Nat.ceil (r / h) : ℕ) := Nat.le_ceil _
  have hceil_lt : (Nat.ceil (r / h) : ℕ) < r / h + 1 :=
    Nat.ceil_lt_add_one hratio
  have hcancel : h * (r / h) = r := by field_simp
  unfold ceilGrid
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hceil hh.le]
  · nlinarith [mul_lt_mul_of_pos_left hceil_lt hh]

/-- The positive mesh `T/(n+1)` tends to zero. -/
theorem mesh_tendsto_zero {T : ℝ} :
    Filter.Tendsto (fun n : ℕ ↦ T / (n + 1 : ℝ)) Filter.atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T

/-- Before terminal clipping, the upward-rounded mesh time converges to its
finite nonnegative clock. -/
theorem ceilGrid_mesh_tendsto {r T : ℝ} (hr : 0 ≤ r) (hT : 0 < T) :
    Tendsto (fun n : ℕ ↦ ceilGrid r (T / (n + 1 : ℝ))) atTop (𝓝 r) := by
  have hmesh_pos (n : ℕ) : 0 < T / (n + 1 : ℝ) := by positivity
  have herror (n : ℕ) := ceilGrid_error hr (hmesh_pos n)
  have herror_tendsto : Tendsto
      (fun n : ℕ ↦ ceilGrid r (T / (n + 1 : ℝ)) - r) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (herror n).1) (fun n ↦ (herror n).2.le) mesh_tendsto_zero
  have hconst : Tendsto (fun _ : ℕ ↦ r) atTop (𝓝 r) := tendsto_const_nhds
  simpa only [add_sub_cancel, add_zero] using hconst.add herror_tendsto

theorem measurable_gridExitIndex (h : ℝ≥0) (horizon : ℕ) :
    Measurable (fun τ => gridExitIndex τ h horizon) := by
  unfold gridExitIndex
  apply Measurable.ite (measurableSet_singleton ∞) measurable_const
  exact (measurable_of_countable (fun k : ℕ => min k horizon)).comp
    ((ENNReal.measurable_toReal.div_const (h : ℝ)).nat_ceil)

/-- The clipped grid exit clocks converge to the clipped continuous clock. -/
theorem tendsto_gridExitTime_mesh {τ : ℝ≥0∞} (hτ : τ ≠ ∞) {T : ℝ≥0} (hT : 0 < T) :
    Tendsto (fun j : ℕ =>
      (gridExitIndex τ (T / (j + 1 : ℝ≥0)) (j + 1) : ℝ≥0) * (T / (j + 1 : ℝ≥0)))
      atTop (𝓝 (min τ.toNNReal T)) := by
  apply NNReal.tendsto_coe.mp
  have h := (ceilGrid_mesh_tendsto (r := τ.toReal) (T := (T : ℝ))
    ENNReal.toReal_nonneg (NNReal.coe_pos.mpr hT)).min
    (tendsto_const_nhds (x := (T : ℝ)) (f := (atTop : Filter ℕ)))
  refine h.congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [gridExitIndex, ite_eq_right hτ]
  push_cast
  rw [min_mul_of_nonneg _ _ (by positivity)]
  have hc : ((j : ℝ) + 1) * ((T : ℝ) / ((j : ℝ) + 1)) = T := by
    field_simp
  rw [hc, ceilGrid]
  congr 1
  ring

/-- Bounded continuous tests of the rounded stopped positions converge in
expectation to the corresponding test at the clipped continuous exit. -/
theorem tendsto_integral_gridExitTime_mesh {n : ℕ} (hn : 0 < n) (pole : Harmonic.Ambient n)
    {D : Set (Harmonic.Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {T : ℝ≥0} (hT : 0 < T) (f : Harmonic.Ambient n → ℝ) (hf : Continuous f)
    (M : ℝ) (hbound : ∀ x, ‖f x‖ ≤ M) :
    let μ := Harmonic.euclideanWiener n pole
    Tendsto (fun j : ℕ => ∫ path, f (path
      ((gridExitIndex (Harmonic.exitTime D path) (T / (j + 1 : ℝ≥0)) (j + 1) : ℝ≥0)
        * (T / (j + 1 : ℝ≥0)))) ∂μ)
      atTop (𝓝 (∫ path, f (path (min (Harmonic.exitTime D path).toNNReal T)) ∂μ)) := by
  dsimp only
  apply tendsto_integral_of_dominated_convergence (fun _ => M)
  · intro j
    let h : ℝ≥0 := T / (j + 1 : ℝ≥0)
    have ht : Measurable (fun path : Harmonic.Path (Harmonic.Ambient n) =>
        (gridExitIndex (Harmonic.exitTime D path) h (j + 1) : ℝ≥0) * h) :=
      (measurable_of_countable (fun k : ℕ => (k : ℝ≥0) * h)).comp
        ((measurable_gridExitIndex h (j + 1)).comp (Harmonic.measurable_exitTime hD))
    exact (hf.measurable.comp (continuous_eval.measurable.comp
      (measurable_id.prodMk ht))).aestronglyMeasurable
  · exact integrable_const _
  · exact fun j => ae_of_all _ fun path => hbound _
  · filter_upwards [Harmonic.euclideanWiener_ae_finiteExit hn pole hb] with path hpath
    exact (hf.comp path.continuous).continuousAt.tendsto.comp (tendsto_gridExitTime_mesh hpath hT)

/-- As the terminal time increases, the stopped tests converge to the test
of the first-exit location. -/
theorem tendsto_integral_clippedExit {n : ℕ} (hn : 0 < n) (pole : Harmonic.Ambient n)
    {D : Set (Harmonic.Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (f : Harmonic.Ambient n → ℝ) (hf : Measurable f)
    (M : ℝ) (hbound : ∀ x, ‖f x‖ ≤ M) :
    let μ := Harmonic.euclideanWiener n pole
    Tendsto
      (fun j : ℕ => ∫ path, f (path (min (Harmonic.exitTime D path).toNNReal (j : ℝ≥0))) ∂μ)
      atTop (𝓝 (∫ x, f x ∂Harmonic.harmonicMeasure D pole)) := by
  let μ := Harmonic.euclideanWiener n pole
  have hae := Harmonic.euclideanWiener_ae_finiteExit hn pole hb
  have hfull : μ.restrict {path | Harmonic.exitTime D path ≠ ∞} = μ :=
    Measure.restrict_eq_self_of_ae_mem hae
  have hExit :
      (∫ x, f x ∂Harmonic.harmonicMeasure D pole) =
        ∫ path, f (Harmonic.exitPoint D path) ∂μ := by
    rw [Harmonic.harmonicMeasure_eq_firstExitLaw, Harmonic.firstExitLaw, hfull,
      integral_map (Harmonic.measurable_exitPoint hD).aemeasurable hf.aestronglyMeasurable]
  dsimp only
  rw [hExit]
  apply tendsto_integral_of_dominated_convergence (fun _ => M)
  · intro j
    have ht : Measurable
        (fun path : Harmonic.Path (Harmonic.Ambient n) =>
          min (Harmonic.exitTime D path).toNNReal (j : ℝ≥0)) :=
      ((Harmonic.measurable_exitTime hD).ennreal_toNNReal.min measurable_const)
    exact (hf.comp (continuous_eval.measurable.comp (measurable_id.prodMk ht))).aestronglyMeasurable
  · exact integrable_const _
  · exact fun j => ae_of_all _ fun path => hbound _
  · apply ae_of_all
    intro path
    obtain ⟨j, hj⟩ := exists_nat_ge (Harmonic.exitTime D path).toNNReal
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop j] with k hk
    have hle : (Harmonic.exitTime D path).toNNReal ≤ (k : ℝ≥0) :=
      hj.trans (by exact_mod_cast hk)
    rw [min_eq_left hle, Harmonic.exitPoint]

end

end Codimension
