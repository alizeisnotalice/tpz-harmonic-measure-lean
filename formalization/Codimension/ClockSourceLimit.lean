module
public import Codimension.FixedSource
import Mathlib.Tactic

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Codimension

theorem eventually_fixedSource_curvature_le {n : ℕ} {s C : ℝ}
    (h : FixedSourceBound n s C) (σ : Measure (Ambient n)) [IsFiniteMeasure σ]
    (hσ : IsCompact σ.support) (hF : IsFrostman s σ)
    {W : Set (Ambient n)} (hW : IsOpen W) (hWb : Bornology.IsBounded W)
    (E : ℝ → Set (Ambient n)) (e : ℝ → Ambient n → Ambient n)
    (hE : ∀ r ∈ Ioo (0:ℝ) 1, MeasurableSet (E r) ∧ E r ⊆ W ∧
      (∀ x ∈ E r, ∀ y ∈ σ.support, r ≤ dist x y) ∧
      Measurable (fun x : E r => e r x) ∧ ∀ x ∈ E r, ‖e r x‖ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, normalizedCurvature σ (E r) (e r) r <
      ENNReal.ofReal (σ.real univ * C+ε) := by
  have hL := h.2 σ hσ hF W hW hWb E e hE
  have hm : σ univ * ENNReal.ofReal C = ENNReal.ofReal (σ.real univ * C) := by
    rw [measureReal_def,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top σ _)]
  rw [hm] at hL
  apply eventually_lt_of_limsup_lt (hL.trans_lt ?_)
  exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos (mul_nonneg ENNReal.toReal_nonneg h.1) hε)).mpr (lt_add_of_pos_right _ hε)

/-- Small-power reparameterization that transports the fixed-source
limsup from its genuine separation parameter to the clock variable. -/
theorem tendsto_clock_separation_power {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Tendsto (fun t : ℝ => c*t^α) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
  · have ht : Tendsto (fun t : ℝ => t^α) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun t : ℝ => t^α) (𝓝[>] 0) (𝓝 ((0:ℝ)^α)) :=
        (Real.continuousAt_rpow_const 0 α (.inr hα.le)).continuousWithinAt
      simpa only [Real.zero_rpow hα.ne'] using h
    simpa using (tendsto_const_nhds (x := c)).mul ht
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht
    exact mul_pos hc (Real.rpow_pos_of_pos ht _)

theorem clock_separation_power_leftInverse {t c α : ℝ}
    (ht : 0 < t) (hc : 0 < c) (hα : 0 < α) :
    ((c*t^α)/c)^(1/α) = t := by
  rw [mul_div_cancel_left₀ _ hc.ne',← Real.rpow_mul ht.le]
  have h : α*(1/α)=1 := by field_simp
  rw [h,Real.rpow_one]

theorem clock_log_separation_power {t c α : ℝ} (ht : 0 < t) (hc : 0 < c) :
    Real.log (1/(c*t^α)) = α*Real.log (1/t)-Real.log c := by
  simp only [one_div,Real.log_inv,Real.log_mul hc.ne' (Real.rpow_pos_of_pos ht α).ne',
    Real.log_rpow ht]
  ring

end Codimension
