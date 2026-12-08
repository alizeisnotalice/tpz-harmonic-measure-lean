module
public import Codimension.FisherAverages
public import Codimension.CenteredFisherSlab
import Mathlib.Tactic

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology

namespace Codimension

/-- The two averaged estimates can be used with a single nonnegative
error depending only on the source and the slab length. -/
theorem compactProbability_fisher_slab_uniform_errors {n : ℕ}
    (μ : Measure (Ambient n)) [IsProbabilityMeasure μ]
    {s R : ℝ} (hs : 0 ≤ s) (hFrost : IsFrostman s μ) (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0:Ambient n) R)ᶜ = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℝ}, 0 < a → a < 1 →
      fisherSlabAverage μ a ≤ (n:ℝ)-s + C/fisherSlabLength a ∧
      hessianEnergySlabAverage μ a ≤ fisherSlabAverage μ a+C/fisherSlabLength a := by
  obtain ⟨B,hB,hd⟩ := compactFrostman_uniform_fisherSlabAverage_bound μ hs hFrost hR hsupp
  refine ⟨max B (n:ℝ),hB.trans (le_max_left _ _),?_⟩
  intro a ha ha1
  have hp : 0 < fisherSlabLength a := Real.log_pos (one_lt_one_div ha ha1)
  exact ⟨(hd ha ha1).trans (add_le_add_right
    (div_le_div_of_nonneg_right (le_max_left _ _) hp.le) _),
    (compactProbability_hessianEnergySlabAverage_le_fisherSlabAverage_add_dimension_div_length
      μ ha ha1 hR hsupp).trans (add_le_add_right
        (div_le_div_of_nonneg_right (le_max_right _ _) hp.le) _)⟩

theorem tendsto_inverse_fisherSlabLength : Tendsto
    (fun a : ℝ => (fisherSlabLength a)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto fisherSlabLength (𝓝[>] 0) atTop := by
    change Tendsto (fun a : ℝ => Real.log (1/a)) (𝓝[>] 0) atTop
    simpa only [fisherSlabLength,one_div,Function.comp_def] using
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  exact tendsto_inv_atTop_zero.comp ht

theorem tendsto_fisher_slab_upper_expression (n : ℕ) (δ C : ℝ) :
    Tendsto (fun a : ℝ => fisherCoefficient n (δ+C/fisherSlabLength a) +
      Real.sqrt (C/fisherSlabLength a)) (𝓝[>] 0) (𝓝 (fisherCoefficient n δ)) := by
  have hη : Tendsto (fun a : ℝ => C/fisherSlabLength a) (𝓝[>] 0) (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_const_nhds (x := C)).mul
      tendsto_inverse_fisherSlabLength
  have hcont : Continuous (fisherCoefficient n) := by
    unfold fisherCoefficient
    fun_prop
  have hδ : Tendsto (fun a : ℝ => δ + C/fisherSlabLength a) (𝓝[>] 0) (𝓝 δ) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := δ)).add hη
  have h₁ := (hcont.continuousAt (x := δ)).tendsto.comp hδ
  have h₂ := (Real.continuous_sqrt.continuousAt (x := (0:ℝ))).tendsto.comp hη
  simpa only [Function.comp_apply,Real.sqrt_zero,add_zero] using h₁.add h₂

end Codimension
