module
public import Codimension.FisherFixedSourceProof
public import Codimension.TorusEntropyDuality
import Mathlib.Tactic

@[expose] public section
open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Codimension

/-- The two limiting operations in Theorem 4.1 are separate. The additive
error may depend on α, with no uniform control near 41/40. -/
theorem spectral_limsup_transfer_from_eventual_bound (δ : ℝ)
    (Z : ℝ → ℝ≥0∞)
    (hZ : ∀ α ∈ Ioo (0:ℝ) alphaR, ∃ C : ℝ,
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        Z r ≤ ENNReal.ofReal (δ/α + C / Real.log (1/r))) :
    limsup Z (𝓝[>] 0) ≤ ENNReal.ofReal ((40/41:ℝ)*δ) := by
  have haR : 0 < alphaR := by norm_num [alphaR]
  have he (α : ℝ) (hα : α ∈ Ioo (0:ℝ) alphaR) :
      limsup Z (𝓝[>] 0) ≤ ENNReal.ofReal (δ/α) := by
    obtain ⟨C,hC⟩ := hZ α hα
    have ht : Tendsto (fun r : ℝ => C / Real.log (1/r)) (𝓝[>] 0) (𝓝 0) := by
      simpa [fisherSlabLength,div_eq_mul_inv] using
        (tendsto_const_nhds (x := C)).mul tendsto_inverse_fisherSlabLength
    have hh : Tendsto (fun r : ℝ => δ/α + C / Real.log (1/r)) (𝓝[>] 0) (𝓝 (δ/α)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := δ/α)).add ht
    exact (Filter.limsup_le_limsup hC).trans_eq (ENNReal.tendsto_ofReal hh).limsup_eq
  have hR : Tendsto (fun α : ℝ => ENNReal.ofReal (δ/α)) (𝓝[<] alphaR)
      (𝓝 (ENNReal.ofReal (δ/alphaR))) := ENNReal.tendsto_ofReal
        (((continuousAt_const.div continuousAt_id haR.ne').tendsto).mono_left nhdsWithin_le_nhds)
  have hle : ∀ᶠ α : ℝ in 𝓝[<] alphaR, limsup Z (𝓝[>] 0) ≤ ENNReal.ofReal (δ/α) := by
    filter_upwards [self_mem_nhdsWithin (s := Iio alphaR),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds haR)] with α hα' hα
    exact he α ⟨hα,hα'⟩
  have hh := le_of_tendsto_of_tendsto (tendsto_const_nhds (x := limsup Z (𝓝[>] 0))) hR hle
  convert hh using 2
  unfold alphaR
  ring

end Codimension
