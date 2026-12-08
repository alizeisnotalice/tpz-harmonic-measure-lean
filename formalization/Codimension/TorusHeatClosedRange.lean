module
public import Codimension.TorusBrownianLaw
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory Filter
open scoped NNReal ENNReal

noncomputable local instance torusClosedRangeHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusClosedRangeHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance torusClosedRangeHaarInvariant : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

namespace Codimension

theorem continuous_mem_closed_of_ae {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] (ν : Measure X) [Measure.IsOpenPosMeasure ν]
    {f : X → Y} (hf : Continuous f) {A : Set Y} (hA : IsClosed A)
    (h : ∀ᵐ x ∂ν, f x ∈ A) (x : X) : f x ∈ A := by
  have he : f ⁻¹' A =ᵐ[ν] univ := h.mono (fun y hy => by simp [hy])
  have heq := ((hA.preimage hf).ae_eq_univ_iff_eq (μ := ν)).mp he
  show x ∈ f ⁻¹' A
  rw [heq]
  trivial

/-- The smooth Fourier representative agrees a.e. with the positive
Gaussian convolution. Closed pointwise bounds therefore pass to it. -/
theorem unitTorusBrownian_continuous_ae_eq {d : Type*} [Fintype d]
    {t : ℝ≥0} (ht : 0 < (t:ℝ)) (f : UnitAddTorus d → ℂ) (hf : Measurable f)
    (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) (hflp : MemLp f 2 volume) :
    (fun x => unitAddTorusHeatFourierRepresentative multiTorusFrequencySq
      ((t:ℝ)/2) (hflp.toLp f) x) =ᵐ[volume]
        (fun x => ∫ y, f (x-y) ∂unitTorusBrownianLaw d t) := by
  let g := fun x : UnitAddTorus d => ∫ y, f (x-y) ∂unitTorusBrownianLaw d t
  let R := unitAddTorusHeatFourierRepresentative multiTorusFrequencySq ((t:ℝ)/2) (hflp.toLp f)
  have hg := unitTorusBrownianAverage_complex_memLp t f hf B hB
  have h₁ := unitAddTorusBrownianHeat_geometric_toLp (t:ℝ) ht (hflp.toLp f)
  have h₂ := unitTorusBrownianAverage_complex_toLp t f hf B hB hflp
  have hR : ContinuousMap.toLp 2 volume ℂ R = hg.toLp g := h₁.trans h₂.symm
  have h : (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus d)) ℂ R) =ᵐ[volume] R :=
    ContinuousMap.coeFn_toLp volume R
  rw [hR] at h
  exact h.symm.trans hg.coeFn_toLp

theorem unitTorusBrownian_continuous_mem_closed {d : Type*} [Fintype d]
    {t : ℝ≥0} (ht : 0 < (t:ℝ)) (f : UnitAddTorus d → ℂ) (hf : Measurable f)
    (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) (hflp : MemLp f 2 volume)
    {A : Set ℂ} (hA : IsClosed A)
    (h : ∀ᵐ x ∂volume, (∫ y, f (x-y) ∂unitTorusBrownianLaw d t) ∈ A)
    (x : UnitAddTorus d) :
    unitAddTorusHeatFourierRepresentative multiTorusFrequencySq ((t:ℝ)/2) (hflp.toLp f) x ∈ A := by
  apply continuous_mem_closed_of_ae volume (ContinuousMap.continuous _) hA
  filter_upwards [unitTorusBrownian_continuous_ae_eq ht f hf B hB hflp,h] with y h₁ h₂
  simpa only [h₁] using h₂

theorem unitTorusBrownian_preserves_complex_mean {d : Type*} [Fintype d]
    (t : ℝ≥0) (f : UnitAddTorus d → ℂ) (hf : Measurable f)
    (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) :
    (∫ x, ∫ y, f (x-y) ∂unitTorusBrownianLaw d t) = ∫ x, f x := by
  have h := mFourierCoeff_unitTorusBrownianAverage_complex t f hf B hB (0 : d → ℤ)
  simpa [UnitAddTorus.mFourierCoeff,UnitAddTorus.mFourier_zero,torusHeatSymbol,
    multiTorusFrequencySq,unitCircleFrequencySq] using h

end Codimension
