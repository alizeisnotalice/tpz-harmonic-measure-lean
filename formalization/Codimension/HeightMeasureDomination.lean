module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Tactic

@[expose] public section

/-! Nonnegative continuous tests determine measure domination. -/

open MeasureTheory Set
open scoped ENNReal CompactlySupported

namespace Codimension

/-- Domination on nonnegative continuous compactly supported tests
implies Borel measure domination. The same tests imply that the measure
on the left is finite on compact sets. -/
theorem measure_le_of_nonneg_compactlySupported_lintegral {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X] [T2Space X]
    [TopologicalSpace.PseudoMetrizableSpace X] [SigmaCompactSpace X]
    {μ ν : Measure X} [ν.OuterRegular] [IsFiniteMeasureOnCompacts ν]
    (h : ∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) →
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν) :
    μ ≤ ν := by
  have hcompact (K : Set X) (hK : IsCompact K) : μ K ≤ ν K := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε hν => ?_
    obtain ⟨V, hKV, hV, hνV⟩ := exists_isOpen_le_add K ν (ne_of_gt (ENNReal.coe_lt_coe.mpr hε))
    obtain ⟨f, hfK, hfc, hfV, hf01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hV hKV
    let g : C_c(X, ℝ) := ⟨f, hasCompactSupport_def.mpr hfc⟩
    have h₀ (x : X) : 0 ≤ g x := (hf01 x).1
    have hleft (x : X) : K.indicator (1 : X → ℝ≥0∞) x ≤ ENNReal.ofReal (g x) := by
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (f x)
        rw [hfK hx, Pi.one_apply, ENNReal.ofReal_one]
      · rw [indicator_of_notMem hx]
        exact zero_le
    have hright (x : X) : ENNReal.ofReal (g x) ≤ V.indicator (1 : X → ℝ≥0∞) x := by
      by_cases hx : x ∈ V
      · rw [indicator_of_mem hx, Pi.one_apply, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hf01 x).2
      · rw [indicator_of_notMem hx]
        change ENNReal.ofReal (f x) ≤ 0
        rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (hfV hs)), ENNReal.ofReal_zero]
    calc
      μ K = ∫⁻ x, K.indicator (1 : X → ℝ≥0∞) x ∂μ :=
        (lintegral_indicator_one hK.measurableSet).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := lintegral_mono hleft
      _ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂ν := h g h₀
      _ ≤ ∫⁻ x, V.indicator (1 : X → ℝ≥0∞) x ∂ν := lintegral_mono hright
      _ = ν V := lintegral_indicator_one hV.measurableSet
      _ ≤ _ := hνV
  let : IsFiniteMeasureOnCompacts μ := ⟨fun K hK => (hcompact K hK).trans_lt hK.measure_lt_top⟩
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [hs.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun hKs => iSup_le fun hK => ?_
  exact (hcompact K hK).trans (measure_mono hKs)

end Codimension
