module
public import Codimension.TorusActualDeBruijn
public import Codimension.SpectralPotentialBounds
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable local instance torusEntropyMassHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusEntropyMassHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

theorem unitTorusHeatLift_real_mass {d : Type*} [Fintype d] {t : ℝ} (ht : 0 < t)
    (f : UnitAddTorus d → ℝ) (hf : Measurable f) (B : ℝ) (hb : ∀ x, ‖f x‖ ≤ B) :
    (∫ x, (unitTorusHeatLift t ((memLp_bounded_real_to_complex f hf B hb).toLp
      (fun y => (f y : ℂ))) (WithLp.toLp 2 x)).re ∂unitCubeMeasure d) =
      ∫ y, f y := by
  let ν := unitCubeMeasure d
  let g := (memLp_bounded_real_to_complex f hf B hb).toLp (fun y => (f y : ℂ))
  let R := unitAddTorusHeatFourierRepresentative multiTorusFrequencySq (t/2) g
  let p := unitTorusQuotient d
  have hp := measurePreserving_unitTorusQuotient d
  let φ : UnitAddTorus d → ℝ := fun x => (R x).re
  have hφ : Continuous φ := Complex.continuous_re.comp R.continuous
  have hR := unitTorusBrownian_continuous_ae_eq (t := t.toNNReal)
    (by simpa [Real.coe_toNNReal _ ht.le] using ht) (fun y => (f y : ℂ))
    (Complex.continuous_ofReal.measurable.comp hf) B
    (fun y => by simpa only [Complex.norm_real] using hb y)
    (memLp_bounded_real_to_complex f hf B hb)
  simp only [Real.coe_toNNReal t ht.le] at hR
  have hMean := unitTorusBrownian_preserves_complex_mean t.toNNReal (fun y => (f y : ℂ))
    (Complex.continuous_ofReal.measurable.comp hf) B
    (fun y => by simpa only [Complex.norm_real] using hb y)
  have hT : (∫ y, R y) = ∫ y, (f y : ℂ) := (integral_congr_ae hR).trans hMean
  have hI : Integrable (fun y => R y) := R.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ x, φ (p x) ∂ν) = _
  calc
    _ = ∫ x, φ x ∂Measure.map p ν :=
      (integral_map_of_stronglyMeasurable hp.measurable hφ.stronglyMeasurable).symm
    _ = ∫ x, φ x := congrArg (fun μ => ∫ x, φ x ∂μ) hp.map_eq
    _ = _ := by
      have he := Complex.reCLM.integral_comp_comm hI
      change (∫ x, φ x) = (∫ x, R x).re at he
      rw [he,hT,integral_complex_ofReal,Complex.ofReal_re]

instance unitCubeMeasure_isProbability (d : Type*) [Fintype d] :
    IsProbabilityMeasure (unitCubeMeasure d) := by
  constructor
  have h := Measure.map_apply (measurable_unitTorusQuotient d)
    (μ := unitCubeMeasure d) MeasurableSet.univ
  rw [(measurePreserving_unitTorusQuotient d).map_eq, measure_univ, preimage_univ] at h
  exact h.symm

theorem integral_entropy_nonneg_of_mass_one {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (f : X → ℝ)
    (hf : ∀ x, 0 < f x) (hI : Integrable f ν)
    (hE : Integrable (fun x => f x * Real.log (f x)) ν) (hm : (∫ x, f x ∂ν) = 1) :
    0 ≤ ∫ x, f x * Real.log (f x) ∂ν := by
  have h (x : X) : f x - 1 ≤ f x * Real.log (f x) := by
    have hl := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (hf x)) (hf x).le
    rw [mul_sub,mul_one,mul_inv_cancel₀ (hf x).ne'] at hl
    exact hl
  have hI' := integral_mono (hI.sub (integrable_const 1)) hE h
  change (∫ x, f x - 1 ∂ν) ≤ _ at hI'
  rw [integral_sub hI (integrable_const 1),hm,integral_const] at hI'
  simpa [Measure.real] using hI' 

theorem integral_weighted_bounds_of_mass_one {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (f ψ : X → ℝ) {lo hi : ℝ} (hf : ∀ x, 0 ≤ f x)
    (hψ : ∀ x, ψ x ∈ Icc lo hi) (hI : Integrable f ν)
    (hE : Integrable (fun x => f x*ψ x) ν) (hm : (∫ x, f x ∂ν) = 1) :
    (∫ x, f x*ψ x ∂ν) ∈ Icc lo hi := by
  have h₁ := integral_mono (hI.mul_const lo) hE (fun x => mul_le_mul_of_nonneg_left (hψ x).1 (hf x))
  have h₂ := integral_mono hE (hI.mul_const hi) (fun x => mul_le_mul_of_nonneg_left (hψ x).2 (hf x))
  rw [integral_mul_const,hm,one_mul] at h₁ h₂
  exact ⟨h₁,h₂⟩

end Codimension
