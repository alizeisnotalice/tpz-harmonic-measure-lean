module
public import Codimension.TorusGreenDensity
import Mathlib.Tactic

@[expose] public section
open MeasureTheory
open scoped ENNReal

noncomputable local instance torusGreenConvolutionHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusGreenConvolutionHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance torusGreenConvolutionHaarInvariant : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

namespace Codimension

noncomputable def torusGreenConvolution {d : Type*} [Fintype d]
    (f : UnitAddTorus d → ℂ) (x : UnitAddTorus d) : ℂ :=
  ∫ y, torusGreenDensityOnCube y * f (x-unitTorusQuotient d y) ∂unitCubeMeasure d

theorem mFourierCoeff_torusGreenConvolution {d : Type*} [Fintype d]
    (f : UnitAddTorus d → ℂ) (hf : Measurable f) (B : ℝ) (hb : ∀ x, ‖f x‖ ≤ B) (k : d → ℤ) :
    UnitAddTorus.mFourierCoeff (torusGreenConvolution f) k =
      ((multiTorusFrequencySq k : ℂ)⁻¹)*UnitAddTorus.mFourierCoeff f k := by
  let ν := unitCubeMeasure d
  let W := UnitAddTorus.mFourier (-k)
  let q := unitTorusQuotient d
  let K := torusGreenDensityOnCube (d := d)
  let J (p : UnitAddTorus d × (d → ℝ)) := W p.1*(K p.2*f (p.1-q p.2))
  have hK : Integrable K ν := torusGreenDensityOnCube_integrable
  have hKm : AEStronglyMeasurable (fun p : UnitAddTorus d × (d → ℝ) => K p.2)
      (volume.prod ν) := (hK.comp_snd (volume : Measure (UnitAddTorus d))).aestronglyMeasurable
  have hfm : Measurable (fun p : UnitAddTorus d × (d → ℝ) => f (p.1-q p.2)) :=
    hf.comp (measurable_fst.sub ((measurable_unitTorusQuotient d).comp measurable_snd))
  have hJm : AEStronglyMeasurable J (volume.prod ν) :=
    (W.continuous.measurable.comp measurable_fst).aestronglyMeasurable.mul
      (hKm.mul hfm.aestronglyMeasurable)
  have hJ : Integrable J (volume.prod ν) := by
    have hdom : Integrable (fun p : UnitAddTorus d × (d → ℝ) => ‖K p.2‖*B)
        (volume.prod ν) := (hK.norm.mul_const B).comp_snd (volume : Measure (UnitAddTorus d))
    refine hdom.mono' hJm (ae_of_all _ fun p => ?_)
    have hw : ‖W p.1‖ ≤ 1 := (W.norm_coe_le_norm p.1).trans_eq UnitAddTorus.mFourier_norm
    change ‖W p.1*(K p.2*f (p.1-q p.2))‖ ≤ ‖K p.2‖*B
    rw [norm_mul,norm_mul]
    exact (mul_le_of_le_one_left (by positivity) hw).trans (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))
  change (∫ x, W x * (∫ y, K y*f (x-q y) ∂ν)) = _
  simp_rw [← integral_const_mul]
  change (∫ x, ∫ y, J (x,y) ∂ν) = _
  rw [integral_integral_swap hJ]
  have hpair (y : d → ℝ) :
      (∫ x, J (x,y)) = K y*W (q y)*UnitAddTorus.mFourierCoeff f k := by
    rw [← integral_add_right_eq_self (fun x => J (x,y)) (q y)]
    simp only [J,add_sub_cancel_right,W,unitTorus_mFourier_eval_add]
    simp_rw [show ∀ x, UnitAddTorus.mFourier (-k) x * UnitAddTorus.mFourier (-k) (q y) * (K y * f x) =
      (K y * UnitAddTorus.mFourier (-k) (q y))*(UnitAddTorus.mFourier (-k) x*f x) by intro x; ring]
    rw [integral_const_mul]
    rfl
  simp_rw [hpair]
  rw [integral_mul_const]
  have hKP : (∫ y, K y*W (q y) ∂ν) = (multiTorusFrequencySq k : ℂ)⁻¹ :=
    (torusGreenPairing_eq_integral_cube W W.continuous.measurable 1
      (fun x => (W.norm_coe_le_norm x).trans_eq UnitAddTorus.mFourier_norm)).symm.trans
      (torusGreenPairing_mode k)
  rw [hKP]

end Codimension
