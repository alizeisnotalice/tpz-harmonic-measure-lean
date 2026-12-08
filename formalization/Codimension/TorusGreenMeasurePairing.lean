module
public import Codimension.TorusShortHeatDensity
import Mathlib.Tactic

@[expose] public section
open MeasureTheory ContinuousLinearMap
open scoped ENNReal ComplexConjugate

noncomputable local instance torusGreenMeasurePairingHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusGreenMeasurePairingHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

noncomputable def torusLateGreenCoeff {d : Type*} [Fintype d] (k : d → ℤ) : ℂ :=
  (Real.exp (-(1/2:ℝ)*multiTorusFrequencySq k)/multiTorusFrequencySq k : ℝ)

noncomputable def torusLateGreenRep {d : Type*} [Fintype d] : C(UnitAddTorus d,ℂ) :=
  ∑' k, torusLateGreenCoeff k • UnitAddTorus.mFourier k

theorem summable_torusLateGreenRep_terms {d : Type*} [Fintype d] :
    Summable (fun k : d → ℤ => torusLateGreenCoeff k • UnitAddTorus.mFourier k) := by
  refine Summable.of_norm_bounded (summable_multiTorusGaussian (d := d) (1/2) (by norm_num)) ?_
  intro k
  simpa only [norm_smul,UnitAddTorus.mFourier_norm,mul_one,torusLateGreenCoeff,multiTorusFrequencySq] using
    norm_torusLateGreenCoeff_le k

theorem torusLateGreenRep_eq_lift {d : Type*} [Fintype d] (x : EuclideanSpace ℝ d) :
    torusLateGreenRep (fun i => (x i : UnitAddCircle)) = torusLateGreenLift x := by
  have hh := (ContinuousMap.evalCLM ℂ (fun i => (x i : UnitAddCircle))).map_tsum
    (summable_torusLateGreenRep_terms (d := d))
  change torusLateGreenRep (fun i => (x i : UnitAddCircle)) = _ at hh
  rw [hh]
  unfold torusLateGreenLift
  apply tsum_congr
  intro k
  change torusLateGreenCoeff k * UnitAddTorus.mFourier k (fun i => (x i : UnitAddCircle)) =
    torusLateGreenCoeff k * multiTorusMode k x
  rw [multiTorusMode_eq_mFourier]

theorem mFourierCoeff_torusLateGreenRep {d : Type*} [Fintype d] (k : d → ℤ) :
    UnitAddTorus.mFourierCoeff (torusLateGreenRep (d := d)) k = torusLateGreenCoeff k := by
  classical
  let E := (lp.evalCLM ℂ (fun _ : d → ℤ => ℂ) 2 k).comp
    UnitAddTorus.mFourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap
  let L := E.comp (ContinuousMap.toLp 2 volume ℂ)
  have hcoeff : UnitAddTorus.mFourierCoeff (ContinuousMap.toLp 2 volume ℂ
      (torusLateGreenRep (d := d))) k = UnitAddTorus.mFourierCoeff (torusLateGreenRep (d := d)) k := by
    unfold UnitAddTorus.mFourierCoeff
    have hAE : (ContinuousMap.toLp 2 volume ℂ (torusLateGreenRep (d := d))) =ᵐ[volume]
        torusLateGreenRep (d := d) := ContinuousMap.coeFn_toLp volume _
    exact integral_congr_ae (hAE.mono fun x hx => congrArg (fun z : ℂ =>
      UnitAddTorus.mFourier (-k) x • z) hx)
  rw [← hcoeff,← UnitAddTorus.mFourierBasis_repr]
  change L (∑' z, torusLateGreenCoeff z • UnitAddTorus.mFourier z) = _
  rw [L.map_tsum summable_torusLateGreenRep_terms]
  have hk (z : d → ℤ) : L (UnitAddTorus.mFourier z) = if z = k then 1 else 0 := by
    change UnitAddTorus.mFourierBasis.repr (UnitAddTorus.mFourierLp 2 z) k = _
    rw [← UnitAddTorus.coe_mFourierBasis,UnitAddTorus.mFourierBasis.repr_self,lp.single_apply]
    by_cases h : z = k
    · subst z; simp
    · simp [h,Ne.symm h]
  simp only [map_smul,hk,smul_eq_mul,mul_ite,mul_one,mul_zero,tsum_ite_eq]

/-- Integration against the mean-zero periodic Green kernel, split into
the genuinely wrapped short-time measure and the smooth late-time term. -/
noncomputable def torusGreenPairing {d : Type*} [Fintype d] (f : UnitAddTorus d → ℂ) : ℂ :=
  (1/2:ℂ)*(∫ x, f x ∂unitTorusShortHeatLaw d) -
    (1/2:ℂ)*(∫ x, f x) + ∫ x, f x * torusLateGreenRep x

theorem torusGreenPairing_mode {d : Type*} [Fintype d] (k : d → ℤ) :
    torusGreenPairing (UnitAddTorus.mFourier (-k)) = (multiTorusFrequencySq k : ℂ)⁻¹ := by
  classical
  have hqn : multiTorusFrequencySq (-k) = multiTorusFrequencySq k := by
    simp [multiTorusFrequencySq,unitCircleFrequencySq,Pi.neg_apply,mul_neg,neg_sq]
  have hl : (∫ x, UnitAddTorus.mFourier (-k) x * torusLateGreenRep x) =
      torusLateGreenCoeff k := by
    simpa only [UnitAddTorus.mFourierCoeff,smul_eq_mul] using mFourierCoeff_torusLateGreenRep k
  unfold torusGreenPairing
  rw [hl,unitTorusShortHeatLaw_fourier_exact,hqn]
  by_cases hk : k = 0
  · subst k
    simp [torusLateGreenCoeff,multiTorusFrequencySq,unitCircleFrequencySq,
      UnitAddTorus.mFourier_zero]
  · have hkn : -k ≠ 0 := neg_ne_zero.mpr hk
    rw [if_neg hkn]
    have hmean : (∫ x, UnitAddTorus.mFourier (-k) x) = 0 := by
      have h := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := d))) k 0
      simpa only [ContinuousMap.inner_toLp,← UnitAddTorus.mFourier_neg,
        ← UnitAddTorus.mFourier_add,zero_add,if_neg hk] using h
    rw [hmean,mul_zero,sub_zero,torusLateGreenCoeff,← Complex.ofReal_add]
    have he : (1 - Real.exp (-multiTorusFrequencySq k/2))/multiTorusFrequencySq k +
        Real.exp (-(1/2:ℝ)*multiTorusFrequencySq k)/multiTorusFrequencySq k =
        (multiTorusFrequencySq k)⁻¹ := by
      rw [show -(1/2:ℝ)*multiTorusFrequencySq k = -multiTorusFrequencySq k/2 by ring,
        ← add_div,sub_add_cancel,one_div]
    rw [he,Complex.ofReal_inv]

end Codimension
