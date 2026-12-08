module
public import Codimension.TorusHeatSpatialDerivative
public import Codimension.SpectralRieszOperator
import Mathlib.Tactic

@[expose] public section
open MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ENNReal

noncomputable local instance torusHeatGradientFourierHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusHeatGradientFourierHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

theorem fderiv_torusHeatLiftTerm_basis {d : Type*} [Fintype d] (t : ℝ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (k : d → ℤ)
    (x : EuclideanSpace ℝ d) (i : d) :
    fderiv ℝ (torusHeatLiftTerm t f k) x (EuclideanSpace.basisFun d ℝ i) =
      (Complex.I * (torusRealFrequency k i : ℂ)) * torusHeatLiftTerm t f k x := by
  let C := torusHeatSymbol multiTorusFrequencySq (t/2) k * UnitAddTorus.mFourierBasis.repr f k
  have hd := ((multiPhaseCLM k).hasFDerivAt (x := x)).cexp
  have hder : HasFDerivAt (torusHeatLiftTerm t f k)
      (C • ((Complex.exp (multiPhaseCLM k x)) • multiPhaseCLM k)) x := by
    exact hd.const_smul C
  rw [hder.fderiv]
  rw [smul_apply,smul_apply,multiPhaseCLM_apply_basis]
  change C * (Complex.exp (multiPhaseCLM k x) * (2 * Real.pi * Complex.I * (k i : ℂ))) =
    (Complex.I * (torusRealFrequency k i : ℂ)) * (C * Complex.exp (multiPhaseCLM k x))
  simp only [torusRealFrequency,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_intCast]
  ring

/-- Character coefficient of the i-th spatial derivative at positive time. -/
noncomputable def torusHeatGradientCoeff {d : Type*} [Fintype d] (t : ℝ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (i : d) (k : d → ℤ) : ℂ :=
  (Complex.I * (torusRealFrequency k i : ℂ)) *
    (torusHeatSymbol multiTorusFrequencySq (t/2) k * UnitAddTorus.mFourierBasis.repr f k)

theorem summable_torusHeatGradientCoeff {d : Type*} [Fintype d] {t : ℝ} (ht : 0 < t)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (i : d) :
    Summable (torusHeatGradientCoeff t f i) := by
  apply Summable.of_norm_bounded (summable_torusHeatLiftMajorant ht f)
  intro k
  have h := norm_iteratedFDeriv_torusHeatLiftTerm_le t f k 0 1 (by norm_num)
  calc
    _ = ‖fderiv ℝ (torusHeatLiftTerm t f k) 0 (EuclideanSpace.basisFun d ℝ i)‖ := by
      rw [fderiv_torusHeatLiftTerm_basis]
      simp [torusHeatGradientCoeff,torusHeatLiftTerm,multiTorusMode]
    _ ≤ ‖iteratedFDeriv ℝ 1 (torusHeatLiftTerm t f k) 0‖ := by
      simpa only [iteratedFDeriv_one_apply,Fin.prod_univ_one,OrthonormalBasis.norm_eq_one,
        mul_one] using (iteratedFDeriv ℝ 1 (torusHeatLiftTerm t f k) 0).le_opNorm
          (fun _ => EuclideanSpace.basisFun d ℝ i)
    _ ≤ _ := h

noncomputable def torusHeatGradientRep {d : Type*} [Fintype d] (t : ℝ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (i : d) : C(UnitAddTorus d,ℂ) :=
  ∑' k, torusHeatGradientCoeff t f i k • UnitAddTorus.mFourier k

theorem torusHeatGradientRep_lift {d : Type*} [Fintype d] {t : ℝ} (ht : 0 < t)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (i : d) (x : EuclideanSpace ℝ d) :
    torusHeatGradientRep t f i (fun j => (x j : UnitAddCircle)) =
      fderiv ℝ (unitTorusHeatLift t f) x (EuclideanSpace.basisFun d ℝ i) := by
  let b := EuclideanSpace.basisFun d ℝ i
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => EuclideanSpace ℝ d) ℂ (fun _ => b)
  have hL (v : EuclideanSpace ℝ d → ℂ) : fderiv ℝ v x b = L (iteratedFDeriv ℝ 1 v x) := by
    simp [L,iteratedFDeriv_one_apply]
  have hSum : Summable (fun k => iteratedFDeriv ℝ 1 (torusHeatLiftTerm t f k) x) :=
    Summable.of_norm_bounded (summable_torusHeatLiftMajorant ht f)
      (fun k => norm_iteratedFDeriv_torusHeatLiftTerm_le t f k x 1 (by norm_num))
  change _ = fderiv ℝ (unitTorusHeatLift t f) x b
  rw [hL,unitTorusHeatLift_eq_tsum ht,
    iteratedFDeriv_tsum_apply (N := (2:ℕ∞)) (v := fun _ => torusHeatLiftMajorant t f)
      (fun k => contDiff_torusHeatLiftTerm t f k)
      (fun _ _ => summable_torusHeatLiftMajorant ht f)
      (fun m k y hm => norm_iteratedFDeriv_torusHeatLiftTerm_le t f k y m (by exact_mod_cast hm))
      (by norm_num) x,L.map_tsum hSum]
  have hrep : Summable (fun k => torusHeatGradientCoeff t f i k • UnitAddTorus.mFourier k) := by
    apply Summable.of_norm
    simpa only [norm_smul,UnitAddTorus.mFourier_norm,mul_one] using
      (summable_torusHeatGradientCoeff ht f i).norm
  unfold torusHeatGradientRep
  have heval := (ContinuousMap.evalCLM ℂ (fun j => (x j : UnitAddCircle))).map_tsum hrep
  change ((∑' k, torusHeatGradientCoeff t f i k • UnitAddTorus.mFourier k)
    (fun j => (x j : UnitAddCircle))) = _ at heval
  rw [heval]
  apply tsum_congr
  intro k
  rw [← hL, fderiv_torusHeatLiftTerm_basis]
  change torusHeatGradientCoeff t f i k * UnitAddTorus.mFourier k (fun j => (x j : UnitAddCircle)) =
    (Complex.I * (torusRealFrequency k i : ℂ)) *
    ((torusHeatSymbol multiTorusFrequencySq (t/2) k * UnitAddTorus.mFourierBasis.repr f k) *
      multiTorusMode k x)
  rw [multiTorusMode_eq_mFourier,torusHeatGradientCoeff,mul_assoc]

theorem mFourierCoeff_torusHeatGradientRep {d : Type*} [Fintype d] {t : ℝ} (ht : 0 < t)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (i : d) (k : d → ℤ) :
    UnitAddTorus.mFourierCoeff (ContinuousMap.toLp 2 volume ℂ (torusHeatGradientRep t f i)) k =
      torusHeatGradientCoeff t f i k := by
  classical
  let E := (lp.evalCLM ℂ (fun _ : d → ℤ => ℂ) 2 k).comp
    UnitAddTorus.mFourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap
  let L := E.comp (ContinuousMap.toLp 2 volume ℂ)
  have hrep : Summable (fun z => torusHeatGradientCoeff t f i z • UnitAddTorus.mFourier z) := by
    apply Summable.of_norm
    simpa only [norm_smul,UnitAddTorus.mFourier_norm,mul_one] using
      (summable_torusHeatGradientCoeff ht f i).norm
  rw [← UnitAddTorus.mFourierBasis_repr]
  change L (∑' z, torusHeatGradientCoeff t f i z • UnitAddTorus.mFourier z) = _
  rw [L.map_tsum hrep]
  have hk (z : d → ℤ) : L (UnitAddTorus.mFourier z) = if z = k then 1 else 0 := by
    change UnitAddTorus.mFourierBasis.repr (UnitAddTorus.mFourierLp 2 z) k = _
    rw [← UnitAddTorus.coe_mFourierBasis,UnitAddTorus.mFourierBasis.repr_self,lp.single_apply]
    by_cases h : z = k
    · subst z; simp
    · simp [h, Ne.symm h]
  simp only [map_smul,hk,smul_eq_mul,mul_ite,mul_one,mul_zero,tsum_ite_eq]

end Codimension
