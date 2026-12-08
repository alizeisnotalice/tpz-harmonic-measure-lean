module
public import Codimension.TorusGreenConvolution
public import Codimension.TorusLiftCoordinates
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory Function
open scoped ENNReal

noncomputable local instance torusComplexIBPHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusComplexIBPHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

theorem integral_unitCube_coordinateDerivative_eq_zero_complex {n : ℕ}
    (i : Fin (n+1)) (F DF : (Fin (n+1) → ℝ) → ℂ)
    (hI : Integrable DF (unitCubeMeasure (Fin (n+1))))
    (hder : ∀ (y : Fin n → ℝ) (s : ℝ), s ∈ Icc 0 1 →
      HasDerivAt (fun u => F (i.insertNth u y)) (DF (i.insertNth s y)) s)
    (hper : ∀ y : Fin n → ℝ, F (i.insertNth 1 y) = F (i.insertNth 0 y)) :
    (∫ x, DF x ∂unitCubeMeasure (Fin (n+1))) = 0 := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
  have hPres : MeasurePreserving E (ν.prod (unitCubeMeasure (Fin n))) (unitCubeMeasure (Fin (n+1))) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) i).symm _
  have hIE : Integrable (fun x => DF (E x)) (ν.prod (unitCubeMeasure (Fin n))) :=
    hPres.integrable_comp_of_integrable hI
  rw [← hPres.integral_comp' DF,integral_prod_symm _ hIE]
  have hLeft : ∀ᵐ y ∂unitCubeMeasure (Fin n), Integrable (fun s => DF (i.insertNth s y)) ν := by
    simpa only [E,MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk] using hIE.prod_left_ae
  have hZero : ∀ᵐ y ∂unitCubeMeasure (Fin n), (∫ s, DF (E (s,y)) ∂ν) = 0 := by
    filter_upwards [hLeft] with y hy
    change (∫ s in Ioc (0:ℝ) 1, DF (i.insertNth s y)) = 0
    have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)).mpr hy
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hder y s (by simpa only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hs)) hint,
      hper y,sub_self]
  simpa using integral_congr_ae hZero

theorem integral_unitCube_coordinate_integration_by_parts_complex {n : ℕ}
    (i : Fin (n+1)) (F G DF DG : (Fin (n+1) → ℝ) → ℂ)
    (hI₁ : Integrable (fun x => DF x * G x) (unitCubeMeasure (Fin (n+1))))
    (hI₂ : Integrable (fun x => F x * DG x) (unitCubeMeasure (Fin (n+1))))
    (hF : ∀ (y : Fin n → ℝ) (s : ℝ), s ∈ Icc 0 1 →
      HasDerivAt (fun u => F (i.insertNth u y)) (DF (i.insertNth s y)) s)
    (hG : ∀ (y : Fin n → ℝ) (s : ℝ), s ∈ Icc 0 1 →
      HasDerivAt (fun u => G (i.insertNth u y)) (DG (i.insertNth s y)) s)
    (hperF : ∀ y : Fin n → ℝ, F (i.insertNth 1 y) = F (i.insertNth 0 y))
    (hperG : ∀ y : Fin n → ℝ, G (i.insertNth 1 y) = G (i.insertNth 0 y)) :
    (∫ x, F x * DG x ∂unitCubeMeasure (Fin (n+1))) =
      -(∫ x, DF x * G x ∂unitCubeMeasure (Fin (n+1))) := by
  have h := integral_unitCube_coordinateDerivative_eq_zero_complex i (fun x => F x * G x)
    (fun x => DF x * G x + F x * DG x) (hI₁.add hI₂)
    (fun y s hs => (hF y s hs).mul (hG y s hs))
    (fun y => by rw [hperF y,hperG y])
  rw [integral_add hI₁ hI₂] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Actual lifted character derivative along a cube coordinate. -/
theorem hasDerivAt_cubeFourier {n : ℕ} (k : Fin (n+1) → ℤ) (i : Fin (n+1))
    (y : Fin n → ℝ) (s : ℝ) :
    HasDerivAt (fun u => UnitAddTorus.mFourier k (unitTorusQuotient _ (i.insertNth u y)))
      ((Complex.I * (torusRealFrequency k i : ℂ)) *
        UnitAddTorus.mFourier k (unitTorusQuotient _ (i.insertNth s y))) s := by
  let z (u : ℝ) : EuclideanSpace ℝ (Fin (n+1)) := WithLp.toLp 2 (i.insertNth u y)
  let F := UnitAddTorus.mFourier k
  have hF (u : ℝ) : Complex.exp (multiPhaseCLM k (z u)) = F (unitTorusQuotient _ (i.insertNth u y)) :=
    multiTorusMode_eq_mFourier k (z u)
  have hh := (((multiPhaseCLM k).hasFDerivAt).comp_hasDerivAt s
    (hasDerivAt_toLp_insertNth i y s)).cexp
  change HasDerivAt (fun u => Complex.exp (multiPhaseCLM k (z u)))
    (Complex.exp (multiPhaseCLM k (z s)) *
      multiPhaseCLM k (EuclideanSpace.basisFun (Fin (n+1)) ℝ i)) s at hh
  simp_rw [hF,multiPhaseCLM_apply_basis] at hh
  convert hh using 1
  unfold torusRealFrequency
  push_cast
  ring

/-- Integration by parts gives the exact character factor for one
derivative of a periodic function on the cube. -/
theorem cubeFourier_coordinate_ibp {n : ℕ} (k : Fin (n+1) → ℤ) (i : Fin (n+1))
    (F D : (Fin (n+1) → ℝ) → ℂ)
    (hI : Integrable (fun x => F x * UnitAddTorus.mFourier (-k) (unitTorusQuotient _ x)) (unitCubeMeasure _))
    (hD : Integrable (fun x => D x * UnitAddTorus.mFourier (-k) (unitTorusQuotient _ x)) (unitCubeMeasure _))
    (hF : ∀ (y : Fin n → ℝ) (s : ℝ), s ∈ Icc 0 1 →
      HasDerivAt (fun u => F (i.insertNth u y)) (D (i.insertNth s y)) s)
    (hp : ∀ y, F (i.insertNth 1 y) = F (i.insertNth 0 y)) :
    (∫ x, D x * UnitAddTorus.mFourier (-k) (unitTorusQuotient _ x) ∂unitCubeMeasure _) =
      (Complex.I * (torusRealFrequency k i : ℂ)) *
        ∫ x, F x * UnitAddTorus.mFourier (-k) (unitTorusQuotient _ x) ∂unitCubeMeasure _ := by
  let W (x : Fin (n+1) → ℝ) := UnitAddTorus.mFourier (-k) (unitTorusQuotient _ x)
  let c := Complex.I * (torusRealFrequency k i : ℂ)
  have hneg : torusRealFrequency (-k) i = -torusRealFrequency k i := by
    simp [torusRealFrequency,Pi.neg_apply,Int.cast_neg]
  have hW (y : Fin n → ℝ) (s : ℝ) : HasDerivAt (fun u => W (i.insertNth u y))
      (-c*W (i.insertNth s y)) s := by
    simpa only [W,c,hneg,Complex.ofReal_neg,mul_neg] using hasDerivAt_cubeFourier (-k) i y s
  have hWper (y : Fin n → ℝ) : W (i.insertNth 1 y) = W (i.insertNth 0 y) :=
    congrArg (UnitAddTorus.mFourier (-k)) (unitTorusQuotient_insertNth_one_eq_zero i y)
  have he : (fun x => F x * (-c*W x)) = fun x => (-c)*(F x*W x) := by
    funext x; ring
  have hh := integral_unitCube_coordinate_integration_by_parts_complex i F W D (fun x => -c*W x)
    hD (he ▸ hI.const_mul (-c)) hF (fun y s _ => hW y s) hp hWper
  rw [he,integral_const_mul] at hh
  change (∫ x, D x*W x ∂unitCubeMeasure _) = c*(∫ x, F x*W x ∂unitCubeMeasure _)
  rw [neg_mul] at hh
  exact (neg_inj.mp hh).symm

/-- Two successive periodic integrations by parts give the mixed-Hessian
multiplier with the negative sign coming from the square of I. -/
theorem cubeFourier_mixed_ibp {n : ℕ} (k : Fin (n+1) → ℤ) (i j : Fin (n+1))
    (F D H : (Fin (n+1) → ℝ) → ℂ)
    (hI : Integrable (fun x => F x * UnitAddTorus.mFourier (-k) (unitTorusQuotient _ x)) (unitCubeMeasure _))
    (hD : Integrable (fun x => D x * UnitAddTorus.mFourier (-k) (unitTorusQuotient _ x)) (unitCubeMeasure _))
    (hH : Integrable (fun x => H x * UnitAddTorus.mFourier (-k) (unitTorusQuotient _ x)) (unitCubeMeasure _))
    (hF : ∀ (y : Fin n → ℝ) (s : ℝ), s ∈ Icc 0 1 →
      HasDerivAt (fun u => F (j.insertNth u y)) (D (j.insertNth s y)) s)
    (hDD : ∀ (y : Fin n → ℝ) (s : ℝ), s ∈ Icc 0 1 →
      HasDerivAt (fun u => D (i.insertNth u y)) (H (i.insertNth s y)) s)
    (hp : ∀ y, F (j.insertNth 1 y) = F (j.insertNth 0 y))
    (hdp : ∀ y, D (i.insertNth 1 y) = D (i.insertNth 0 y)) :
    (∫ x, H x * UnitAddTorus.mFourier (-k) (unitTorusQuotient _ x) ∂unitCubeMeasure _) =
      -((torusRealFrequency k i * torusRealFrequency k j : ℝ):ℂ) *
        ∫ x, F x * UnitAddTorus.mFourier (-k) (unitTorusQuotient _ x) ∂unitCubeMeasure _ := by
  rw [cubeFourier_coordinate_ibp k i D H hD hH hDD hdp,
    cubeFourier_coordinate_ibp k j F D hI hD hF hp,Complex.ofReal_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

end Codimension
