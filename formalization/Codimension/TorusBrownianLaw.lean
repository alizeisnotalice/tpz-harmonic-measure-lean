module
public import Codimension.TorusModePDE
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable local instance torusBrownianLawHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusBrownianLawHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance torusBrownianLawHaarInvariant : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

namespace Codimension

def unitTorusQuotient (d : Type*) (x : d → ℝ) : UnitAddTorus d :=
  fun i => (x i : UnitAddCircle)

theorem measurable_unitTorusQuotient (d : Type*) :
    Measurable (unitTorusQuotient d) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (AddCircle.continuous_mk' (1:ℝ)).measurable.comp (measurable_pi_apply i)

noncomputable def unitTorusBrownianLaw (d : Type*) [Fintype d] (t : ℝ≥0) :
    Measure (UnitAddTorus d) :=
  (Measure.pi (fun _ : d => gaussianReal 0 t)).map (unitTorusQuotient d)

theorem unitTorusBrownianLaw_isProbabilityMeasure (d : Type*) [Fintype d] (t : ℝ≥0) :
    IsProbabilityMeasure (unitTorusBrownianLaw d t) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_unitTorusQuotient d).aemeasurable).2 inferInstance

theorem integral_unitCircleMode_gaussianReal (t : ℝ≥0) (k : ℤ) :
    (∫ x, unitCircleMode k x ∂gaussianReal 0 t) =
      (Real.exp (-((t:ℝ)/2) * unitCircleFrequencySq k) : ℂ) := by
  have hh := charFun_gaussianReal (μ := 0) (v := t) (2 * Real.pi * (k:ℝ))
  rw [charFun_apply_real] at hh
  simp only [unitCircleMode_eq_exp,unitCircleFrequencySq]
  trans ∫ x : ℝ, Complex.exp (((2 * Real.pi * (k:ℝ) : ℝ) : ℂ) * x * Complex.I) ∂gaussianReal 0 t
  · apply integral_congr_ae
    exact ae_of_all _ (fun x => by push_cast; ring_nf)
  · rw [hh,Complex.ofReal_exp]
    congr 1
    push_cast
    ring

/-- The actual positive torus Brownian law has precisely the geometric
heat multiplier Fourier coefficients, with variance t. -/
theorem integral_mFourier_unitTorusBrownianLaw {d : Type*} [Fintype d]
    (t : ℝ≥0) (k : d → ℤ) :
    (∫ y, UnitAddTorus.mFourier k y ∂unitTorusBrownianLaw d t) =
      torusHeatSymbol multiTorusFrequencySq ((t:ℝ)/2) k := by
  rw [unitTorusBrownianLaw, integral_map (measurable_unitTorusQuotient d).aemeasurable
    (UnitAddTorus.mFourier k).continuous.aestronglyMeasurable]
  change (∫ x : d → ℝ, ∏ i, unitCircleMode (k i) (x i) ∂Measure.pi
    (fun _ : d => gaussianReal 0 t)) = _
  rw [integral_fintype_prod_eq_prod (fun i => unitCircleMode (k i))]
  simp only [integral_unitCircleMode_gaussianReal,torusHeatSymbol,Complex.ofReal_exp,
    ← Complex.exp_sum,multiTorusFrequencySq,Finset.mul_sum,Complex.ofReal_sum,Complex.ofReal_mul]

/-- Positive Gaussian heat averaging on the quotient. -/
noncomputable def unitTorusBrownianAverage {d : Type*} [Fintype d] (t : ℝ≥0)
    (f : UnitAddTorus d → ℝ) (x : UnitAddTorus d) : ℝ :=
  ∫ y, f (x-y) ∂unitTorusBrownianLaw d t

theorem measurable_unitTorusBrownianAverage {d : Type*} [Fintype d] (t : ℝ≥0)
    {f : UnitAddTorus d → ℝ} (hf : Measurable f) :
    Measurable (unitTorusBrownianAverage t f) := by
  let _ : IsProbabilityMeasure (unitTorusBrownianLaw d t) := unitTorusBrownianLaw_isProbabilityMeasure d t
  have h : Measurable (fun p : UnitAddTorus d × UnitAddTorus d => f (p.1-p.2)) :=
    hf.comp (measurable_fst.sub measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem unitTorusBrownianAverage_bounds {d : Type*} [Fintype d] (t : ℝ≥0)
    {f : UnitAddTorus d → ℝ} (hf : Measurable f) {c C : ℝ}
    (hb : ∀ x, c ≤ f x ∧ f x ≤ C) (x : UnitAddTorus d) :
    c ≤ unitTorusBrownianAverage t f x ∧ unitTorusBrownianAverage t f x ≤ C := by
  let _ : IsProbabilityMeasure (unitTorusBrownianLaw d t) := unitTorusBrownianLaw_isProbabilityMeasure d t
  have hI : Integrable (fun y => f (x-y)) (unitTorusBrownianLaw d t) := by
    refine (integrable_const (max |c| |C|)).mono'
      (hf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨(neg_le.mpr ((neg_le_abs c).trans (le_max_left _ _))).trans (hb _).1,
      (hb _).2.trans ((le_abs_self C).trans (le_max_right _ _))⟩
  exact ⟨by simpa [unitTorusBrownianAverage] using
    integral_mono (integrable_const c) hI (fun y => (hb (x-y)).1),
    by simpa [unitTorusBrownianAverage] using
    integral_mono hI (integrable_const C) (fun y => (hb (x-y)).2)⟩

theorem unitTorus_mFourier_eval_add {d : Type*} [Fintype d]
    (k : d → ℤ) (x y : UnitAddTorus d) :
    UnitAddTorus.mFourier k (x+y) = UnitAddTorus.mFourier k x * UnitAddTorus.mFourier k y := by
  unfold UnitAddTorus.mFourier
  simp only [ContinuousMap.coe_mk,Pi.add_apply]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]

/-- Identification of the positive Gaussian averaging with the Fourier heat
symbol at the coefficient level, on all bounded measurable inputs. -/
theorem mFourierCoeff_unitTorusBrownianAverage_complex {d : Type*} [Fintype d]
    (t : ℝ≥0) (f : UnitAddTorus d → ℂ) (hf : Measurable f)
    (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) (k : d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => ∫ y, f (x-y) ∂unitTorusBrownianLaw d t) k =
      torusHeatSymbol multiTorusFrequencySq ((t:ℝ)/2) k * UnitAddTorus.mFourierCoeff f k := by
  let ν := unitTorusBrownianLaw d t
  let _ : IsProbabilityMeasure ν := unitTorusBrownianLaw_isProbabilityMeasure d t
  let W := UnitAddTorus.mFourier (-k)
  let J (p : UnitAddTorus d × UnitAddTorus d) := W p.1 * f (p.1-p.2)
  have hJm : Measurable J := (W.continuous.measurable.comp measurable_fst).mul
    (hf.comp (measurable_fst.sub measurable_snd))
  have hJ : Integrable J (volume.prod ν) := by
    refine (integrable_const B).mono' hJm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have hw : ‖W p.1‖ ≤ 1 := by simpa [W,UnitAddTorus.mFourier_norm] using W.norm_coe_le_norm p.1
    change ‖W p.1 * f (p.1-p.2)‖ ≤ B
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans (hB _)
  change (∫ x, W x * (∫ y, f (x-y) ∂ν)) = _
  simp_rw [← integral_const_mul]
  change (∫ x, ∫ y, J (x,y) ∂ν) = _
  rw [integral_integral_swap hJ]
  have hpair (y : UnitAddTorus d) :
      (∫ x, J (x,y)) = W y * UnitAddTorus.mFourierCoeff f k := by
    rw [← integral_add_right_eq_self (fun x => J (x,y)) y]
    simp only [J,add_sub_cancel_right, W,unitTorus_mFourier_eval_add]
    simp_rw [show ∀ x, UnitAddTorus.mFourier (-k) x * UnitAddTorus.mFourier (-k) y * f x =
      UnitAddTorus.mFourier (-k) y * (UnitAddTorus.mFourier (-k) x * f x) by intro x; ring]
    rw [integral_const_mul]
    rfl
  simp_rw [hpair]
  rw [integral_mul_const]
  change (∫ y, UnitAddTorus.mFourier (-k) y ∂ν) * _ = _
  rw [integral_mFourier_unitTorusBrownianLaw t (-k)]
  have hsym : multiTorusFrequencySq (-k) = multiTorusFrequencySq k := by
    simp only [multiTorusFrequencySq,unitCircleFrequencySq,Pi.neg_apply,Int.cast_neg,mul_neg,neg_sq]
  simp only [torusHeatSymbol,hsym]

theorem unitTorusBrownianAverage_complex_memLp {d : Type*} [Fintype d]
    (t : ℝ≥0) (f : UnitAddTorus d → ℂ) (hf : Measurable f)
    (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) :
    MemLp (fun x => ∫ y, f (x-y) ∂unitTorusBrownianLaw d t) 2 volume := by
  let _ : IsProbabilityMeasure (unitTorusBrownianLaw d t) := unitTorusBrownianLaw_isProbabilityMeasure d t
  have h : Measurable (fun p : UnitAddTorus d × UnitAddTorus d => f (p.1-p.2)) :=
    hf.comp (measurable_fst.sub measurable_snd)
  exact MemLp.of_bound h.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable B
    (ae_of_all _ (fun x => by
      have hnorm := norm_integral_le_of_norm_le_const (μ := unitTorusBrownianLaw d t)
        (f := fun y => f (x-y)) (ae_of_all _ (fun y => hB (x-y)))
      simpa using hnorm))

/-- The bounded-input Gaussian averaging is the actual L² heat operator,
not just a coefficientwise proxy. -/
theorem unitTorusBrownianAverage_complex_toLp {d : Type*} [Fintype d]
    (t : ℝ≥0) (f : UnitAddTorus d → ℂ) (hf : Measurable f)
    (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) (hflp : MemLp f 2 volume) :
    let g := fun x => ∫ y, f (x-y) ∂unitTorusBrownianLaw d t
    (unitTorusBrownianAverage_complex_memLp t f hf B hB).toLp g =
      unitAddTorusHeat multiTorusFrequencySq multiTorusFrequencySq_nonneg
        ((t:ℝ)/2) (by positivity) (hflp.toLp f) := by
  dsimp only
  let g := fun x => ∫ y, f (x-y) ∂unitTorusBrownianLaw d t
  have hG := unitTorusBrownianAverage_complex_memLp t f hf B hB
  apply UnitAddTorus.mFourierBasis.repr.injective
  apply Subtype.ext
  funext k
  simp only [UnitAddTorus.mFourierBasis_repr,mFourierCoeff_unitAddTorusHeat]
  have hcoeff {v : UnitAddTorus d → ℂ} (hv : MemLp v 2 volume) :
      UnitAddTorus.mFourierCoeff (hv.toLp v) k = UnitAddTorus.mFourierCoeff v k := by
    unfold UnitAddTorus.mFourierCoeff
    exact integral_congr_ae (hv.coeFn_toLp.mono fun x hx => congrArg (fun z : ℂ => UnitAddTorus.mFourier (-k) x • z) hx)
  rw [hcoeff hG,hcoeff hflp]
  exact mFourierCoeff_unitTorusBrownianAverage_complex t f hf B hB k

end Codimension
