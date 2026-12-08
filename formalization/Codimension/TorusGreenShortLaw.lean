module
public import Codimension.TorusGreenSpectrum
public import Codimension.TorusBrownianLaw
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Interval

noncomputable local instance torusGreenShortLawHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusGreenShortLawHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

noncomputable def unitShortTimeLaw : Measure ℝ :=
  (volume : Measure ℝ).restrict (Ioc 0 1)

instance unitShortTimeLaw_isProbability : IsProbabilityMeasure unitShortTimeLaw := by
  constructor
  simp [unitShortTimeLaw,Real.volume_Ioc]

noncomputable def unitProductNormal (d : Type*) [Fintype d] : Measure (d → ℝ) :=
  Measure.pi (fun _ : d => gaussianReal 0 1)

instance unitProductNormal_isProbability (d : Type*) [Fintype d] :
    IsProbabilityMeasure (unitProductNormal d) := by
  unfold unitProductNormal
  infer_instance

noncomputable def unitBrownianScale (d : Type*) (t : ℝ) (x : d → ℝ) : d → ℝ :=
  fun i => Real.sqrt t * x i

theorem measurable_unitBrownianScale (d : Type*) (t : ℝ) : Measurable (unitBrownianScale d t) :=
  Measurable.of_eval fun i => measurable_const.mul (measurable_pi_apply i)

theorem measurable_unitBrownianScale_joint (d : Type*) :
    Measurable (fun p : ℝ × (d → ℝ) => unitBrownianScale d p.1 p.2) :=
  Measurable.of_eval fun i => (Real.continuous_sqrt.measurable.comp measurable_fst).mul
    ((measurable_pi_apply i).comp measurable_snd)

theorem unitProductNormal_map_scale {d : Type*} [Fintype d] {t : ℝ} (ht : 0 ≤ t) :
    (unitProductNormal d).map (unitBrownianScale d t) =
      Measure.pi (fun _ : d => gaussianReal 0 t.toNNReal) := by
  have h₁ : (gaussianReal 0 1).map (Real.sqrt t * ·) = gaussianReal 0 t.toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    exact (Real.sq_sqrt ht).trans (Real.coe_toNNReal t ht).symm
  unfold unitProductNormal unitBrownianScale
  have hm : Measurable (Real.sqrt t * ·) := measurable_const.mul measurable_id
  rw [Measure.pi_map_pi (f := fun _ : d => (Real.sqrt t * ·))
    (μ := fun _ : d => gaussianReal 0 1) (fun _ => hm.aemeasurable)]
  simp_rw [h₁]

/-- The wrapped mixture of heat kernels for Brownian times in (0,1].
This is defined by one joint measurable map, not by a placeholder density. -/
noncomputable def unitTorusShortHeatLaw (d : Type*) [Fintype d] : Measure (UnitAddTorus d) :=
  (unitShortTimeLaw.prod (unitProductNormal d)).map
    (fun p => unitTorusQuotient d (unitBrownianScale d p.1 p.2))

theorem integral_unitTorusShortHeatLaw_fourier {d : Type*} [Fintype d] (k : d → ℤ) :
    (∫ x, UnitAddTorus.mFourier k x ∂unitTorusShortHeatLaw d) =
      (∫ t in (0:ℝ)..1, (Real.exp (-t*multiTorusFrequencySq k/2):ℂ)) := by
  let Φ : ℝ × (d → ℝ) → UnitAddTorus d :=
    fun p => unitTorusQuotient d (unitBrownianScale d p.1 p.2)
  let ν := unitShortTimeLaw.prod (unitProductNormal d)
  have hΦ : Measurable Φ :=
    (measurable_unitTorusQuotient d).comp (measurable_unitBrownianScale_joint d)
  let G := fun p => UnitAddTorus.mFourier k (Φ p)
  have hG : Integrable G ν := (integrable_const (1:ℝ)).mono'
    ((UnitAddTorus.mFourier k).continuous.measurable.comp hΦ).aestronglyMeasurable
    (ae_of_all _ fun p => by
      change ‖UnitAddTorus.mFourier k (Φ p)‖ ≤ 1
      exact ((UnitAddTorus.mFourier k).norm_coe_le_norm (Φ p)).trans_eq UnitAddTorus.mFourier_norm)
  change (∫ x, UnitAddTorus.mFourier k x ∂ν.map Φ) = _
  rw [integral_map hΦ.aemeasurable (UnitAddTorus.mFourier k).continuous.aestronglyMeasurable]
  change (∫ p, G p ∂ν) = _
  rw [integral_prod _ hG,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  change (∫ t, ∫ x, G (t,x) ∂unitProductNormal d ∂unitShortTimeLaw) = _
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
  have h := (measurable_unitTorusQuotient d).comp (measurable_unitBrownianScale d t)
  have he : (unitProductNormal d).map (fun x => unitTorusQuotient d (unitBrownianScale d t x)) =
      unitTorusBrownianLaw d t.toNNReal := by
    change (unitProductNormal d).map (unitTorusQuotient d ∘ unitBrownianScale d t) = _
    rw [← Measure.map_map (measurable_unitTorusQuotient d) (measurable_unitBrownianScale d t),
      unitProductNormal_map_scale ht.1.le,unitTorusBrownianLaw]
  change (∫ x, UnitAddTorus.mFourier k ((unitTorusQuotient d ∘ unitBrownianScale d t) x)
    ∂unitProductNormal d) = _
  rw [← integral_map h.aemeasurable (UnitAddTorus.mFourier k).continuous.aestronglyMeasurable,
    show (unitProductNormal d).map (unitTorusQuotient d ∘ unitBrownianScale d t) =
      unitTorusBrownianLaw d t.toNNReal from he,integral_mFourier_unitTorusBrownianLaw]
  rw [Real.coe_toNNReal t ht.1.le]
  unfold torusHeatSymbol
  congr 2
  ring

theorem unitTorusShortHeatLaw_fourier_exact {d : Type*} [Fintype d] (k : d → ℤ) :
    (1/2:ℂ) * (∫ x, UnitAddTorus.mFourier k x ∂unitTorusShortHeatLaw d) =
      if k = 0 then (1/2:ℂ) else
        (((1 - Real.exp (-multiTorusFrequencySq k/2))/multiTorusFrequencySq k : ℝ) : ℂ) := by
  classical
  rw [integral_unitTorusShortHeatLaw_fourier]
  by_cases hk : k = 0
  · subst k
    simp [multiTorusFrequencySq,unitCircleFrequencySq]
  · rw [if_neg hk,intervalIntegral.integral_ofReal]
    have hq := zero_lt_one.trans_le (multiTorusFrequencySq_one_le hk)
    have hh := torus_green_symbol_split _ hq
    have h : (1/2:ℝ)*(∫ t in (0:ℝ)..1, Real.exp (-t*multiTorusFrequencySq k/2)) =
        (1 - Real.exp (-multiTorusFrequencySq k/2))/multiTorusFrequencySq k := by
      calc
        _ = (multiTorusFrequencySq k)⁻¹ - Real.exp (-multiTorusFrequencySq k/2)/multiTorusFrequencySq k :=
          eq_sub_of_add_eq hh
        _ = _ := by rw [sub_div,one_div]
    simpa only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
      congrArg (fun x : ℝ => (x : ℂ)) h

end Codimension
