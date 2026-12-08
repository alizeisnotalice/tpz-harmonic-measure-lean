module
public import Codimension.TorusProductGaussianDensity
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Codimension

noncomputable def unitEuclideanShortHeatDensity (d : Type*) [Fintype d] (x : d → ℝ) : ℝ :=
  ∫ t : ℝ, productGaussianDensity d t.toNNReal x ∂unitShortTimeLaw

theorem measurable_productGaussianDensity_joint (d : Type*) [Fintype d] :
    Measurable (fun p : ℝ × (d → ℝ) => productGaussianDensity d p.1.toNNReal p.2) := by
  unfold productGaussianDensity
  exact Finset.measurable_prod _ fun i _ =>
    measurable_uncurry_gaussianPDFReal.comp (measurable_const.prodMk
      ((measurable_real_toNNReal.comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)))

theorem integral_productGaussianDensity_eq_one (d : Type*) [Fintype d] {t : ℝ≥0} (ht : t ≠ 0) :
    (∫ x, productGaussianDensity d t x) = 1 := by
  unfold productGaussianDensity
  rw [integral_fintype_prod_volume_eq_prod]
  simp [integral_gaussianPDFReal_eq_one _ ht]

theorem integrable_productGaussianDensity_joint (d : Type*) [Fintype d] :
    Integrable (fun p : ℝ × (d → ℝ) => productGaussianDensity d p.1.toNNReal p.2)
      (unitShortTimeLaw.prod (volume : Measure (d → ℝ))) := by
  apply (integrable_prod_iff (measurable_productGaussianDensity_joint d).aestronglyMeasurable).2
  refine ⟨ae_of_all _ fun t => productGaussianDensity_integrable d t.toNNReal,?_⟩
  apply (integrable_const (1:ℝ)).congr
  have h : ∀ᵐ t ∂unitShortTimeLaw, t ∈ Ioc (0:ℝ) 1 :=
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc
  filter_upwards [h] with t ht
  have ht' : t.toNNReal ≠ 0 := by
    exact ne_of_gt (Real.toNNReal_pos.mpr ht.1)
  simp_rw [Real.norm_of_nonneg (productGaussianDensity_nonneg d _ _)]
  exact (integral_productGaussianDensity_eq_one d ht').symm

theorem unitEuclideanShortHeatDensity_integrable (d : Type*) [Fintype d] :
    Integrable (unitEuclideanShortHeatDensity d) :=
  (integrable_productGaussianDensity_joint d).integral_prod_right

theorem integral_unitTorusShortHeatLaw_density {d : Type*} [Fintype d]
    (f : UnitAddTorus d → ℂ) (hf : Measurable f) (B : ℝ) (hb : ∀ x, ‖f x‖ ≤ B) :
    (∫ x, f x ∂unitTorusShortHeatLaw d) =
      ∫ x : d → ℝ, (unitEuclideanShortHeatDensity d x : ℂ) * f (unitTorusQuotient d x) := by
  let Φ : ℝ × (d → ℝ) → UnitAddTorus d :=
    fun p => unitTorusQuotient d (unitBrownianScale d p.1 p.2)
  let ν := unitShortTimeLaw.prod (unitProductNormal d)
  let G (x : d → ℝ) := f (unitTorusQuotient d x)
  let H (p : ℝ × (d → ℝ)) := (productGaussianDensity d p.1.toNNReal p.2 : ℂ) * G p.2
  have hΦ : Measurable Φ :=
    (measurable_unitTorusQuotient d).comp (measurable_unitBrownianScale_joint d)
  have hG : Measurable G := hf.comp (measurable_unitTorusQuotient d)
  have hL : Integrable (f ∘ Φ) ν := (integrable_const B).mono'
    (hf.comp hΦ).aestronglyMeasurable (ae_of_all _ fun p => hb (Φ p))
  have hH : Integrable H (unitShortTimeLaw.prod (volume : Measure (d → ℝ))) := by
    apply ((integrable_productGaussianDensity_joint d).const_mul B).mono'
    · exact ((Complex.continuous_ofReal.measurable.comp (measurable_productGaussianDensity_joint d)).mul
        (hG.comp measurable_snd)).aestronglyMeasurable
    · refine ae_of_all _ fun p => ?_
      change ‖(productGaussianDensity d p.1.toNNReal p.2 : ℂ) * G p.2‖ ≤
        B * productGaussianDensity d p.1.toNNReal p.2
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (productGaussianDensity_nonneg d _ _),mul_comm B]
      exact mul_le_mul_of_nonneg_left (hb _) (productGaussianDensity_nonneg d _ _)
  change (∫ x, f x ∂ν.map Φ) = _
  rw [integral_map hΦ.aemeasurable hf.aestronglyMeasurable]
  have hEq : (∫ p, f (Φ p) ∂ν) = ∫ p, H p ∂unitShortTimeLaw.prod (volume : Measure (d → ℝ)) := by
    change (∫ p, (f ∘ Φ) p ∂unitShortTimeLaw.prod (unitProductNormal d)) = _
    rw [integral_prod _ hL,integral_prod _ hH]
    apply integral_congr_ae
    have h : ∀ᵐ t ∂unitShortTimeLaw, t ∈ Ioc (0:ℝ) 1 :=
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc
    filter_upwards [h] with t ht
    have ht' : t.toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr ht.1)
    have hmap : (unitProductNormal d).map (unitBrownianScale d t) =
        (volume : Measure (d → ℝ)).withDensity
          (fun x => ENNReal.ofReal (productGaussianDensity d t.toNNReal x)) :=
      (unitProductNormal_map_scale ht.1.le).trans (pi_gaussianReal_eq_withDensity d ht')
    change (∫ x, G (unitBrownianScale d t x) ∂unitProductNormal d) =
      ∫ x, (productGaussianDensity d t.toNNReal x : ℂ) * G x
    rw [← integral_map (measurable_unitBrownianScale d t).aemeasurable hG.aestronglyMeasurable,hmap]
    let ρ (x : d → ℝ) := (productGaussianDensity d t.toNNReal x).toNNReal
    have hρ : Measurable ρ := measurable_real_toNNReal.comp
      (productGaussianDensity_measurable d t.toNNReal)
    have hco (x : d → ℝ) : ((ρ x : ℝ≥0∞)) = ENNReal.ofReal (productGaussianDensity d t.toNNReal x) :=
      rfl
    simp_rw [← hco]
    rw [integral_withDensity_eq_integral_smul hρ]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change (ρ x : ℝ) • G x = (productGaussianDensity d t.toNNReal x : ℂ) * G x
    rw [Real.coe_toNNReal _ (productGaussianDensity_nonneg d _ _),Complex.real_smul]
  rw [hEq,integral_prod_symm _ hH]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change (∫ t, (productGaussianDensity d t.toNNReal x : ℂ) * G x ∂unitShortTimeLaw) = _
  rw [integral_mul_const,integral_complex_ofReal]
  rfl

theorem unitTorusQuotient_add_lattice {d : Type*} (x : d → ℝ) (m : d → ℤ) :
    unitTorusQuotient d (x + fun i => (m i : ℝ)) = unitTorusQuotient d x := by
  funext i
  have hmk : ((m i : ℝ) : UnitAddCircle) = 0 := by
    calc
      _ = (↑(m i • (1:ℝ)) : UnitAddCircle) := by simp
      _ = _ := by rw [AddCircle.coe_zsmul,AddCircle.coe_period,zsmul_zero]
  change ((x i + (m i : ℝ) : ℝ) : UnitAddCircle) = (x i : UnitAddCircle)
  rw [AddCircle.coe_add,hmk,add_zero]

/-- The wrapped hot part is an actual lattice periodization of the
integrated Euclidean product Gaussian, as an identity against bounded tests. -/
theorem integral_unitTorusShortHeatLaw_periodized {d : Type*} [Fintype d]
    (f : UnitAddTorus d → ℂ) (hf : Measurable f) (B : ℝ) (hb : ∀ x, ‖f x‖ ≤ B) :
    (∫ x, f x ∂unitTorusShortHeatLaw d) =
      ∫ x, (∑' m : d → ℤ, (unitEuclideanShortHeatDensity d (x + fun i => (m i : ℝ)) : ℂ)) *
        f (unitTorusQuotient d x) ∂unitCubeMeasure d := by
  rw [integral_unitTorusShortHeatLaw_density f hf B hb]
  let h (x : d → ℝ) := (unitEuclideanShortHeatDensity d x : ℂ) * f (unitTorusQuotient d x)
  have hI : Integrable h := by
    have hh : Integrable (fun x : d → ℝ => (unitEuclideanShortHeatDensity d x : ℂ)) := (unitEuclideanShortHeatDensity_integrable d).ofReal
    refine (hh.norm.mul_const B).mono' (hh.aestronglyMeasurable.mul
      (hf.comp (measurable_unitTorusQuotient d)).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))
  change (∫ x, h x) = _
  rw [integral_eq_cube_tsum_lattice_translate h hI]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [h,unitTorusQuotient_add_lattice,tsum_mul_right]

end Codimension
