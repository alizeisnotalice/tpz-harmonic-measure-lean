module
public import Codimension.FisherLogDirection
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace

namespace Codimension

noncomputable def fisherRawDirection {n : ℕ} (μ : Measure (Ambient n))
    (E : Set (Ambient n)) (e : Ambient n → Ambient n) (p : ℝ × Ambient n) : ℝ :=
  E.indicator (fun x => - fderiv ℝ (fderiv ℝ (gaussianConvolution μ p.1)) x (e x) (e x)) p.2

theorem fisher_rawDirection_weighted_le {n : ℕ}
    (μ : Measure (Ambient n)) [IsProbabilityMeasure μ] {a : ℝ}
    (ha : 0 < a) (ha1 : a < 1)
    (E : Set (Ambient n)) (e : Ambient n → Ambient n) :
    ∀ᵐ p ∂fisherSlabBase n a,
      fisherRawDirection μ E e p / fisherSlabLength a ≤
        (gaussianConvolution μ p.1 p.2 * (p.1⁻¹ * (fisherSlabLength a)⁻¹)) *
          ⟪fisherDirectionField E e p,fisherHeatField μ p⟫_ℝ := by
  have hL : 0 < fisherSlabLength a := Real.log_pos (one_lt_one_div ha ha1)
  filter_upwards [ae_fisherSlabBase_mem (n := n) a] with p hp
  have ht := ha.trans hp.1
  have hρ := gaussianConvolution_pos μ (NeZero.ne μ) ht
  by_cases hx : p.2 ∈ E
  · simp only [fisherRawDirection,fisherDirectionField,indicator_of_mem hx,fisherHeatField,
      ite_eq_left ht,inner_smul_right,inner_fisherRankOne_hessian]
    have h := neg_scaled_densityHessian_le_logHessian (gaussianConvolution μ p.1)
      (contDiff_two_gaussianConvolution μ ht) hρ p.2 (e p.2) ht.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h
      (mul_nonneg (hρ p.2).le (mul_nonneg (inv_nonneg.mpr ht.le) (inv_nonneg.mpr hL.le))))
    apply le_of_eq
    field_simp [ht.ne',hL.ne',(hρ p.2).ne']
  · simp [fisherRawDirection,fisherDirectionField,indicator_of_notMem hx]

theorem fisher_rawDirection_main_slab_bound {n : ℕ} (hn : 3 ≤ n)
    (μ : Measure (Ambient n)) [IsProbabilityMeasure μ]
    {a R δ η : ℝ} (ha : 0 < a) (ha1 : a < 1) (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0)
    {E : Set (Ambient n)} (hE : MeasurableSet E)
    {e : Ambient n → Ambient n} (he : Measurable (fun x : E => e x)) (hunit : ∀ x ∈ E, ‖e x‖ = 1)
    (hraw : Integrable (fisherRawDirection μ E e) (fisherSlabBase n a))
    (hd : fisherSlabAverage μ a ≤ δ+η) (hq : hessianEnergySlabAverage μ a ≤ fisherSlabAverage μ a+η)
    (hη : 0 ≤ η) (hδη : δ+η ≤ 1) :
    (∫ p, fisherRawDirection μ E e p ∂fisherSlabBase n a) / fisherSlabLength a
      ≤ fisherCoefficient n (δ+η) + Real.sqrt η := by
  let Q := fisherSlabMeasure μ a
  let _ : IsProbabilityMeasure Q := fisherSlabMeasure_isProbabilityMeasure μ ha ha1
  let P := fisherDirectionField E e
  let A := fisherHeatField μ
  let f : ℝ × Ambient n → ℝ := fun p => ⟪P p,A p⟫_ℝ
  have hP := (fisherDirectionField_moments (Q := Q) hE he hunit).1
  have hA := (fisherHeatField_memLp_sq_moment μ ha ha1 hR hsupp).1
  have hf : Integrable f Q := by
    refine (L2.integrable_inner (𝕜 := ℝ) (hP.toLp P) (hA.toLp A)).congr ?_
    filter_upwards [hP.coeFn_toLp,hA.coeFn_toLp] with p h₁ h₂
    change ⟪hP.toLp P p,hA.toLp A p⟫_ℝ = f p
    rw [h₁,h₂]
  let G : ℝ × Ambient n → ℝ := fun p =>
    (gaussianConvolution μ p.1 p.2 * (p.1⁻¹ * (fisherSlabLength a)⁻¹)) * f p
  have hG : Integrable G (fisherSlabBase n a) :=
    (integrable_fisherSlabMeasure_iff μ ha ha1 f).mp hf
  calc
    _ = ∫ p, fisherRawDirection μ E e p / fisherSlabLength a ∂fisherSlabBase n a :=
      (integral_div _ _).symm
    _ ≤ ∫ p, G p ∂fisherSlabBase n a :=
      integral_mono_ae (hraw.div_const _) hG (fisher_rawDirection_weighted_le μ ha ha1 E e)
    _ = ∫ p, f p ∂Q := by
      change (∫ p, G p ∂(volume.restrict (Ioc a 1)).prod volume) =
        ∫ p, f p ∂fisherSlabMeasure μ a
      rw [integral_prod _ hG,integral_fisherSlabMeasure μ ha ha1 f hf]
    _ ≤ _ := fisher_actual_pairing hn μ ha ha1 hR hsupp hE he hunit hd hq hη hδη

end Codimension
