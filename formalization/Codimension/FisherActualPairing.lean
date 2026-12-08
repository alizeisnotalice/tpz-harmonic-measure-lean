module
public import Codimension.FisherHeatMoments
public import Codimension.FisherDirectionField
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory InnerProductSpace
open scoped Interval RealInnerProductSpace

namespace Codimension

/-- The centered slab estimate for the actual matrix fields of §3, with
moments identified with the entropy and dissipation time averages. -/
theorem fisher_actual_pairing {n : ℕ} (hn : 3 ≤ n)
    (μ : Measure (Ambient n)) [IsProbabilityMeasure μ]
    {a R δ η : ℝ} (ha : 0 < a) (ha1 : a < 1) (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0)
    {E : Set (Ambient n)} (hE : MeasurableSet E)
    {e : Ambient n → Ambient n} (he : Measurable (fun x : E => e x))
    (hunit : ∀ x ∈ E, ‖e x‖ = 1)
    (hd : fisherSlabAverage μ a ≤ δ+η) (hq : hessianEnergySlabAverage μ a ≤ fisherSlabAverage μ a+η)
    (hη : 0 ≤ η) (hδη : δ+η ≤ 1) :
    (∫ p, ⟪fisherDirectionField E e p,fisherHeatField μ p⟫_ℝ ∂fisherSlabMeasure μ a)
      ≤ fisherCoefficient n (δ+η) + Real.sqrt η := by
  let Q := fisherSlabMeasure μ a
  let _ : IsProbabilityMeasure Q := fisherSlabMeasure_isProbabilityMeasure μ ha ha1
  let P := fisherDirectionField E e
  let A := fisherHeatField μ
  let c := ∫ p : ℝ × Ambient n, (E.indicator (fun _ => (1:ℝ))) p.2 ∂Q
  let I := fisherIdentity n
  let u := (Real.sqrt (n:ℝ))⁻¹ • I
  have hu : ‖u‖ = 1 := norm_fisherIdentity_normalized (by omega)
  obtain ⟨hP,hc₀,hc₁,hPn,hPi⟩ := fisherDirectionField_moments (Q := Q) hE he hunit
  obtain ⟨hA,hAn⟩ := fisherHeatField_memLp_sq_moment μ ha ha1 hR hsupp
  have hAi := integral_inner_fisherHeatField_identity μ ha ha1 hR hsupp
  have hd₀ : 0 ≤ fisherSlabAverage μ a := by
    rw [fisherSlabAverage,intervalIntegral.integral_of_le ha1.le]
    refine div_nonneg (integral_nonneg_of_ae ?_) (Real.log_nonneg (one_lt_one_div ha ha1).le)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact integral_nonneg fun x => div_nonneg (sq_nonneg _)
      (gaussianConvolution_pos μ (NeZero.ne μ) (ha.trans ht.1) x).le
  have hproj (V : ℝ × Ambient n → FisherMatrix n) :
      (∫ p, ⟪V p,u⟫_ℝ ∂Q) = (∫ p, ⟪V p,I⟫_ℝ ∂Q) / Real.sqrt n := by
    simp only [u,inner_smul_right,integral_const_mul,div_eq_mul_inv,mul_comm]
  change (∫ p, ⟪P p,A p⟫_ℝ ∂Q) ≤ _
  exact centered_pairing_fisher_bound_integrated Q n hn u hu P A hP hA
    (c := c) (d := fisherSlabAverage μ a) (q := hessianEnergySlabAverage μ a)
    ((hproj P).trans (congrArg (fun z : ℝ => z / Real.sqrt n) hPi))
    ((hproj A).trans (congrArg (fun z : ℝ => z / Real.sqrt n) hAi))
    hPn.le hAn.le hc₀ hc₁ hd₀ hd hη hδη hq

end Codimension
