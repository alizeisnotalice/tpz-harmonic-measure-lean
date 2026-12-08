module
public import Codimension.TorusGreenMeasurePairing
public import Codimension.TorusGreenImageDifferential
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set Filter ENNReal
open scoped ComplexConjugate

noncomputable local instance torusGreenDensityHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusGreenDensityHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

theorem integrable_tsum_of_summable_integral_norm_local
    {ι X : Type*} [Countable ι] [MeasurableSpace X] {μ : Measure X}
    (F : ι → X → ℂ) (hF : ∀ k, Integrable (F k) μ)
    (hSN : Summable (fun k => ∫ t, ‖F k t‖ ∂μ)) :
    Integrable (fun t => ∑' k, F k t) μ := by
  have hline (k : ι) : ∫⁻ t, ‖F k t‖ₑ ∂μ = ‖∫ t, ‖F k t‖ ∂μ‖ₑ := by
    dsimp [eNorm]
    rw [lintegral_coe_eq_integral _ (hF k).norm,coe_nnreal_eq,coe_nnNorm,
      Real.norm_of_nonneg (integral_nonneg (fun t => norm_nonneg (F k t)))]
    simp only [coe_nnNorm]
  refine ⟨AEStronglyMeasurable.tsum (fun k => (hF k).aestronglyMeasurable),?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine (lintegral_mono (fun t => eNorm_tsum_le_tsum_eNorm)).trans_lt ?_
  rw [lintegral_tsum (fun k => (hF k).aestronglyMeasurable.eNorm),funext hline,lt_top_iff_ne_top]
  exact ENNReal.tsum_coe_ne_top_iff_summable.2 <| NNReal.summable_coe.1 hSN.abs

/-- A genuine cylinder representation of the periodic Green density,
combining the translated short Euclidean kernel, mean correction and
smooth long-time Fourier component. -/
noncomputable def torusGreenDensityOnCube {d : Type*} [Fintype d] (x : d → ℝ) : ℂ :=
  (1/2:ℂ)*(∑' m : d → ℤ, (unitEuclideanShortHeatDensity d
    (x + fun i => (m i : ℝ)) : ℂ)) - 1/2 + torusLateGreenRep (unitTorusQuotient d x)

theorem torusGreenDensityOnCube_integrable {d : Type*} [Fintype d] :
    Integrable (torusGreenDensityOnCube (d := d)) (unitCubeMeasure d) := by
  let φ (x : d → ℝ) := (unitEuclideanShortHeatDensity d x : ℂ)
  have hφ : Integrable φ := (unitEuclideanShortHeatDensity_integrable d).ofReal
  have h₁ := integrable_tsum_of_summable_integral_norm_local _
    (fun m : d → ℤ => integrable_unitLattice_translate m φ hφ)
    (summable_integral_norm_unitLattice_translate φ hφ)
  have h₂ : Integrable (fun x => torusLateGreenRep (unitTorusQuotient d x))
      (unitCubeMeasure d) := (measurePreserving_unitTorusQuotient d).integrable_comp_of_integrable
    (torusLateGreenRep.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  exact ((h₁.const_mul (1/2:ℂ)).sub (integrable_const _)).add h₂

/-- The Fourier-defined Green pairing really integrates the periodic
Green density on the normalized fundamental cube. -/
theorem torusGreenPairing_eq_integral_cube {d : Type*} [Fintype d]
    (f : UnitAddTorus d → ℂ) (hf : Measurable f) (B : ℝ) (hb : ∀ x, ‖f x‖ ≤ B) :
    torusGreenPairing f = ∫ x, torusGreenDensityOnCube x * f (unitTorusQuotient d x) ∂unitCubeMeasure d := by
  let ν := unitCubeMeasure d
  let q := unitTorusQuotient d
  have hq := measurePreserving_unitTorusQuotient d
  let P (x : d → ℝ) := ∑' m : d → ℤ, (unitEuclideanShortHeatDensity d
      (x + fun i => (m i : ℝ)) : ℂ)
  let F (x : d → ℝ) := f (q x)
  let R (x : d → ℝ) := torusLateGreenRep (q x)
  have hP : Integrable P ν := by
    let φ (x : d → ℝ) := (unitEuclideanShortHeatDensity d x : ℂ)
    have hφ : Integrable φ := (unitEuclideanShortHeatDensity_integrable d).ofReal
    exact integrable_tsum_of_summable_integral_norm_local _
      (fun m : d → ℤ => integrable_unitLattice_translate m φ hφ)
      (summable_integral_norm_unitLattice_translate φ hφ)
  have hR : Integrable R ν := hq.integrable_comp_of_integrable
    (torusLateGreenRep.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hF : Measurable F := hf.comp hq.measurable
  have hIF : Integrable F ν := (integrable_const B).mono' hF.aestronglyMeasurable (ae_of_all _ fun x => hb _)
  have hBF (f₁ : (d → ℝ) → ℂ) (h₁ : Integrable f₁ ν) : Integrable (fun x => f₁ x * F x) ν :=
    (h₁.norm.mul_const B).mono' (h₁.aestronglyMeasurable.mul hF.aestronglyMeasurable)
      (ae_of_all _ fun x => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)))
  have hm (g : UnitAddTorus d → ℂ) (hg : AEStronglyMeasurable g volume) :
      (∫ x, g x) = ∫ x, g (q x) ∂ν := by
    have hg' : AEStronglyMeasurable g (Measure.map q ν) := by rw [hq.map_eq]; exact hg
    calc
      _ = ∫ x, g x ∂Measure.map q ν := congrArg (fun μ => ∫ x, g x ∂μ) hq.map_eq.symm
      _ = _ := integral_map hq.measurable.aemeasurable hg'
  unfold torusGreenPairing
  rw [integral_unitTorusShortHeatLaw_periodized f hf B hb,hm f hf.aestronglyMeasurable,
    hm (fun x => f x * torusLateGreenRep x) (hf.mul torusLateGreenRep.continuous.measurable).aestronglyMeasurable]
  change (1/2:ℂ)*(∫ x, P x*F x ∂ν) - (1/2:ℂ)*(∫ x, F x ∂ν) + (∫ x, F x*R x ∂ν) =
    ∫ x, ((1/2:ℂ)*P x-1/2+R x)*F x ∂ν
  have hh : (fun x => ((1/2:ℂ)*P x-1/2+R x)*F x) =
      fun x => ((1/2:ℂ)*(P x*F x)-(1/2:ℂ)*F x)+R x*F x := by
    funext x; ring
  rw [hh]
  have h1 : Integrable (fun x => (1/2:ℂ)*(P x*F x)-(1/2:ℂ)*F x) ν :=
    ((hBF P hP).const_mul (1/2:ℂ)).sub (hIF.const_mul (1/2:ℂ))
  rw [integral_add h1 (hBF R hR),integral_sub ((hBF P hP).const_mul (1/2:ℂ))
    (hIF.const_mul (1/2:ℂ)),integral_const_mul,integral_const_mul]
  simp only [mul_comm (F _) (R _)]

end Codimension
