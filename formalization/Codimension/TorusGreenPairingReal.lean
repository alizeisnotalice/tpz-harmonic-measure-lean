module
public import Codimension.TorusGreenActualRiesz
public import Codimension.TorusEntropyDuality
public import Codimension.TorusCentralChart
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped InnerProductSpace ENNReal

noncomputable local instance torusGreenPairingRealHaar : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusGreenPairingRealProb : IsProbabilityMeasure
    (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

/-- Pairing the actual lifted real Hessian with a bounded matrix field
equals the corresponding Fourier pairing, and the constant trace term
has integral zero. -/
theorem torusGreenRealHessian_pairing
    (f : UnitAddTorus (Fin 3) → ℝ) (hf : Measurable f) (Bf : ℝ)
    (hBf : ∀ u, ‖f u‖ ≤ Bf)
    (F : Ambient 3 → ℂ)
    (hF : ∀ x : Fin 3 → ℝ, (f (unitTorusQuotient _ x) : ℂ) = F (WithLp.toLp 2 x))
    (hC : ContDiff ℝ 2 F) (C : ℝ)
    (hb : ∀ z, ‖F z‖ ≤ C ∧ ‖fderiv ℝ F z‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ C)
    (M : UnitAddTorus (Fin 3) → Mat3)
    (hm : ∀ i j, Measurable (fun u => M u i j)) (Bm : ℝ)
    (hBm : ∀ u i j, ‖M u i j‖ ≤ Bm) :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    let G := fun z => (torusGreenLiftConvolution F z).re
    let H := fun u i j => -fderiv ℝ (fderiv ℝ G) (unitTorusCentralSection 3 u) (e i) (e j)
    let F₀ := (memLp_bounded_real_to_complex f hf Bf hBf).toLp (fun y => (f y : ℂ))
    let M₀ := fun i j => (memLp_bounded_real_to_complex _ (hm i j) Bm
      (fun u => hBm u i j)).toLp (fun u => (M u i j : ℂ))
    (∀ i j, Integrable (fun u => H u i j)) ∧
    Integrable (fun u => ∑ i, ∑ j, M u i j * H u i j) ∧
    (∫ u, ∑ i, H u i i) = 0 ∧
    (∫ u, ∑ i, ∑ j, M u i j * H u i j) =
      (∫ u, star (F₀ u) * (unitTorusMatrixRiesz M₀) u).re := by
  dsimp only
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let Q := torusGreenLiftConvolution F
  let G (x : Ambient 3) := (Q x).re
  let H (u : UnitAddTorus (Fin 3)) (i j : Fin 3) :=
    -fderiv ℝ (fderiv ℝ G) (unitTorusCentralSection 3 u) (e i) (e j)
  let hLp := memLp_bounded_real_to_complex f hf Bf hBf
  let hMLp (i j : Fin 3) := memLp_bounded_real_to_complex _ (hm i j) Bm (fun u => hBm u i j)
  let Fx := hLp.toLp (fun u => (f u : ℂ))
  let Mx (i j : Fin 3) := (hMLp i j).toLp (fun u => (M u i j : ℂ))
  have hMe : Measurable (fun u => (f u : ℂ)) := Complex.continuous_ofReal.measurable.comp hf
  have hR (i j : Fin 3) := torusGreenConvolution_actual_negative_Hessian_eq_Riesz
    (n:=2) _ hMe F hF hC C hb i j hLp
  choose h hh hLift hL2 using hR
  have hDiff : Differentiable ℝ Q := fun x =>
    (torusGreenLiftConvolution_hasFDerivAt_twice F hC C hb x).1.differentiableAt
  have hDiffD : Differentiable ℝ (fderiv ℝ Q) := fun x =>
    (torusGreenLiftConvolution_hasFDerivAt_twice F hC C hb x).2.differentiableAt
  have hRealFirst : fderiv ℝ G =
      (ContinuousLinearMap.compL ℝ (Ambient 3) ℂ ℝ Complex.reCLM) ∘ fderiv ℝ Q := by
    funext x
    exact (Complex.reCLM.hasFDerivAt.comp x (hDiff x).hasFDerivAt).fderiv
  have hRealSecond (x : Ambient 3) (i j : Fin 3) :
      fderiv ℝ (fderiv ℝ G) x (e i) (e j) =
        (fderiv ℝ (fderiv ℝ Q) x (e i) (e j)).re := by
    rw [hRealFirst,((ContinuousLinearMap.compL ℝ (Ambient 3) ℂ ℝ Complex.reCLM).hasFDerivAt.comp x
      (hDiffD x).hasFDerivAt).fderiv]
    rfl
  have hSec (u : UnitAddTorus (Fin 3)) :
      unitTorusQuotient _ (WithLp.ofLp (unitTorusCentralSection 3 u)) = u := by
    funext i
    exact AddCircle.coe_equivIoc (p := (1:ℝ)) (a := (-1/2:ℝ))
  have hRe (u : UnitAddTorus (Fin 3)) (i j : Fin 3) : (h i j u).re = H u i j := by
    have he := hLift i j (WithLp.ofLp (unitTorusCentralSection 3 u))
    rw [hSec] at he
    change h i j u = -fderiv ℝ (fderiv ℝ Q) (unitTorusCentralSection 3 u) (e i) (e j) at he
    rw [he,Complex.neg_re]
    exact congrArg Neg.neg (hRealSecond _ _ _).symm
  change (∀ i j, Integrable (fun u => H u i j)) ∧
    Integrable (fun u => ∑ i, ∑ j, M u i j * H u i j) ∧
    (∫ u, ∑ i, H u i i) = 0 ∧
    (∫ u, ∑ i, ∑ j, M u i j * H u i j) =
      (∫ u, star (Fx u) * (unitTorusMatrixRiesz Mx) u).re
  have hInt (i j : Fin 3) : Integrable (fun u => h i j u) :=
    (hh i j).integrable (by norm_num)
  have hProd (i j : Fin 3) : Integrable (fun u => star (h i j u) * (M u i j : ℂ)) := by
    have hA := L2.integrable_inner (𝕜:=ℂ) ((hh i j).toLp (h i j)) (Mx i j)
    refine hA.congr ?_
    filter_upwards [(hh i j).coeFn_toLp,(hMLp i j).coeFn_toLp] with u hu hv
    rw [RCLike.inner_apply',hu,hv]
    rfl
  have hProj (i j : Fin 3) :
      (fun u => M u i j * H u i j) =
        fun u => (star (h i j u) * (M u i j : ℂ)).re := by
    funext u
    rw [← hRe]
    simp [Complex.mul_re,mul_comm]
  have hPR (i j : Fin 3) : Integrable (fun u => M u i j * H u i j) := by
    rw [hProj]
    exact Complex.reCLM.integrable_comp (hProd i j)
  have hHR (i j : Fin 3) : Integrable (fun u => H u i j) := by
    simp_rw [← hRe]
    exact Complex.reCLM.integrable_comp (hInt i j)
  have hZero (i j : Fin 3) : (∫ u, H u i j) = 0 := by
    have he : (∫ u, h i j u) = 0 := by
      rw [← integral_congr_ae (hh i j).coeFn_toLp,hL2]
      exact integral_torusRieszComponent_zero i j Fx
    simp_rw [← hRe]
    change (∫ u, Complex.reCLM (h i j u)) = _
    rw [Complex.reCLM.integral_comp_comm (hInt i j),he,map_zero]
  refine ⟨hHR,integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hPR i j,?_,?_⟩
  · rw [integral_finsetSum _ (fun i _ => hHR i i)]
    simp [hZero]
  · have hInner (i j : Fin 3) :
        (∫ u, M u i j * H u i j) =
        (inner ℂ ((hh i j).toLp (h i j)) (Mx i j)).re := by
      rw [hProj,L2.inner_def]
      change (∫ u, Complex.reCLM (star (h i j u) * (M u i j : ℂ))) = _
      rw [Complex.reCLM.integral_comp_comm (hProd i j)]
      apply congrArg Complex.re
      apply integral_congr_ae
      filter_upwards [(hh i j).coeFn_toLp,(hMLp i j).coeFn_toLp] with u hu hv
      rw [RCLike.inner_apply',hu,hv]
      rfl
    have hSum : (∫ u, star (Fx u) * (unitTorusMatrixRiesz Mx) u) =
        inner ℂ Fx (unitTorusMatrixRiesz Mx) := by
      rw [L2.inner_def]
      simp only [RCLike.inner_apply']
      rfl
    rw [hSum,unitTorusMatrixRiesz_inner_contraction,
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hPR i j)]
    have hmap (s : Fin 3 → ℂ) : (∑ j, s j).re = ∑ j, (s j).re :=
      map_sum Complex.reCLM s Finset.univ
    rw [hmap]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hPR i j),hmap]
    apply Finset.sum_congr rfl
    intro j _
    rw [hInner,hL2]

end Codimension
