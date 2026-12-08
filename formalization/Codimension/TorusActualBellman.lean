module
public import Codimension.TorusActualWeightedEntropy
public import Codimension.EulerianBellman
import Mathlib.Tactic

@[expose] public section
open MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal

noncomputable local instance torusActualBellmanHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusActualBellmanHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

/-- Differentiating the matrix trace and symmetry constraints of a smooth lift. -/
theorem fderiv_matrix_constraints {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : E → Mat3) (hU : Differentiable ℝ U)
    (htr : ∀ x, Matrix.trace (U x) = 1) (hsymm : ∀ x i j, U x i j = U x j i)
    (x v : E) :
    diagonalPart (fderiv ℝ U x v) = 0 ∧
      ∀ i j, fderiv ℝ U x v i j = fderiv ℝ U x v j i := by
  let e (i j : Fin 3) : Mat3 →L[ℝ] ℝ :=
    (proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).comp
      (proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → ℝ) i)
  let T : Mat3 →L[ℝ] ℝ := ∑ i, e i i
  have hT : T ∘ U = fun _ => 1 := by
    funext w
    change (∑ i, e i i) (U w) = 1
    simpa only [sum_apply,e,ContinuousLinearMap.comp_apply,proj_apply,Matrix.trace,Matrix.diag] using htr w
  have hd := T.hasFDerivAt.comp x (hU x).hasFDerivAt
  rw [hT] at hd
  have hdv := congrArg (fun L : E →L[ℝ] ℝ => L v) (hd.unique (hasFDerivAt_const 1 x))
  have heq (i j : Fin 3) : e i j ∘ U = e j i ∘ U := funext fun y => hsymm y i j
  constructor
  · change T (fderiv ℝ U x v) = 0 at hdv
    simpa only [T,sum_apply,e,ContinuousLinearMap.comp_apply,proj_apply,diagonalPart] using hdv
  · intro i j
    have hl := (e i j).hasFDerivAt.comp x (hU x).hasFDerivAt
    rw [heq] at hl
    exact congrArg (fun L : E →L[ℝ] ℝ => L v)
      (hl.unique ((e j i).hasFDerivAt.comp x (hU x).hasFDerivAt))

/-- The actual heat-mask coordinate derivatives meet all tangent constraints
of the Bellman inequality. -/
theorem torusHeatFloorLift_bellman_tangent (M : UnitAddTorus (Fin 3) → Mat3)
    (hm : ∀ i j, Measurable (fun y => M y i j)) (B : ℝ)
    (hb : ∀ y i j, ‖M y i j‖ ≤ B) {ell t : ℝ} (he : 0 ≤ ell) (he' : ell < 1)
    (ht : 0 < t) (hM : ∀ y, Matrix.PosSemidef (M y) ∧ Matrix.trace (M y) = 1)
    (x : EuclideanSpace ℝ (Fin 3)) :
    let U := torusHeatFloorLift M hm B hb ell t
    BellmanInequalityAt (U x) (fun i => fderiv ℝ U x (EuclideanSpace.basisFun _ ℝ i)) := by
  dsimp only
  let U := torusHeatFloorLift M hm B hb ell t
  have hp (z : _) := (torusHeatFloorLift_valid M hm B hb he he' ht hM z).1
  have htr (z : _) := (torusHeatFloorLift_valid M hm B hb he he' ht hM z).2.1
  have hsym (z : _) (i j : Fin 3) : U z i j = U z j i := by
    exact congrFun (congrFun (hp z).isHermitian.eq j) i
  have hU := (contDiff_torusHeatFloorLift M hm B hb ell ht).differentiable (by norm_num)
  have hc (i : Fin 3) := fderiv_matrix_constraints U hU htr hsym x (EuclideanSpace.basisFun _ ℝ i)
  exact bellman_pointwise (U x) (hp x) (htr x) _ (fun i => (hc i).1) (fun k => (hc k).2)

/-- Pointwise (4.6) weighted by a positive density, in unnormalized
coordinate gradients so that the spectral pairing is bilinear. -/
theorem eulerian_weighted_frechet (M : Mat3) (G : Fin 3 → Mat3) (g : Fin 3 → ℝ)
    {F : ℝ} (hF : 0 < F) (hL : 0 < tracePotential M)
    (hbellman : BellmanInequalityAt M G) :
    2*alphaR*eulerianPairing G g -
      (F*(∑ i, fderiv ℝ (fderiv ℝ (bellmanPotential gammaR)) M (G i) (G i)) +
        2*∑ i, g i * fderiv ℝ (bellmanPotential gammaR) M (G i)) ≤
      ∑ i, (g i)^2/F := by
  have h := eulerian_bellman_of_pointwise M G (fun i => g i/F) hbellman
  have hh := mul_le_mul_of_nonneg_left h hF.le
  unfold eulerianPairing eulerianEnergy eulerianFisher at hh
  unfold eulerianPairing
  simp_rw [← (frechet_bellmanPotential_matrixLine gammaR M _ hL).1,
    ← (frechet_bellmanPotential_matrixLine gammaR M _ hL).2] at hh
  have he (a b : ℝ) : F * (a/F*b) = a*b := by field_simp
  have hs (a : ℝ) : F * (a/F)^2 = a^2/F := by field_simp
  have hsum (b : Fin 3 → ℝ) : F*(∑ i, g i/F*b i) = ∑ i, g i*b i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => he _ _
  calc
    _ = F * (2 * alphaR * (∑ j, (g j/F) * (∑ i, G i i j)) -
      ((∑ i, fderiv ℝ (fderiv ℝ (bellmanPotential gammaR)) M (G i) (G i)) +
        2 * ∑ i, (g i/F) * fderiv ℝ (bellmanPotential gammaR) M (G i))) := by
        rw [mul_sub,mul_add,← mul_assoc F 2, mul_comm F 2,mul_assoc 2 F,
          ← mul_assoc F (2*alphaR),mul_comm F (2*alphaR),mul_assoc (2*alphaR) F,hsum,hsum]
    _ ≤ F * (∑ i, (g i/F)^2) := hh
    _ = _ := by simp only [Finset.mul_sum,hs]

end Codimension
