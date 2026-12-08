module
public import Codimension.TorusRealGradientFourier
public import Codimension.TorusActualBellman
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Matrix

noncomputable local instance torusMatrixGradientPairingHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusMatrixGradientPairingHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

theorem fderiv_torusHeatFloorLift_entry {d : Type*} [Fintype d]
    (M : UnitAddTorus d → Mat3) (hm : ∀ i j, Measurable (fun y => M y i j))
    (B : ℝ) (hb : ∀ y i j, ‖M y i j‖ ≤ B) (ell : ℝ) {t : ℝ} (ht : 0 < t)
    (x v : EuclideanSpace ℝ d) (i j : Fin 3) :
    fderiv ℝ (torusHeatFloorLift M hm B hb ell t) x v i j =
      ell * fderiv ℝ (torusHeatMaskEntry M hm B hb i j t) x v := by
  let U := torusHeatFloorLift M hm B hb ell t
  let m := torusHeatMaskEntry M hm B hb i j t
  let e : Mat3 →L[ℝ] ℝ := (proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).comp
    (proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → ℝ) i)
  have hU := (contDiff_torusHeatFloorLift M hm B hb ell ht).differentiable (by norm_num) x
  have hmC : ContDiff ℝ 2 m := Complex.reCLM.contDiff.comp (contDiff_unitTorusHeatLift ht _)
  have h₁ := e.hasFDerivAt.comp x hU.hasFDerivAt
  have h₂ := (((hmC.differentiable (by norm_num) x).hasFDerivAt).const_smul ell).add_const
    ((((1-ell)/3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j)
  have hh := congrArg (fun L : EuclideanSpace ℝ d →L[ℝ] ℝ => L v) (h₁.unique h₂)
  exact hh

/-- Evaluate the actual divergence pairing as a finite sum of scalar kernels. -/
theorem torus_actual_matrix_gradient_pair_at_time {t : ℝ} (ht : 0 < t)
    (f : UnitAddTorus (Fin 3) → ℝ) (hf : Measurable f) (Bf : ℝ)
    (hBf : ∀ x, ‖f x‖ ≤ Bf)
    (M : UnitAddTorus (Fin 3) → Mat3)
    (hm : ∀ i j, Measurable (fun y => M y i j)) (Bm : ℝ)
    (hb : ∀ y i j, ‖M y i j‖ ≤ Bm) (ell : ℝ) :
    let F₀ := (memLp_bounded_real_to_complex f hf Bf hBf).toLp (fun y => (f y : ℂ))
    let G₀ := fun i j => (memLp_bounded_real_to_complex _ (hm i j) Bm
      (fun y => hb y i j)).toLp (fun y => (M y i j : ℂ))
    let U := torusHeatFloorLift M hm Bm hb ell
    (∫ x, eulerianPairing
      (fun i => fderiv ℝ (U t) (WithLp.toLp 2 x) (EuclideanSpace.basisFun _ ℝ i))
      (fun j => cubeCoordDeriv (fun z => (unitTorusHeatLift t F₀ z).re) j x)
        ∂unitCubeMeasure (Fin 3)) =
      ell * ∑ j, ∑ i, (torusFourierPairingKernel i j F₀ (G₀ i j) t).re := by
  dsimp only
  let F₀ := (memLp_bounded_real_to_complex f hf Bf hBf).toLp (fun y => (f y : ℂ))
  let g (t : ℝ) := fun z => (unitTorusHeatLift t F₀ z).re
  let U := torusHeatFloorLift M hm Bm hb ell
  let ν := unitCubeMeasure (Fin 3)
  let P (t : ℝ) := ∫ x, eulerianPairing
      (fun i => fderiv ℝ (U t) (WithLp.toLp 2 x) (EuclideanSpace.basisFun _ ℝ i))
      (fun j => cubeCoordDeriv (g t) j x) ∂ν
  let A (i j : Fin 3) (t : ℝ) := ∫ x, cubeCoordDeriv (g t) j x *
    cubeCoordDeriv (torusHeatMaskEntry M hm Bm hb i j t) i x ∂ν
  have hsum : P t = ell*∑ j, ∑ i, A i j t := by
    have hterm (i j : Fin 3) : Integrable (fun x => cubeCoordDeriv (g t) j x *
        cubeCoordDeriv (torusHeatMaskEntry M hm Bm hb i j t) i x) ν := by
      refine continuous_integrable_unitCube ((continuous_cubeCoordDeriv _
        (Complex.reCLM.contDiff.comp (contDiff_unitTorusHeatLift ht F₀)) j).mul
        (continuous_cubeCoordDeriv _ (Complex.reCLM.contDiff.comp
          (contDiff_unitTorusHeatLift ht _)) i))
    have hpoint (x : Fin 3 → ℝ) : eulerianPairing
        (fun i => fderiv ℝ (U t) (WithLp.toLp 2 x) (EuclideanSpace.basisFun _ ℝ i))
        (fun j => cubeCoordDeriv (g t) j x) =
        ell * ∑ j, ∑ i, cubeCoordDeriv (g t) j x *
          cubeCoordDeriv (torusHeatMaskEntry M hm Bm hb i j t) i x := by
      unfold eulerianPairing
      simp_rw [U,fderiv_torusHeatFloorLift_entry M hm Bm hb ell ht,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro i _
      unfold cubeCoordDeriv
      ring
    simp only [P,hpoint,integral_const_mul]
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => hterm i j))]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    exact integral_finsetSum _ (fun i _ => hterm i j)
  change P t = _
  rw [hsum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  symm
  have hh := congrArg Complex.re
    (torusFourierPairingKernel_eq_real_cube (n := 2) ht i j f (fun y => M y i j)
      hf (hm i j) Bf Bm hBf (fun y => hb y i j))
  change _ = ∫ x, cubeCoordDeriv (g t) j x *
    cubeCoordDeriv (torusHeatMaskEntry M hm Bm hb i j t) i x ∂ν
  unfold torusHeatMaskEntry
  simpa only [g,F₀,ν,Complex.ofReal_re] using hh

/-- Exact, time-integrated periodic pairing for the actual scalar heat
and the actual floored matrix heat (the divergence term in (4.6)). -/
theorem torus_actual_matrix_gradient_time_pair
    (f : UnitAddTorus (Fin 3) → ℝ) (hf : Measurable f) (Bf : ℝ)
    (hBf : ∀ x, ‖f x‖ ≤ Bf)
    (M : UnitAddTorus (Fin 3) → Mat3)
    (hm : ∀ i j, Measurable (fun y => M y i j)) (Bm : ℝ)
    (hb : ∀ y i j, ‖M y i j‖ ≤ Bm) (ell : ℝ) :
    let F₀ := (memLp_bounded_real_to_complex f hf Bf hBf).toLp (fun y => (f y : ℂ))
    let G₀ := fun i j => (memLp_bounded_real_to_complex _ (hm i j) Bm
      (fun y => hb y i j)).toLp (fun y => (M y i j : ℂ))
    let U := torusHeatFloorLift M hm Bm hb ell
    let P (t : ℝ) := ∫ x, eulerianPairing
      (fun i => fderiv ℝ (U t) (WithLp.toLp 2 x) (EuclideanSpace.basisFun _ ℝ i))
      (fun j => cubeCoordDeriv (fun z => (unitTorusHeatLift t F₀ z).re) j x)
        ∂unitCubeMeasure (Fin 3)
    IntegrableOn P (Ioi 0) ∧
      (∫ t in Ioi 0, P t) =
        ell*(∑ j, ∑ i,
          (∫ x, star (F₀ x) * (unitAddTorusFourierMultiplier (torusRieszSymbol i j)
             (norm_torusRieszSymbol_le_one i j) (G₀ i j)) x).re) := by
  dsimp only
  let F₀ := (memLp_bounded_real_to_complex f hf Bf hBf).toLp (fun y => (f y : ℂ))
  let g (t : ℝ) := fun z => (unitTorusHeatLift t F₀ z).re
  let U := torusHeatFloorLift M hm Bm hb ell
  let ν := unitCubeMeasure (Fin 3)
  let P (t : ℝ) := ∫ x, eulerianPairing
      (fun i => fderiv ℝ (U t) (WithLp.toLp 2 x) (EuclideanSpace.basisFun _ ℝ i))
      (fun j => cubeCoordDeriv (g t) j x) ∂ν
  let A (i j : Fin 3) (t : ℝ) := ∫ x, cubeCoordDeriv (g t) j x *
    cubeCoordDeriv (torusHeatMaskEntry M hm Bm hb i j t) i x ∂ν
  have hA (i j : Fin 3) := torus_real_cube_gradient_time_pair i j f (fun y => M y i j)
    hf (hm i j) Bf Bm hBf (fun y => hb y i j)
  have hAi (i j : Fin 3) : IntegrableOn (A i j) (Ioi 0) := (hA i j).1
  have ht (t : ℝ) (ht : 0 < t) : P t = ell*∑ j, ∑ i, A i j t := by
    have hterm (i j : Fin 3) : Integrable (fun x => cubeCoordDeriv (g t) j x *
        cubeCoordDeriv (torusHeatMaskEntry M hm Bm hb i j t) i x) ν := by
      refine continuous_integrable_unitCube ((continuous_cubeCoordDeriv _
        (Complex.reCLM.contDiff.comp (contDiff_unitTorusHeatLift ht F₀)) j).mul
        (continuous_cubeCoordDeriv _ (Complex.reCLM.contDiff.comp
          (contDiff_unitTorusHeatLift ht _)) i))
    have hpoint (x : Fin 3 → ℝ) : eulerianPairing
        (fun i => fderiv ℝ (U t) (WithLp.toLp 2 x) (EuclideanSpace.basisFun _ ℝ i))
        (fun j => cubeCoordDeriv (g t) j x) =
        ell * ∑ j, ∑ i, cubeCoordDeriv (g t) j x *
          cubeCoordDeriv (torusHeatMaskEntry M hm Bm hb i j t) i x := by
      unfold eulerianPairing
      simp_rw [U,fderiv_torusHeatFloorLift_entry M hm Bm hb ell ht,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro i _
      unfold cubeCoordDeriv
      ring
    simp only [P,hpoint,integral_const_mul]
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => hterm i j))]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    exact integral_finsetSum _ (fun i _ => hterm i j)
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have he : (fun t => ell*∑ j, ∑ i, A i j t) =ᵐ[μ] P :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi).mono fun t hs =>
      (ht t hs).symm
  have hsum (j : Fin 3) : Integrable (fun t => ∑ i, A i j t) μ :=
    integrable_finsetSum _ (fun i _ => hAi i j)
  refine ⟨((integrable_finsetSum _ (fun j _ => hsum j)).const_mul ell).congr he,?_⟩
  change (∫ t, P t ∂μ) = _
  rw [← integral_congr_ae he,integral_const_mul,integral_finsetSum _ (fun j _ => hsum j)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun i _ => hAi i j)]
  exact Finset.sum_congr rfl (fun i _ => (hA i j).2)

end Codimension
