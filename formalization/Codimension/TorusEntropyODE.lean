module
public import Codimension.TorusMatrixGradientPairing
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal

noncomputable local instance torusEntropyODEHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusEntropyODEHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

/-- The two actual entropy derivatives satisfy the differential inequality
in the manuscript with the bilinear divergence pairing. -/
theorem torus_actual_entropy_deriv_inequality {t : ℝ} (ht : 0 < t)
    (f : UnitAddTorus (Fin 3) → ℝ) (hf : Measurable f) (Bf : ℝ)
    (hBf : ∀ x, ‖f x‖ ≤ Bf) {lo hi : ℝ} (hlo : 0 < lo)
    (hfpos : ∀ x, lo ≤ f x ∧ f x ≤ hi)
    (M : UnitAddTorus (Fin 3) → Mat3)
    (hm : ∀ i j, Measurable (fun y => M y i j)) (Bm : ℝ)
    (hb : ∀ y i j, ‖M y i j‖ ≤ Bm)
    (hM : ∀ y, Matrix.PosSemidef (M y) ∧ Matrix.trace (M y) = 1)
    {ell : ℝ} (he : 0 ≤ ell) (he' : ell < 1) :
    let F₀ := (memLp_bounded_real_to_complex f hf Bf hBf).toLp (fun y => (f y : ℂ))
    let F (s : ℝ) := fun z => (unitTorusHeatLift s F₀ z).re
    let U := torusHeatFloorLift M hm Bm hb ell
    let ν := unitCubeMeasure (Fin 3)
    let P (s : ℝ) := ∫ x, eulerianPairing
      (fun i => fderiv ℝ (U s) (WithLp.toLp 2 x) (EuclideanSpace.basisFun _ ℝ i))
      (fun j => cubeCoordDeriv (F s) j x) ∂ν
    let H (s : ℝ) := ∫ x, F s (WithLp.toLp 2 x) * Real.log (F s (WithLp.toLp 2 x)) ∂ν
    let E (s : ℝ) := ∫ x, F s (WithLp.toLp 2 x) * bellmanPotential gammaR (U s (WithLp.toLp 2 x)) ∂ν
    alphaR * P t + deriv E t ≤ -deriv H t := by
  dsimp only
  let F₀ := (memLp_bounded_real_to_complex f hf Bf hBf).toLp (fun y => (f y : ℂ))
  let F (s : ℝ) := fun z => (unitTorusHeatLift s F₀ z).re
  let U := torusHeatFloorLift M hm Bm hb ell
  let z (x : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 x
  let ν := unitCubeMeasure (Fin 3)
  let g (x : Fin 3 → ℝ) (j : Fin 3) := cubeCoordDeriv (F t) j x
  let G (x : Fin 3 → ℝ) (i : Fin 3) := fderiv ℝ (U t) (z x) (EuclideanSpace.basisFun _ ℝ i)
  let ψ := bellmanPotential gammaR
  let u := U t ∘ z
  let p := F t ∘ z
  let I (x : Fin 3 → ℝ) := ∑ i, (g x i)^2 / p x
  let Q (x : Fin 3 → ℝ) := ∑ i, fderiv ℝ (fderiv ℝ ψ) (u x) (G x i) (G x i)
  let A (x : Fin 3 → ℝ) := p x * Q x + 2 * ∑ i, g x i * cubeCoordDeriv (fun y => ψ (U t y)) i x
  let J (x : Fin 3 → ℝ) := eulerianPairing (G x) (g x)
  have hF : ContDiff ℝ 2 (F t) := Complex.reCLM.contDiff.comp (contDiff_unitTorusHeatLift ht F₀)
  have hU := contDiff_torusHeatFloorLift M hm Bm hb ell ht
  have hz : Continuous z := PiLp.continuous_toLp 2 _
  have hP : Continuous p := hF.continuous.comp hz
  have hp (x : Fin 3 → ℝ) : 0 < p x := by
    change 0 < F t (z x)
    dsimp only [F,F₀]
    rw [unitTorusHeatLift_real_eq_repr ht.le f hf Bf hBf]
    exact hlo.trans_le (torusRealHeatRep_bounds (t := t.toNNReal)
      (by simpa [Real.coe_toNNReal _ ht.le] using ht) f hf Bf hBf hfpos _).1
  have hLc (x : EuclideanSpace ℝ (Fin 3)) : 0 < tracePotential (U t x) := by
    obtain ⟨hpd,htr,hfloor⟩ := torusHeatFloorLift_valid M hm Bm hb he he' ht hM x
    have hc : 0 < (1-ell)/3 := by linarith
    exact (show 0 < 3*((1-ell)/3)^2+((1-ell)/3)^3 by positivity).trans_le
      (spectral_tracePotential_bounds_of_floor _ hpd htr hc hfloor).1
  have hψC : ContDiff ℝ 2 (fun x => ψ (U t x)) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      (contDiffAt_bellmanPotential (hLc x) gammaR).comp x hU.contDiffAt
  have hψ₁ (x : Fin 3 → ℝ) (i : Fin 3) :
      cubeCoordDeriv (fun y => ψ (U t y)) i x = fderiv ℝ ψ (u x) (G x i) := by
    have hpψ : DifferentiableAt ℝ ψ (U t (z x)) :=
      (contDiffAt_bellmanPotential (hLc (z x)) gammaR).differentiableAt (by norm_num)
    have hh := hpψ.hasFDerivAt.comp (z x) ((hU.differentiable (by norm_num) _).hasFDerivAt)
    change fderiv ℝ (ψ ∘ U t) (z x) (EuclideanSpace.basisFun _ ℝ i) = _
    rw [hh.fderiv]
    rfl
  have hineq (x : Fin 3 → ℝ) : 2*alphaR*J x - A x ≤ I x := by
    have hh := eulerian_weighted_frechet (u x) (G x) (g x) (hp x) (hLc (z x))
      (torusHeatFloorLift_bellman_tangent M hm Bm hb he he' ht hM (z x))
    simpa only [J,A,I,Q,hψ₁] using hh
  have hGc (i : Fin 3) : Continuous (fun x => G x i) :=
    ((hU.continuous_fderiv (by norm_num)).comp hz).clm_apply continuous_const
  have hgC (i : Fin 3) : Continuous (fun x => g x i) := continuous_cubeCoordDeriv _ hF i
  have hJ : Integrable J ν := by
    apply continuous_integrable_unitCube
    unfold J eulerianPairing
    exact continuous_finsetSum _ fun j _ => (hgC j).mul
      (continuous_finsetSum _ fun i _ => (continuous_apply j).comp
        ((continuous_apply i).comp (hGc i)))
  have hI : Integrable I ν := continuous_integrable_unitCube
    (continuous_finsetSum _ fun i _ => ((hgC i).pow 2).div hP (fun x => (hp x).ne'))
  have hQ : Continuous Q := by
    apply continuous_finsetSum
    intro i _
    have hψ₂ : Continuous (fun x => fderiv ℝ (fderiv ℝ ψ) (u x)) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      have hh₁ : ContDiffAt ℝ 1 (fderiv ℝ ψ) (u x) :=
        (contDiffAt_bellmanPotential (hLc (z x)) gammaR).fderiv_right (by norm_num)
      have hh₂ : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ ψ)) (u x) := hh₁.fderiv_right (by norm_num)
      exact hh₂.continuousAt.tendsto.comp ((hU.continuous.comp hz).continuousAt (x := x)).tendsto
    exact (hψ₂.clm_apply (hGc i)).clm_apply (hGc i)
  have hA : Integrable A ν := continuous_integrable_unitCube ((hP.mul hQ).add
    (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (hgC i).mul (continuous_cubeCoordDeriv _ hψC i))))
  have hInt := integral_mono ((hJ.const_mul (2*alphaR)).sub hA) hI hineq
  change (∫ x, 2*alphaR*J x - A x ∂ν) ≤ ∫ x, I x ∂ν at hInt
  rw [integral_sub (hJ.const_mul (2*alphaR)) hA,integral_const_mul] at hInt
  have hHd : HasDerivAt (fun s => ∫ x, F s (z x) * Real.log (F s (z x)) ∂ν)
      (-(1/2)*(∫ x, I x ∂ν)) t := torus_heat_deBruijn_actual (n := 2) ht f hf Bf hBf hlo hfpos
  have hEd : HasDerivAt (fun s => ∫ x, F s (z x) * ψ (U s (z x)) ∂ν)
      (-(1/2)*(∫ x, A x ∂ν)) t :=
    torus_weighted_entropy_actual (n := 2) ht f hf Bf hBf M hm Bm hb hM he he' gammaR
  change alphaR*(∫ x, J x ∂ν) + deriv (fun s => ∫ x, F s (z x) * ψ (U s (z x)) ∂ν) t ≤
    -deriv (fun s => ∫ x, F s (z x) * Real.log (F s (z x)) ∂ν) t
  rw [hHd.deriv,hEd.deriv]
  linarith only [hInt]

end Codimension
