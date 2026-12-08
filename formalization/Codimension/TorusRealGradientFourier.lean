module
public import Codimension.TorusPairingParseval
import Mathlib.Tactic

@[expose] public section
open MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal

noncomputable local instance torusRealGradientFourierHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusRealGradientFourierHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance torusRealGradientFourierHaarInvariant : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

namespace Codimension

theorem unitTorusHeatLift_im_eq_zero {d : Type*} [Fintype d] {t : ℝ} (ht : 0 < t)
    (f : UnitAddTorus d → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B)
    (x : EuclideanSpace ℝ d) :
    (unitTorusHeatLift t ((memLp_bounded_real_to_complex f hf B hB).toLp
      (fun y => (f y : ℂ))) x).im = 0 := by
  let g := (memLp_bounded_real_to_complex f hf B hB).toLp (fun y => (f y : ℂ))
  let R := unitAddTorusHeatFourierRepresentative multiTorusFrequencySq ((t:ℝ)/2) g
  have h := unitTorusBrownian_continuous_ae_eq (t := t.toNNReal)
    (by simpa [Real.coe_toNNReal _ ht.le] using ht) (fun y => (f y : ℂ))
    (Complex.continuous_ofReal.measurable.comp hf) B
    (fun y => by simpa only [Complex.norm_real] using hB y)
    (memLp_bounded_real_to_complex f hf B hB)
  simp only [Real.coe_toNNReal t ht.le] at h
  have hR : ∀ᵐ y ∂(volume : Measure (UnitAddTorus d)), (R y).im ∈ ({0} : Set ℝ) := by
    filter_upwards [h] with y hy
    change (R y).im = 0
    change R y = ∫ z, (f (y-z) : ℂ) ∂unitTorusBrownianLaw d t.toNNReal at hy
    rw [hy,integral_complex_ofReal,Complex.ofReal_im]
  exact continuous_mem_closed_of_ae volume
    (Complex.continuous_im.comp (ContinuousMap.continuous _)) isClosed_singleton hR _

theorem torusHeatGradientRep_eq_ofReal {d : Type*} [Fintype d] {t : ℝ} (ht : 0 < t)
    (f : UnitAddTorus d → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B)
    (i : d) (x : EuclideanSpace ℝ d) :
    let g := (memLp_bounded_real_to_complex f hf B hB).toLp (fun y => (f y : ℂ))
    torusHeatGradientRep t g i (fun j => (x j : UnitAddCircle)) =
      (fderiv ℝ (fun z => (unitTorusHeatLift t g z).re) x
        (EuclideanSpace.basisFun d ℝ i) : ℂ) := by
  dsimp only
  let g := (memLp_bounded_real_to_complex f hf B hB).toLp (fun y => (f y : ℂ))
  rw [torusHeatGradientRep_lift ht]
  let b := EuclideanSpace.basisFun d ℝ i
  have hD := ((contDiff_unitTorusHeatLift ht g).differentiable (by norm_num) x).hasFDerivAt
  have hRe := Complex.reCLM.hasFDerivAt.comp x hD
  have hIm := Complex.imCLM.hasFDerivAt.comp x hD
  have heq : (fun z => (unitTorusHeatLift t g z).im) = (fun _ => 0) :=
    funext (unitTorusHeatLift_im_eq_zero ht f hf B hB)
  change HasFDerivAt (fun z => (unitTorusHeatLift t g z).im)
    (Complex.imCLM.comp (fderiv ℝ (unitTorusHeatLift t g) x)) x at hIm
  rw [heq] at hIm
  have hv := congrArg (fun L : EuclideanSpace ℝ d →L[ℝ] ℝ => L b)
    (hIm.unique (hasFDerivAt_const 0 x))
  change (fderiv ℝ (unitTorusHeatLift t g) x b).im = 0 at hv
  apply Complex.ext
  · change (fderiv ℝ (unitTorusHeatLift t g) x b).re =
      fderiv ℝ (Complex.reCLM ∘ unitTorusHeatLift t g) x b
    rw [hRe.fderiv]
    rfl
  · simpa using hv

/-- Identifies a real mixed-gradient product on the fundamental cube with the
exact Fourier pairing, without neglecting the conjugation or zero mode. -/
theorem torusFourierPairingKernel_eq_real_cube {n : ℕ} {t : ℝ} (ht : 0 < t)
    (i j : Fin (n+1)) (f g : UnitAddTorus (Fin (n+1)) → ℝ)
    (hf : Measurable f) (hg : Measurable g) (Bf Bg : ℝ)
    (hBf : ∀ x, ‖f x‖ ≤ Bf) (hBg : ∀ x, ‖g x‖ ≤ Bg) :
    let F := (memLp_bounded_real_to_complex f hf Bf hBf).toLp (fun y => (f y : ℂ))
    let G := (memLp_bounded_real_to_complex g hg Bg hBg).toLp (fun y => (g y : ℂ))
    torusFourierPairingKernel i j F G t =
      (↑((∫ x, cubeCoordDeriv (fun z => (unitTorusHeatLift t F z).re) j x *
        cubeCoordDeriv (fun z => (unitTorusHeatLift t G z).re) i x
          ∂unitCubeMeasure (Fin (n+1))) : ℝ) : ℂ) := by
  dsimp only
  let F := (memLp_bounded_real_to_complex f hf Bf hBf).toLp (fun y => (f y : ℂ))
  let G := (memLp_bounded_real_to_complex g hg Bg hBg).toLp (fun y => (g y : ℂ))
  rw [torusFourierPairingKernel_eq_gradient_pair ht]
  let funC := fun y => star (torusHeatGradientRep t F j y) * torusHeatGradientRep t G i y
  change (∫ y, funC y) = _
  have hp := measurePreserving_unitTorusQuotient (Fin (n+1))
  have hcont : Continuous funC := (continuous_star.comp (ContinuousMap.continuous _)).mul
    (ContinuousMap.continuous _)
  have hmap : (∫ y, funC y) =
      ∫ x, funC (unitTorusQuotient (Fin (n+1)) x) ∂unitCubeMeasure (Fin (n+1)) := by
    calc
      _ = ∫ y, funC y ∂Measure.map (unitTorusQuotient (Fin (n+1))) (unitCubeMeasure (Fin (n+1))) :=
        congrArg (fun μ => ∫ y, funC y ∂μ) hp.map_eq.symm
      _ = _ := integral_map_of_stronglyMeasurable hp.measurable hcont.stronglyMeasurable
  rw [hmap,← integral_complex_ofReal]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have h₁ := torusHeatGradientRep_eq_ofReal ht f hf Bf hBf j (WithLp.toLp 2 x)
  have h₂ := torusHeatGradientRep_eq_ofReal ht g hg Bg hBg i (WithLp.toLp 2 x)
  change torusHeatGradientRep t F j (unitTorusQuotient _ x) = _ at h₁
  change torusHeatGradientRep t G i (unitTorusQuotient _ x) = _ at h₂
  change star (torusHeatGradientRep t F j (unitTorusQuotient _ x)) *
    torusHeatGradientRep t G i (unitTorusQuotient _ x) = _
  rw [h₁,h₂]
  simp [cubeCoordDeriv,Complex.ofReal_mul]

/-- The real mixed-gradient product is absolutely time integrable and has
the exact Riesz multiplier as its time integral. -/
theorem torus_real_cube_gradient_time_pair {n : ℕ}
    (i j : Fin (n+1)) (f g : UnitAddTorus (Fin (n+1)) → ℝ)
    (hf : Measurable f) (hg : Measurable g) (Bf Bg : ℝ)
    (hBf : ∀ x, ‖f x‖ ≤ Bf) (hBg : ∀ x, ‖g x‖ ≤ Bg) :
    let F := (memLp_bounded_real_to_complex f hf Bf hBf).toLp (fun y => (f y : ℂ))
    let G := (memLp_bounded_real_to_complex g hg Bg hBg).toLp (fun y => (g y : ℂ))
    let P (t : ℝ) := ∫ x, cubeCoordDeriv (fun z => (unitTorusHeatLift t F z).re) j x *
      cubeCoordDeriv (fun z => (unitTorusHeatLift t G z).re) i x ∂unitCubeMeasure (Fin (n+1))
    IntegrableOn P (Set.Ioi 0) ∧
      (∫ t in Set.Ioi 0, P t) =
        (∫ x, star (F x) *
          (unitAddTorusFourierMultiplier (torusRieszSymbol i j)
            (norm_torusRieszSymbol_le_one i j) G) x).re := by
  dsimp only
  let F := (memLp_bounded_real_to_complex f hf Bf hBf).toLp (fun y => (f y : ℂ))
  let G := (memLp_bounded_real_to_complex g hg Bg hBg).toLp (fun y => (g y : ℂ))
  let P (t : ℝ) := ∫ x, cubeCoordDeriv (fun z => (unitTorusHeatLift t F z).re) j x *
    cubeCoordDeriv (fun z => (unitTorusHeatLift t G z).re) i x ∂unitCubeMeasure (Fin (n+1))
  let ν := (volume : Measure ℝ).restrict (Set.Ioi 0)
  have hp : (fun t => (torusFourierPairingKernel i j F G t).re) =ᵐ[ν] P := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    simpa only [Complex.ofReal_re] using congrArg Complex.re
      (torusFourierPairingKernel_eq_real_cube ht i j f g hf hg Bf Bg hBf hBg)
  have hi := integrableOn_torusFourierPairingKernel i j F G
  refine ⟨(Complex.reCLM.integrable_comp hi).congr hp,?_⟩
  change (∫ t, P t ∂ν) = _
  rw [← integral_congr_ae hp]
  have hr := Complex.reCLM.integral_comp_comm hi
  change (∫ a, (torusFourierPairingKernel i j F G a).re ∂ν) =
    (∫ a, torusFourierPairingKernel i j F G a ∂ν).re at hr
  rw [hr,integral_torusFourierPairingKernel]
  rfl

end Codimension
