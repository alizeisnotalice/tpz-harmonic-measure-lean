module
public import Codimension.TorusComplexFourierIBP
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set
open scoped ENNReal ComplexConjugate InnerProductSpace

noncomputable local instance torusGreenHessianSpectralHaarSpace : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusGreenHessianSpectralHaarProb :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

theorem mFourierCoeff_torusRieszComponent {d : Type*} [Fintype d]
    (i j : d) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (k : d → ℤ) :
    UnitAddTorus.mFourierCoeff (unitAddTorusFourierMultiplier
      (torusRieszSymbol i j) (norm_torusRieszSymbol_le_one i j) f) k =
      torusRieszSymbol i j k * UnitAddTorus.mFourierCoeff f k := by
  simpa only [UnitAddTorus.mFourierBasis_repr] using
    mFourierBasis_repr_unitAddTorusFourierMultiplier
      (torusRieszSymbol i j) (norm_torusRieszSymbol_le_one i j) f k

theorem torusGreen_negativeMixedHessian_eq_Riesz_of_coefficients {d : Type*} [Fintype d]
    (i j : d) (f g H : Lp ℂ 2 (volume : Measure (UnitAddTorus d)))
    (hg : ∀ k, UnitAddTorus.mFourierCoeff g k =
      ((multiTorusFrequencySq k : ℂ)⁻¹) * UnitAddTorus.mFourierCoeff f k)
    (hH : ∀ k, UnitAddTorus.mFourierCoeff H k =
      (((torusRealFrequency k i * torusRealFrequency k j : ℝ) : ℂ)) *
        UnitAddTorus.mFourierCoeff g k) :
    H = unitAddTorusFourierMultiplier (torusRieszSymbol i j)
      (norm_torusRieszSymbol_le_one i j) f := by
  apply UnitAddTorus.mFourierBasis.repr.injective
  apply Subtype.ext
  funext k
  rw [UnitAddTorus.mFourierBasis_repr,UnitAddTorus.mFourierBasis_repr,hH,hg,
    mFourierCoeff_torusRieszComponent]
  simp only [torusRieszSymbol,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv,mul_assoc]

theorem torusRieszComponent_inner_swap {d : Type*} [Fintype d]
    (i j : d) (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    inner ℂ (unitAddTorusFourierMultiplier (torusRieszSymbol i j)
      (norm_torusRieszSymbol_le_one i j) f) g =
    inner ℂ f (unitAddTorusFourierMultiplier (torusRieszSymbol i j)
      (norm_torusRieszSymbol_le_one i j) g) := by
  let N := unitAddTorusFourierMultiplier (torusRieszSymbol i j) (norm_torusRieszSymbol_le_one i j)
  have hh (a b : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
      inner ℂ a b = ∑' k, conj (UnitAddTorus.mFourierCoeff a k) * UnitAddTorus.mFourierCoeff b k := by
    rw [L2.inner_def]
    simp only [RCLike.inner_apply']
    exact (UnitAddTorus.hasSum_prod_mFourierCoeff a b).tsum_eq.symm
  rw [hh (N f) g,hh f (N g)]
  apply tsum_congr
  intro k
  dsimp only [N]
  rw [mFourierCoeff_torusRieszComponent,mFourierCoeff_torusRieszComponent,map_mul]
  simp only [torusRieszSymbol,Complex.conj_ofReal]
  ring

/-- Convert the cube's mixed integration by parts into the actual
Fourier coefficient of the lifted torus fields. -/
theorem mFourierCoeff_of_cube_mixed_derivatives {n : ℕ}
    (i j : Fin (n+1)) (f d h : UnitAddTorus (Fin (n+1)) → ℂ)
    (hf : Measurable f) (hd : Measurable d) (hh : Measurable h)
    (B : ℝ) (hb : ∀ x, ‖f x‖ ≤ B ∧ ‖d x‖ ≤ B ∧ ‖h x‖ ≤ B)
    (hF : ∀ (y : Fin n → ℝ) (s : ℝ), s ∈ Icc 0 1 →
      HasDerivAt (fun u => f (unitTorusQuotient _ (j.insertNth u y)))
        (d (unitTorusQuotient _ (j.insertNth s y))) s)
    (hDD : ∀ (y : Fin n → ℝ) (s : ℝ), s ∈ Icc 0 1 →
      HasDerivAt (fun u => d (unitTorusQuotient _ (i.insertNth u y)))
        (h (unitTorusQuotient _ (i.insertNth s y))) s)
    (k : Fin (n+1) → ℤ) :
    UnitAddTorus.mFourierCoeff h k =
      -((torusRealFrequency k i*torusRealFrequency k j : ℝ):ℂ)*UnitAddTorus.mFourierCoeff f k := by
  let q := unitTorusQuotient (Fin (n+1))
  let W := UnitAddTorus.mFourier (-k)
  let ν := unitCubeMeasure (Fin (n+1))
  have hq : MeasurePreserving q ν volume := measurePreserving_unitTorusQuotient _
  have hW (x : UnitAddTorus (Fin (n+1))) : ‖W x‖ ≤ 1 :=
    (W.norm_coe_le_norm x).trans_eq UnitAddTorus.mFourier_norm
  have hI (a : UnitAddTorus (Fin (n+1)) → ℂ) (ha : Measurable a)
      (hab : ∀ x, ‖a x‖ ≤ B) : Integrable (fun x => a (q x)*W (q x)) ν := by
    refine (integrable_const B).mono'
      ((ha.mul W.continuous.measurable).comp hq.measurable).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hW _)).trans (hab _)
  have hc (a : UnitAddTorus (Fin (n+1)) → ℂ) (ha : Measurable a) :
      UnitAddTorus.mFourierCoeff a k = ∫ x, a (q x)*W (q x) ∂ν := by
    let P (x : UnitAddTorus (Fin (n+1))) := a x*W x
    have hp : AEStronglyMeasurable P (Measure.map q ν) := by
      rw [hq.map_eq]
      exact (ha.mul W.continuous.measurable).aestronglyMeasurable
    calc
      _ = ∫ y, P y := by simp only [UnitAddTorus.mFourierCoeff,smul_eq_mul,P,W,mul_comm]
      _ = ∫ y, P y ∂Measure.map q ν := congrArg (fun μ => ∫ y, P y ∂μ) hq.map_eq.symm
      _ = _ := integral_map hq.measurable.aemeasurable hp
  rw [hc h hh,hc f hf]
  exact cubeFourier_mixed_ibp k i j (f ∘ q) (d ∘ q) (h ∘ q)
    (hI f hf (fun x => (hb x).1)) (hI d hd (fun x => (hb x).2.1))
    (hI h hh (fun x => (hb x).2.2)) hF hDD
    (fun y => congrArg f (unitTorusQuotient_insertNth_one_eq_zero j y))
    (fun y => congrArg d (unitTorusQuotient_insertNth_one_eq_zero i y))

/-- The derivative pairing against a constant mask vanishes exactly. -/
theorem integral_torusRieszComponent_zero {d : Type*} [Fintype d]
    (i j : d) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    (∫ x, (unitAddTorusFourierMultiplier (torusRieszSymbol i j)
      (norm_torusRieszSymbol_le_one i j) f) x) = 0 := by
  have h := mFourierCoeff_torusRieszComponent i j f (0 : d → ℤ)
  simpa only [UnitAddTorus.mFourierCoeff,neg_zero,UnitAddTorus.mFourier_zero,ContinuousMap.one_apply,one_smul,
    torusRieszSymbol_zero,zero_mul] using h

/-- Contract all mixed Hessian entries against the mask and shift the
self-adjoint Riesz operators from the density to that mask. -/
theorem unitTorusMatrixRiesz_inner_contraction {d : Type*} [Fintype d]
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d)))
    (M : d → d → Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    inner ℂ f (unitTorusMatrixRiesz M) =
      ∑ i, ∑ j, inner ℂ (unitAddTorusFourierMultiplier (torusRieszSymbol i j)
        (norm_torusRieszSymbol_le_one i j) f) (M i j) := by
  simp only [unitTorusMatrixRiesz,inner_sum,torusRieszComponent_inner_swap]

end Codimension
