module
public import Codimension.SpectralEntropyTime
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set
open scoped Matrix

namespace Codimension

/-- Trace-one positive semidefinite masks remain so after averaging against
a probability measure. This applies to a positive heat convolution once
identified with its Fourier multiplier. -/
theorem spectral_average_traceOne_mask {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (M : X → Matrix (Fin 3) (Fin 3) ℝ)
    (hM : ∀ᵐ y ∂ν, (M y).PosSemidef ∧ (M y).trace = 1)
    (hI : ∀ i j, Integrable (fun y => M y i j) ν) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j => ∫ y, M y i j ∂ν
    A.PosSemidef ∧ A.trace = 1 := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j => ∫ y, M y i j ∂ν
  have hH : A.IsHermitian := by
    ext i j
    simp only [A]
    exact integral_congr_ae (hM.mono fun y hy => by
      have hh := congrFun (congrFun hy.1.isHermitian.eq i) j
      simpa only [Matrix.conjTranspose_apply,star_trivial] using hh)
  refine ⟨(Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH,?_⟩),?_⟩
  · intro x
    have hK : (star x) ⬝ᵥ (A *ᵥ x) = ∫ y, (star x) ⬝ᵥ (M y *ᵥ x) ∂ν := by
      simp only [Matrix.mulVec,dotProduct,star_trivial,A,Finset.mul_sum]
      have hinner (i : Fin 3) :
          (∫ y, ∑ j : Fin 3, x i * (M y i j * x j) ∂ν) =
              ∑ j : Fin 3, x i * ((∫ y, M y i j ∂ν) * x j) := by
        rw [integral_finsetSum _ (fun j _ => ((hI i j).mul_const _).const_mul _)]
        simp only [integral_const_mul,integral_mul_const]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
        ((hI i j).mul_const _).const_mul _))]
      simp only [hinner]
    rw [hK]
    exact integral_nonneg_of_ae (hM.mono fun y hy => hy.1.dotProduct_mulVec_nonneg x)
  · change (∑ i, ∫ y, M y i i ∂ν) = 1
    rw [← integral_finsetSum _ (fun i _ => hI i i)]
    trans ∫ _y : X, (1:ℝ) ∂ν
    · exact integral_congr_ae (hM.mono fun _ hy => hy.2)
    · simp

theorem spectral_average_floored_mask {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (M : X → Matrix (Fin 3) (Fin 3) ℝ) {ell : ℝ}
    (hM : ∀ᵐ y ∂ν, (M y).PosSemidef ∧ (M y).trace = 1)
    (hI : ∀ i j, Integrable (fun y => M y i j) ν) (h₀ : 0 ≤ ell) (h₁ : ell < 1) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j => ∫ y, M y i j ∂ν
    let U := spectralFloorMask ell A
    U.PosDef ∧ U.trace = 1 ∧
      (U - ((1-ell)/3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef := by
  obtain ⟨hP,hT⟩ := spectral_average_traceOne_mask ν M hM hI
  exact ⟨spectralFloorMask_posDef hP h₀ h₁,spectralFloorMask_trace hT ell,
    spectralFloorMask_lower hP h₀⟩

end Codimension
