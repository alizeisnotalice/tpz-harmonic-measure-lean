module

public import Codimension.SpectralTraceLine
public import Codimension.SpectralRotation
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic

@[expose] public section

/-! Mixing the direction index in the Bellman differential and Hessian. -/

namespace Codimension

open scoped BigOperators Matrix

noncomputable def mixDirections (U : Matrix (Fin 3) (Fin 3) ℝ)
    (G : Fin 3 → Mat3) (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun a b => ∑ j, U i j * G j a b

theorem rotateTensor_eq_conjugate_mix (U : Matrix (Fin 3) (Fin 3) ℝ)
    (G : Fin 3 → Mat3) (i : Fin 3) :
    (rotateTensor U G i : Matrix (Fin 3) (Fin 3) ℝ) = U * mixDirections U G i * Uᵀ := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rotateTensor, mixDirections,
    Fin.sum_univ_three]
  ring

theorem diagonalPart_mixDirections (U : Matrix (Fin 3) (Fin 3) ℝ)
    (G : Fin 3 → Mat3) (i : Fin 3) :
    diagonalPart (mixDirections U G i) = ∑ j, U i j * diagonalPart (G j) := by
  unfold diagonalPart mixDirections
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem isSymm_mixDirections (U : Matrix (Fin 3) (Fin 3) ℝ)
    (G : Fin 3 → Mat3) (hsymm : ∀ k a b, G k a b = G k b a) (i : Fin 3) :
    (mixDirections U G i).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, mixDirections, hsymm]

theorem lineFirst_mixDirections (U : Matrix (Fin 3) (Fin 3) ℝ)
    (M : Mat3) (G : Fin 3 → Mat3) (i : Fin 3) :
    lineFirst M (mixDirections U G i) = ∑ j, U i j * lineFirst M (G j) := by
  simp only [lineFirst, tracePair, traceTriple, mixDirections, Fin.sum_univ_three]
  ring

noncomputable def lineSecondPair (M H K : Mat3) : ℝ :=
  traceTriple M H K - tracePair H K

theorem lineSecond_mixDirections (U : Matrix (Fin 3) (Fin 3) ℝ)
    (M : Mat3) (G : Fin 3 → Mat3) (i : Fin 3) :
    lineSecond M (mixDirections U G i) =
      ∑ j, ∑ k, (U i j * U i k) * lineSecondPair M (G j) (G k) := by
  simp only [lineSecond, lineSecondPair, tracePair, traceTriple, tr2, mixDirections, Fin.sum_univ_three]
  ring

theorem lineSecond_sum_mixDirections {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : HasOrthonormalColumns U) (M : Mat3) (G : Fin 3 → Mat3) :
    (∑ i, lineSecond M (mixDirections U G i)) = ∑ i, lineSecond M (G i) := by
  simp_rw [lineSecond_mixDirections]
  exact orthonormal_contraction hU (fun j k => lineSecondPair M (G j) (G k))

end Codimension
