module

public import Codimension.SpectralTraceLine
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace Codimension

noncomputable def matrixConjugate
    (U M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  U * M * Matrix.transpose U

/-- The coordinate definition of `tracePair` is the ordinary matrix trace. -/
theorem tracePair_eq_matrix_trace (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    tracePair M N = Matrix.trace (M * N) := by
  simp [tracePair, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_three]

/-- Orthogonal conjugation preserves the bilinear trace pairing. -/
theorem tracePair_matrixConjugate (U M N : Matrix (Fin 3) (Fin 3) ℝ)
    (hU : Matrix.transpose U * U = (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    tracePair (matrixConjugate U M) (matrixConjugate U N) = tracePair M N := by
  rw [tracePair_eq_matrix_trace, tracePair_eq_matrix_trace]
  have hproduct :
      matrixConjugate U M * matrixConjugate U N =
        U * (M * ((Matrix.transpose U * U) * N)) * Matrix.transpose U := by
    unfold matrixConjugate
    noncomm_ring
  rw [hproduct, hU]
  simp only [one_mul]
  calc
    Matrix.trace (U * (M * N) * Matrix.transpose U) =
        Matrix.trace (Matrix.transpose U * (U * (M * N))) := by
          rw [Matrix.trace_mul_comm]
    _ = Matrix.trace ((Matrix.transpose U * U) * (M * N)) := by
          rw [Matrix.mul_assoc]
    _ = Matrix.trace (M * N) := by rw [hU, one_mul]

/-- The coordinate definition of `traceTriple` is the trace of a triple product. -/
theorem traceTriple_eq_matrix_trace (M N P : Matrix (Fin 3) (Fin 3) ℝ) :
    traceTriple M N P = Matrix.trace (M * N * P) := by
  simp [traceTriple, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- Orthogonal conjugation preserves the trilinear trace contraction. -/
theorem traceTriple_matrixConjugate (U M N P : Matrix (Fin 3) (Fin 3) ℝ)
    (hU : Matrix.transpose U * U = (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    traceTriple (matrixConjugate U M) (matrixConjugate U N) (matrixConjugate U P) =
      traceTriple M N P := by
  rw [traceTriple_eq_matrix_trace, traceTriple_eq_matrix_trace]
  have hproduct :
      matrixConjugate U M * matrixConjugate U N * matrixConjugate U P =
        U * (M * ((Matrix.transpose U * U) * N) * ((Matrix.transpose U * U) * P)) *
          Matrix.transpose U := by
    unfold matrixConjugate
    noncomm_ring
  rw [hproduct, hU]
  simp only [one_mul]
  calc
    Matrix.trace (U * (M * N * P) * Matrix.transpose U) =
        Matrix.trace (Matrix.transpose U * (U * (M * N * P))) := by
          rw [Matrix.trace_mul_comm]
    _ = Matrix.trace ((Matrix.transpose U * U) * (M * N * P)) := by
          rw [← Matrix.mul_assoc]
    _ = Matrix.trace (M * N * P) := by rw [hU, one_mul]

end Codimension
