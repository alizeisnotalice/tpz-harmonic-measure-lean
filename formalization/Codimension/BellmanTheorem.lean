module

public import Codimension.BellmanTransport
public import Codimension.TraceRotation
import Mathlib.Tactic

@[expose] public section

/-! The full pointwise spectral Bellman inequality of Lemma 4.2. -/

namespace Codimension

open scoped BigOperators Matrix

theorem bellman_pointwise (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : M.PosDef) (htrace : M.trace = 1) (G : Fin 3 → Mat3)
    (hfree : ∀ i, diagonalPart (G i) = 0) (hsymm : ∀ k i j, G k i j = G k j i) :
    BellmanInequalityAt M G := by
  obtain ⟨U, lam, hcol, hU, _, hdiag, hpositive, hlam⟩ :=
    exists_orthogonal_diagonalization M hM htrace
  have hd : matrixConjugate U M = diagonal lam := by
    rw [matrixConjugate, hdiag]
    ext a b
    simp [Matrix.diagonal_apply, diagonal]
  have htr (H : Matrix (Fin 3) (Fin 3) ℝ) : tr2 (matrixConjugate U H) = tr2 H :=
    tracePair_matrixConjugate U H H hU
  have htr₃ : tr3 (matrixConjugate U M) = tr3 M :=
    traceTriple_matrixConjugate U M M M hU
  have hpot : tracePotential (matrixConjugate U M) = tracePotential M := by
    unfold tracePotential
    rw [htr M, htr₃]
  have hfirst (H : Matrix (Fin 3) (Fin 3) ℝ) :
      lineFirst (matrixConjugate U M) (matrixConjugate U H) = lineFirst M H := by
    unfold lineFirst
    rw [tracePair_matrixConjugate U M H hU,
      traceTriple_matrixConjugate U M M H hU]
  have hsecond (H : Matrix (Fin 3) (Fin 3) ℝ) :
      lineSecond (matrixConjugate U M) (matrixConjugate U H) = lineSecond M H := by
    unfold lineSecond
    rw [traceTriple_matrixConjugate U M H H hU, htr H]
  have hL : 0 < tracePotential M := by
    rw [← hpot, hd, tracePotential_diagonal_eq_symmetric_sum lam hlam]
    have h₀ := hpositive 0
    have h₁ := hpositive 1
    have h₂ := hpositive 2
    positivity
  apply (bellman_transport_of_trace_invariants U M G hcol hpot hfirst hsecond hL).mp
  change BellmanInequalityAt (matrixConjugate U M) (rotateTensor U G)
  rw [hd]
  exact bellman_diagonal lam (rotateTensor U G) hpositive hlam
    (rotatedDirections_tracefree hU G hfree) (rotatedDirections_symm U G hsymm)

end Codimension
