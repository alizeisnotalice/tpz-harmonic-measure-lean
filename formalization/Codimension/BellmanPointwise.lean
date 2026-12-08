module

public import Codimension.SpectralBlockZero
public import Codimension.SpectralRotation
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

@[expose] public section

/-! Directional form of the three-dimensional pointwise Bellman inequality. -/

namespace Codimension

open scoped BigOperators Matrix

def BellmanInequalityAt (M : Mat3) (G : Fin 3 → Mat3) : Prop :=
  (∑ j, (alphaR * (∑ i, G i i j) -
    deriv (fun t : ℝ => bellmanPotential gammaR (M + t • G j)) 0) ^ 2) ≤
    ∑ i, deriv (deriv (fun t : ℝ => bellmanPotential gammaR (M + t • G i))) 0

theorem bellman_diagonal
    (lam : Fin 3 → ℝ) (G : Fin 3 → Mat3)
    (hpos : ∀ i, 0 < lam i) (htrace : ∑ i, lam i = 1)
    (hfree : ∀ i, diagonalPart (G i) = 0)
    (hsymm : ∀ k i j, G k i j = G k j i) :
    BellmanInequalityAt (diagonal lam) G := by
  have hL : 0 < tracePotential (diagonal lam) := by
    rw [tracePotential_diagonal_eq_symmetric_sum lam htrace]
    have h₀ := hpos 0
    have h₁ := hpos 1
    have h₂ := hpos 2
    positivity
  have hD (j : Fin 3) :=
    (bellmanPotential_hasDerivAt_zero gammaR lam (G j) hL).deriv
  have hD2 (i : Fin 3) :=
    (bellmanPotential_second_hasDerivAt_zero gammaR lam (G i) hL).deriv
  unfold BellmanInequalityAt
  simp_rw [hD, hD2]
  exact spectral_diagonal_of_block_zero spectralBlockZero
    lam G hpos htrace hfree hsymm

/-- A positive definite trace-one matrix admits orthogonal diagonalization
with a positive trace-one eigenvalue triple. -/
theorem exists_orthogonal_diagonalization (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : M.PosDef) (htrace : M.trace = 1) :
    ∃ (U : Matrix (Fin 3) (Fin 3) ℝ) (lam : Fin 3 → ℝ),
      HasOrthonormalColumns U ∧
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      U * M * Uᵀ = Matrix.diagonal lam ∧
      (∀ i, 0 < lam i) ∧ ∑ i, lam i = 1 := by
  let V : unitary (Matrix (Fin 3) (Fin 3) ℝ) := hM.isHermitian.eigenvectorUnitary
  let U : Matrix (Fin 3) (Fin 3) ℝ := ((V : Matrix (Fin 3) (Fin 3) ℝ))ᵀ
  have hstar : star (V : Matrix (Fin 3) (Fin 3) ℝ) = U :=
    Matrix.conjTranspose_eq_transpose_of_trivial _
  have hVtrans : Uᵀ = (V : Matrix (Fin 3) (Fin 3) ℝ) := Matrix.transpose_transpose _
  have h1 : Uᵀ * U = 1 := by rw [hVtrans, ← hstar]; exact Unitary.coe_mul_star_self V
  have h2 : U * Uᵀ = 1 := by rw [hVtrans, ← hstar]; exact Unitary.coe_star_mul_self V
  refine ⟨U, hM.isHermitian.eigenvalues, ?_, h1, h2, ?_, hM.eigenvalues_pos, ?_⟩
  · intro j k
    have hh := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A j k) h1
    simpa [Matrix.mul_apply, Matrix.one_apply] using hh
  · have hd := hM.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hd
    change star (V : Matrix (Fin 3) (Fin 3) ℝ) * M * (V : Matrix (Fin 3) (Fin 3) ℝ) = _ at hd
    simpa only [hstar, hVtrans, RCLike.ofReal_real_eq_id, Function.id_comp] using hd
  · have hd := hM.isHermitian.trace_eq_sum_eigenvalues
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hd.symm.trans htrace

end Codimension
