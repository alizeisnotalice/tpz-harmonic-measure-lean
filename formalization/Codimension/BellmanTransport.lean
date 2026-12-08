module

public import Codimension.BellmanPointwise
public import Codimension.SpectralMixing
import Mathlib.Tactic

@[expose] public section

/-! Transport the pointwise inequality between orthonormal coordinates. -/

namespace Codimension

open scoped BigOperators Matrix

private theorem sumBellmanEnergy (M : Mat3) (G : Fin 3 → Mat3) :
    (∑ i, (-2 * gammaR * lineSecond M (G i) / tracePotential M +
      gammaR * lineFirst M (G i) ^ 2 / tracePotential M ^ 2)) =
    (-2 * gammaR / tracePotential M) * (∑ i, lineSecond M (G i)) +
      (gammaR / tracePotential M ^ 2) * (∑ i, lineFirst M (G i) ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem bellman_transport_of_trace_invariants
    (U M : Matrix (Fin 3) (Fin 3) ℝ) (G : Fin 3 → Mat3)
    (hU : HasOrthonormalColumns U)
    (htrace : tracePotential (U * M * Uᵀ) = tracePotential M)
    (hfirst : ∀ H : Matrix (Fin 3) (Fin 3) ℝ,
      lineFirst (U * M * Uᵀ) (U * H * Uᵀ) = lineFirst M H)
    (hsecond : ∀ H : Matrix (Fin 3) (Fin 3) ℝ,
      lineSecond (U * M * Uᵀ) (U * H * Uᵀ) = lineSecond M H)
    (hL : 0 < tracePotential M) :
    BellmanInequalityAt (U * M * Uᵀ) (rotateTensor U G) ↔ BellmanInequalityAt M G := by
  let M' := U * M * Uᵀ
  let G' := rotateTensor U G
  let L := tracePotential M
  have hL' : tracePotential M' = L := htrace
  have hpos' : 0 < tracePotential M' := hL' ▸ hL
  have hf (i : Fin 3) : lineFirst M' (G' i) = ∑ j, U i j * lineFirst M (G j) := by
    change lineFirst M' (rotateTensor U G i) = _
    rw [rotateTensor_eq_conjugate_mix, hfirst]
    exact lineFirst_mixDirections U M G i
  have hs (i : Fin 3) : lineSecond M' (G' i) = lineSecond M (mixDirections U G i) := by
    change lineSecond M' (rotateTensor U G i) = _
    rw [rotateTensor_eq_conjugate_mix, hsecond]
  have hder (i : Fin 3) := (bellmanPotential_line_derivatives gammaR M (G i) hL).1.deriv
  have hder₂ (i : Fin 3) := (bellmanPotential_line_derivatives gammaR M (G i) hL).2.deriv
  have hder' (i : Fin 3) := (bellmanPotential_line_derivatives gammaR M' (G' i) hpos').1.deriv
  have hder₂' (i : Fin 3) := (bellmanPotential_line_derivatives gammaR M' (G' i) hpos').2.deriv
  change BellmanInequalityAt M' G' ↔ BellmanInequalityAt M G
  unfold BellmanInequalityAt
  simp_rw [hder, hder', hder₂, hder₂']
  rw [sumBellmanEnergy M' G', sumBellmanEnergy M G, hL']
  simp_rw [hs, hf]
  rw [lineSecond_sum_mixDirections hU M G,
    rotateVector_sq_sum (U := U) hU (fun j => lineFirst M (G j))]
  suffices (∑ i, (alphaR * (∑ j, G' j j i) -
      -gammaR * (∑ j, U i j * lineFirst M (G j)) / L) ^ 2) =
      ∑ i, (alphaR * (∑ j, G j j i) - -gammaR * lineFirst M (G i) / L) ^ 2 by
    exact iff_of_eq (congrArg (· ≤ _) this)
  have hm (i : Fin 3) :
      -gammaR * (∑ j, U i j * lineFirst M (G j)) / L =
        ∑ j, U i j * (-gammaR * lineFirst M (G j) / L) := by
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hm]
  exact rotateBellmanLeft hU G alphaR (fun j => -gammaR * lineFirst M (G j) / L)

theorem rotatedDirections_symm (U : Matrix (Fin 3) (Fin 3) ℝ) (G : Fin 3 → Mat3)
    (hsymm : ∀ k a b, G k a b = G k b a) :
    ∀ k a b, rotateTensor U G k a b = rotateTensor U G k b a := by
  intro k
  have hS : Matrix.IsSymm (rotateTensor U G k) := by
    rw [rotateTensor_eq_conjugate_mix]
    change (U * mixDirections U G k * Uᵀ)ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
      isSymm_mixDirections U G hsymm k, mul_assoc]
  intro a b
  exact congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A b a) hS

theorem rotatedDirections_tracefree {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : Uᵀ * U = 1)
    (G : Fin 3 → Mat3) (hfree : ∀ i, diagonalPart (G i) = 0) (k : Fin 3) :
    diagonalPart (rotateTensor U G k) = 0 := by
  change Matrix.trace (rotateTensor U G k) = 0
  rw [rotateTensor_eq_conjugate_mix, Matrix.trace_mul_comm, ← mul_assoc, hU, one_mul]
  change diagonalPart (mixDirections U G k) = 0
  rw [diagonalPart_mixDirections]
  simp [hfree]

end Codimension
