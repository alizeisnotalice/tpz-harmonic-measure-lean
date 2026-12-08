module

public import Codimension.SpectralAssembly
public import Codimension.SpectralSchur
import Mathlib.Tactic

@[expose] public section

/-! The selected scalar block, specialized to the coefficients in (4.4). -/

namespace Codimension

open scoped BigOperators

theorem spectralBlockZero
    (lam : Fin 3 → ℝ) (G : Fin 3 → Mat3)
    (hpos : ∀ i, 0 < lam i) (htrace : ∑ i, lam i = 1)
    (hfree : ∀ i, diagonalPart (G i) = 0) :
    spectralBlockLinear lam G 0 ^ 2 ≤ spectralBlockEnergy lam G 0 := by
  let x := lam 0
  let y := lam 1
  let z := lam 2
  let ell := LR x y z
  let u := AR x - AR y
  let v := AR z - AR y
  let k11 := 2 * ell * (2 - x - y) + u ^ 2
  let k22 := 2 * ell * (2 - y - z) + v ^ 2
  let k12 := 2 * ell * (1 - y) + u * v
  let w1 := alphaR * ell - gammaR * u
  let w2 := -gammaR * v
  let d1 := G 0 0 0
  let d2 := G 0 2 2
  let o1 := G 1 1 0
  let o2 := G 2 2 0
  have hx : 0 < x := hpos 0
  have hy : 0 < y := hpos 1
  have hz : 0 < z := hpos 2
  have hxyz : x + y + z = 1 := by simpa [Fin.sum_univ_three, x, y, z] using htrace
  have hL : 0 < ell := by dsimp only [ell, LR]; positivity
  have hγ : 0 < gammaR := by norm_num [gammaR]
  have hLtrace : tracePotential (diagonal lam) = ell := by
    rw [tracePotential_diagonal_eq_symmetric_sum lam htrace]
    rfl
  have hk11 : 0 < k11 := by
    have hw : 0 < 2 - x - y := by linarith
    dsimp only [k11]
    positivity
  have hdet : 0 < diagonalDet k11 k12 k22 := by
    have hp := determinant_pos_of_positive_weights (u := u) (v := v) hL
      (hX := show 0 < 2 * (1 - x) by linarith) (hY := show 0 < 2 * (1 - y) by linarith)
      (hZ := show 0 < 2 * (1 - z) by linarith)
    convert hp using 2 <;> dsimp only [k11, k12, k22] <;> ring
  have hscore : diagonalDualScore alphaR gammaR ell y z (diagonalDet k11 k12 k22)
      (adjugatePairing k11 k12 k22 w1 w2) ≤ 1 :=
    paper_dual_score_le_one hx hy hz hxyz
  have hmiddle : G 0 1 1 = -d1 - d2 := by
    have h := hfree 0
    rw [diagonalPart, Fin.sum_univ_three] at h
    change d1 + G 0 1 1 + d2 = 0 at h
    linarith
  have hFirst : curvatureFirst lam (G 0) = u * d1 + v * d2 := by
    rw [curvatureFirst, Fin.sum_univ_three, hmiddle]
    change (2 * x - x ^ 2) * d1 + (2 * y - y ^ 2) * (-d1 - d2) + (2 * z - z ^ 2) * d2 = _
    dsimp only [u, v, AR]
    ring
  have hlin : spectralBlockLinear lam G 0 = (w1 * d1 + w2 * d2) / ell + alphaR * (o1 + o2) := by
    rw [spectralBlockLinear, hLtrace, hFirst, Fin.sum_univ_three]
    change alphaR * (d1 + o1 + o2) - gammaR * (u * d1 + v * d2) / ell = _
    dsimp only [w1, w2]
    field_simp [hL.ne']
    ring
  have hen : spectralBlockEnergy lam G 0 =
      gammaR / ell ^ 2 * (k11 * d1 ^ 2 + 2 * k12 * d1 * d2 + k22 * d2 ^ 2) +
        2 * gammaR / ell * ((1 + z) * o1 ^ 2 + (1 + y) * o2 ^ 2) := by
    unfold spectralBlockEnergy
    rw [hLtrace, hFirst]
    simp only [Fin.sum_univ_three, hmiddle]
    norm_num
    change gammaR / ell * (2 * (1 - x) * d1 ^ 2 + 2 * (1 - y) * (-d1 - d2) ^ 2 +
      2 * (1 - z) * d2 ^ 2) + gammaR / ell ^ 2 * (u * d1 + v * d2) ^ 2 +
        2 * gammaR / ell * ((2 - y - x) * o1 ^ 2 + (2 - z - x) * o2 ^ 2) = _
    rw [show 2 - y - x = 1 + z by linarith, show 2 - z - x = 1 + y by linarith]
    dsimp only [k11, k12, k22]
    field_simp [hL.ne']
    ring
  rw [hlin, hen]
  exact spectral_schur_four_variable alphaR gammaR ell y z k11 k12 k22 w1 w2 d1 d2 o1 o2
    hL hγ hk11 hdet (by linarith) (by linarith) hscore

end Codimension
