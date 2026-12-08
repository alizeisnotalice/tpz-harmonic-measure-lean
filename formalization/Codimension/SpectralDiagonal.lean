module

public import Codimension.AppendixA
import Mathlib.Tactic

@[expose] public section

/-!
  The elementary Schur-complement step in the proof of Lemma 4.2.

  This module deliberately separates the analytic positivity hypotheses from
  the Appendix A certificate.  It is therefore reusable once positivity of the
  diagonal quadratic block has been supplied from the SPD eigenvalue argument.
-/

namespace Codimension

noncomputable section

def diagonalDet (k11 k12 k22 : ℝ) : ℝ := k11 * k22 - k12^2

def adjugatePairing (k11 k12 k22 w1 w2 : ℝ) : ℝ :=
  k22 * w1^2 + k11 * w2^2 - 2 * k12 * w1 * w2

def bellmanNumerator
    (alpha gamma ell y z determinant pairing : ℝ) : ℝ :=
  (2 * gamma * (1 + y) * (1 + z) - alpha^2 * ell * (2 + y + z)) * determinant -
    2 * (1 + y) * (1 + z) * pairing

def diagonalDualScore
    (alpha gamma ell y z determinant pairing : ℝ) : ℝ :=
  pairing / (gamma * determinant) +
    alpha^2 * ell / (2 * gamma) * (1 / (1 + y) + 1 / (1 + z))

lemma bellman_numerator_identity
    (alpha gamma ell y z determinant pairing : ℝ)
    (hγ : gamma ≠ 0) (hy : 1 + y ≠ 0) (hz : 1 + z ≠ 0)
    (hdet : determinant ≠ 0) :
    (2 * gamma * (1 + y) * (1 + z) * determinant) *
        (1 - diagonalDualScore alpha gamma ell y z determinant pairing) =
      bellmanNumerator alpha gamma ell y z determinant pairing := by
  simp only [diagonalDualScore, bellmanNumerator]
  field_simp [hγ, hy, hz, hdet]
  ring

/-- A nonnegative cleared numerator yields the diagonal and off-diagonal dual
score bound required in the spectral Bellman calculation. -/
theorem diagonal_dual_score_le_one
    (alpha gamma ell y z determinant pairing : ℝ)
    (hγ : 0 < gamma) (hy : -1 < y) (hz : -1 < z) (hdet : 0 < determinant)
    (hN : 0 ≤ bellmanNumerator alpha gamma ell y z determinant pairing) :
    diagonalDualScore alpha gamma ell y z determinant pairing ≤ 1 := by
  have hy' : 0 < 1 + y := by linarith
  have hz' : 0 < 1 + z := by linarith
  have hcoefficient : 0 < 2 * gamma * (1 + y) * (1 + z) * determinant := by positivity
  have hid := bellman_numerator_identity alpha gamma ell y z determinant pairing
    (ne_of_gt hγ) (ne_of_gt hy') (ne_of_gt hz') (ne_of_gt hdet)
  nlinarith


theorem determinant_pos_of_positive_weights {L X Y Z u v : ℝ}
    (hL : 0 < L) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    0 < diagonalDet (L * (X + Y) + u ^ 2) (L * Y + u * v) (L * (Y + Z) + v ^ 2) := by
  have heq :
      diagonalDet (L * (X + Y) + u ^ 2) (L * Y + u * v) (L * (Y + Z) + v ^ 2) =
        L ^ 2 * (X * Y + X * Z + Y * Z) +
          L * (Z * u ^ 2 + X * v ^ 2 + Y * (u - v) ^ 2) := by
    unfold diagonalDet
    ring
  rw [heq]
  positivity

/-- The diagonal dual score in Lemma 4.2, including the two off-diagonal entries. -/
noncomputable def paperDualScore (x y z : ℝ) : ℝ :=
  let ell := LR x y z
  let u := AR x - AR y
  let v := AR z - AR y
  let k11 := 2 * ell * (2 - x - y) + u ^ 2
  let k22 := 2 * ell * (2 - y - z) + v ^ 2
  let k12 := 2 * ell * (1 - y) + u * v
  let w1 := alphaR * ell - gammaR * u
  let w2 := -gammaR * v
  diagonalDualScore alphaR gammaR ell y z (diagonalDet k11 k12 k22)
    (adjugatePairing k11 k12 k22 w1 w2)

theorem paper_dual_score_le_one {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxyz : x + y + z = 1) : paperDualScore x y z ≤ 1 := by
  let ell := LR x y z
  let u := AR x - AR y
  let v := AR z - AR y
  have hell : 0 < ell := by dsimp [ell, LR]; positivity
  have hdet := determinant_pos_of_positive_weights (u := u) (v := v) hell
    (hX := show 0 < 2 * (1 - x) by linarith) (hY := show 0 < 2 * (1 - y) by linarith)
    (hZ := show 0 < 2 * (1 - z) by linarith)
  unfold paperDualScore
  apply diagonal_dual_score_le_one _ _ _ _ _ _ _ (by norm_num [gammaR])
    (by linarith) (by linarith)
  · convert hdet using 2 <;> ring
  · have hnonneg := numeratorR_nonneg hx.le hy.le hz.le hxyz
    convert hnonneg using 1
    unfold bellmanNumerator diagonalDet adjugatePairing numeratorR
    ring

end

end Codimension
