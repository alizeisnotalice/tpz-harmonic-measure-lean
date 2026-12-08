module

public import Codimension.SpectralDiagonal
import Mathlib.Tactic

@[expose] public section

/-!
  Combination of the diagonal Schur block with the two off-diagonal variables
  in the pointwise spectral Bellman calculation.
-/

namespace Codimension

noncomputable section

private lemma abs_le_sqrt_mul_sqrt {X a A : ℝ}
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hX : X^2 ≤ a * A) :
    |X| ≤ Real.sqrt a * Real.sqrt A := by
  have hs : 0 ≤ Real.sqrt a * Real.sqrt A := by positivity
  have hsq : X^2 ≤ (Real.sqrt a * Real.sqrt A)^2 := by
    rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hA]
    exact hX
  simpa [abs_of_nonneg hs] using (sq_le_sq.mp hsq)

private lemma two_term_weighted_cauchy {X Y a b A B : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hX : X^2 ≤ a * A) (hY : Y^2 ≤ b * B) :
    (X + Y)^2 ≤ (a + b) * (A + B) := by
  have habsX := abs_le_sqrt_mul_sqrt ha hA hX
  have habsY := abs_le_sqrt_mul_sqrt hb hB hY
  have hsumabs : |X + Y| ≤ Real.sqrt a * Real.sqrt A + Real.sqrt b * Real.sqrt B := by
    calc
      |X + Y| ≤ |X| + |Y| := abs_add_le _ _
      _ ≤ Real.sqrt a * Real.sqrt A + Real.sqrt b * Real.sqrt B := by linarith
  have hright : 0 ≤ Real.sqrt a * Real.sqrt A + Real.sqrt b * Real.sqrt B := by positivity
  have hcauchy :
      (Real.sqrt a * Real.sqrt A + Real.sqrt b * Real.sqrt B)^2 ≤
        (a + b) * (A + B) := by
    have hsquare := sq_nonneg (Real.sqrt a * Real.sqrt B - Real.sqrt b * Real.sqrt A)
    rw [show (a + b) * (A + B) =
        (Real.sqrt a)^2 * (Real.sqrt A)^2 + (Real.sqrt a)^2 * (Real.sqrt B)^2 +
          (Real.sqrt b)^2 * (Real.sqrt A)^2 + (Real.sqrt b)^2 * (Real.sqrt B)^2 by
      rw [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hA, Real.sq_sqrt hB]
      ring]
    nlinarith
  have hsq : (X + Y)^2 ≤
      (Real.sqrt a * Real.sqrt A + Real.sqrt b * Real.sqrt B)^2 := by
    apply (sq_le_sq).mpr
    simpa [abs_of_nonneg hright] using hsumabs
  exact hsq.trans hcauchy

private lemma diagonal_block_cauchy
    (k11 k12 k22 w1 w2 d1 d2 : ℝ)
    (hdet : 0 < diagonalDet k11 k12 k22) :
    (w1 * d1 + w2 * d2)^2 ≤
      adjugatePairing k11 k12 k22 w1 w2 /
        diagonalDet k11 k12 k22 *
          (k11 * d1^2 + 2 * k12 * d1 * d2 + k22 * d2^2) := by
  let determinant := diagonalDet k11 k12 k22
  let pairing := adjugatePairing k11 k12 k22 w1 w2
  let quadratic := k11 * d1^2 + 2 * k12 * d1 * d2 + k22 * d2^2
  have hidentity : pairing * quadratic - determinant * (w1 * d1 + w2 * d2)^2 =
      ((k12 * w1 - k11 * w2) * d1 + (k22 * w1 - k12 * w2) * d2)^2 := by
    simp only [pairing, quadratic, determinant, adjugatePairing, diagonalDet]
    ring
  have hcleared : determinant * (w1 * d1 + w2 * d2)^2 ≤ pairing * quadratic := by
    nlinarith [sq_nonneg ((k12 * w1 - k11 * w2) * d1 + (k22 * w1 - k12 * w2) * d2)]
  calc
    (w1 * d1 + w2 * d2)^2 ≤ pairing * quadratic / determinant := by
      apply (le_div_iff₀ hdet).mpr
      nlinarith
    _ = adjugatePairing k11 k12 k22 w1 w2 / diagonalDet k11 k12 k22 *
        (k11 * d1^2 + 2 * k12 * d1 * d2 + k22 * d2^2) := by
      simp only [pairing, quadratic, determinant]
      field_simp [ne_of_gt hdet]

private lemma off_diagonal_block_cauchy
    (alpha gamma ell y z u v : ℝ)
    (hgamma : 0 < gamma) (hell : 0 < ell) (hy : -1 < y) (hz : -1 < z) :
    (alpha * (u + v))^2 ≤
      (alpha^2 * ell / (2 * gamma) * (1 / (1 + y) + 1 / (1 + z))) *
        (2 * gamma / ell * ((1 + z) * u^2 + (1 + y) * v^2)) := by
  have hp : 0 < 1 + y := by linarith
  have hq : 0 < 1 + z := by linarith
  have hden : 0 < (1 + y) * (1 + z) := mul_pos hp hq
  have hid :
      (alpha^2 * ell / (2 * gamma) * (1 / (1 + y) + 1 / (1 + z))) *
          (2 * gamma / ell * ((1 + z) * u^2 + (1 + y) * v^2)) -
        (alpha * (u + v))^2 =
      alpha^2 * ((1 + z) * u - (1 + y) * v)^2 / ((1 + y) * (1 + z)) := by
    field_simp [ne_of_gt hgamma, ne_of_gt hell, ne_of_gt hp, ne_of_gt hq]
    ring
  have hnonneg : 0 ≤ alpha^2 * ((1 + z) * u - (1 + y) * v)^2 /
      ((1 + y) * (1 + z)) := by positivity
  nlinarith [hid, hnonneg]

/-- The four-variable weighted Cauchy estimate used to assemble one spectral
coordinate block of Lemma 4.2. -/
theorem spectral_schur_four_variable
    (alpha gamma ell y z k11 k12 k22 w1 w2 d1 d2 u v : ℝ)
    (hell : 0 < ell) (hgamma : 0 < gamma) (hk11 : 0 < k11)
    (hdet : 0 < diagonalDet k11 k12 k22) (hy : -1 < y) (hz : -1 < z)
    (hscore : diagonalDualScore alpha gamma ell y z
      (diagonalDet k11 k12 k22) (adjugatePairing k11 k12 k22 w1 w2) ≤ 1) :
    ((w1 * d1 + w2 * d2) / ell + alpha * (u + v))^2 ≤
      gamma / ell^2 * (k11 * d1^2 + 2*k12*d1*d2 + k22*d2^2) +
        2*gamma / ell * ((1 + z)*u^2 + (1 + y)*v^2) := by
  let determinant := diagonalDet k11 k12 k22
  let pairing := adjugatePairing k11 k12 k22 w1 w2
  let quadratic := k11 * d1^2 + 2*k12*d1*d2 + k22*d2^2
  let a := pairing / (gamma * determinant)
  let b := alpha^2 * ell / (2 * gamma) * (1 / (1+y) + 1 / (1+z))
  let A := gamma / ell^2 * quadratic
  let B := 2*gamma / ell * ((1+z)*u^2 + (1+y)*v^2)
  have hquadratic : 0 ≤ quadratic := by
    have hrewrite : quadratic =
        k11 * (d1 + k12 / k11 * d2)^2 + determinant / k11 * d2^2 := by
      simp only [quadratic, determinant, diagonalDet]
      field_simp [ne_of_gt hk11]
      ring
    rw [hrewrite]
    positivity
  have hpairing : 0 ≤ pairing := by
    have hrewrite : pairing =
        k11 * (w2 - k12 / k11 * w1)^2 + determinant / k11 * w1^2 := by
      simp only [pairing, determinant, adjugatePairing, diagonalDet]
      field_simp [ne_of_gt hk11]
      ring
    rw [hrewrite]
    positivity
  have hp : 0 < 1 + y := by linarith
  have hq : 0 < 1 + z := by linarith
  have ha : 0 ≤ a := by exact div_nonneg hpairing (mul_nonneg hgamma.le hdet.le)
  have hb : 0 ≤ b := by
    exact mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg alpha) hell.le)
      (mul_nonneg (by norm_num) hgamma.le)) (add_nonneg (by positivity) (by positivity))
  have hA : 0 ≤ A := by exact mul_nonneg (div_nonneg hgamma.le (sq_nonneg ell)) hquadratic
  have hB : 0 ≤ B := by
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hgamma.le) hell.le)
      (add_nonneg (mul_nonneg hq.le (sq_nonneg u)) (mul_nonneg hp.le (sq_nonneg v)))
  have hdiag0 := diagonal_block_cauchy k11 k12 k22 w1 w2 d1 d2 hdet
  have hdiag : ((w1*d1 + w2*d2) / ell)^2 ≤ a * A := by
    calc
      ((w1*d1 + w2*d2) / ell)^2 = (w1*d1 + w2*d2)^2 / ell^2 := by
        field_simp [ne_of_gt hell]
      _ ≤ (pairing / determinant * quadratic) / ell^2 := by
        exact div_le_div_of_nonneg_right hdiag0 (sq_nonneg ell)
      _ = a * A := by
        simp only [a, A]
        field_simp [ne_of_gt hell, ne_of_gt hgamma, ne_of_gt hdet]
  have hoff : (alpha * (u+v))^2 ≤ b * B := by
    simp only [b, B]
    exact off_diagonal_block_cauchy alpha gamma ell y z u v hgamma hell hy hz
  have hcomb := two_term_weighted_cauchy ha hb hA hB hdiag hoff
  have hscore' : a + b ≤ 1 := by
    simpa only [a, b, diagonalDualScore] using hscore
  calc
    ((w1*d1 + w2*d2) / ell + alpha*(u+v))^2 ≤ (a+b) * (A+B) := hcomb
    _ ≤ 1 * (A+B) := mul_le_mul_of_nonneg_right hscore' (add_nonneg hA hB)
    _ = gamma / ell^2 * quadratic + 2*gamma / ell * ((1+z)*u^2 + (1+y)*v^2) := by
      simp only [A, B]
      ring

end

end Codimension
