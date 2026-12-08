module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
  The algebraic part of Proposition A.1 in
  `Harmonic_Measure_Codimension_TPZ_v1.0`.

  `numerator` is the polynomial called `N` in (4.4), after the trace-free
  diagonal coordinates used by the paper's independent rational checker.  The
  theorem below uses the explicit parametrisation

      y = (1 - x) r,  z = (1 - x) (1 - r),  t = 4 r (1 - r).

  It therefore avoids choosing square roots when expressing `y + z` and `y*z`.
  All arithmetic is over `ℚ`; `ring` produces a kernel-checked certificate.
-/

namespace Codimension

def alpha : ℚ := 41 / 40
def gamma : ℚ := 7 / 10

def L (x y z : ℚ) : ℚ := x * y + x * z + y * z + x * y * z
def A (u : ℚ) : ℚ := u * (2 - u)

def numerator (x y z : ℚ) : ℚ :=
  let ell := L x y z
  let u := A x - A y
  let v := A z - A y
  let k11 := 2 * ell * (2 - x - y) + u^2
  let k22 := 2 * ell * (2 - y - z) + v^2
  let k12 := 2 * ell * (1 - y) + u * v
  let w1 := alpha * ell - gamma * u
  let w2 := -gamma * v
  let determinant := k11 * k22 - k12^2
  let adjugatePairing := k22 * w1^2 + k11 * w2^2 - 2 * k12 * w1 * w2
  let factor := (1 + y) * (1 + z)
  (2 * gamma * factor - alpha^2 * ell * (2 + y + z)) * determinant -
    2 * factor * adjugatePairing

/- The integer coefficient table in Proposition A.1. -/
def Q (x t : ℚ) : ℚ :=
  172032 - 304768*t + 123248*t^2 + 15461*t^3 +
  x * (-1391104 + 1548736*t - 250116*t^2 - 62627*t^3) +
  x^2 * (3878912 - 1982608*t - 184980*t^2 + 67440*t^3) +
  x^3 * (-2781888 + 45232*t + 700828*t^2 + 46392*t^3) +
  x^4 * (-1024960 + 817056*t - 303412*t^2 - 135566*t^3) +
  x^5 * (1634496 + 473184*t - 242860*t^2 + 57354*t^3) +
  x^6 * (-401472 - 824464*t + 116964*t^2 + 46392*t^3) +
  x^7 * (227632*t + 78868*t^2 - 42800*t^3) +
  x^8 * (-38540*t^2 + 6273*t^3) +
  x^9 * (1681*t^3)

def simplexY (x r : ℚ) : ℚ := (1 - x) * r
def simplexZ (x r : ℚ) : ℚ := (1 - x) * (1 - r)
def simplexT (r : ℚ) : ℚ := 4 * r * (1 - r)

theorem simplex_parameterization (x r : ℚ) :
    simplexY x r + simplexZ x r = 1 - x ∧
      simplexY x r * simplexZ x r = simplexT r * (1 - x)^2 / 4 := by
  constructor <;> simp [simplexY, simplexZ, simplexT] <;> ring

/-- Equation (A.1), in a rational parametrisation of the eigenvalue simplex. -/
theorem appendix_A1_factorization (x r : ℚ) :
    204800 * numerator x (simplexY x r) (simplexZ x r) =
      (1 - x) * (4*x + simplexT r * (1 - x^2)) * Q x (simplexT r) := by
  norm_num [numerator, simplexY, simplexZ, simplexT, L, A, alpha, gamma, Q]
  ring

end Codimension

/-! The same certified identity over `ℝ`, used by the analytic Bellman module. -/
namespace Codimension

noncomputable section

def alphaR : ℝ := 41 / 40
def gammaR : ℝ := 7 / 10

def LR (x y z : ℝ) : ℝ := x * y + x * z + y * z + x * y * z
def AR (u : ℝ) : ℝ := u * (2 - u)

def numeratorR (x y z : ℝ) : ℝ :=
  let ell := LR x y z
  let u := AR x - AR y
  let v := AR z - AR y
  let k11 := 2 * ell * (2 - x - y) + u^2
  let k22 := 2 * ell * (2 - y - z) + v^2
  let k12 := 2 * ell * (1 - y) + u * v
  let w1 := alphaR * ell - gammaR * u
  let w2 := -gammaR * v
  let determinant := k11 * k22 - k12^2
  let adjugatePairing := k22 * w1^2 + k11 * w2^2 - 2 * k12 * w1 * w2
  let factor := (1 + y) * (1 + z)
  (2 * gammaR * factor - alphaR^2 * ell * (2 + y + z)) * determinant -
    2 * factor * adjugatePairing

def QR (x t : ℝ) : ℝ :=
  172032 - 304768*t + 123248*t^2 + 15461*t^3 +
  x * (-1391104 + 1548736*t - 250116*t^2 - 62627*t^3) +
  x^2 * (3878912 - 1982608*t - 184980*t^2 + 67440*t^3) +
  x^3 * (-2781888 + 45232*t + 700828*t^2 + 46392*t^3) +
  x^4 * (-1024960 + 817056*t - 303412*t^2 - 135566*t^3) +
  x^5 * (1634496 + 473184*t - 242860*t^2 + 57354*t^3) +
  x^6 * (-401472 - 824464*t + 116964*t^2 + 46392*t^3) +
  x^7 * (227632*t + 78868*t^2 - 42800*t^3) +
  x^8 * (-38540*t^2 + 6273*t^3) +
  x^9 * (1681*t^3)

def simplexYR (x r : ℝ) : ℝ := (1 - x) * r
def simplexZR (x r : ℝ) : ℝ := (1 - x) * (1 - r)
def simplexTR (r : ℝ) : ℝ := 4 * r * (1 - r)

/-- Equation (A.1) over the reals, in the rational eigenvalue parametrisation. -/
theorem appendix_A1_factorization_real (x r : ℝ) :
    204800 * numeratorR x (simplexYR x r) (simplexZR x r) =
      (1 - x) * (4*x + simplexTR r * (1 - x^2)) * QR x (simplexTR r) := by
  norm_num [numeratorR, simplexYR, simplexZR, simplexTR, LR, AR, alphaR, gammaR, QR]
  ring

end

end Codimension
