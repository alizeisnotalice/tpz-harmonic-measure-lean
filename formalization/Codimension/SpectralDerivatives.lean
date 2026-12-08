module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

@[expose] public section

/-!
  Exact finite-dimensional trace expansions used in (4.2) of
  Tang--Peng--Zheng, version 1.0.  We use `Fin 3` directly, so every displayed
  identity is reduced by the kernel to a finite polynomial identity.
-/

namespace Codimension

noncomputable section

abbrev Mat3 := Fin 3 → Fin 3 → ℝ

def diagonal (lam : Fin 3 → ℝ) : Mat3 := fun i j => if i = j then lam i else 0

def tr2 (M : Mat3) : ℝ := ∑ i, ∑ j, M i j * M j i

def tr3 (M : Mat3) : ℝ := ∑ i, ∑ j, ∑ k, M i j * M j k * M k i

def diagonalPart (H : Mat3) : ℝ := ∑ i, H i i

def diagonalWeighted (lam : Fin 3 → ℝ) (H : Mat3) : ℝ := ∑ i, lam i * H i i

def diagonalSquare (lam : Fin 3 → ℝ) : ℝ := ∑ i, lam i ^ 2

def diagonalCube (lam : Fin 3 → ℝ) : ℝ := ∑ i, lam i ^ 3

def quadraticWeighted (lam : Fin 3 → ℝ) (H : Mat3) : ℝ :=
  ∑ i, ∑ j, lam i * H i j * H j i

def tracePotential (M : Mat3) : ℝ := 2 / 3 - tr2 M + tr3 M / 3

def bellmanPotential (γ : ℝ) (M : Mat3) : ℝ := -γ * Real.log (tracePotential M)

def curvatureFirst (lam : Fin 3 → ℝ) (H : Mat3) : ℝ :=
  ∑ i, (2 * lam i - lam i ^ 2) * H i i

def curvatureSecond (lam : Fin 3 → ℝ) (H : Mat3) : ℝ :=
  quadraticWeighted lam H - tr2 H

theorem tr2_diagonal_add_smul (lam : Fin 3 → ℝ) (H : Mat3) (t : ℝ) :
    tr2 (diagonal lam + t • H) =
      diagonalSquare lam + 2 * t * diagonalWeighted lam H + t ^ 2 * tr2 H := by
  simp [tr2, diagonal, diagonalSquare, diagonalWeighted, Fin.sum_univ_succ,
    Pi.add_apply, Pi.smul_apply]
  ring

/-- Exact cubic trace expansion about a diagonal matrix. -/
theorem tr3_diagonal_add_smul (lam : Fin 3 → ℝ) (H : Mat3) (t : ℝ) :
    tr3 (diagonal lam + t • H) =
      diagonalCube lam + 3 * t * (∑ i, lam i ^ 2 * H i i) +
        3 * t ^ 2 * quadraticWeighted lam H + t ^ 3 * tr3 H := by
  simp [tr3, diagonal, diagonalCube, quadraticWeighted, Fin.sum_univ_succ,
    Pi.add_apply, Pi.smul_apply]
  ring

/-- The exact line expansion of `L` in equation (4.2), before symmetry is used. -/
theorem tracePotential_diagonal_add_smul (lam : Fin 3 → ℝ) (H : Mat3) (t : ℝ) :
    tracePotential (diagonal lam + t • H) =
      tracePotential (diagonal lam) - t * curvatureFirst lam H +
        t ^ 2 * curvatureSecond lam H + t ^ 3 * tr3 H / 3 := by
  rw [tracePotential, tr2_diagonal_add_smul, tr3_diagonal_add_smul]
  simp [tracePotential, tr2, tr3, diagonal, diagonalCube, diagonalSquare,
    diagonalWeighted, curvatureFirst, curvatureSecond, quadraticWeighted,
    Fin.sum_univ_succ]
  ring

theorem cubic_line_has_deriv (c₀ c₁ c₂ c₃ t : ℝ) :
    HasDerivAt (fun s : ℝ => c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3)
      (c₁ + 2 * c₂ * t + 3 * c₃ * t ^ 2) t := by
  have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id _
  have hlinear : HasDerivAt (fun s : ℝ => c₁ * s) c₁ t := by
    simpa using hid.const_mul c₁
  have hquad : HasDerivAt (fun s : ℝ => c₂ * s ^ 2) (2 * c₂ * t) t := by
    convert (hid.pow 2).const_mul c₂ using 1
    norm_num
    ring
  have hcubic : HasDerivAt (fun s : ℝ => c₃ * s ^ 3) (3 * c₃ * t ^ 2) t := by
    convert (hid.pow 3).const_mul c₃ using 1
    norm_num
    ring
  simpa [Pi.add_def] using
    HasDerivAt.add (HasDerivAt.add (HasDerivAt.add (hasDerivAt_const t c₀) hlinear) hquad) hcubic

private theorem tracePotential_hasDerivAt (lam : Fin 3 → ℝ) (H : Mat3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => tracePotential (diagonal lam + s • H))
      (-curvatureFirst lam H + 2 * curvatureSecond lam H * t + tr3 H * t ^ 2) t := by
  have hline : (fun s : ℝ => tracePotential (diagonal lam + s • H)) =
      (fun s : ℝ => tracePotential (diagonal lam) - s * curvatureFirst lam H +
        s ^ 2 * curvatureSecond lam H + s ^ 3 * tr3 H / 3) :=
    funext (tracePotential_diagonal_add_smul lam H)
  rw [hline]
  convert cubic_line_has_deriv (tracePotential (diagonal lam))
    (-curvatureFirst lam H) (curvatureSecond lam H) (tr3 H / 3) t using 1
  · funext s
    ring
  · ring

/-- The first directional derivative of the trace polynomial at a diagonal base. -/
theorem tracePotential_hasDerivAt_zero (lam : Fin 3 → ℝ) (H : Mat3) :
    HasDerivAt (fun t : ℝ => tracePotential (diagonal lam + t • H))
      (-curvatureFirst lam H) 0 := by
  simpa using tracePotential_hasDerivAt lam H 0

theorem neg_mul_log_derivatives_of_cubic
    (γ : ℝ) (f : ℝ → ℝ) (A B C : ℝ)
    (hdf : ∀ t, HasDerivAt f (A + 2 * B * t + C * t ^ 2) t) (hL : 0 < f 0) :
    HasDerivAt (fun t => -γ * Real.log (f t)) (-γ * A / f 0) 0 ∧
      HasDerivAt (deriv (fun t => -γ * Real.log (f t)))
        (-2 * γ * B / f 0 + γ * A ^ 2 / f 0 ^ 2) 0 := by
  let D (t : ℝ) := A + 2 * B * t + C * t ^ 2
  have hD : HasDerivAt D (2 * B) 0 := by
    simpa [D] using cubic_line_has_deriv A (2 * B) C 0 0
  constructor
  · convert ((hdf 0).log hL.ne').const_mul (-γ) using 1
    simp
    ring
  · have hnear : ∀ᶠ t in nhds (0 : ℝ), 0 < f t :=
      (hdf 0).continuousAt.eventually (isOpen_Ioi.mem_nhds hL)
    have heq :
        deriv (fun t => -γ * Real.log (f t)) =ᶠ[nhds 0] fun t => -γ * (D t / f t) := by
      filter_upwards [hnear] with t ht
      exact ((hdf t).log ht.ne').const_mul (-γ) |>.deriv
    apply HasDerivAt.congr_of_eventuallyEq _ heq
    convert (hD.div (hdf 0) hL.ne').const_mul (-γ) using 1
    simp [D]
    field_simp [hL.ne']
    ring

/-- The first derivative of the Bellman potential along a diagonal line. -/
theorem bellmanPotential_hasDerivAt_zero (γ : ℝ) (lam : Fin 3 → ℝ) (H : Mat3)
    (hL : 0 < tracePotential (diagonal lam)) :
    HasDerivAt (fun t : ℝ => bellmanPotential γ (diagonal lam + t • H))
      (γ * curvatureFirst lam H / tracePotential (diagonal lam)) 0 := by
  have hh := neg_mul_log_derivatives_of_cubic γ
    (fun t => tracePotential (diagonal lam + t • H)) (-curvatureFirst lam H)
    (curvatureSecond lam H) (tr3 H) (tracePotential_hasDerivAt lam H)
    (by simpa using hL)
  simpa [bellmanPotential] using hh.1

/-- The second derivative along a diagonal line, in trace coordinates. -/
theorem bellmanPotential_second_hasDerivAt_zero
    (γ : ℝ) (lam : Fin 3 → ℝ) (H : Mat3)
    (hL : 0 < tracePotential (diagonal lam)) :
    HasDerivAt (deriv (fun t : ℝ => bellmanPotential γ (diagonal lam + t • H)))
      (-2 * γ * curvatureSecond lam H / tracePotential (diagonal lam) +
        γ * curvatureFirst lam H ^ 2 / tracePotential (diagonal lam) ^ 2) 0 := by
  have hh := neg_mul_log_derivatives_of_cubic γ
    (fun t => tracePotential (diagonal lam + t • H)) (-curvatureFirst lam H)
    (curvatureSecond lam H) (tr3 H) (tracePotential_hasDerivAt lam H)
    (by simpa using hL)
  simpa [bellmanPotential] using hh.2

/-- On a trace-one diagonal matrix, the trace potential equals the sum of
the elementary symmetric polynomials of degrees two and three. -/
theorem tracePotential_diagonal_eq_symmetric_sum (lam : Fin 3 → ℝ)
    (htrace : ∑ i, lam i = 1) :
    tracePotential (diagonal lam) =
      lam 0 * lam 1 + lam 0 * lam 2 + lam 1 * lam 2 + lam 0 * lam 1 * lam 2 := by
  have hlast : lam 2 = 1 - lam 0 - lam 1 := by
    rw [Fin.sum_univ_three] at htrace
    linarith
  simp [tracePotential, tr2, tr3, diagonal, Fin.sum_univ_three]
  rw [hlast]
  ring

/-- The diagonal and off-diagonal weights in the Hessian formula (4.3). -/
theorem curvatureSecond_eq_diagonal_weights (lam : Fin 3 → ℝ) (H : Mat3)
    (hsymm : ∀ i j, H i j = H j i) :
    -2 * curvatureSecond lam H = (∑ i, 2 * (1 - lam i) * H i i ^ 2) +
      2 * ((2 - lam 0 - lam 1) * H 0 1 ^ 2 +
        (2 - lam 0 - lam 2) * H 0 2 ^ 2 + (2 - lam 1 - lam 2) * H 1 2 ^ 2) := by
  simp only [curvatureSecond, quadraticWeighted, tr2, Fin.sum_univ_three]
  rw [hsymm 1 0, hsymm 2 0, hsymm 2 1]
  ring

/-- A diagonal trace-one base and a trace-free direction stay in the trace-one affine space. -/
theorem diagonal_add_smul_trace_one
    (lam : Fin 3 → ℝ) (H : Mat3) (t : ℝ)
    (hlam : ∑ i, lam i = 1) (hH : diagonalPart H = 0) :
    ∑ i, (diagonal lam + t • H) i i = 1 := by
  simp [diagonal, diagonalPart, Fin.sum_univ_succ, Pi.add_apply, Pi.smul_apply] at hlam hH ⊢
  linear_combination hlam + t * hH

end

end Codimension
