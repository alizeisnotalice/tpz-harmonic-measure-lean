module

public import Codimension.SpectralDerivatives
import Mathlib.Tactic

@[expose] public section

/-! The coefficient formulas for tracing a line through an arbitrary base matrix. -/

namespace Codimension

open scoped BigOperators

noncomputable def tracePair (M N : Mat3) : ℝ :=
  ∑ i, ∑ j, M i j * N j i

noncomputable def traceTriple (M N P : Mat3) : ℝ :=
  ∑ i, ∑ j, ∑ k, M i j * N j k * P k i

noncomputable def lineFirst (M H : Mat3) : ℝ := (-2) * tracePair M H + traceTriple M M H

noncomputable def lineSecond (M H : Mat3) : ℝ := traceTriple M H H - tr2 H

theorem tracePotential_add_smul (M H : Mat3) (t : ℝ) :
    tracePotential (M + t • H) = tracePotential M + t * lineFirst M H +
      t ^ 2 * lineSecond M H + t ^ 3 * tr3 H / 3 := by
  simp only [tracePotential, lineFirst, lineSecond, tracePair, traceTriple, tr2, tr3,
    Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem tracePotential_line_hasDerivAt (M H : Mat3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => tracePotential (M + s • H))
      (lineFirst M H + 2 * lineSecond M H * t + tr3 H * t ^ 2) t := by
  have hline : (fun s : ℝ => tracePotential (M + s • H)) =
      (fun s : ℝ => tracePotential M + lineFirst M H * s +
        lineSecond M H * s ^ 2 + (tr3 H / 3) * s ^ 3) := by
    funext s
    rw [tracePotential_add_smul]
    ring
  rw [hline]
  convert cubic_line_has_deriv (tracePotential M) (lineFirst M H)
    (lineSecond M H) (tr3 H / 3) t using 1
  ring

theorem bellmanPotential_line_derivatives (γ : ℝ) (M H : Mat3)
    (hL : 0 < tracePotential M) :
    HasDerivAt (fun t : ℝ => bellmanPotential γ (M + t • H))
      (-γ * lineFirst M H / tracePotential M) 0 ∧
    HasDerivAt (deriv (fun t : ℝ => bellmanPotential γ (M + t • H)))
      (-2 * γ * lineSecond M H / tracePotential M +
        γ * lineFirst M H ^ 2 / tracePotential M ^ 2) 0 := by
  have h := neg_mul_log_derivatives_of_cubic γ
    (fun t : ℝ => tracePotential (M + t • H)) (lineFirst M H) (lineSecond M H)
    (tr3 H) (tracePotential_line_hasDerivAt M H) (by simpa using hL)
  simpa [bellmanPotential] using h

end Codimension
