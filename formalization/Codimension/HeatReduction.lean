module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-!
  The finite-time calculus core of Section 4.3 in
  Tang--Peng--Zheng, "Heat Entropy, Green Curvature, and the Codimension
  of Harmonic Measure", version 1.0, equation (4.6).

  `J` is the Bellman energy `∫ F_t ψ(U_t)`, `H` is entropy, `A` is the
  Eulerian curvature term from the first displayed identity after (4.6),
  `I` is Fisher information, and `B` is the Riesz pairing.  The analytic
  heat-flow identities themselves are deliberately hypotheses here.  This
  file proves their exact one-dimensional consequence without hiding signs
  or factors of two.
-/

open Set
open scoped Interval
open MeasureTheory

namespace Codimension

/-- The algebraic rearrangement of (4.6) after spatial integration. -/
theorem bellman_step {α B A I : ℝ}
    (h : 2 * α * B - A ≤ I) :
    α * B ≤ (A + I) / 2 := by
  linarith

/--
The finite-time heat--entropy estimate underlying Lemma 4.3.

The hypotheses correspond respectively to the integrated pointwise Bellman
inequality (4.6), the two heat-flow derivative identities, and integrability
of the Riesz pairing.  It proves the endpoint estimate before the paper's
limit `T → ∞` and torus-to-Euclidean transfer.
-/
theorem heat_entropy_interval
    {a b α : ℝ} {J H B A I : ℝ → ℝ}
    (hab : a ≤ b)
    (hJ : ContinuousOn J (Icc a b))
    (hH : ContinuousOn H (Icc a b))
    (hJderiv : ∀ t ∈ Ioo a b, HasDerivAt J (-(A t) / 2) t)
    (hHderiv : ∀ t ∈ Ioo a b, HasDerivAt H (-(I t) / 2) t)
    (hbellman : ∀ t ∈ Ioo a b, 2 * α * B t - A t ≤ I t)
    (hBint : IntegrableOn (fun t => α * B t) (Icc a b)) :
    (∫ t in a..b, α * B t) ≤ (J a + H a) - (J b + H b) := by
  have hcont : ContinuousOn (fun t => -(J t + H t)) (Icc a b) :=
    (hJ.add hH).neg
  have hderiv : ∀ t ∈ Ioo a b,
      HasDerivWithinAt (fun t => -(J t + H t)) ((A t + I t) / 2) (Ioi t) t := by
    intro t ht
    have hJt := (hJderiv t ht).add (hHderiv t ht)
    have : HasDerivAt (fun t => -(J t + H t)) ((A t + I t) / 2) t := by
      convert hJt.neg using 1; ring
    exact this.hasDerivWithinAt
  have hpoint : ∀ t ∈ Ioo a b, α * B t ≤ (A t + I t) / 2 := by
    intro t ht
    exact bellman_step (hbellman t ht)
  have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab hcont hderiv hBint hpoint
  convert h using 1; ring

end Codimension
