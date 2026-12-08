module

public import Harmonic.EuclideanWiener

/-!
# Two-scale limit algebra for the mollified Green comparison

This file isolates the scalar endgame of TPZ v1.0, Proposition 2.4.  Once the
path-clock lower bound and the mollified-source upper bound have both passed
the `t ↓ 0` limit, a vanishing spectator error is removed by the `h ↓ 0`
limit.  The remaining factor converts `a = 1 - 1 / β` into `β - 1`.
-/

public section

namespace Codimension

/-- If `a` is at most `b` plus every positive error, then `a ≤ b`. -/
theorem le_of_le_add_every_pos {a b : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ε) : a ≤ b := by
  by_contra hab
  have hlt : b < a := lt_of_not_ge hab
  have hε : 0 < (a - b) / 2 := by linarith
  have hbound := h ((a - b) / 2) hε
  linarith

/-- Remove a spectator term after the second (`h ↓ 0`) scale limit. -/
theorem le_of_vanishing_spectator
    {A B : ℝ} (spectator : ℝ → ℝ)
    (hbound : ∀ h : ℝ, 0 < h → A ≤ B + spectator h)
    (hvanish : ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧ spectator h < ε) :
    A ≤ B := by
  apply le_of_le_add_every_pos
  intro ε hε
  obtain ⟨h, hh, hs⟩ := hvanish ε hε
  exact (hbound h hh).trans (by linarith)

/-- The exact prefactor conversion used after the two scale limits. -/
theorem beta_prefactor_comparison
    {β C ω m : ℝ} (hβ : 0 < β)
    (h : (1 - β⁻¹) * ω ≤ (C * m) / β) :
    (β - 1) * ω ≤ C * m := by
  calc
    (β - 1) * ω = β * ((1 - β⁻¹) * ω) := by
      field_simp [ne_of_gt hβ]
    _ ≤ β * ((C * m) / β) := mul_le_mul_of_nonneg_left h hβ.le
    _ = C * m := by field_simp [ne_of_gt hβ]

/-- Scalar Proposition 2.4 endgame.  `clock` is the lower bound obtained from
the pathwise logarithmic clock after the first scale limit.  `upper` is the
mollified source estimate at a fixed outer scale, and `vanish` is the
spectator-mass disappearance as that outer scale tends to zero. -/
theorem mollified_comparison_after_two_scale_limits
    {β C ω m L : ℝ} (spectator : ℝ → ℝ) (hβ : 0 < β)
    (clock : (1 - β⁻¹) * ω ≤ L)
    (upper : ∀ h : ℝ, 0 < h → L ≤ (C * m) / β + spectator h)
    (vanish : ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧ spectator h < ε) :
    (β - 1) * ω ≤ C * m := by
  apply beta_prefactor_comparison hβ
  exact clock.trans (le_of_vanishing_spectator spectator upper vanish)

end Codimension
