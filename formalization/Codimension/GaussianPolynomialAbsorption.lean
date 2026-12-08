module

public import Mathlib

@[expose] public section

namespace Codimension

/-- Elementary Gaussian absorption: `u e^{-u}` never exceeds one. -/
theorem mul_exp_neg_le_one (u : ℝ) : u * Real.exp (-u) ≤ 1 := by
  have hpos : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have hmain : (u + 1) * Real.exp (-u) ≤ 1 := by
    calc
      (u + 1) * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) hpos
      _ = 1 := by rw [← Real.exp_add]; ring_nf; simp
  calc
    u * Real.exp (-u) ≤ (u + 1) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right (by linarith) hpos
    _ ≤ 1 := hmain

/-- Squared form of the elementary Gaussian absorption inequality.  This is
the exact algebraic core used with `u = b r² / 2` to absorb a fourth-degree
radial polynomial into a weaker Gaussian. -/
theorem sq_gaussian_u_mul_exp_neg_le_one {u : ℝ} (hu : 0 ≤ u) :
    (u * Real.exp (-u)) ^ 2 ≤ 1 := by
  have h := mul_exp_neg_le_one u
  have hnonneg : 0 ≤ u * Real.exp (-u) := mul_nonneg hu (Real.exp_pos _).le
  nlinarith [sq_nonneg (1 - u * Real.exp (-u))]

/-- Explicit positivity of the rescaled radial variable used in compact
Gaussian estimates. -/
theorem gaussian_radial_rescaling_nonneg {b r : ℝ} (hb : 0 ≤ b) :
    0 ≤ b * r ^ 2 / 2 := by positivity

/-- Fourth-degree radial growth is absorbed by one Gaussian factor. -/
theorem rpow_four_mul_exp_neg_mul_sq_le {b r : ℝ} (hb : 0 < b) :
    r ^ 4 * Real.exp (-b * r ^ 2) ≤ 4 / b ^ 2 := by
  let u : ℝ := b * r ^ 2 / 2
  have hu : 0 ≤ u := gaussian_radial_rescaling_nonneg hb.le
  have hsquare := sq_gaussian_u_mul_exp_neg_le_one hu
  have hfactor : 0 ≤ 4 / b ^ 2 := by positivity
  have hid : r ^ 4 * Real.exp (-b * r ^ 2) =
      (4 / b ^ 2) * (u * Real.exp (-u)) ^ 2 := by
    have hexp : Real.exp (-b * r ^ 2) = Real.exp (-u) * Real.exp (-u) := by
      rw [← Real.exp_add]
      dsimp [u]
      congr 1
      ring
    rw [hexp]
    dsimp [u]
    field_simp [hb.ne']
    ring
  rw [hid]
  simpa using mul_le_mul_of_nonneg_left hsquare hfactor

/-- Explicit compact-Gaussian polynomial absorption used for entropy
majorants. -/
theorem one_add_rpow_four_mul_exp_neg_two_mul_sq_le {b r : ℝ} (hb : 0 < b) :
    (1 + r ^ 4) * Real.exp (-2 * b * r ^ 2) ≤
      (1 + 4 / b ^ 2) * Real.exp (-b * r ^ 2) := by
  have he : 0 ≤ Real.exp (-b * r ^ 2) := (Real.exp_pos _).le
  have he_one : Real.exp (-b * r ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r, hb.le])
  have hpoly := rpow_four_mul_exp_neg_mul_sq_le (r := r) hb
  have hinner : (1 + r ^ 4) * Real.exp (-b * r ^ 2) ≤ 1 + 4 / b ^ 2 := by
    calc
      (1 + r ^ 4) * Real.exp (-b * r ^ 2) =
          Real.exp (-b * r ^ 2) + r ^ 4 * Real.exp (-b * r ^ 2) := by ring
      _ ≤ 1 + 4 / b ^ 2 := add_le_add he_one hpoly
  have hrewrite : Real.exp (-2 * b * r ^ 2) =
      Real.exp (-b * r ^ 2) * Real.exp (-b * r ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hrewrite]
  calc
    (1 + r ^ 4) * (Real.exp (-b * r ^ 2) * Real.exp (-b * r ^ 2)) =
        Real.exp (-b * r ^ 2) * ((1 + r ^ 4) * Real.exp (-b * r ^ 2)) := by ring
    _ ≤ Real.exp (-b * r ^ 2) * (1 + 4 / b ^ 2) :=
      mul_le_mul_of_nonneg_left hinner he
    _ = (1 + 4 / b ^ 2) * Real.exp (-b * r ^ 2) := by ring

end Codimension
