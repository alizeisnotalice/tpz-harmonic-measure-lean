module

public import Codimension.Factorization
public import Codimension.BernsteinReplay
import Mathlib.Tactic

@[expose] public section

/-! The passage from the square to the eigenvalue simplex in Proposition A.1. -/

open Set

namespace Codimension

/-- Exchanging the last two eigenvalues switches between the manuscript's
trace-free coordinates and the ones used by the rational replay. -/
theorem numeratorR_swap_last (x y z : ℝ) : numeratorR x z y = numeratorR x y z := by
  unfold numeratorR LR AR alphaR gammaR
  ring

theorem simplexTR_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    simplexTR r ∈ Icc (0 : ℝ) 1 := by
  change 0 ≤ 4 * r * (1 - r) ∧ 4 * r * (1 - r) ≤ 1
  exact ⟨mul_nonneg (mul_nonneg (by norm_num) hr.1) (sub_nonneg.mpr hr.2),
    by nlinarith [sq_nonneg (2 * r - 1)]⟩

theorem simplex_parameterization_surjective {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1) :
    x ∈ Icc (0 : ℝ) 1 ∧ ∃ r ∈ Icc (0 : ℝ) 1,
      simplexYR x r = y ∧ simplexZR x r = z := by
  have hx₁ : x ≤ 1 := by linarith
  refine ⟨⟨hx, hx₁⟩, ?_⟩
  rcases hx₁.lt_or_eq with h | h
  · have hpos : 0 < 1 - x := sub_pos.mpr h
    refine ⟨y / (1 - x), ⟨div_nonneg hy hpos.le, (div_le_one hpos).2 (by linarith)⟩, ?_⟩
    have hy' : simplexYR x (y / (1 - x)) = y := by
      dsimp [simplexYR]
      field_simp
    refine ⟨hy', ?_⟩
    unfold simplexYR at hy'
    unfold simplexZR
    linarith
  · subst x
    have hy₀ : y = 0 := by linarith
    have hz₀ : z = 0 := by linarith
    exact ⟨0, by norm_num, by simp [simplexYR, hy₀], by simp [simplexZR, hz₀]⟩

theorem numeratorR_nonneg_of_QR_positive
    (hpos : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, 0 < QR x t)
    {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1) :
    0 ≤ numeratorR x y z := by
  obtain ⟨hx', r, hr, rfl, rfl⟩ := simplex_parameterization_surjective hx hy hz hsum
  have hpoly := hpos x hx' (simplexTR r) (simplexTR_mem hr)
  have hxsq : 0 ≤ 1 - x ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx'.2) (show 0 ≤ 1 + x by positivity)]
  have hscale : 0 ≤ (1 - x) * (4 * x + simplexTR r * (1 - x ^ 2)) :=
    mul_nonneg (sub_nonneg.mpr hx'.2)
      (add_nonneg (by positivity) (mul_nonneg (simplexTR_mem hr).1 hxsq))
  have hscaled := mul_nonneg hscale hpoly.le
  rw [← appendix_A1_factorization_real] at hscaled
  linarith

/-- Proposition A.1 on the closed eigenvalue simplex. -/
theorem numeratorR_nonneg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hsum : x + y + z = 1) : 0 ≤ numeratorR x y z :=
  numeratorR_nonneg_of_QR_positive
    (fun x hx t ht => (by norm_num : (0 : ℝ) < 8).trans_le
      (appendixA_QR_lower_bound hx.1 hx.2 ht.1 ht.2)) hx hy hz hsum

end Codimension
