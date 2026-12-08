module

public import Codimension.NewtonHessianBounds
public import Codimension.TaylorRemainder
import Codimension.GreenRepresentation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic

@[expose] public section

/-! Derivative and Taylor inequalities for the Newton source kernel. -/

open Set

namespace Codimension

theorem norm_fderiv_newtonKernel_le {n : ℕ} (x : Ambient n) (hx : x ≠ 0) :
    ‖fderiv ℝ (newtonKernel n) x‖ ≤
      ‖(((n : ℝ) - 2) * unitSphereArea n)⁻¹‖ * |2 - (n : ℝ)| *
        ‖x‖ ^ (1 - (n : ℝ)) := by
  let c : ℝ := (((n : ℝ) - 2) * unitSphereArea n)⁻¹
  let p : ℝ := (2 - (n : ℝ)) / 2
  let f (y : Ambient n) : ℝ := (‖y‖ ^ 2) ^ p
  have hp : 2 * p = 2 - (n : ℝ) := by dsimp [p]; ring
  have heq : newtonKernel n = c • f := by
    funext y
    simp only [newtonKernel, norm_rpow_newtonExponent_eq_normSq, f, p, c, Pi.smul_apply,
      smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hpower : (‖x‖ ^ 2) ^ (p - 1) * ‖x‖ = ‖x‖ ^ (1 - (n : ℝ)) := by
    calc
      _ = ‖x‖ ^ (-(n : ℝ)) * ‖x‖ ^ (1 : ℝ) := by
        rw [Real.rpow_one, ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 2
        dsimp [p]
        ring
      _ = _ := by
        rw [← Real.rpow_add (norm_pos_iff.mpr hx), add_comm]
        rfl
  have h := (hasFDerivAt_normSq_rpow x p hx).fderiv
  change fderiv ℝ f x = _ at h
  rw [heq, fderiv_const_smul_field (f := f) c, Pi.smul_apply, h, hp]
  calc
    _ ≤ ‖c‖ * ‖( (2 - (n : ℝ)) * (‖x‖ ^ 2) ^ (p - 1)) • innerSL ℝ x‖ :=
      ContinuousLinearMap.opNorm_smul_le c _
    _ ≤ ‖c‖ * (‖(2 - (n : ℝ)) * (‖x‖ ^ 2) ^ (p - 1)‖ * ‖innerSL ℝ x‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_smul_le _ _) (norm_nonneg c)
    _ = _ := by
      rw [innerSL_apply_norm, norm_mul, Real.norm_eq_abs (2 - (n : ℝ)),
        Real.norm_eq_abs ((‖x‖ ^ 2) ^ (p - 1)),
        abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      change ‖c‖ * (|2 - (n : ℝ)| * (‖x‖ ^ 2) ^ (p - 1) * ‖x‖) =
        ‖c‖ * |2 - (n : ℝ)| * ‖x‖ ^ (1 - (n : ℝ))
      rw [mul_assoc |2 - (n : ℝ)|, hpower, ← mul_assoc]

theorem norm_iteratedFDeriv_two_le_norm_fderiv_fderiv {n : ℕ}
    (f : Ambient n → ℝ) (x : Ambient n) :
    ‖iteratedFDeriv ℝ 2 f x‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  let H := fderiv ℝ (fderiv ℝ f) x
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg H) fun m => ?_
  rw [iteratedFDeriv_two_apply, Fin.prod_univ_two]
  exact ((H (m 0)).le_opNorm (m 1)).trans <|
    (mul_le_mul_of_nonneg_right (H.le_opNorm (m 0)) (norm_nonneg (m 1))).trans_eq
      (mul_assoc _ _ _)

theorem norm_iteratedFDeriv_two_newtonKernel_le {n : ℕ} (x : Ambient n) (hx : x ≠ 0) :
    ‖iteratedFDeriv ℝ 2 (newtonKernel n) x‖ ≤
      ‖(((n : ℝ) - 2) * unitSphereArea n)⁻¹‖ *
        (|2 - (n : ℝ)| + |(2 - (n : ℝ)) * (-(n : ℝ))|) *
        ‖x‖ ^ (-(n : ℝ)) :=
  (norm_iteratedFDeriv_two_le_norm_fderiv_fderiv (newtonKernel n) x).trans
    (norm_fderiv_fderiv_newtonKernel_le x hx)

/-- One-sided bound for the near-field contribution of a positive source. -/
theorem neg_newtonKernel_taylor_remainder_le {n : ℕ} (hn : 3 ≤ n)
    (x z y : Ambient n) (hzy : z ≠ y) :
      -(newtonKernel n (x-y) - newtonKernel n (z-y) -
        fderiv ℝ (newtonKernel n) (z-y) (x-z)) ≤
      newtonKernel n (z-y) +
        (‖(((n : ℝ) - 2) * unitSphereArea n)⁻¹‖ * |2 - (n : ℝ)| *
          ‖z-y‖ ^ (1 - (n : ℝ))) * ‖x-z‖ := by
  have hk : 0 ≤ newtonKernel n (x-y) := newtonKernel_nonneg hn _
  have hb :=
    (le_abs_self ((fderiv ℝ (newtonKernel n) (z-y)) (x-z))).trans
      (((fderiv ℝ (newtonKernel n) (z-y)).le_opNorm (x-z)).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_newtonKernel_le (z-y) (sub_ne_zero.mpr hzy))
          (norm_nonneg _)))
  linarith only [hk, hb]

/-- The far-source Taylor remainder is quadratic in the displacement and
has the inverse-nth power of the source distance as its weight. -/
theorem abs_newtonKernel_taylor_remainder_le {n : ℕ} (x z y : Ambient n)
    (hzy : z ≠ y) (hsep : 2 * ‖x-z‖ ≤ ‖z-y‖) :
    |newtonKernel n (x-y) - newtonKernel n (z-y) -
        fderiv ℝ (newtonKernel n) (z-y) (x-z)| ≤
      (‖(((n : ℝ) - 2) * unitSphereArea n)⁻¹‖ *
        (|2 - (n : ℝ)| + |(2 - (n : ℝ)) * (-(n : ℝ))|) * (2 : ℝ) ^ (n : ℝ)) *
          ‖z-y‖ ^ (-(n : ℝ)) * ‖x-z‖ ^ 2 := by
  let a := z-y
  let d := x-z
  let K := ‖(((n : ℝ) - 2) * unitSphereArea n)⁻¹‖ *
    (|2 - (n : ℝ)| + |(2 - (n : ℝ)) * (-(n : ℝ))|)
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzy)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hdist (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖a‖/2 ≤ ‖a + t • d‖ := by
    have h₁ : ‖a‖ ≤ ‖a + t • d‖ + ‖t • d‖ := by
      have h := norm_sub_le (a + t • d) (t • d)
      rwa [add_sub_cancel_right] at h
    have h₂ : ‖t • d‖ ≤ ‖d‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    change 2 * ‖d‖ ≤ ‖a‖ at hsep
    linarith only [h₁, h₂, hsep]
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : a + t • d ∈ ({0} : Set (Ambient n))ᶜ :=
    norm_pos_iff.mp ((half_pos ha).trans_le (hdist t ht))
  have hH (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖iteratedFDeriv ℝ 2 (newtonKernel n) (a + t • d)‖ ≤ K * (‖a‖/2) ^ (-(n : ℝ)) :=
    (norm_iteratedFDeriv_two_newtonKernel_le _ (hseg t ht)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (half_pos ha) (hdist t ht)
          (neg_nonpos.mpr (Nat.cast_nonneg n))) hK)
  have h := affine_second_order_taylor_bound_on isOpen_compl_singleton
    (contDiffOn_newtonKernel (k := 2)) a d hseg hH
  have had : a + d = x-y := by dsimp [a, d]; abel
  rw [had] at h
  calc
    _ ≤ K * (‖a‖/2) ^ (-(n : ℝ)) * ‖d‖ ^ 2 := h
    _ = _ := by
      rw [Real.div_rpow (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg
        (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
      change K * (‖a‖ ^ (-(n : ℝ)) * (2 : ℝ) ^ (n : ℝ)) * ‖d‖ ^ 2 =
        K * (2 : ℝ) ^ (n : ℝ) * ‖a‖ ^ (-(n : ℝ)) * ‖d‖ ^ 2
      ring

end Codimension
