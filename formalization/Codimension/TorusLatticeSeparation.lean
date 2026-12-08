module
public import Codimension.TorusGreenGaussianEnvelope
import Mathlib.Tactic

@[expose] public section
open Set

namespace Codimension

theorem abs_int_add_central_lower (k : ℤ) {x : ℝ} (hx : |x| ≤ 1/2) :
    |(k:ℝ)|/2 ≤ |(k:ℝ)+x| := by
  by_cases hk : k = 0
  · simp [hk]
  · have hZ : 1 ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have h := abs_add_le ((k:ℝ)+x) (-x)
    rw [add_neg_cancel_right,abs_neg] at h
    linarith

theorem norm_lattice_add_central_lower {n : ℕ} (m : Fin n → ℤ) (x : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ 1/2) :
    ‖(WithLp.toLp 2 (fun i => (m i : ℝ)) : Ambient n)‖ / 2 ≤
      ‖(WithLp.toLp 2 (fun i => (m i : ℝ)+x i) : Ambient n)‖ := by
  have hh (i : Fin n) : ((m i : ℝ)/2)^2 ≤ ((m i : ℝ)+x i)^2 := by
    have hi := abs_int_add_central_lower (m i) (hx i)
    have hj := mul_le_mul hi hi (by positivity) (abs_nonneg _)
    nlinarith only [hj,sq_abs ((m i : ℝ)+x i),sq_abs (m i : ℝ)]
  have ht := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hh i
  have he :
      ‖(WithLp.toLp 2 (fun i => (m i : ℝ)) : Ambient n)‖^2/4 ≤
        ‖(WithLp.toLp 2 (fun i => (m i : ℝ)+x i) : Ambient n)‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Finset.sum_div]
    simp only [Real.norm_eq_abs,sq_abs]
    simpa only [div_pow,show (2:ℝ)^2 = 4 by norm_num] using ht
  have hr := norm_nonneg (WithLp.toLp 2 (fun i => (m i : ℝ)) : Ambient n)
  have hs := norm_nonneg (WithLp.toLp 2 (fun i => (m i : ℝ)+x i) : Ambient n)
  nlinarith only [he,hr,hs]

theorem one_le_norm_lattice_nonzero {n : ℕ} {m : Fin n → ℤ} (hm : m ≠ 0) :
    1 ≤ ‖(WithLp.toLp 2 (fun i => (m i : ℝ)) : Ambient n)‖ := by
  classical
  have h : ∃ i, m i ≠ 0 := by
    by_contra! H
    exact hm (funext H)
  obtain ⟨i,hi⟩ := h
  have hA : 1 ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hB : 1 ≤ (m i : ℝ)^2 := (one_le_sq_iff_one_le_abs _).mpr hA
  have hC : (m i : ℝ)^2 ≤ ‖(WithLp.toLp 2 (fun i => (m i : ℝ)) : Ambient n)‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (m j : ℝ)) (Finset.mem_univ i)
  have hp := norm_nonneg (WithLp.toLp 2 (fun i => (m i : ℝ)) : Ambient n)
  nlinarith only [hB.trans hC,hp]

theorem norm_nonzero_lattice_add_central_separated {n : ℕ} {m : Fin n → ℤ} (hm : m ≠ 0)
    (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1/2) :
    1/2 ≤ ‖(WithLp.toLp 2 (fun i => (m i : ℝ)+x i) : Ambient n)‖ :=
  (div_le_div_of_nonneg_right (one_le_norm_lattice_nonzero hm) (by norm_num : (0:ℝ) ≤ 2)).trans
    (norm_lattice_add_central_lower m x hx)

theorem summable_central_lattice_gaussian {n : ℕ} :
    Summable (fun m : Fin n → ℤ =>
      Real.exp (-(‖(WithLp.toLp 2 (fun i => (m i : ℝ)) : Ambient n)‖^2/32))) := by
  let a := (32*(2*Real.pi)^2)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have h := summable_multiTorusGaussian (d := Fin n) a ha
  convert h using 1
  funext m
  congr 1
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  unfold a unitCircleFrequencySq
  rw [show (∑ i, (2*Real.pi*(m i:ℝ))^2) =
    (2*Real.pi)^2 * ∑ i, (m i : ℝ)^2 by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_pow _ _ _]
  field_simp [Real.pi_ne_zero]

end Codimension
