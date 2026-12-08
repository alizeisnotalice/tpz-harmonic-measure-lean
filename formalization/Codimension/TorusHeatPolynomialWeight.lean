module
public import Codimension.TorusModePDE
import Mathlib.Tactic

@[expose] public section

namespace Codimension

/-- Any polynomial factor in the heat symbol is absorbed by half the
positive heat time. The constant depends on the derivative order and time. -/
theorem exists_pow_mul_exp_neg_le (m : ℕ) :
    ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x →
      x^m * Real.exp (-a*x) ≤ C * Real.exp (-(a/2)*x) := by
  induction m with
  | zero =>
    intro a ha
    refine ⟨1,zero_le_one,fun x hx => ?_⟩
    simp only [pow_zero,one_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx)
  | succ m ih =>
    intro a ha
    obtain ⟨C,hC,hCb⟩ := ih (a/2) (half_pos ha)
    refine ⟨C*(2/(a/2)),by positivity,fun x hx => ?_⟩
    have h₁ := hCb x hx
    have h₂ := spectralWeight_mul_exp_neg_le (a/2) x (half_pos ha) hx
    calc
      _ = (x^m * Real.exp (-(a/2)*x)) * (x * Real.exp (-(a/2)*x)) := by
        rw [pow_succ,show -a*x = -(a/2)*x+(-(a/2)*x) by ring,Real.exp_add]
        ring
      _ ≤ (C*Real.exp (-(a/2/2)*x)) *
          ((2/(a/2))*Real.exp (-(a/2/2)*x)) :=
        mul_le_mul h₁ h₂ (by positivity) (by positivity)
      _ = _ := by
        rw [show -(a/2)*x = -(a/2/2)*x + (-(a/2/2)*x) by ring,Real.exp_add]
        ring

theorem summable_multiTorusGaussian_polynomial {d : Type*} [Fintype d]
    {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Summable (fun k : d → ℤ => (multiTorusFrequencySq k)^m *
      Real.exp (-a*multiTorusFrequencySq k)) := by
  obtain ⟨C,hC,h⟩ := exists_pow_mul_exp_neg_le m a ha
  exact Summable.of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (multiTorusFrequencySq_nonneg k) _) (Real.exp_nonneg _))
    (fun k => h _ (multiTorusFrequencySq_nonneg k))
    ((summable_multiTorusGaussian (d := d) (a/2) (half_pos ha)).mul_left C)

end Codimension
