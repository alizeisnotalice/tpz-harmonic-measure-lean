module

public import Codimension.GaussianMoment
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic

public section

/-! A global third-derivative Taylor bound along an affine Euclidean line. -/

namespace Codimension

open Set
open scoped BigOperators

private theorem iteratedDeriv_affine_line {n : ℕ} {f : Ambient n → ℝ}
    (hf : ContDiff ℝ 3 f) {k : ℕ} (hk : k ≤ 3) (x z : Ambient n) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ f (x + s • z)) t =
      iteratedFDeriv ℝ k f (x + t • z) (fun _ ↦ z) := by
  let L : ℝ →L[ℝ] Ambient n := (ContinuousLinearMap.id ℝ ℝ).smulRight z
  have hg : ContDiff ℝ 3 (fun q : Ambient n ↦ f (x + q)) := hf.comp (by fun_prop)
  change iteratedDeriv k ((fun q : Ambient n ↦ f (x + q)) ∘ L) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_right hg t (by exact_mod_cast hk),
    iteratedFDeriv_comp_add_left]
  simp [L]

/-- A global cubic Taylor bound.  Its right-hand side is the requested
`M / 2 * ‖z‖³`; the standard third-order Taylor estimate in fact arises from
the factorial `2!` in the scalar remainder theorem. -/
theorem global_cubic_taylor_bound {n : ℕ} {f : Ambient n → ℝ}
    (hf : ContDiff ℝ 3 f) {M : ℝ}
    (h₃ : ∀ q, ‖iteratedFDeriv ℝ 3 f q‖ ≤ M) (x z : Ambient n) :
    |f (x + z) - f x - fderiv ℝ f x z -
        (iteratedFDeriv ℝ 2 f x ![z, z]) / 2| ≤ (M / 2) * ‖z‖^3 := by
  let F : ℝ → ℝ := fun t ↦ f (x + t • z)
  let I := Icc (0 : ℝ) 1
  have hF : ContDiff ℝ 3 F := hf.comp (by fun_prop)
  have hDeriv (k : ℕ) (hk : k ≤ 3) {t : ℝ} (ht : t ∈ I) :
      iteratedDerivWithin k F I t = iteratedFDeriv ℝ k f (x + t • z) (fun _ ↦ z) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hF.of_le (by exact_mod_cast hk)).contDiffAt ht]
    exact iteratedDeriv_affine_line hf hk x z t
  have hEstimate : ∀ t ∈ I, ‖iteratedDerivWithin 3 F I t‖ ≤ M * ‖z‖^3 := by
    intro t ht
    rw [hDeriv 3 le_rfl ht]
    exact (by simpa using
      (iteratedFDeriv ℝ 3 f (x + t • z)).le_opNorm (fun _ ↦ z) :
      ‖iteratedFDeriv ℝ 3 f (x + t • z) (fun _ ↦ z)‖ ≤
        ‖iteratedFDeriv ℝ 3 f (x + t • z)‖ * ‖z‖ ^ 3).trans
        (mul_le_mul_of_nonneg_right (h₃ _) (by positivity))
  have hBound := taylor_mean_remainder_bound (f := F) (a := 0) (b := 1)
    (x := 1) (n := 2) hF.contDiffOn (by norm_num) hEstimate
  have h₀ : (0 : ℝ) ∈ I := by norm_num [I]
  have hVec : (fun _ : Fin 2 ↦ z) = ![z, z] := by
    ext i
    fin_cases i <;> rfl
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, Nat.factorial,
    Nat.cast_one, sub_zero, one_pow, mul_one, smul_eq_mul] at hBound
  change ‖F 1 - (F 0 + _ * iteratedDerivWithin 1 F I 0 +
    _ * iteratedDerivWithin 2 F I 0)‖ ≤ _ at hBound
  rw [hDeriv 1 (by decide) h₀, hDeriv 2 (by decide) h₀,
    iteratedFDeriv_one_apply, hVec] at hBound
  simp only [F, zero_smul, one_smul, add_zero, Real.norm_eq_abs] at hBound
  calc
    _ = |f (x + z) - (f x + fderiv ℝ f x z +
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x ![z, z])| := by
      congr 1
      ring
    _ = |f (x + z) - f x - fderiv ℝ f x z -
        iteratedFDeriv ℝ 2 f x ![z, z] / 2| := by
      congr 1
      ring
    _ ≤ (M / 2) * ‖z‖ ^ 3 := by
      convert hBound using 1 <;> ring_nf

end Codimension
