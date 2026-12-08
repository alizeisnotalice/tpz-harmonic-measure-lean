module

public import Codimension.Statements
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Tactic

@[expose] public section

open Filter Set
open scoped Topology

namespace Codimension

private theorem iteratedDeriv_affine_line_one_local {n : ℕ} {f : Ambient n → ℝ}
    {x z : Ambient n} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f (x + t • z)) :
    iteratedDeriv 1 (fun s : ℝ ↦ f (x + s • z)) t =
      fderiv ℝ f (x + t • z) z := by
  rw [iteratedDeriv_one]
  simpa using
    (hf.differentiableAt (by norm_num)).deriv_comp_add_smul (x := x) (y := z) (t := t)

private theorem iteratedDeriv_affine_line_two_local {n : ℕ} {f : Ambient n → ℝ}
    {U : Set (Ambient n)} (hU : IsOpen U) {x z : Ambient n} {t : ℝ}
    (htU : x + t • z ∈ U) (hf : ContDiffOn ℝ 2 f U) :
    iteratedDeriv 2 (fun s : ℝ ↦ f (x + s • z)) t =
      iteratedFDeriv ℝ 2 f (x + t • z) (fun _ ↦ z) := by
  let F : ℝ → ℝ := fun s ↦ f (x + s • z)
  let G : ℝ → ℝ := fun s ↦ iteratedFDeriv ℝ 1 f (x + s • z) (fun _ ↦ z)
  have hline : Continuous (fun s : ℝ ↦ x + s • z) := by fun_prop
  have hderiv : (fun s ↦ deriv F s) =ᶠ[𝓝 t] G := by
    filter_upwards [(hU.preimage hline).mem_nhds htU] with s hs
    simpa [F, G, iteratedFDeriv_one_apply] using
      ((hf.contDiffAt (hU.mem_nhds hs)).differentiableAt (by norm_num)).deriv_comp_add_smul
        (x := x) (y := z) (t := s)
  rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one,
    hderiv.deriv_eq]
  simpa [G] using
    (hf.contDiffAt (hU.mem_nhds htU)).deriv_fderiv_add_smul (x := x) (y := z) (t := t)

/-- Local second-order Taylor estimate on an affine segment contained in an
open set with a Hessian operator-norm bound along the segment. -/
theorem affine_second_order_taylor_bound_on {n : ℕ} {f : Ambient n → ℝ}
    {U : Set (Ambient n)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    {M : ℝ} (x z : Ambient n)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • z ∈ U)
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 2 f (x + t • z)‖ ≤ M) :
    |f (x + z) - f x - fderiv ℝ f x z| ≤ M * ‖z‖ ^ 2 := by
  let F : ℝ → ℝ := fun t ↦ f (x + t • z)
  let I := Icc (0 : ℝ) 1
  have hFAt : ∀ ⦃t : ℝ⦄, t ∈ I → ContDiffAt ℝ 2 F t := by
    intro t ht
    have hAt := hf.contDiffAt (hU.mem_nhds (hseg t ht))
    simpa [F, Function.comp_def] using hAt.comp t (by fun_prop)
  have hF : ContDiffOn ℝ 2 F I := fun t ht ↦ (hFAt ht).contDiffWithinAt
  have hDerivOne {t : ℝ} (ht : t ∈ I) :
      iteratedDerivWithin 1 F I t = fderiv ℝ f (x + t • z) z := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (n := 1)
      (uniqueDiffOn_Icc zero_lt_one) ((hFAt ht).of_le (by norm_num)) ht]
    exact iteratedDeriv_affine_line_one_local
      (hf.contDiffAt (hU.mem_nhds (hseg t ht)))
  have hDerivTwo {t : ℝ} (ht : t ∈ I) :
      iteratedDerivWithin 2 F I t =
        iteratedFDeriv ℝ 2 f (x + t • z) (fun _ ↦ z) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (hFAt ht) ht]
    exact iteratedDeriv_affine_line_two_local hU (hseg t ht) hf
  have hEstimate : ∀ t ∈ I, ‖iteratedDerivWithin 2 F I t‖ ≤ M * ‖z‖ ^ 2 := by
    intro t ht
    rw [hDerivTwo ht]
    exact (by simpa using
      (iteratedFDeriv ℝ 2 f (x + t • z)).le_opNorm (fun _ ↦ z) :
      ‖iteratedFDeriv ℝ 2 f (x + t • z) (fun _ ↦ z)‖ ≤
        ‖iteratedFDeriv ℝ 2 f (x + t • z)‖ * ‖z‖ ^ 2).trans
        (mul_le_mul_of_nonneg_right (h₂ t ht) (by positivity))
  have hBound := taylor_mean_remainder_bound (f := F) (a := 0) (b := 1)
    (x := 1) (n := 1) hF (by norm_num) hEstimate
  have h₀ : (0 : ℝ) ∈ I := by norm_num [I]
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, Nat.factorial,
    Nat.cast_one, sub_zero, one_pow, mul_one, smul_eq_mul] at hBound
  change ‖F 1 - (F 0 + _ * iteratedDerivWithin 1 F I 0)‖ ≤ _ at hBound
  rw [hDerivOne h₀] at hBound
  simp only [F, zero_smul, one_smul, add_zero, Real.norm_eq_abs] at hBound
  calc
    _ = |f (x + z) - (f x + (1 : ℝ) * fderiv ℝ f x z)| := by
      congr 1
      ring
    _ ≤ M * ‖z‖ ^ 2 := by
      convert hBound using 1 <;> norm_num

end Codimension
