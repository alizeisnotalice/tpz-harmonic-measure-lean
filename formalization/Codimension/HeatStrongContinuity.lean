module

public import Codimension.TorusHeatSemigroup
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

open Filter Topology
open scoped Topology

namespace Codimension

/-- Dominated convergence for square coefficient energies along an arbitrary
filter.  This is the tail estimate behind Fourier-side strong continuity. -/
theorem tendsto_tsum_sq_mul_of_dominated_filter
    {α ι : Type*} {l : Filter α} (a : ι → ℂ) (b : α → ι → ℂ)
    (ha : Summable (fun k => ‖a k‖ ^ 2))
    (hlim : ∀ k, Tendsto (fun x => b x k) l (𝓝 0))
    (hbound : ∀ᶠ x in l, ∀ k, ‖b x k‖ ≤ 2) :
    Tendsto (fun x => ∑' k, ‖b x k * a k‖ ^ 2) l (𝓝 0) := by
  have hsum : Summable (fun k => 4 * ‖a k‖ ^ 2) := ha.mul_left 4
  have hpoint (k : ι) : Tendsto (fun x => ‖b x k * a k‖ ^ 2) l (𝓝 0) := by
    have hmul := (hlim k).mul (tendsto_const_nhds (x := a k))
    simpa using hmul.norm.pow 2
  have hdom : ∀ᶠ x in l, ∀ k, ‖‖b x k * a k‖ ^ 2‖ ≤ 4 * ‖a k‖ ^ 2 := by
    filter_upwards [hbound] with x hx k
    have hnonneg : 0 ≤ ‖b x k * a k‖ ^ 2 := sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, norm_mul]
    have hb2 : ‖b x k‖ ^ 2 ≤ 4 := by
      calc
        ‖b x k‖ ^ 2 ≤ (2 : ℝ) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mpr (hx k)
        _ = 4 := by norm_num
    calc
      (‖b x k‖ * ‖a k‖) ^ 2 = ‖b x k‖ ^ 2 * ‖a k‖ ^ 2 := by ring
      _ ≤ 4 * ‖a k‖ ^ 2 := mul_le_mul_of_nonneg_right hb2 (sq_nonneg _)
  simpa using tendsto_tsum_of_dominated_convergence hsum hpoint hdom

end Codimension
