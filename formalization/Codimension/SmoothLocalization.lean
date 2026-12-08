module

public import Codimension.Statements
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic

@[expose] public section

/-! A local smooth function can be cut off without changing it on a smaller ball. -/

open Set Filter
open scoped Topology

namespace Codimension

theorem exists_smooth_compact_eqOn_closedBall {n : ℕ} {x : Ambient n} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) {U : Set (Ambient n)} (hU : IsOpen U)
    (hball : Metric.closedBall x R ⊆ U) {f : Ambient n → ℝ}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U) :
    ∃ g : Ambient n → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
      HasCompactSupport g ∧ EqOn g f (Metric.closedBall x r) := by
  let b : ContDiffBump x := ⟨r, R, hr, hrR⟩
  let g (y : Ambient n) := b y * f y
  refine ⟨g, ?_, b.hasCompactSupport.mul_right, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · exact b.contDiffAt.mul ((hf y hy).contDiffAt (hU.mem_nhds hy))
    · have hy' : y ∈ (Metric.closedBall x R)ᶜ := fun h => hy (hball h)
      have hz : g =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy'] with z hz
        have hdist : R ≤ dist z x := le_of_not_ge (fun h => hz (Metric.mem_closedBall.mpr h))
        change b z * f z = 0
        rw [b.zero_of_le_dist hdist, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  · intro y hy
    change b y * f y = f y
    rw [b.one_of_mem_closedBall hy, one_mul]

end Codimension
