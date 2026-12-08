module
public import Codimension.BellmanCompositeChain
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

@[expose] public section
open Set Metric

namespace Codimension

/-- Uniform domination of the potential and its differential from an entry
norm bound and the strictly positive trace-potential floor. -/
theorem bellmanPotential_compact_bounds (γ R δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : Mat3, ‖M‖ ≤ R → δ ≤ tracePotential M →
      ‖bellmanPotential γ M‖ ≤ C ∧ ‖fderiv ℝ (bellmanPotential γ) M‖ ≤ C := by
  let K : Set Mat3 := closedBall 0 R ∩ {M | δ ≤ tracePotential M}
  have hc : IsCompact K := (isCompact_closedBall 0 R).inter_right
    (isClosed_le continuous_const contDiff_tracePotential.continuous)
  have hs (x : Mat3) (hx : x ∈ K) : ContDiffAt ℝ 2 (bellmanPotential γ) x :=
    contDiffAt_bellmanPotential (hδ.trans_le hx.2) γ
  have h₁ : ContinuousOn (fun x : Mat3 => ‖bellmanPotential γ x‖) K :=
    fun x hx => (hs x hx).continuousAt.norm.continuousWithinAt
  have h₂ : ContinuousOn (fun x : Mat3 => ‖fderiv ℝ (bellmanPotential γ) x‖) K :=
    fun x hx => (show ContDiffAt ℝ 1 (fderiv ℝ (bellmanPotential γ)) x from
      (hs x hx).fderiv_right (by norm_num)).continuousAt.norm.continuousWithinAt
  obtain ⟨a,ha⟩ := hc.bddAbove_image h₁
  obtain ⟨b,hb⟩ := hc.bddAbove_image h₂
  refine ⟨max 0 (max a b),le_max_left _ _,?_⟩
  intro M hR hδM
  have hM : M ∈ K := ⟨(mem_closedBall_zero_iff).mpr hR,hδM⟩
  exact ⟨(ha ⟨M,hM,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hb ⟨M,hM,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end Codimension
