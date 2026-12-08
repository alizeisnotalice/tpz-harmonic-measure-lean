module

public import Codimension.ClockMollifiedGreen
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory Filter Harmonic Function
open scoped Topology

namespace Codimension

/-- A ball around a retained point stays in its repaired pole component
when it is strictly below both retained-set distance and pole distance. -/
theorem closedBall_subset_repaired_punctured {n : ℕ}
    {B K : Set (Ambient n)} {p x : Ambient n}
    (hx : x ∈ connectedComponentIn (B \ K) p)
    {d : ℝ} (hd : 0 ≤ d)
    (hB : Metric.closedBall x d ⊆ B)
    (hK : d < Metric.infDist x K) (hp : d < dist x p) :
    Metric.closedBall x d ⊆ connectedComponentIn (B \ K) p \ {p} := by
  have hsub : Metric.closedBall x d ⊆ B \ K := by
    intro y hy
    refine ⟨hB hy,?_⟩
    intro hyK
    have hxy : dist x y ≤ d := by
      simpa only [Metric.mem_closedBall,dist_comm y x] using hy
    exact (not_le_of_gt hK) ((Metric.infDist_le_dist_of_mem hyK).trans hxy)
  have hc := (Metric.isConnected_closedBall hd).isPreconnected.subset_connectedComponentIn
    (Metric.mem_closedBall_self hd) hsub
  rw [← connectedComponentIn_eq hx] at hc
  intro y hy
  refine ⟨hc hy,?_⟩
  intro he
  have hy' : y = p := mem_singleton_iff.mp he
  subst y
  exact (not_le_of_gt hp) (by simpa only [Metric.mem_closedBall,dist_comm p x] using hy)

/-- Step (2.11) gives a single power-law radius for the retained points.
The auxiliary scale δ bounds separation from p and from the outer ball. -/
theorem exists_retained_interior_radius {n : ℕ}
    {D B K : Set (Ambient n)} {p : Ambient n}
    (hD : D ⊆ connectedComponentIn (B \ K) p)
    (u g : Ambient n → ℝ) {C ρ β γ δ : ℝ}
    (hC : 0 ≤ C) (hρ : 0 < ρ) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hdec : ∀ x ∈ D, Metric.infDist x K < ρ → g x ≤ C*(Metric.infDist x K)^β) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ D, 0 < u x → u x ≤ 1 → (u x)^(1+γ) ≤ g x →
      Metric.closedBall x δ ⊆ B → δ ≤ dist x p →
      ∃ d : ℝ, 0 < d ∧ c*(u x)^((1+γ)/β) ≤ d ∧
        Metric.closedBall x d ⊆ connectedComponentIn (B \ K) p \ {p} := by
  obtain ⟨c,hc,hlow⟩ := retained_distance_power_lower hC hρ hβ hγ
  refine ⟨min δ c / 2,by positivity,?_⟩
  intro x hx hu hu₁ hg hxB hxp
  let d := min δ (Metric.infDist x K) / 2
  have hpow : 0 < (u x)^((1+γ)/β) := Real.rpow_pos_of_pos hu _
  have hdist := hlow hu hu₁ Metric.infDist_nonneg hg (hdec x hx)
  have hd0 : 0 < Metric.infDist x K := (mul_pos hc hpow).trans_le hdist
  have hd : 0 < d := by dsimp [d]; positivity
  have hPow1 : (u x)^((1+γ)/β) ≤ 1 := Real.rpow_le_one hu.le hu₁ (by positivity)
  refine ⟨d,hd,?_,?_⟩
  · have hMin : min δ c * (u x)^((1+γ)/β) ≤ min δ (Metric.infDist x K) := by
      apply le_min
      · exact (mul_le_of_le_one_right (by positivity) hPow1).trans (min_le_left _ _)
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hpow.le).trans hdist
    dsimp [d]
    linarith only [hMin, show min δ c / 2 * (u x)^((1+γ)/β) =
      min δ c * (u x)^((1+γ)/β) / 2 by ring]
  · have hdδ : d < δ := by dsimp [d]; linarith [min_le_left δ (Metric.infDist x K)]
    have hdK : d < Metric.infDist x K := by
      dsimp [d]
      linarith [min_le_right δ (Metric.infDist x K)]
    exact closedBall_subset_repaired_punctured (hD hx) hd.le
      ((Metric.closedBall_subset_closedBall hdδ.le).trans hxB) hdK (hdδ.trans_le hxp)

end Codimension
