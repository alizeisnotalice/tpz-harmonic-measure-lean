module

public import Codimension.FixedSource
public import Codimension.PoleComponentBall
import Mathlib.Tactic

@[expose] public section

/-! Reduction of the geometric assertion to bounded connected domains. -/

open MeasureTheory Metric Set
open scoped ENNReal

namespace Codimension

def BoundedGeometricImplication : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ s s' C : ℝ,
    (n : ℝ) - 1 < s → s < s' → s' < n → FixedSourceBound n s C →
    ∀ D : DomainPole n, Bornology.IsBounded D.domain →
      ENNReal.ofReal s' < exitDimension D → 1 - ((n : ℝ) - s) ≤ C

theorem geometricImplication_of_bounded (hbounded : BoundedGeometricImplication) :
    GeometricImplication := by
  intro n hn s s' C hs hss' hs'n hsource D hD
  by_contra! hfalse
  refine (not_le_of_gt hD) ?_
  change Harmonic.upperHausdorffDimension (Harmonic.harmonicMeasure D.domain D.pole) ≤ _
  apply upperHausdorffDimension_harmonicMeasure_le_of_poleComponentBalls
    (by omega) D.pole D.domain _ D.isOpen D.pole_mem
  intro Ω hΩopen hΩbounded hΩconnected hΩpole
  have hΩnonzero : Harmonic.harmonicMeasure Ω D.pole ≠ 0 := by
    let _ := Harmonic.harmonicMeasure_isProbabilityMeasure (by omega : 0 < n)
      D.pole hΩopen hΩbounded
    intro hzero
    have hone : Harmonic.harmonicMeasure Ω D.pole univ = 1 := measure_univ
    simp [hzero] at hone
  let Dj : DomainPole n := ⟨Ω, D.pole, hΩopen, hΩconnected, hΩpole, hΩnonzero⟩
  change exitDimension Dj ≤ ENNReal.ofReal s'
  by_contra! hDj
  exact (not_le_of_gt hfalse) (hbounded n hn s s' C hs hss' hs'n hsource Dj hΩbounded hDj)

end Codimension
