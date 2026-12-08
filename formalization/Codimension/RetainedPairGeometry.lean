module

public import Codimension.RepairedGreenSequence
public import Codimension.FrostmanSelection
public import Codimension.NestedRetainedComparison
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Harmonic Filter
open scoped ENNReal

namespace Codimension

/-- A centered local bound with an arbitrary positive radius implies the
global unit-scale Frostman bound for the restriction of a finite measure. -/
theorem isFrostman_restrict_of_local_closedBall {n : ℕ} {s C R : ℝ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] {F : Set (Ambient n)}
    (hs : 0 ≤ s) (hC : 0 ≤ C) (hR : 0 < R)
    (hball : ∀ z ∈ F, ∀ r : ℝ, 0 < r → r ≤ R →
      μ (Metric.closedBall z r) ≤ ENNReal.ofReal (C * r ^ s)) :
    IsFrostman s (μ.restrict F) := by
  let L := max C ((μ Set.univ).toReal / R^s)
  have hCL : C ≤ L := le_max_left _ _
  have hL : 0 ≤ L := hC.trans hCL
  apply isFrostman_restrict_of_uniform_ball μ hL
  intro z hz r hr _hr2
  by_cases hle : r ≤ R
  · apply (measure_mono Metric.ball_subset_closedBall).trans
    apply (hball z hz r hr hle).trans
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCL (by positivity))
  · have hRp : 0 < R^s := Real.rpow_pos_of_pos hR _
    have hpow : R^s ≤ r^s := Real.rpow_le_rpow hR.le (le_of_not_ge hle) hs
    calc
      μ (Metric.ball z r) ≤ μ Set.univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal ((μ Set.univ).toReal) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (L * r^s) := by
        apply ENNReal.ofReal_le_ofReal
        have hLR : (μ Set.univ).toReal ≤ L * R^s :=
          (div_le_iff₀ hRp).mp (le_max_right _ _)
        exact hLR.trans (mul_le_mul_of_nonneg_left hpow hL)

/-- Looking one stage ahead bounds the larger-domain Green function by
distance to the final retained compact, and makes its exit measure
restricted to that compact Frostman. This is the second bound in (2.7)
and the restricted-measure hypothesis of Proposition 2.4. -/
theorem repaired_lookahead_bounds {n : ℕ} {s s' : ℝ} (hs : 0 ≤ s)
    (hss' : s ≤ s') (hpow : 0 ≤ s'+2-(n : ℝ))
    {D E F : Set (Ambient n)} {p : Ambient n} (hD : IsOpen D)
    (hFE : F ⊆ E) (hFne : F.Nonempty) {C R r : ℝ}
    (hC : 0 ≤ C) (hR : 0 < R)
    (hmass : ∀ z ∈ E, ∀ t : ℝ, 0 < t → t ≤ R →
      harmonicMeasure D p (Metric.closedBall z t) ≤ ENNReal.ofReal (C * t^s'))
    (hae : ∀ᵐ x : Ambient n ∂volume, Metric.infDist x E < r →
      greenNewton D p x ≤ C * (Metric.infDist x E)^(s'+2-(n : ℝ)))
    (hpt : ∀ x ∈ D, Metric.infDist x E < r →
      greenNewton D p x ≤ C * (Metric.infDist x E)^(s'+2-(n : ℝ))) :
    IsFrostman s ((harmonicMeasure D p).restrict F) ∧
    (∀ᵐ x : Ambient n ∂volume, Metric.infDist x F < r →
      greenNewton D p x ≤ C * (Metric.infDist x F)^(s'+2-(n : ℝ))) ∧
    ∀ x ∈ D, Metric.infDist x F < r →
      greenNewton D p x ≤ C * (Metric.infDist x F)^(s'+2-(n : ℝ)) := by
  let μ := harmonicMeasure D p
  letI : IsFiniteMeasure μ :=
    ⟨lt_of_le_of_lt (harmonicMeasure_apply_le_one D Set.univ p hD) ENNReal.one_lt_top⟩
  have hf : IsFrostman s' (μ.restrict F) :=
    isFrostman_restrict_of_local_closedBall μ (hs.trans hss') hC hR
      (fun z hz => hmass z (hFE hz))
  obtain ⟨L,hL,hf⟩ := hf
  have hdist (x : Ambient n) := Metric.infDist_le_infDist_of_subset (x := x) hFE hFne
  have hpowDist (x : Ambient n) :
      C * (Metric.infDist x E)^(s'+2-(n : ℝ)) ≤
        C * (Metric.infDist x F)^(s'+2-(n : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow Metric.infDist_nonneg (hdist x) hpow) hC
  refine ⟨⟨L,hL,?_⟩,?_,?_⟩
  · intro z t ht ht1
    exact (hf z t ht ht1).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht ht1 hss') hL))
  · filter_upwards [hae] with x hx
    exact fun h => (hx ((hdist x).trans_lt h)).trans (hpowDist x)
  · exact fun x hx h => (hpt x hx ((hdist x).trans_lt h)).trans (hpowDist x)

end Codimension
