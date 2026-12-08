module

public import Codimension.FrostmanPotentialDecay
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

@[expose] public section

/-! Uniform Green power decay measured by distance to a nonempty compact
family of Frostman centers where the Newtonian representative vanishes.
A countable dense set of centers is essential in the a.e. conclusion. -/

open MeasureTheory Set Filter Harmonic
open scoped ENNReal

namespace Codimension

theorem exists_greenNewton_decay_infDist_of_compact_center_zero {n : ℕ} (hn : 3 ≤ n)
    {D E : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hE : IsCompact E) (hEn : E.Nonempty) {p : Ambient n} (hp : p ∈ D)
    {s K r₀ r : ℝ}
    (hs₀ : (n : ℝ)-1 < s) (hs₁ : s < n) (hK : 0 ≤ K) (hr₀ : 0 < r₀)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hrF : r ≤ r₀/4)
    (hsep : ∀ z ∈ E, 2*r ≤ ‖z-p‖)
    (hcenter : ∀ z ∈ E, ∀ t : ℝ, 0 < t → t ≤ r₀ →
      harmonicMeasure D p (Metric.ball z t) ≤ ENNReal.ofReal (K * t ^ s))
    (hzero : ∀ z ∈ E, greenNewton D p z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ᵐ x : Ambient n ∂volume, Metric.infDist x E < r →
        greenNewton D p x ≤ C * (Metric.infDist x E)^(s+2-(n : ℝ))) ∧
      ∀ x ∈ D, Metric.infDist x E < r →
        greenNewton D p x ≤ C * (Metric.infDist x E)^(s+2-(n : ℝ)) := by
  classical
  obtain ⟨C, hC, hlocal⟩ := exists_uniform_greenNewton_power_decay_of_center_zero
    hn hD hDb hp hs₀ hs₁ hK hr₀ hr hr₁ hrF
  refine ⟨C, hC, ?_, ?_⟩
  · obtain ⟨S, hSE, hSc, hES⟩ := hE.exists_countable_dense_subset
    letI : Countable S := hSc.to_subtype
    let β : ℝ := s + 2 - (n : ℝ)
    have hb : 0 ≤ β := by dsimp [β]; linarith
    have hcount : ∀ᵐ x : Ambient n ∂volume, ∀ z : S, x ∈ Metric.ball z.1 r →
        greenNewton D p x ≤ C * ‖x-z.1‖ ^ β := by
      apply ae_all_iff.mpr
      intro z
      exact (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp
        ((hlocal z.1 (hsep z.1 (hSE z.2)) (hcenter z.1 (hSE z.2)) (hzero z.1 (hSE z.2))).1)
    filter_upwards [hcount] with x hx
    intro hdist
    obtain ⟨z, hz, hdz⟩ := hE.exists_infDist_eq_dist hEn x
    let A : Set (Ambient n) := {w | r ≤ dist x w ∨
      greenNewton D p x ≤ C * ‖x-w‖ ^ β}
    have hdcont : Continuous (fun w : Ambient n => dist x w) := continuous_const.dist continuous_id
    have hpowcont : Continuous (fun w : Ambient n => C * ‖x-w‖ ^ β) :=
      continuous_const.mul (((continuous_const.sub continuous_id).norm).rpow_const
        (fun _ => Or.inr hb))
    have hAcl : IsClosed A :=
      (isClosed_le continuous_const hdcont).union (isClosed_le continuous_const hpowcont)
    have hSA : S ⊆ A := by
      intro w hw
      by_cases hwr : dist x w < r
      · exact Or.inr (hx ⟨w, hw⟩ (Metric.mem_ball.mpr hwr))
      · exact Or.inl (le_of_not_gt hwr)
    have hzA := (closure_minimal hSA hAcl) (hES hz)
    change r ≤ dist x z ∨ greenNewton D p x ≤ C * ‖x-z‖ ^ β at hzA
    have hzr : dist x z < r := hdz ▸ hdist
    have hh := hzA.resolve_left (not_le_of_gt hzr)
    simpa only [← dist_eq_norm, ← hdz, β] using hh
  · intro x hx hdist
    obtain ⟨z, hz, hdz⟩ := hE.exists_infDist_eq_dist hEn x
    have hb : x ∈ Metric.ball z r := Metric.mem_ball.mpr (hdz ▸ hdist)
    have hh := (hlocal z (hsep z hz) (hcenter z hz) (hzero z hz)).2 x ⟨hx, hb⟩
    simpa only [← dist_eq_norm, ← hdz] using hh

end Codimension
