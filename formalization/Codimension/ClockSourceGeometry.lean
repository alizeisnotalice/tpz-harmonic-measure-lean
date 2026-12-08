module
public import Codimension.ClockSourceIntegratedSplit
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory Filter Function

namespace Codimension

theorem clock_thickening_far_separation {n : ℕ} {F : Set (Ambient n)}
    (hF : F.Nonempty) {h : ℝ} {x y : Ambient n}
    (hx : x ∈ Metric.thickening h F) (hy : y ∉ Metric.thickening (2*h) F) :
    h ≤ ‖x-y‖ := by
  have hx' := (Metric.mem_thickening_iff_infDist_lt hF).mp hx
  have hy' : 2*h ≤ Metric.infDist y F :=
    le_of_not_gt (fun hh => hy ((Metric.mem_thickening_iff_infDist_lt hF).mpr hh))
  have hxy : Metric.infDist y F ≤ Metric.infDist x F+dist y x :=
    Metric.infDist_le_infDist_add_dist
  rw [dist_comm y x,dist_eq_norm] at hxy
  linarith

theorem clock_thickening_pole_separation {n : ℕ} {F : Set (Ambient n)}
    (hF : F.Nonempty) {h : ℝ} {x p : Ambient n}
    (hx : x ∈ Metric.thickening h F) (hp : 2*h < Metric.infDist p F) :
    h ≤ ‖x-p‖ := by
  exact clock_thickening_far_separation hF hx
    (fun hh => hp.not_gt ((Metric.mem_thickening_iff_infDist_lt hF).mp hh))

theorem clock_restrict_carried_inter {n : ℕ} (μ : Measure (Ambient n))
    {S K : Set (Ambient n)} (hs : MeasurableSet S) (hk : MeasurableSet K)
    (hμ : μ Kᶜ = 0) : (μ.restrict S) (K ∩ S)ᶜ = 0 := by
  rw [Measure.restrict_apply (hk.inter hs).compl]
  apply measure_mono_null (t := Kᶜ) _ hμ
  intro x hx hxK
  exact hx.1 ⟨hxK,hx.2⟩

theorem clock_restrict_carried_mono {n : ℕ} (μ : Measure (Ambient n))
    (S : Set (Ambient n)) {K : Set (Ambient n)} (hμ : μ Kᶜ = 0) :
    (μ.restrict S) Kᶜ = 0 :=
  le_antisymm ((Measure.restrict_le_self Kᶜ).trans_eq hμ) bot_le

end Codimension
