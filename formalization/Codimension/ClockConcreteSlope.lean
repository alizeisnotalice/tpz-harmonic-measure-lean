module

public import Codimension.ClockSlopeSublevel
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory Filter Harmonic Function
open scoped ENNReal Topology

namespace Codimension

/-- Proposition 2.4's slope-sublevel energy estimate (2.12) on the
actual repaired pair, using only its spatial separation and Green decay
assumptions. The logarithmic lower limit is stated with epsilon and an
eventually quantifier. -/
theorem exists_clock_slope_sublevel_lower {n : ℕ} (hn : 3 ≤ n)
    {D B K F : Set (Ambient n)} {p : Ambient n}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hp : p ∈ D) (hDc : Dᶜ.Nonempty)
    (hB : IsOpen B) (hBb : Bornology.IsBounded B) (hK : IsCompact K)
    (hDU : D ⊆ connectedComponentIn (B \ K) p)
    (hF : IsCompact F) (hFn : F.Nonempty)
    {h β β' C C' ρ ρ' b T : ℝ}
    (hh : 0 < h) (hhp : 2*h < Metric.infDist p F)
    (hhB : ∀ z ∈ F, Metric.closedBall z (2*h) ⊆ B)
    (hβ : 1 < β) (hβ' : β < β') (hβ₂ : β < 2)
    (hC : 0 ≤ C) (hρ : 0 < ρ) (hρ' : 0 < ρ') (hb : 0 < b) (hT : 0 < T)
    (hdec : ∀ x ∈ D, Metric.infDist x K < ρ →
      greenNewton D p x ≤ C*(Metric.infDist x K)^β')
    (hbig : ∀ x ∈ connectedComponentIn (B \ K) p, Metric.infDist x F < ρ' →
      greenNewton (connectedComponentIn (B \ K) p) p x ≤ C'*(Metric.infDist x F)^β') :
    ∃ ψ : Ambient n → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
      (∀ x, ψ x ∈ Icc 0 1) ∧ EqOn ψ (fun _ => 1) (Metric.cthickening (h/2) F) ∧
      Function.support ψ = Metric.thickening h F ∧
      let U := connectedComponentIn (B \ K) p
      let a := 1-1/β
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0,
        let V := clockMollifiedGreen U p (t^2)
        (harmonicMeasure D p F).toReal - ε ≤
          (∫ x in {x | V x ∈ Ioo (2*t) T ∧
            ‖fderiv ℝ V x‖^2 + V x < b^2*(V x)^(2*a)},
            ψ x * ‖fderiv ℝ V x‖^2 / V x) / Real.log (1/t) := by
  let U := connectedComponentIn (B \ K) p
  have hU : IsOpen U := (hB.sdiff hK.isClosed).connectedComponentIn
  have hUb : Bornology.IsBounded U :=
    hBb.subset ((connectedComponentIn_subset (B \ K) p).trans sdiff_subset)
  obtain ⟨ψ,A,P,Q,hψ,hψ01,hplateau,hsupp,hψp,hA,hheight,hP,hQ⟩ :=
    exists_greenLogClock_spatial_cutoff hn hU hUb hDU hp hF hFn hh hhp
  have hpc : HasCompactSupport ψ := by
    rw [HasCompactSupport,tsupport,hsupp]
    exact hF.isBounded.thickening.isCompact_closure
  have hsep (x : Ambient n) (hx : x ∈ tsupport ψ) :
      Metric.closedBall x h ⊆ B ∧ h ≤ dist x p := by
    have hxc : x ∈ Metric.cthickening h F := by
      rw [tsupport,hsupp] at hx
      exact Metric.closure_thickening_subset_cthickening h F hx
    rw [hF.cthickening_eq_biUnion_closedBall hh.le] at hxc
    obtain ⟨z,hzF,hxz⟩ := mem_iUnion₂.mp hxc
    have hxz' : dist x z ≤ h := Metric.mem_closedBall.mp hxz
    have hpz : Metric.infDist p F ≤ dist p z := Metric.infDist_le_dist_of_mem hzF
    have hdist := dist_triangle p x z
    rw [dist_comm p x] at hdist
    refine ⟨(Metric.closedBall_subset_closedBall' (by linarith : h+dist x z ≤ 2*h)).trans
      (hhB z hzF),by linarith⟩
  have hψF := hplateau.mono (Metric.self_subset_cthickening (δ := h/2) (E := F))
  exact ⟨ψ,hψ,hψ01,hplateau,hsupp,
    clock_slope_sublevel_lower hn hD hDb hp hDc hF.measurableSet hU hUb hDU
      hψ hpc hψ01 hψp hψF hA hβ hβ' hβ₂ hC hρ hρ' hh hb hT
      hP hQ hsep hdec hbig hheight⟩

end Codimension
