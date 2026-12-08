module

public import Codimension.BallExitSupport
import Mathlib.Tactic

@[expose] public section

/-! Positivity of the Green representative from ball exit support. -/

open Filter Set Harmonic MeasureTheory InnerProductSpace
open scoped Topology

namespace Codimension

/-- Full support of the centered exit law propagates a Green zero through
the interior. Positivity near the pole and connectedness exclude any such
zero. -/
theorem greenNewton_pos_interior_of_sphere_support {n : ℕ} (hn : 3 ≤ n)
    (hSphere : ∀ x : Ambient n, ∀ r > 0,
      Metric.sphere x r ⊆ (harmonicMeasure (Metric.ball x r) x).support)
    {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hconn : IsPreconnected D) {p x : Ambient n} (hp : p ∈ D) (hx : x ∈ D) (hxne : x ≠ p) :
    0 < greenNewton D p x := by
  let U := D \ {p}
  let G := greenNewton D p
  let Z := U ∩ G ⁻¹' {0}
  let P := D \ Z
  have hn₀ : 0 < n := by omega
  have hU : IsOpen U := hD.sdiff isClosed_singleton
  have hsub : U ⊆ (frontier D ∪ {p})ᶜ := by
    rintro y ⟨hy, hne⟩ (hf | he)
    · exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hD) hf hy
    · exact hne he
  have hG : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G U :=
    (contDiffOn_infty_greenNewton_off_frontier hn₀ hD hb hp).mono hsub
  have hh : HarmonicOnNhd G U := harmonicOnNhd_greenNewton_interior hn₀ hD hb hp
  have hge (y : Ambient n) (hy : y ∈ U) : 0 ≤ G y :=
    greenNewton_nonneg_off_frontier hn p hD hb hp y (hsub hy)
  have hZ : IsOpen Z := isOpen_zeroSet_of_sphere_exit_support hn₀ hSphere hU hG hge hh
  have hpZ : p ∉ Z := fun h => h.1.2 (mem_singleton p)
  have hP : IsOpen P := by
    apply isOpen_iff_eventually.mpr
    intro y hy
    by_cases he : y = p
    · subst y
      have hnear := eventually_nhdsWithin_iff.mp (greenNewton_pos_near_pole hn hD hb hp)
      filter_upwards [hD.mem_nhds hp, hnear] with z hz hpos
      refine ⟨hz, ?_⟩
      intro hZz
      have hpositive : 0 < G z := hpos hZz.1.2
      exact hpositive.ne' hZz.2
    · have hyU : y ∈ U := ⟨hy.1, he⟩
      have hy0 : G y ≠ 0 := fun h => hy.2 ⟨hyU, h⟩
      have hyp : 0 < G y := lt_of_le_of_ne (hge y hyU) (Ne.symm hy0)
      have hGc := (hG.continuousOn y hyU).continuousAt (hU.mem_nhds hyU)
      filter_upwards [hU.mem_nhds hyU, hGc.tendsto (Ioi_mem_nhds hyp)] with z hz hpos
      refine ⟨hz.1, ?_⟩
      have hpos' : 0 < G z := hpos
      exact fun hzZ => hpos'.ne' hzZ.2
  have hcover : D ⊆ P ∪ Z := by
    intro y hy
    by_cases hz : y ∈ Z
    · exact Or.inr hz
    · exact Or.inl ⟨hy, hz⟩
  have hdisj : Disjoint P Z := disjoint_left.mpr (fun _ hy hz => hy.2 hz)
  have hsubset : D ⊆ P :=
    hconn.subset_left_of_subset_union hP hZ hdisj hcover ⟨p, hp, hp, hpZ⟩
  have hxU : x ∈ U := ⟨hx, hxne⟩
  have hne : G x ≠ 0 := fun h => (hsubset hx).2 ⟨hxU, h⟩
  exact lt_of_le_of_ne (hge x hxU) (Ne.symm hne)

end Codimension
