module

public import Codimension.GreenJointContinuity
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Filter Harmonic
open scoped ENNReal Topology

namespace Codimension

theorem killedOccupation_apply_greenNewton {n : ℕ} (hn : 3 ≤ n)
    {D B : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hB : MeasurableSet B) (x : Ambient n) :
    killedOccupation D x B = ∫⁻ y in B, ENNReal.ofReal (2 * greenNewton D x y) := by
  let f : Ambient n → ℝ≥0∞ := B.indicator 1
  have hfm : Measurable f := measurable_const.indicator hB
  have he := lintegral_killedOccupation_eq_twice_greenDensity (by omega : 0 < n) x hD hDb f hfm
  have hF : (fun y => ENNReal.ofReal (2 * occupationGreenDensity D x y) * f y) =
      B.indicator (fun y => ENNReal.ofReal (2 * occupationGreenDensity D x y)) := by
    funext y
    by_cases hy : y ∈ B <;> simp [f, hy]
  have hleft : (∫⁻ y, f y ∂killedOccupation D x) = killedOccupation D x B :=
    lintegral_indicator_one hB
  rw [hleft, hF, lintegral_indicator hB] at he
  rw [he]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (s := B) (occupationGreenDensity_eq_newton_ae hn x hD hDb)] with y hy
  rw [hy, greenNewton]

private theorem bounded_open_compl_nonempty {n : ℕ} (hn : 0 < n) (p : Ambient n)
    {D : Set (Ambient n)} (hDb : Bornology.IsBounded D) : Dᶜ.Nonempty := by
  have hne : ∃ path : Path (Ambient n), exitTime D path ≠ ⊤ :=
    (euclideanWiener_ae_finiteExit hn p hDb).exists
  obtain ⟨path, h⟩ := hne
  obtain ⟨t, ht⟩ := (exitTime_ne_top_iff D path).mp h
  exact ⟨path t, ht⟩

private theorem not_greenNewton_lt_swap {n : ℕ} (hn : 3 ≤ n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {p y : Ambient n} (hp : p ∈ D) (hy : y ∈ D) (hne : p ≠ y) :
    ¬ greenNewton D p y < greenNewton D y p := by
  intro hlt
  let a := greenNewton D p y
  let b := greenNewton D y p
  let ε := (b-a)/3
  have hε : 0 < ε := by dsimp [ε, a,b]; linarith
  have ha₀ : 0 ≤ a := greenNewton_nonneg_off_frontier hn p hD hDb hp y
    (by
      intro h
      rcases h with hf | he
      · exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hD) hf) hy
      · exact hne (mem_singleton_iff.mp he).symm)
  obtain ⟨r₁, hr₁, h₁⟩ := Metric.continuousWithinAt_iff.mp
    (continuousWithinAt_greenNewton_joint hn hD hDb hp hy hne) ε hε
  obtain ⟨r₂, hr₂, h₂⟩ := Metric.continuousWithinAt_iff.mp
    (continuousWithinAt_greenNewton_joint hn hD hDb hy hp hne.symm) ε hε
  obtain ⟨rp, hrp, hbp⟩ := Metric.isOpen_iff.mp hD p hp
  obtain ⟨ry, hry, hby⟩ := Metric.isOpen_iff.mp hD y hy
  let r := min (min r₁ r₂) (min rp ry)
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (lt_min hrp hry)
  let A := Metric.ball p r
  let B := Metric.ball y r
  have hAD : A ⊆ D := (Metric.ball_subset_ball ((min_le_right _ _).trans
    (min_le_left _ _))).trans hbp
  have hBD : B ⊆ D := (Metric.ball_subset_ball ((min_le_right _ _).trans
    (min_le_right _ _))).trans hby
  have hA : MeasurableSet A := Metric.isOpen_ball.measurableSet
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hlt₁ (x z : Ambient n) (hx : x ∈ A) (hz : z ∈ B) : greenNewton D x z ≤ a+ε := by
    have hh := h₁ (show (x,z) ∈ D ×ˢ D from ⟨hAD hx,hBD hz⟩)
      (show dist (x,z) (p,y) < r₁ from
        (max_lt (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hz)).trans_le
          ((min_le_left _ _).trans (min_le_left _ _)))
    change dist (greenNewton D x z) a < ε at hh
    rw [Real.dist_eq, abs_lt] at hh
    linarith [hh.2]
  have hlt₂ (x z : Ambient n) (hx : x ∈ A) (hz : z ∈ B) : b-ε ≤ greenNewton D z x := by
    have hh := h₂ (show (z,x) ∈ D ×ˢ D from ⟨hBD hz,hAD hx⟩)
      (show dist (z,x) (y,p) < r₂ from
        (max_lt (Metric.mem_ball.mp hz) (Metric.mem_ball.mp hx)).trans_le
          ((min_le_left _ _).trans (min_le_right _ _)))
    change dist (greenNewton D z x) b < ε at hh
    rw [Real.dist_eq, abs_lt] at hh
    linarith [hh.1]
  have hupper : (∫⁻ x in A, killedOccupation D x B) ≤
      ENNReal.ofReal (2*(a+ε)) * volume B * volume A := by
    rw [← Measure.restrict_apply_univ (s := A), ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hA] with x hx
    rw [killedOccupation_apply_greenNewton hn hD hDb hB x,
      ← Measure.restrict_apply_univ (s := B), ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hB] with z hz
    exact ENNReal.ofReal_le_ofReal (by linarith [hlt₁ x z hx hz])
  have hlower : ENNReal.ofReal (2*(b-ε)) * volume A * volume B ≤
      ∫⁻ z in B, killedOccupation D z A := by
    rw [← Measure.restrict_apply_univ (s := B), ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hB] with z hz
    rw [killedOccupation_apply_greenNewton hn hD hDb hA z,
      ← Measure.restrict_apply_univ (s := A), ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hA] with x hx
    exact ENNReal.ofReal_le_ofReal (by linarith [hlt₂ x z hx hz])
  have hAfin : volume A ≠ ∞ :=
    ((measure_mono (subset_closure (s := A))).trans_lt
      Metric.isBounded_ball.isCompact_closure.measure_lt_top).ne
  have hBfin : volume B ≠ ∞ :=
    ((measure_mono (subset_closure (s := B))).trans_lt
      Metric.isBounded_ball.isCompact_closure.measure_lt_top).ne
  have hA₀ : volume A ≠ 0 := (Metric.measure_ball_pos volume p hr).ne'
  have hB₀ : volume B ≠ 0 := (Metric.measure_ball_pos volume y hr).ne'
  have hgap : ENNReal.ofReal (2*(a+ε)) < ENNReal.ofReal (2*(b-ε)) := by
    apply (ENNReal.ofReal_lt_ofReal_iff (by dsimp [ε]; linarith)).mpr
    dsimp [ε]
    linarith
  have hstrict := ENNReal.mul_lt_mul_left hA₀ hAfin (ENNReal.mul_lt_mul_left hB₀ hBfin hgap)
  have hlower' : ENNReal.ofReal (2*(b-ε)) * volume B * volume A ≤
      ∫⁻ z in B, killedOccupation D z A := by
    rw [mul_right_comm]
    exact hlower
  have hsym := lintegral_killedOccupation_rect_symm hD hDb
    (bounded_open_compl_nonempty (by omega) p hDb) hA hB hAD hBD
  exact (not_lt_of_ge (hlower'.trans (hsym.symm.trans_le hupper))) hstrict

/-- Pointwise interior reciprocity of the actual Newtonian Green representative. -/
theorem greenNewton_symm {n : ℕ} (hn : 3 ≤ n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {p y : Ambient n} (hp : p ∈ D) (hy : y ∈ D) :
    greenNewton D p y = greenNewton D y p := by
  by_cases h : p = y
  · subst y
    rfl
  · exact le_antisymm (le_of_not_gt (not_greenNewton_lt_swap hn hD hDb hy hp (Ne.symm h)))
      (le_of_not_gt (not_greenNewton_lt_swap hn hD hDb hp hy h))

end Codimension
