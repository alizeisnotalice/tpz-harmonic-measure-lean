module

public import Codimension.RetainedPairGeometry
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Harmonic Filter
open scoped ENNReal

namespace Codimension

/-- Spatial input (2.7) and the Frostman input for a single comparison,
with the two genuine pole domains rather than arbitrary Green functions. -/
structure RepairedPairData {n : ℕ} (p : Ambient n) (D D' K F : Set (Ambient n))
    (s s' : ℝ) : Prop where
  retained : F ⊆ K
  frontierK : K ⊆ frontier D
  frostman : IsFrostman s ((harmonicMeasure D' p).restrict F)
  decays : ∃ C C' r : ℝ, 0 ≤ C ∧ 0 ≤ C' ∧ 0 < r ∧
    (∀ x ∈ D, Metric.infDist x K < r →
       greenNewton D p x ≤ C * (Metric.infDist x K)^(s'+2-(n : ℝ))) ∧
    (∀ᵐ x : Ambient n ∂volume, Metric.infDist x F < r →
       greenNewton D' p x ≤ C' * (Metric.infDist x F)^(s'+2-(n : ℝ))) ∧
    ∀ x ∈ D', Metric.infDist x F < r →
       greenNewton D' p x ≤ C' * (Metric.infDist x F)^(s'+2-(n : ℝ))

/-- Build a nontrivial retained compact and all adjacent pairs needed in
the bounded-domain argument. Only the analytic comparison itself is left
to be proved on these pairs. -/
theorem exists_actual_repaired_pairs {n : ℕ} (hn : 3 ≤ n)
    {Ω K₀ : Set (Ambient n)} (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (B : ℕ → Set (Ambient n)) (hB : ∀ j, IsOpen (B j))
    (hBb : ∀ j, Bornology.IsBounded (B j)) (hBm : Monotone B)
    (hΩB : Ω ⊆ B 0)
    (hK₀ : IsCompact K₀) (hK₀front : K₀ ⊆ frontier Ω)
    {p : Ambient n} (hp : p ∈ Ω) (ν : Measure (Ambient n)) [IsFiniteMeasure ν]
    (hdom : ν ≤ harmonicMeasure Ω p) (hpos : 0 < ν K₀)
    {s s' : ℝ} (hs₀ : (n : ℝ)-1 < s) (hss' : s < s') (hs' : s' < n)
    (hF : IsFrostman s' ν) :
    ∃ K : ℕ → Set (Ambient n),
      K 0 = K₀ ∧ (∀ j, IsCompact (K j)) ∧ Antitone K ∧
      let F := ⋂ j, K j
      let D := fun j => connectedComponentIn (B j \ K j) p
      IsCompact F ∧ 0 < ν F ∧ Monotone D ∧
      (∀ j, Ω ⊆ D j ∧ IsOpen (D j) ∧ Bornology.IsBounded (D j) ∧ IsConnected (D j)) ∧
      (∀ j, ν.restrict (K j) ≤ harmonicMeasure (D j) p) ∧
      ∀ j, RepairedPairData p (D j) (D (j+1)) (K (j+1)) F s s' := by
  have hs₀' : (n : ℝ)-1 < s' := hs₀.trans hss'
  obtain ⟨K,hK0,hK,hanti,hFc,hFpos,hDm,hD,hν,hst⟩ :=
    exists_repaired_green_sequence hn hΩ hconn B hB hBb hBm hΩB
      hK₀ hK₀front hp ν hdom hpos hs₀' hs' hF
  let F := ⋂ j, K j
  let D := fun j => connectedComponentIn (B j \ K j) p
  have hFn : F.Nonempty := by
    by_contra hh
    change 0 < ν F at hFpos
    exact hFpos.ne' (by rw [Set.not_nonempty_iff_eq_empty.mp hh, measure_empty])
  have hnn : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨K,hK0,hK,hanti,hFc,hFpos,hDm,hD,hν,?_⟩
  intro j
  have hFK : F ⊆ K (j+1) := iInter_subset K _
  obtain ⟨hfront,C,R,r,hC,hR,hr,hmass,hae,hpt⟩ := hst j
  obtain ⟨_,C',R',r',hC',hR',hr',hmass',hae',hpt'⟩ := hst (j+1)
  obtain ⟨hfrost,hnear,hnearPt⟩ :=
    repaired_lookahead_bounds (by linarith : 0 ≤ s) hss'.le (by linarith)
      (hD (j+1)).2.1 (iInter_subset K _) hFn hC' hR' hmass' hae' hpt'
  refine ⟨hFK,hfront,hfrost,C,C',min 1 (min r r'),hC,hC',lt_min zero_lt_one (lt_min hr hr'),?_,?_,?_⟩
  · intro x hx ht
    exact hpt x hx (ht.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  · filter_upwards [hnear] with x hx
    exact fun ht => hx (ht.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  · exact fun x hx ht => hnearPt x hx (ht.trans_le ((min_le_right _ _).trans (min_le_right _ _)))

end Codimension
