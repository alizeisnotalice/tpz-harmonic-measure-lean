module
public import Codimension.ClockConcreteTwoScale
public import Codimension.ActualRepairedPairs
public import Codimension.PoleComponentBall
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory Filter Harmonic
open scoped ENNReal Topology NNReal

namespace Codimension

set_option maxHeartbeats 1000000 in
theorem geometric_coefficient_bounded_domain {n : ℕ} (hn : 3 ≤ n)
    {Ω : Set (Ambient n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) {p : Ambient n} (hp : p ∈ Ω)
    {s s' C : ℝ} (hs : (n:ℝ)-1 < s) (hss' : s < s') (hsn : s' < n)
    (hSource : FixedSourceBound n s C)
    (hdim : ENNReal.ofReal s' < upperHausdorffDimension (harmonicMeasure Ω p)) :
    1-((n:ℝ)-s) ≤ C := by
  let μ := harmonicMeasure Ω p
  letI : IsFiniteMeasure μ :=
    ⟨(harmonicMeasure_apply_le_one Ω univ p hΩ).trans_lt ENNReal.one_lt_top⟩
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hs'₀ : 0 ≤ s' := by linarith
  let s₀ : ℝ≥0 := NNReal.mk s' hs'₀
  have hdim₀ : (s₀:ℝ≥0∞) < upperHausdorffDimension μ := by
    simpa only [s₀,μ,ENNReal.ofReal_eq_coe_nnreal hs'₀] using hdim
  obtain ⟨K',hK',hK'pos,_,hFrost,_⟩ :=
    exists_compact_frostman_source_of_upperDimension μ hdim₀
  let K₀ := K' ∩ frontier Ω
  have hK₀ : IsCompact K₀ := hK'.inter_right isClosed_frontier
  have hK₀front : K₀ ⊆ frontier Ω := inter_subset_right
  have hK₀mass : μ K₀ = μ K' :=
    measure_inter_conull (harmonicMeasure_frontier_compl hΩ hp)
  have hνF : IsFrostman s' (μ.restrict K₀) := by
    have hh := hFrost.mono_measure (Measure.restrict_mono_set μ (inter_subset_left : K₀ ⊆ K'))
    exact hh
  let ν := μ.restrict K₀
  have hνdom : ν ≤ μ := Measure.restrict_le_self
  have hνpos : 0 < ν K₀ := by
    rw [show ν = μ.restrict K₀ from rfl,Measure.restrict_apply hK₀.isClosed.measurableSet,
      inter_self,hK₀mass]
    exact hK'pos
  obtain ⟨R,hR⟩ := hΩb.closure.subset_ball p
  let B := Metric.ball p R
  let Bseq : ℕ → Set (Ambient n) := fun _ => B
  obtain ⟨K,hK0,hK,hKn,Fc,Fpos,hDm,hD,hdom,hPair⟩ :=
    exists_actual_repaired_pairs hn hΩ hΩc Bseq (fun _ => Metric.isOpen_ball)
      (fun _ => Metric.isBounded_ball) (fun _ _ _ => Subset.rfl)
      (subset_closure.trans hR) hK₀ hK₀front hp ν hνdom hνpos hs hss' hsn hνF
  let F := ⋂ j, K j
  let D := fun j => connectedComponentIn (Bseq j \ K j) p
  have hF₀ : F ⊆ K₀ := (iInter_subset K 0).trans (by rw [hK0])
  have hFfront : F ⊆ frontier Ω := hF₀.trans hK₀front
  have hFB : F ⊆ B := (hFfront.trans frontier_subset_closure).trans hR
  have hpF : p ∉ F := by
    intro h
    exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hΩ)) (hFfront h) hp
  have hFn : F.Nonempty := by
    by_contra hf
    change 0 < ν F at Fpos
    exact Fpos.ne' (by rw [not_nonempty_iff_eq_empty.mp hf,measure_empty])
  have hout (j : ℕ) : F ⊆ (D j)ᶜ := by
    intro x hx hy
    exact ((connectedComponentIn_subset _ _ hy).2) ((iInter_subset K j) hx)
  have hmass : ν F ≤ harmonicMeasure (D 0) p F := by
    have hh := hdom 0 F
    rw [Measure.restrict_apply Fc.isClosed.measurableSet,
      inter_eq_left.mpr (iInter_subset K 0)] at hh
    exact hh
  have hm₀ : 0 < (harmonicMeasure (D 0) p F).toReal :=
    ENNReal.toReal_pos (Fpos.trans_le hmass).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top
        (harmonicMeasure_apply_le_one _ _ _ (hD 0).2.1))
  let β := s+2-(n:ℝ)
  let β' := s'+2-(n:ℝ)
  have hβ : 1 < β := by dsimp [β]; linarith
  have hββ' : β < β' := by dsimp [β,β']; linarith
  have hβ₂ : β < 2 := by dsimp [β]; linarith
  have hstage (j : ℕ) :
      (β-1)*(harmonicMeasure (D j) p F).toReal ≤
        C*(harmonicMeasure (D (j+1)) p F).toReal := by
    have hDj := hD j
    have hjpos : p ∈ D j := hDj.1 hp
    have hDc : (D j)ᶜ.Nonempty := by
      have hne := (euclideanWiener_ae_finiteExit (by omega : 0 < n) p hDj.2.2.1).exists
      obtain ⟨path, h⟩ := hne
      obtain ⟨t,ht⟩ := (exitTime_ne_top_iff (D j) path).mp h
      exact ⟨path t,ht⟩
    obtain ⟨_,_,hFj,hdec⟩ := hPair j
    obtain ⟨a,a',ρ,ha,_,hρ,hsmall,_,hbig⟩ := hdec
    exact clock_mollified_green_comparison_two_scale hn hDj.2.1 hDj.2.2.1 hjpos hDc
      (B := Bseq (j+1)) (K := K (j+1)) Metric.isOpen_ball Metric.isBounded_ball (hK (j+1))
      (hDm (Nat.le_succ j)) Fc hFn hFB hpF hβ hββ' hβ₂ ha hρ hρ
      (b := 1) (T := 1) zero_lt_one zero_lt_one hsmall hbig hSource hFj
  obtain ⟨L,hL,hlim⟩ := retainedMass_tendsto_of_nested D F p
    (fun j => (hD j).2.1) hDm Fc.isClosed.measurableSet hout hm₀
  have hb := coefficient_le_of_successive_mass_bound hlim hL (Eventually.of_forall hstage)
  dsimp [β] at hb
  linarith

/-- The geometric implication in Theorem 2.1, for every admissible
bounded or unbounded domain. The fixed-source estimate remains an
explicit premise, not an axiom. -/
theorem geometricImplication_proved : GeometricImplication := by
  intro n hn s s' C hs hss' hsn hSource D hdim
  by_contra hh
  have hcontra : ∀ U : Set (Ambient n), IsOpen U → Bornology.IsBounded U →
      IsConnected U → D.pole ∈ U →
      upperHausdorffDimension (harmonicMeasure U D.pole) ≤ ENNReal.ofReal s' := by
    intro U ho hb hc hp
    exact le_of_not_gt fun hd => hh
      (geometric_coefficient_bounded_domain hn ho hb hc hp hs hss' hsn hSource hd)
  exact hdim.not_ge (upperHausdorffDimension_harmonicMeasure_le_of_poleComponentBalls
    (by omega) D.pole D.domain _ D.isOpen D.pole_mem hcontra)

end Codimension
