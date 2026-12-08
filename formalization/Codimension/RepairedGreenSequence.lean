module

public import Codimension.RepairedGreenStage
public import Codimension.RetainedCompact
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Harmonic
open scoped ENNReal

namespace Codimension

/-- Carry out all compact repair stages with the dyadic loss budget.
Each Green bound is for the actual repaired domain at that stage. -/
theorem exists_repaired_green_sequence {n : ℕ} (hn : 3 ≤ n)
    {Ω K₀ : Set (Ambient n)} (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (B : ℕ → Set (Ambient n)) (hB : ∀ j, IsOpen (B j))
    (hBb : ∀ j, Bornology.IsBounded (B j)) (hBm : Monotone B)
    (hΩB : Ω ⊆ B 0)
    (hK₀ : IsCompact K₀) (hK₀front : K₀ ⊆ frontier Ω)
    {p : Ambient n} (hp : p ∈ Ω) (ν : Measure (Ambient n)) [IsFiniteMeasure ν]
    (hdom : ν ≤ harmonicMeasure Ω p) (hpos : 0 < ν K₀)
    {s : ℝ} (hs₀ : (n : ℝ)-1 < s) (hs₁ : s < n) (hF : IsFrostman s ν) :
    ∃ K : ℕ → Set (Ambient n),
      K 0 = K₀ ∧ (∀ j, IsCompact (K j)) ∧ Antitone K ∧
      IsCompact (⋂ j, K j) ∧ 0 < ν (⋂ j, K j) ∧
      let D := fun j => connectedComponentIn (B j \ K j) p
      Monotone D ∧ (∀ j, Ω ⊆ D j ∧ IsOpen (D j) ∧ Bornology.IsBounded (D j) ∧ IsConnected (D j)) ∧
      (∀ j, ν.restrict (K j) ≤ harmonicMeasure (D j) p) ∧
      ∀ j, K (j+1) ⊆ frontier (D j) ∧
        ∃ C R r : ℝ, 0 ≤ C ∧ 0 < R ∧ 0 < r ∧
          (∀ z ∈ K (j+1), ∀ t : ℝ, 0 < t → t ≤ R →
            harmonicMeasure (D j) p (Metric.closedBall z t) ≤ ENNReal.ofReal (C * t^s)) ∧
          (∀ᵐ x : Ambient n ∂volume, Metric.infDist x (K (j+1)) < r →
            greenNewton (D j) p x ≤ C * (Metric.infDist x (K (j+1)))^(s+2-(n : ℝ))) ∧
          ∀ x ∈ D j, Metric.infDist x (K (j+1)) < r →
            greenNewton (D j) p x ≤ C * (Metric.infDist x (K (j+1)))^(s+2-(n : ℝ)) := by
  classical
  let Q := {L : Set (Ambient n) // IsCompact L ∧ L ⊆ frontier Ω ∧ 0 < ν L}
  let ε := fun j : ℕ => ν K₀ * ((2 : ℝ≥0∞)⁻¹)^(j+2)
  have hε (j : ℕ) : 0 < ε j :=
    ENNReal.mul_pos hpos.ne' (ENNReal.pow_pos (by norm_num) _).ne'
  let Repair := fun (j : ℕ) (L : Q) => connectedComponentIn (B j \ (L : Set (Ambient n))) p
  let Stage := fun (j : ℕ) (L E : Q) =>
    (E : Set (Ambient n)) ⊆ (L : Set (Ambient n)) ∧
    ν ((L : Set (Ambient n)) \ (E : Set (Ambient n))) < ε j ∧
    (E : Set (Ambient n)) ⊆ frontier (Repair j L) ∧
    ∃ C R r : ℝ, 0 ≤ C ∧ 0 < R ∧ 0 < r ∧
      (∀ z ∈ (E : Set (Ambient n)), ∀ t : ℝ, 0 < t → t ≤ R →
        harmonicMeasure (Repair j L) p (Metric.closedBall z t) ≤ ENNReal.ofReal (C * t^s)) ∧
      (∀ᵐ x : Ambient n ∂volume, Metric.infDist x (E : Set (Ambient n)) < r →
        greenNewton (Repair j L) p x ≤ C * (Metric.infDist x (E : Set (Ambient n)))^(s+2-(n : ℝ))) ∧
      ∀ x ∈ Repair j L, Metric.infDist x (E : Set (Ambient n)) < r →
        greenNewton (Repair j L) p x ≤ C * (Metric.infDist x (E : Set (Ambient n)))^(s+2-(n : ℝ))
  have hΩBj (j : ℕ) := hΩB.trans (hBm (Nat.zero_le j))
  have hstep (j : ℕ) (L : Q) : ∃ E : Q, Stage j L E := by
    let b := ν (L : Set (Ambient n)) - ε j
    have hb : b < ν (L : Set (Ambient n)) :=
      ENNReal.sub_lt_self (measure_ne_top _ _) L.property.2.2.ne' (hε j).ne'
    obtain ⟨E,hsub,hE,hm,_hzero,hC⟩ :=
      exists_repaired_green_stage hn hΩ hconn (hB j) (hBb j) (hΩBj j)
        L.property.1 L.property.2.1 hp ν hdom hs₀ hs₁ hF hb
    have hmass : ν (L : Set (Ambient n)) < ν E + ε j := by
      by_cases he : ε j ≤ ν (L : Set (Ambient n))
      · exact (ENNReal.sub_lt_iff_lt_right (ne_top_of_le_ne_top (measure_ne_top _ _) he) he).mp hm
      · exact (lt_of_not_ge he).trans_le le_add_self
    have hloss : ν ((L : Set (Ambient n)) \ E) < ε j := by
      rw [measure_sdiff (hsub.trans inter_subset_left) hE.measurableSet.nullMeasurableSet
        (measure_ne_top _ _)]
      exact (ENNReal.sub_lt_iff_lt_left (measure_ne_top _ _)
        (measure_mono (hsub.trans inter_subset_left))).mpr hmass
    exact ⟨⟨E,hE,hsub.trans (inter_subset_left.trans L.property.2.1),bot_le.trans_lt hm⟩,
      hsub.trans inter_subset_left,hloss,hsub.trans inter_subset_right,hC⟩
  let S : ℕ → Q := Nat.rec ⟨K₀,hK₀,hK₀front,hpos⟩ fun j L => Classical.choose (hstep j L)
  let K := fun j => (S j).val
  have hstage (j : ℕ) : Stage j (S j) (S (j+1)) := Classical.choose_spec (hstep j (S j))
  have hcompact (j : ℕ) : IsCompact (K j) := (S j).property.1
  have hanti : Antitone K := antitone_nat_of_succ_le fun j => (hstage j).1
  obtain ⟨hc,hpF⟩ := exists_compact_iInter_pos_of_dyadic_losses ν K (ν K₀) hcompact hanti
    hpos (measure_ne_top _ _) rfl (fun j => (hstage j).2.1)
  refine ⟨K,rfl,hcompact,hanti,hc,hpF,?_⟩
  dsimp only
  refine ⟨fun i j hij => connectedComponentIn_mono p
    (fun x hx => ⟨hBm hij hx.1,fun hxj => hx.2 (hanti hij hxj)⟩),?_,?_,fun j => (hstage j).2.2⟩
  · intro j
    have hsub : Ω ⊆ B j \ K j := fun x hx => ⟨hΩBj j hx,fun hxK =>
      (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hΩ)
        ((S j).property.2.1 hxK)) hx⟩
    exact ⟨hconn.isPreconnected.subset_connectedComponentIn hp hsub,
      ((hB j).inter (hcompact j).isClosed.isOpen_compl).connectedComponentIn,
      (hBb j).subset ((connectedComponentIn_subset _ _).trans diff_subset),
      isConnected_connectedComponentIn_iff.mpr (hsub hp)⟩
  · intro j
    exact (Measure.restrict_mono_measure hdom _).trans
      (harmonicMeasure_restrict_le_repairedComponent Ω (B j) (K j) p
        hΩ hconn hp (hΩBj j) (hB j) (hcompact j) (S j).property.2.1)

end Codimension
