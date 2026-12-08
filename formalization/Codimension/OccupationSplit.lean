module

public import Codimension.GridMarkov
public import Codimension.KilledOccupation
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic

@[expose] public section

/-! Splitting free Brownian occupation at the first exit. -/

open MeasureTheory ProbabilityTheory Set Harmonic
open scoped ENNReal NNReal

namespace Codimension

private theorem future_exit_apply {n : ℕ} (hn : 0 < n) (pole : Ambient n)
    {D A : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hA : MeasurableSet A) (s : Time) :
    (euclideanWiener n pole) {path | path ((exitTime D path).toNNReal + s) ∈ A} =
      ∫⁻ x, (euclideanWiener n x).map (fun path => path s) A ∂harmonicMeasure D pole := by
  let X : Path (Ambient n) → Ambient n := fun path => path ((exitTime D path).toNNReal + s)
  let Y : Ambient n × Ambient n → Ambient n := fun z => z.1 + Real.sqrt (s : ℝ) • z.2
  have hX : Measurable X := continuous_eval.measurable.comp
    (measurable_id.prodMk ((measurable_exitTime hD).ennreal_toNNReal.add measurable_const))
  have hY : Measurable Y := by unfold Y; fun_prop
  change euclideanWiener n pole (X ⁻¹' A) = _
  rw [← Measure.map_apply hX hA, euclideanWiener_future_exit_law hn pole hD hb s]
  change (((harmonicMeasure D pole).prod (stdGaussian (Ambient n))).map Y) A = _
  let := harmonicMeasure_isProbabilityMeasure hn pole hD hb
  rw [Measure.map_apply hY hA, Measure.prod_apply (hY hA)]
  apply lintegral_congr
  intro x
  rw [(euclideanWiener_eval_hasLaw_scaled_stdGaussian x s).map_eq]
  rw [Measure.map_apply (by fun_prop) hA]
  rfl

private theorem translate_after_exit_section {n : ℕ} {D A : Set (Ambient n)}
    (hA : MeasurableSet A) (path : Path (Ambient n)) (hfin : exitTime D path ≠ ⊤) :
    volume {t : ℝ | 0 ≤ t ∧ exitTime D path ≤ ENNReal.ofReal t ∧ path t.toNNReal ∈ A} =
      (volume.restrict (Ici (0 : ℝ))) {s | path ((exitTime D path).toNNReal + s.toNNReal) ∈ A} := by
  let τ := exitTime D path
  let a := τ.toReal
  let U : Set ℝ := {t | 0 ≤ t ∧ τ ≤ ENNReal.ofReal t ∧ path t.toNNReal ∈ A}
  let V : Set ℝ := {s | path (τ.toNNReal + s.toNNReal) ∈ A}
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hU : MeasurableSet U := by
    exact (measurableSet_le measurable_const measurable_id).inter
      ((measurableSet_le measurable_const measurable_id.ennreal_ofReal).inter
        (hA.preimage (path.continuous.comp continuous_real_toNNReal).measurable))
  have hV : MeasurableSet V := hA.preimage
    (path.continuous.comp (continuous_const.add continuous_real_toNNReal)).measurable
  have hshift : (fun s => a + s) ⁻¹' U = V ∩ Ici 0 := by
    ext s
    change (0 ≤ a + s ∧ τ ≤ ENNReal.ofReal (a + s) ∧ path (a + s).toNNReal ∈ A) ↔
      (path (τ.toNNReal + s.toNNReal) ∈ A ∧ 0 ≤ s)
    have hτ : a.toNNReal = τ.toNNReal := by simp [a]
    constructor
    · rintro ⟨ht, hle, hx⟩
      have hs : 0 ≤ s := by
        have := (ENNReal.le_ofReal_iff_toReal_le hfin ht).mp hle
        change a ≤ a + s at this
        linarith
      have htime : (a + s).toNNReal = τ.toNNReal + s.toNNReal :=
        (Real.toNNReal_add ha hs).trans (by rw [hτ])
      exact ⟨htime ▸ hx, hs⟩
    · rintro ⟨hx, hs⟩
      refine ⟨add_nonneg ha hs, (ENNReal.le_ofReal_iff_toReal_le hfin
        (add_nonneg ha hs)).mpr (le_add_of_nonneg_right hs), ?_⟩
      rwa [Real.toNNReal_add ha hs, hτ]
  change volume U = volume.restrict (Ici 0) V
  rw [Measure.restrict_apply hV, ← hshift]
  exact ((measurePreserving_add_left (volume : Measure ℝ) a).measure_preimage
    hU.nullMeasurableSet).symm

/-- Free occupation is the sum of killed occupation and the free occupation
started with the exit distribution. The identity holds for every measurable
set, including sets with infinite free occupation. -/
theorem killedOccupation_add_exit_free_occupation {n : ℕ} (hn : 0 < n) (pole : Ambient n)
    {D A : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hA : MeasurableSet A) :
    killedOccupation D pole A +
      (∫⁻ s in Ioi (0 : ℝ), ∫⁻ x,
        (euclideanWiener n x).map (fun path => path s.toNNReal) A ∂harmonicMeasure D pole) =
      ∫⁻ t in Ioi (0 : ℝ), (euclideanWiener n pole).map (fun path => path t.toNNReal) A := by
  let μ := euclideanWiener n pole
  let T := (volume : Measure ℝ).restrict (Ici 0)
  let X := fun z : Path (Ambient n) × ℝ => z.1 z.2.toNNReal
  let Y := fun z : Path (Ambient n) × ℝ => z.1 ((exitTime D z.1).toNNReal + z.2.toNNReal)
  let F := {z : Path (Ambient n) × ℝ | 0 ≤ z.2 ∧ X z ∈ A}
  let B := {z : Path (Ambient n) × ℝ | 0 ≤ z.2 ∧ ENNReal.ofReal z.2 < exitTime D z.1 ∧ X z ∈ A}
  let E := {z : Path (Ambient n) × ℝ | 0 ≤ z.2 ∧ exitTime D z.1 ≤ ENNReal.ofReal z.2 ∧ X z ∈ A}
  have hX : Measurable X := continuous_eval.measurable.comp
    (measurable_fst.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))
  have hY : Measurable Y := continuous_eval.measurable.comp
    (measurable_fst.prodMk (((measurable_exitTime hD).comp measurable_fst).ennreal_toNNReal.add
      (continuous_real_toNNReal.measurable.comp measurable_snd)))
  have htime : MeasurableSet {z : Path (Ambient n) × ℝ | 0 ≤ z.2} :=
    measurableSet_le measurable_const measurable_snd
  have hB : MeasurableSet B := htime.inter
    ((measurableSet_lt measurable_snd.ennreal_ofReal ((measurable_exitTime hD).comp measurable_fst)).inter (hX hA))
  have hE : MeasurableSet E := htime.inter
    ((measurableSet_le ((measurable_exitTime hD).comp measurable_fst) measurable_snd.ennreal_ofReal).inter (hX hA))
  have heq : F = B ∪ E := by
    ext z
    change (0 ≤ z.2 ∧ X z ∈ A) ↔
      (0 ≤ z.2 ∧ ENNReal.ofReal z.2 < exitTime D z.1 ∧ X z ∈ A) ∨
        (0 ≤ z.2 ∧ exitTime D z.1 ≤ ENNReal.ofReal z.2 ∧ X z ∈ A)
    constructor
    · rintro ⟨ht, hx⟩
      exact (lt_or_ge (ENNReal.ofReal z.2) (exitTime D z.1)).imp
        (fun h => ⟨ht, h, hx⟩) (fun h => ⟨ht, h, hx⟩)
    · rintro (⟨ht, _, hx⟩ | ⟨ht, _, hx⟩) <;> exact ⟨ht, hx⟩
  have hd : Disjoint B E := Set.disjoint_left.mpr
    (fun _ hB' hE' => (not_lt_of_ge hE'.2.1) hB'.2.1)
  have hbefore : (μ.prod volume) B = killedOccupation D pole A := by
    rw [Measure.prod_apply hB, killedOccupation_apply pole hD hA]
    rfl
  have hafter : (μ.prod volume) E = (μ.prod T) (Y ⁻¹' A) := by
    rw [Measure.prod_apply hE, Measure.prod_apply (hY hA)]
    apply lintegral_congr_ae
    filter_upwards [euclideanWiener_ae_finiteExit hn pole hb] with path hpath
    exact translate_after_exit_section hA path hpath
  have hfull : (μ.prod volume) F = (μ.prod T) (X ⁻¹' A) := by
    have hprod : μ.prod T =
        (μ.prod volume).restrict (Set.univ ×ˢ Ici (0 : ℝ)) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hprod, Measure.restrict_apply (hX hA)]
    congr 1
    ext z
    change (0 ≤ z.2 ∧ X z ∈ A) ↔ (X z ∈ A ∧ z.1 ∈ Set.univ ∧ 0 ≤ z.2)
    simp [and_comm]
  have htotal : (μ.prod T) (X ⁻¹' A) =
      ∫⁻ t, (euclideanWiener n pole).map (fun path => path t.toNNReal) A ∂T := by
    rw [Measure.prod_apply_symm (hX hA)]
    apply lintegral_congr
    intro t
    rw [Measure.map_apply (ContinuousMap.measurable_eval _) hA]
    rfl
  have hpost : (μ.prod T) (Y ⁻¹' A) =
      ∫⁻ s, ∫⁻ x, (euclideanWiener n x).map (fun path => path s.toNNReal) A
        ∂harmonicMeasure D pole ∂T := by
    rw [Measure.prod_apply_symm (hY hA)]
    exact lintegral_congr fun s => future_exit_apply hn pole hD hb hA s.toNNReal
  rw [restrict_Ioi_eq_restrict_Ici, ← hpost, ← htotal, ← hbefore, ← hafter, ← hfull,
    heq, measure_union hd hE]

end Codimension
