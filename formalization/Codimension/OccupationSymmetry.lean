module

public import Codimension.OpenSurvivalSymmetry
public import Codimension.GreenPointwise
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Harmonic
open scoped NNReal ENNReal

namespace Codimension

open Classical in
noncomputable def beforeExitTest {n : ℕ} (D A : Set (Ambient n))
    (t : ℝ) (path : Path (Ambient n)) : ℝ≥0∞ :=
  if ENNReal.ofReal t < exitTime D path ∧ path t.toNNReal ∈ A then 1 else 0

theorem measurable_uncurry_beforeExitTest {n : ℕ} {D A : Set (Ambient n)}
    (hD : IsOpen D) (hA : MeasurableSet A) :
    Measurable (Function.uncurry (beforeExitTest D A)) := by
  classical
  have hP : Measurable (fun z : ℝ × Path (Ambient n) => z.2 z.1.toNNReal) :=
    (continuous_eval.comp (continuous_snd.prodMk
      (continuous_real_toNNReal.comp continuous_fst))).measurable
  change Measurable (fun z : ℝ × Path (Ambient n) =>
    if ENNReal.ofReal z.1 < exitTime D z.2 ∧ z.2 z.1.toNNReal ∈ A then (1 : ℝ≥0∞) else 0)
  exact Measurable.ite
    ((measurableSet_lt measurable_fst.ennreal_ofReal
      ((measurable_exitTime hD).comp measurable_snd)).inter (hP hA))
    measurable_const measurable_const

theorem killedOccupation_apply_lintegral_time {n : ℕ} (x : Ambient n)
    {D A : Set (Ambient n)} (hD : IsOpen D) (hA : MeasurableSet A) :
    killedOccupation D x A = ∫⁻ t : ℝ in Ioi 0, ∫⁻ path,
      beforeExitTest D A t path ∂euclideanWiener n x := by
  classical
  have hm := measurable_uncurry_beforeExitTest hD hA
  have hpos : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff, show {t : ℝ | ¬ t ≠ 0} = {0} by ext t; simp]
    exact measure_singleton 0
  have hswap := lintegral_lintegral_swap (μ := (volume : Measure ℝ).restrict (Ioi 0))
    (ν := euclideanWiener n x) hm.aemeasurable
  rw [killedOccupation_apply x hD hA, hswap]
  apply lintegral_congr
  intro path
  let S : Set ℝ := {t | ENNReal.ofReal t < exitTime D path ∧ path t.toNNReal ∈ A}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_id.ennreal_ofReal measurable_const).inter
      ((path.continuous.comp continuous_real_toNNReal).measurable hA)
  have he : {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < exitTime D path ∧ path t.toNNReal ∈ A} =ᵐ[volume]
      S ∩ Ioi 0 := hpos.mono fun t ht => by
    change (0 ≤ t ∧ ENNReal.ofReal t < exitTime D path ∧ path t.toNNReal ∈ A) ↔ _
    change _ ↔ (ENNReal.ofReal t < exitTime D path ∧ path t.toNNReal ∈ A) ∧ 0 < t
    rw [show 0 ≤ t ↔ 0 < t from ⟨fun h => lt_of_le_of_ne h ht.symm, le_of_lt⟩]
    tauto
  rw [measure_congr he]
  have htest : (fun t => beforeExitTest D A t path) = S.indicator (1 : ℝ → ℝ≥0∞) := by
    funext t
    simp only [beforeExitTest, indicator_apply, S, mem_ofPred_eq, Pi.one_apply]
  simp_rw [htest]
  rw [lintegral_indicator_one hS, Measure.restrict_apply hS]

theorem measurable_uncurry_killedBeforeExitTest {n : ℕ} {D B : Set (Ambient n)}
    (hD : IsOpen D) (hB : MeasurableSet B) :
    Measurable (fun q : Ambient n × ℝ =>
      ∫⁻ path, beforeExitTest D B q.2 path ∂euclideanWiener n q.1) := by
  let F (q : (Ambient n × ℝ) × ScalarPaths n) :=
    beforeExitTest D B q.1.2 (assemblePaths q.1.1 q.2)
  have hm := measurable_uncurry_beforeExitTest hD hB
  have hF : Measurable F :=
    hm.comp (measurable_fst.snd.prodMk
      (measurable_joint_assemblePaths.comp (measurable_fst.fst.prodMk measurable_snd)))
  have he :
      (fun q : Ambient n × ℝ => ∫⁻ path, beforeExitTest D B q.2 path ∂euclideanWiener n q.1) =
      fun q => ∫⁻ paths, F (q, paths) ∂coordinateWiener n := by
    funext q
    have hs : Measurable (beforeExitTest D B q.2) := hm.comp
      (show Measurable (fun path : Path (Ambient n) => (q.2,path)) from measurable_const.prodMk measurable_id)
    rw [euclideanWiener_eq_map, lintegral_map hs (measurable_assemblePaths q.1)]
  rw [he]
  exact hF.lintegral_prod_right' 

/-- The Green occupation measure is symmetric on all measurable rectangles inside D. -/
theorem lintegral_killedOccupation_rect_symm {n : ℕ} {D A B : Set (Ambient n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hDc : Dᶜ.Nonempty)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAD : A ⊆ D) (hBD : B ⊆ D) :
    (∫⁻ x in A, killedOccupation D x B) = ∫⁻ x in B, killedOccupation D x A := by
  classical
  simp_rw [killedOccupation_apply_lintegral_time _ hD hA, killedOccupation_apply_lintegral_time _ hD hB]
  have hswapB := lintegral_lintegral_swap (μ := (volume : Measure (Ambient n)).restrict A)
    (ν := (volume : Measure ℝ).restrict (Ioi 0))
    (f := fun x t => ∫⁻ path, beforeExitTest D B t path ∂euclideanWiener n x)
    (measurable_uncurry_killedBeforeExitTest hD hB).aemeasurable
  have hswapA := lintegral_lintegral_swap (μ := (volume : Measure (Ambient n)).restrict B)
    (ν := (volume : Measure ℝ).restrict (Ioi 0))
    (f := fun x t => ∫⁻ path, beforeExitTest D A t path ∂euclideanWiener n x)
    (measurable_uncurry_killedBeforeExitTest hD hA).aemeasurable
  rw [hswapB, hswapA]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  have ht' : (0 : ℝ) < t := ht
  let f : Ambient n → ℝ≥0∞ := A.indicator (fun _ => 1)
  let g : Ambient n → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hA
  have hg : Measurable g := measurable_const.indicator hB
  have hf1 : ∀ x, f x ≤ 1 := fun x => by by_cases hx : x ∈ A <;> simp [f, hx]
  have hg1 : ∀ x, g x ≤ 1 := fun x => by by_cases hx : x ∈ B <;> simp [g, hx]
  have h := lintegral_wiener_beforeExit_endpoint_symm hD hDb hDc
    (Real.toNNReal_pos.mpr ht') hf hg hf1 hg1
  have he : ((t.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal t := rfl
  simp_rw [he] at h
  have hAg (path : Path (Ambient n)) :
      (if ENNReal.ofReal t < exitTime D path then g (path t.toNNReal) else 0) =
        beforeExitTest D B t path := by
    by_cases hx : ENNReal.ofReal t < exitTime D path <;>
      by_cases hy : path t.toNNReal ∈ B <;> simp [g, beforeExitTest, hx, hy]
  have hBf (path : Path (Ambient n)) :
      (if ENNReal.ofReal t < exitTime D path then f (path t.toNNReal) else 0) =
        beforeExitTest D A t path := by
    by_cases hx : ENNReal.ofReal t < exitTime D path <;>
      by_cases hy : path t.toNNReal ∈ A <;> simp [f, beforeExitTest, hx, hy]
  simp_rw [hAg, hBf] at h
  have hInd (E : Set (Ambient n)) (F : Ambient n → ℝ≥0∞) :
      (fun x => E.indicator (fun _ => (1 : ℝ≥0∞)) x * F x) = E.indicator F := by
    funext x
    by_cases hx : x ∈ E <;> simp [hx]
  unfold f g at h
  rw [hInd, hInd, lintegral_indicator hA, lintegral_indicator hB,
    Measure.restrict_restrict hA, Measure.restrict_restrict hB,
    inter_eq_left.mpr hAD, inter_eq_left.mpr hBD] at h
  exact h

end Codimension
