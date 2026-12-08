module

public import Codimension.WienerPathShift
public import Harmonic.PathExit
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Harmonic

/-- Shift the time parameter without shifting the spatial origin. -/
def absoluteFuture {E : Type*} [TopologicalSpace E] (s : Time) (path : Path E) : Path E :=
  ⟨fun r => path (s+r), path.continuous.comp (continuous_const.add continuous_id)⟩

theorem absoluteFuture_apply {E : Type*} [TopologicalSpace E] (s : Time) (path : Path E)
    (r : Time) : absoluteFuture s path r = path (s+r) := rfl

/-- On survival through a deterministic time, the shifted path reaches
the same first exit point. -/
theorem exitPoint_absoluteFuture_eq {E : Type*} [TopologicalSpace E] {D : Set E}
    (hD : IsOpen D) (path : Path E) (s : Time) (hfin : exitTime D path ≠ ∞)
    (hs : (s : ℝ≥0∞) < exitTime D path) :
    exitPoint D (absoluteFuture s path) = exitPoint D path := by
  let t := (exitTime D path).toNNReal
  have ht : (t : ℝ≥0∞) = exitTime D path := ENNReal.coe_toNNReal hfin
  have hst : s ≤ t := ENNReal.coe_le_coe.mp (ht ▸ hs.le)
  have tout : path t ∉ D := by
    obtain ⟨r, hr, hout⟩ := (exitTime_le_iff_exists hD path t).mp ht.ge
    have hr' : exitTime D path ≤ (r : ℝ≥0∞) :=
      (exitTime_le_iff_exists hD path r).mpr ⟨r, le_rfl, hout⟩
    have htr := ENNReal.coe_le_coe.mp (ht ▸ hr')
    exact (le_antisymm hr htr) ▸ hout
  have hsum : s + (t-s) = t := add_tsub_cancel_of_le hst
  let φ := absoluteFuture s path
  have hupper : exitTime D φ ≤ ((t-s : Time) : ℝ≥0∞) :=
    (exitTime_le_iff_exists hD φ (t-s)).mpr
      ⟨t-s, le_rfl, by simpa only [φ, absoluteFuture_apply, hsum] using tout⟩
  have htop : exitTime D φ ≠ ∞ :=
    (hupper.trans_lt ENNReal.coe_lt_top).ne
  have hc : (((exitTime D φ).toNNReal : Time) : ℝ≥0∞) = exitTime D φ :=
    ENNReal.coe_toNNReal htop
  obtain ⟨r, hr, hrout⟩ := (exitTime_le_iff_exists hD φ (exitTime D φ).toNNReal).mp hc.ge
  have horig : exitTime D path ≤ ((s+r : Time) : ℝ≥0∞) :=
    (exitTime_le_iff_exists hD path (s+r)).mpr
      ⟨s+r, le_rfl, by simpa only [φ, absoluteFuture_apply] using hrout⟩
  have hlow : t-s ≤ (exitTime D φ).toNNReal :=
    (tsub_le_iff_right.mpr (by
      rw [add_comm]
      exact (ENNReal.coe_le_coe.mp (ht ▸ horig)).trans (add_le_add_right hr s)))
  have heq : (exitTime D φ).toNNReal = t-s :=
    le_antisymm (ENNReal.coe_le_coe.mp (hc ▸ hupper)) hlow
  change φ ((exitTime D φ).toNNReal) = path t
  rw [heq, show φ (t-s) = path (s+(t-s)) from rfl, hsum]

/-- Translate a path by a spatial vector. -/
def translateWienerPath {n : ℕ} (x : Ambient n) (path : Path (Ambient n)) : Path (Ambient n) :=
  ⟨fun r => x + path r, continuous_const.add path.continuous⟩

theorem measurable_joint_translateWienerPath {n : ℕ} :
    Measurable (fun q : Ambient n × Path (Ambient n) => translateWienerPath q.1 q.2) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun r => ?_
  change Measurable (fun q : Ambient n × Path (Ambient n) => q.1 + q.2 r)
  exact measurable_fst.add ((ContinuousMap.measurable_eval r).comp measurable_snd)

theorem euclideanWiener_map_translateWienerPath {n : ℕ} (x : Ambient n) :
    (euclideanWiener n 0).map (translateWienerPath x) = euclideanWiener n x := by
  have hm : Measurable (translateWienerPath x) :=
    measurable_joint_translateWienerPath.comp (measurable_const.prodMk measurable_id)
  have h : translateWienerPath x ∘ assemblePaths 0 = assemblePaths x := by
    funext paths
    apply ContinuousMap.ext
    intro t
    change x + assemblePaths 0 paths t = assemblePaths x paths t
    simp only [assemblePaths_apply, zero_add]
  rw [euclideanWiener_eq_map, Measure.map_map hm (measurable_assemblePaths 0), h]
  rfl

/-- The entire shifted future, with its spatial starting point restored,
is a mixture of Wiener laws over the current position. -/
theorem integral_absoluteFuture_wiener {n : ℕ} (pole : Ambient n) (s : Time)
    {F : Path (Ambient n) → ℝ} (hF : Measurable F) (M : ℝ) (hb : ∀ p, ‖F p‖ ≤ M) :
    (∫ p, F (absoluteFuture s p) ∂euclideanWiener n pole) =
      ∫ p, (∫ q, F q ∂euclideanWiener n (p s)) ∂euclideanWiener n pole := by
  let μ := euclideanWiener n pole
  let X : Path (Ambient n) → Ambient n := fun path => path s
  let Y : Path (Ambient n) → Path (Ambient n) := relativeFuture s
  let V := fun q : Ambient n × Path (Ambient n) => F (translateWienerPath q.1 q.2)
  have hX : Measurable X := ContinuousMap.measurable_eval s
  have hY : Measurable Y := measurable_relativeFuture s
  have hV : Measurable V := hF.comp measurable_joint_translateWienerPath
  have hind : IndepFun X Y μ :=
    ((euclideanWiener_relativeFuture_indep_past pole s).comp measurable_id
      (measurable_pi_apply (⟨s, le_rfl⟩ : Iic s))).symm
  have hmap := hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hYmap : μ.map Y = euclideanWiener n 0 := euclideanWiener_map_relativeFuture pole s
  let ν := μ.map X
  letI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hi : Integrable V (ν.prod (euclideanWiener n 0)) :=
    (integrable_const M).mono' hV.aestronglyMeasurable (Eventually.of_forall fun z => hb _)
  have he (p : Path (Ambient n)) : absoluteFuture s p = translateWienerPath (X p) (Y p) := by
    apply ContinuousMap.ext
    intro r
    simp only [absoluteFuture_apply, translateWienerPath, ContinuousMap.coe_mk,
      X, Y, relativeFuture_apply]
    abel
  calc
    _ = ∫ p, V (X p, Y p) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun p => congrArg F (he p)
    _ = ∫ z, V z ∂ν.prod (euclideanWiener n 0) := by
      rw [← integral_map (hX.prodMk hY).aemeasurable hV.aestronglyMeasurable, hmap, hYmap]
    _ = ∫ p, (∫ q, V (p s, q) ∂euclideanWiener n 0) ∂μ := by
      rw [integral_prod _ hi, ← integral_map hX.aemeasurable
        hV.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable]
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun p => ?_
      have hm : Measurable (translateWienerPath (p s)) :=
        measurable_joint_translateWienerPath.comp
          (show Measurable (fun q : Path (Ambient n) => (p s,q)) from measurable_const.prodMk measurable_id)
      change (∫ q, V (p s, q) ∂euclideanWiener n 0) = ∫ q, F q ∂euclideanWiener n (p s)
      rw [← euclideanWiener_map_translateWienerPath (p s),
        integral_map hm.aemeasurable hF.aestronglyMeasurable]

end Harmonic
