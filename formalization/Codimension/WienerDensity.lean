module

public import Harmonic.EuclideanWiener
public import Codimension.GaussianNormalization
import Mathlib.Tactic

@[expose] public section

/-! One-time Euclidean Wiener laws, reduced exactly to a finite product of
one-dimensional Gaussian laws. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Harmonic

noncomputable section

/-- The coordinate reading map at time `t`. -/
def readCoordinates {n : ℕ} (t : Time) (path : Path (Ambient n)) : Fin n → ℝ :=
  fun i ↦ (path t).ofLp i

theorem measurable_readCoordinates {n : ℕ} (t : Time) : Measurable (readCoordinates (n := n) t) := by
  apply Measurable.of_eval
  intro i
  exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp
    (ContinuousMap.measurable_eval (Y := Ambient n) t)

theorem measurable_coordinate_read {n : ℕ} (t : Time) :
    Measurable (fun paths : ScalarPaths n ↦ fun i ↦ paths i t) := by
  apply Measurable.of_eval
  intro i
  exact (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)

theorem euclideanWiener_readCoordinates_hasLaw {n : ℕ} (pole : Ambient n)
    (t : Time) :
    HasLaw (readCoordinates (n := n) t)
      (Measure.pi fun i : Fin n ↦ gaussianReal (pole.ofLp i) t)
      (euclideanWiener n pole) := by
  refine ⟨(measurable_readCoordinates t).aemeasurable, ?_⟩
  rw [euclideanWiener_eq_map, Measure.map_map (measurable_readCoordinates t)
    (measurable_assemblePaths pole)]
  have hcompose : readCoordinates t ∘ assemblePaths pole =
      (fun coords : ScalarPaths n ↦ fun i ↦ pole.ofLp i + coords i t) := by
    funext paths i
    exact assemblePaths_coordinate pole paths t i
  rw [hcompose]
  let read : ScalarPaths n → Fin n → ℝ := fun paths i ↦ paths i t
  have hread : Measurable read := measurable_coordinate_read t
  let shift : Fin n → ℝ → ℝ := fun i x ↦ pole.ofLp i + x
  have hshift : Measurable (fun q : Fin n → ℝ ↦ fun i ↦ shift i (q i)) := by
    apply Measurable.of_eval
    intro i
    exact measurable_const.add (measurable_pi_apply i)
  rw [show (fun coords : ScalarPaths n ↦ fun i ↦ pole.ofLp i + coords i t) =
    (fun q : Fin n → ℝ ↦ fun i ↦ shift i (q i)) ∘ read by rfl,
    ← Measure.map_map hshift hread, coordinateWiener_eq_pi]
  have hreadmap : Measure.map read (Measure.pi fun _ : Fin n ↦ wienerMeasure) =
      Measure.pi (fun _ : Fin n ↦ wienerMeasure.map (fun path : Path ℝ ↦ path t)) := by
    exact Measure.pi_map_pi (fun _ ↦ (ContinuousMap.measurable_eval t).aemeasurable)
  rw [hreadmap]
  let ν : Fin n → Measure ℝ := fun _ ↦ wienerMeasure.map (fun path : Path ℝ ↦ path t)
  have (i : Fin n) : IsFiniteMeasure (ν i) := by
    dsimp [ν]
    infer_instance
  have hshiftmap :
      Measure.map (fun q : Fin n → ℝ ↦ fun i ↦ shift i (q i)) (Measure.pi ν) =
        Measure.pi (fun i ↦ (ν i).map (shift i)) := by
    exact Measure.pi_map_pi (fun _ ↦ (continuous_const.add continuous_id).measurable.aemeasurable)
  rw [hshiftmap]
  congr 2
  funext i
  have hscalar : (wienerMeasure.map (fun path : Path ℝ ↦ path t)) = gaussianReal 0 t :=
    (isBrownianReal_wiener.toIsPreBrownianReal.hasLaw_eval t).map_eq
  change Measure.map (fun q : ℝ ↦ pole.ofLp i + q)
    (Measure.map (fun path : Path ℝ ↦ path t) wienerMeasure) = gaussianReal (pole.ofLp i) t
  have hadd : Measurable (fun q : ℝ ↦ pole.ofLp i + q) :=
    (continuous_const.add continuous_id).measurable
  have heval : Measurable (fun path : Path ℝ ↦ path t) := ContinuousMap.measurable_eval t
  rw [hscalar]
  simpa using (show Measure.map (fun q : ℝ ↦ pole.ofLp i + q) (gaussianReal 0 t) =
    gaussianReal (pole.ofLp i) t by rw [gaussianReal_map_const_add]; simp)

/-- The ambient one-time Wiener law is the pushforward of the exact independent
coordinate Gaussian product under the Euclidean `toLp` isometry. -/
theorem euclideanWiener_eval_hasLaw_map_pi_gaussian {n : ℕ} (pole : Ambient n)
    (t : Time) :
    HasLaw (fun path : Path (Ambient n) ↦ path t)
      ((Measure.pi fun i : Fin n ↦ gaussianReal (pole.ofLp i) t).map (WithLp.toLp 2))
      (euclideanWiener n pole) := by
  have hcoord := euclideanWiener_readCoordinates_hasLaw pole t
  refine ⟨((PiLp.continuous_toLp 2 _).measurable.comp (measurable_readCoordinates t)).aemeasurable, ?_⟩
  have heq : (fun path : Path (Ambient n) ↦ path t) =
      (WithLp.toLp 2) ∘ readCoordinates t := by
    funext path
    apply WithLp.ofLp_injective 2
    ext i
    rfl
  rw [heq, ← Measure.map_map (PiLp.continuous_toLp 2 _).measurable
    (measurable_readCoordinates t), hcoord.map_eq]

/-- The target Euclidean heat density is the product of the shifted scalar
Gaussian densities. -/
theorem gaussianHeatKernel_translate_eq_product {n : ℕ} {t : ℝ≥0}
    (x pole : Ambient n) :
    Codimension.gaussianHeatKernel n (t : ℝ) (x - pole) =
      ∏ i : Fin n, gaussianPDFReal (pole.ofLp i) t (x.ofLp i) := by
  rw [Codimension.gaussianHeatKernel_eq_product]
  apply Finset.prod_congr rfl
  intro i _
  rw [PiLp.sub_apply, gaussianPDFReal_sub]
  simp

/-- Finite products of nondegenerate scalar Gaussian laws have the expected
product density with respect to product Lebesgue measure. -/
theorem pi_gaussian_eq_withDensity_product {n : ℕ} (pole : Ambient n) {t : ℝ≥0}
    (ht : t ≠ 0) :
    Measure.pi (fun i : Fin n ↦ gaussianReal (pole.ofLp i) t) =
      (volume.withDensity fun q : Fin n → ℝ ↦
        ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal (pole.ofLp i) t (q i))) := by
  apply Measure.pi_eq
  intro s hs
  have hrect : MeasurableSet (Set.pi univ s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hrect]
  simp_rw [gaussianReal_apply_eq_integral _ ht]
  let g : Fin n → ℝ → ℝ := fun i x ↦ gaussianPDFReal (pole.ofLp i) t x
  let f : Fin n → ℝ → ℝ := fun i ↦ (s i).indicator (g i)
  have hg_nonneg (i : Fin n) (x : ℝ) : 0 ≤ g i x := gaussianPDFReal_nonneg _ _ _
  have hf_int (i : Fin n) : Integrable (f i) :=
    (integrable_gaussianPDFReal (pole.ofLp i) t).indicator (hs i)
  have hprod_int : Integrable (fun q : Fin n → ℝ ↦ ∏ i, f i (q i)) :=
    Integrable.fintype_prod hf_int
  have hprod_nonneg : 0 ≤ᵐ[volume] (fun q : Fin n → ℝ ↦ ∏ i, f i (q i)) :=
    Filter.Eventually.of_forall fun q ↦ Finset.prod_nonneg fun i _ ↦
      Set.indicator_nonneg (fun x _ ↦ hg_nonneg i x) _
  have hindicator : (Set.pi univ s).indicator
      (fun q : Fin n → ℝ ↦ ∏ i, g i (q i)) = fun q ↦ ∏ i, f i (q i) := by
    funext q
    by_cases hq : q ∈ Set.pi univ s
    · rw [Set.indicator_of_mem hq]
      apply Finset.prod_congr rfl
      intro i _
      have hqi : q i ∈ s i := by simpa [Set.mem_pi] using hq i
      rw [show f i (q i) = g i (q i) by simp [f, hqi]]
    · simp only [Set.indicator, ite_eq_right hq]
      obtain ⟨i, hi⟩ : ∃ i, q i ∉ s i := by
        by_contra hall
        push Not at hall
        apply hq
        simp [hall]
      symm
      apply Finset.prod_eq_zero (i := i)
      · simp
      · change (s i).indicator (g i) (q i) = 0
        simp only [Set.indicator, ite_eq_right hi]
  rw [← lintegral_indicator hrect]
  have hofreal_indicator : (Set.pi univ s).indicator
      (fun q : Fin n → ℝ ↦ ENNReal.ofReal (∏ i, g i (q i))) =
      fun q ↦ ENNReal.ofReal (∏ i, f i (q i)) := by
    ext q
    by_cases hq : q ∈ Set.pi univ s
    · rw [Set.indicator_of_mem hq]
      have hh := congrFun hindicator q
      rw [Set.indicator_of_mem hq] at hh
      exact congrArg ENNReal.ofReal hh
    · have hh : ∏ i, f i (q i) = 0 := by
        rw [← congrFun hindicator q]
        simp only [Set.indicator, ite_eq_right hq]
      simp only [Set.indicator, ite_eq_right hq, hh, ENNReal.ofReal_zero]
  rw [hofreal_indicator, ← ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nonneg]
  rw [integral_fintype_prod_volume_eq_prod]
  simp_rw [← integral_indicator (hs _)]
  rw [ENNReal.ofReal_prod_of_nonneg]
  intro i _
  exact integral_nonneg fun x ↦ Set.indicator_nonneg (fun y _ ↦ hg_nonneg i y) x

theorem euclideanWiener_eval_hasLaw_gaussianHeatKernel {n : ℕ} (pole : Ambient n)
    {t : Time} (ht : t ≠ 0) :
    HasLaw (fun path : Path (Ambient n) => path t)
      (volume.withDensity fun x => ENNReal.ofReal (Codimension.gaussianHeatKernel n t (x - pole)))
      (euclideanWiener n pole) := by
  have h := euclideanWiener_eval_hasLaw_map_pi_gaussian pole t
  refine ⟨h.aemeasurable, ?_⟩
  rw [h.map_eq, pi_gaussian_eq_withDensity_product pole ht]
  ext A hA
  let g := @WithLp.toLp 2 (Fin n → ℝ)
  have hg : MeasurePreserving g := PiLp.volume_preserving_toLp (Fin n)
  let f := fun x : Ambient n => ENNReal.ofReal (Codimension.gaussianHeatKernel n t (x - pole))
  have hf : Measurable f := ((Codimension.continuous_gaussianHeatKernel n t).comp
    (continuous_id.sub continuous_const : Continuous fun x : Ambient n => x - pole)).measurable.ennreal_ofReal
  rw [Measure.map_apply hg.measurable hA, withDensity_apply _ (hg.measurable hA),
    withDensity_apply _ hA, ← hg.setLIntegral_comp_preimage hA hf]
  apply lintegral_congr
  intro q
  change _ = ENNReal.ofReal (Codimension.gaussianHeatKernel n t (g q - pole))
  rw [gaussianHeatKernel_translate_eq_product]

end

end Harmonic
