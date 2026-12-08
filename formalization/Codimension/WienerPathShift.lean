module

public import Codimension.EuclideanIncrement
import Mathlib.Tactic

@[expose] public section

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Set
open scoped NNReal

namespace Harmonic

/-- Recenter the entire deterministic-time future path. -/
def relativeFuture {E : Type*} [TopologicalSpace E] [Sub E] [ContinuousSub E]
    (s : Time) (path : Path E) : Path E :=
  ⟨fun t => path (s+t) - path s, (path.continuous.comp (continuous_const.add continuous_id)).sub
    continuous_const⟩

theorem relativeFuture_apply {E : Type*} [TopologicalSpace E] [Sub E] [ContinuousSub E]
    (s : Time) (path : Path E) (t : Time) :
    relativeFuture s path t = path (s+t) - path s := rfl

theorem measurable_relativeFuture {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (s : Time) :
    Measurable (relativeFuture (E := E) s) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  simp_rw [relativeFuture_apply]
  exact (ContinuousMap.measurable_eval (Y := E) (s+t)).sub (ContinuousMap.measurable_eval s)

private theorem path_measurable_eq_comap_coe :
    (inferInstance : MeasurableSpace (Path ℝ)) =
      MeasurableSpace.comap (fun γ : Path ℝ => (γ : Time → ℝ)) inferInstance := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  change _ = MeasurableSpace.comap _ MeasurableSpace.pi
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

theorem scalarWiener_relativeFuture_indep_past (s : Time) :
    IndepFun (relativeFuture s) (fun path : Path ℝ => fun r : Iic s => path r) wienerMeasure := by
  let e := fun γ : Path ℝ => (γ : Time → ℝ)
  let Y := fun path : Path ℝ => fun r : Iic s => path r
  have hm : Measurable e := Measurable.of_eval fun r => ContinuousMap.measurable_eval r
  have hY : Measurable Y := Measurable.of_eval fun r => ContinuousMap.measurable_eval r.1
  have h := isBrownianReal_wiener.toIsPreBrownianReal.indepFun_shift s
  have hi : IndepFun (e ∘ relativeFuture s) Y wienerMeasure := h
  apply (indepFun_iff_indepSet_preimage (measurable_relativeFuture s) hY).mpr
  intro A B hA hB
  have hA' : @MeasurableSet (Path ℝ) (MeasurableSpace.comap e inferInstance) A := by
    rw [← path_measurable_eq_comap_coe]
    exact hA
  obtain ⟨A', hmA', rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA'
  exact (indepFun_iff_indepSet_preimage (hm.comp (measurable_relativeFuture s)) hY).mp hi A' B hmA' hB

theorem scalarWiener_map_relativeFuture (s : Time) :
    wienerMeasure.map (relativeFuture s) = wienerMeasure := by
  let e := fun γ : Path ℝ => (γ : Time → ℝ)
  have hm : Measurable e := Measurable.of_eval fun r => ContinuousMap.measurable_eval r
  have hrel := measurable_relativeFuture (E := ℝ) s
  have h1 : IsProjectiveLimit (wienerMeasure.map (e ∘ relativeFuture s)) projectiveFamily := by
    intro I
    rw [Measure.map_map I.measurable_restrict (hm.comp hrel)]
    exact ((isBrownianReal_wiener.toIsPreBrownianReal.shift s).hasLaw I).map_eq
  have h2 : IsProjectiveLimit (wienerMeasure.map e) projectiveFamily := by
    intro I
    rw [Measure.map_map I.measurable_restrict hm]
    exact (isBrownianReal_wiener.toIsPreBrownianReal.hasLaw I).map_eq
  have h := h1.unique h2
  rw [← Measure.map_map hm hrel] at h
  ext A hA
  have hA' : @MeasurableSet (Path ℝ) (MeasurableSpace.comap e inferInstance) A := by
    rw [← path_measurable_eq_comap_coe]
    exact hA
  obtain ⟨A', hmA', rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA'
  have hh := congrArg (fun μ : Measure (Time → ℝ) => μ A') h
  rw [Measure.map_apply hm hmA', Measure.map_apply hm hmA'] at hh
  exact hh

theorem euclideanWiener_relativeFuture_indep_past {n : ℕ} (pole : Ambient n) (t : Time) :
    IndepFun (relativeFuture (E := Ambient n) t)
      (fun path (s : Iic t) => path s) (euclideanWiener n pole) := by
  let f : Path ℝ → Path ℝ := relativeFuture t
  let g : Path ℝ → (Iic t → ℝ) := fun path s => path s
  have hf : Measurable f := measurable_relativeFuture t
  have hg : Measurable g := Measurable.of_eval fun s => ContinuousMap.measurable_eval (s : Time)
  let X : ScalarPaths n → Fin n → Path ℝ := fun paths i => f (paths i)
  let Y : ScalarPaths n → Fin n → (Iic t → ℝ) := fun paths i => g (paths i)
  let μ := coordinateWiener n
  have hX : Measurable X := Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
  have hY : Measurable Y := Measurable.of_eval fun i => hg.comp (measurable_pi_apply i)
  have hpair_scalar := (scalarWiener_relativeFuture_indep_past t).map_prod_eq_prod_map_map
    hf.aemeasurable hg.aemeasurable
  have hw (i : Fin n) : MeasurePreserving (fun x : ScalarPaths n => x i) μ wienerMeasure :=
    measurePreserving_eval (fun _ : Fin n => wienerMeasure) i
  have hx (i : Fin n) : μ.map (fun paths => X paths i) = wienerMeasure.map f := by
    exact (hf.measurePreserving _).comp (hw i) |>.map_eq
  have hy (i : Fin n) : μ.map (fun paths => Y paths i) = wienerMeasure.map g := by
    exact (hg.measurePreserving _).comp (hw i) |>.map_eq
  have hXY : IndepFun X Y μ := by
    refine indepFun_assemble_of_pi_pair_law μ X Y hX.aemeasurable hY.aemeasurable ?_ ?_ ?_
    · simp_rw [hx, hy, ← hpair_scalar]
      change (Measure.pi fun _ : Fin n => wienerMeasure).map
        (fun paths i => (f (paths i), g (paths i))) = _
      exact Measure.pi_map_pi (fun _ => (hf.prodMk hg).aemeasurable)
    · simp_rw [hx]
      exact Measure.pi_map_pi (fun _ => hf.aemeasurable)
    · simp_rw [hy]
      exact Measure.pi_map_pi (fun _ => hg.aemeasurable)
  let φ : ScalarPaths n → Path (Ambient n) := assemblePaths 0
  let ψ : (Fin n → (Iic t → ℝ)) → (Iic t → Ambient n) :=
    fun w s => pole + WithLp.toLp 2 (fun i => w i s)
  have hφ : Measurable φ := measurable_assemblePaths 0
  have hψ : Measurable ψ := by
    apply Measurable.of_eval
    intro s
    apply measurable_const.add
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    exact Measurable.of_eval fun i => (measurable_pi_apply s).comp (measurable_pi_apply i)
  let A : Path (Ambient n) → Path (Ambient n) := relativeFuture t
  let B : Path (Ambient n) → (Iic t → Ambient n) := fun path s => path s
  have hA : Measurable A := measurable_relativeFuture t
  have hB : Measurable B := Measurable.of_eval fun s => ContinuousMap.measurable_eval (s : Time)
  have heqA : A ∘ assemblePaths pole = φ ∘ X := by
    funext paths
    ext h i
    simp [A, φ, X, f, relativeFuture_apply, PiLp.sub_apply, assemblePaths_coordinate]
  have heqB : B ∘ assemblePaths pole = ψ ∘ Y := rfl
  have heqPair : (fun path => (A path, B path)) ∘ assemblePaths pole =
      fun paths => (φ (X paths), ψ (Y paths)) := by
    funext paths
    exact Prod.ext (congrFun heqA paths) (congrFun heqB paths)
  apply (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).2
  have hm := measurable_assemblePaths pole
  rw [euclideanWiener_eq_map, Measure.map_map (hA.prodMk hB) hm, Measure.map_map hA hm,
    Measure.map_map hB hm, heqA, heqB, heqPair]
  change μ.map (fun paths => (φ (X paths), ψ (Y paths))) =
    (μ.map (φ ∘ X)).prod (μ.map (ψ ∘ Y))
  exact (hXY.comp hφ hψ).map_prod_eq_prod_map_map
    (hφ.comp hX).aemeasurable (hψ.comp hY).aemeasurable

open Classical in
theorem euclideanWiener_map_relativeFuture {n : ℕ} (pole : Ambient n) (t : Time) :
    (euclideanWiener n pole).map (relativeFuture t) = euclideanWiener n 0 := by
  let X : ScalarPaths n → ScalarPaths n := fun paths i => relativeFuture t (paths i)
  have hX : Measurable X := Measurable.of_eval fun i =>
    (measurable_relativeFuture t).comp (measurable_pi_apply i)
  have he : relativeFuture t ∘ assemblePaths pole = assemblePaths 0 ∘ X := by
    funext paths
    ext h i
    simp [X, relativeFuture_apply, PiLp.sub_apply, assemblePaths_coordinate]
  have hmap : (coordinateWiener n).map X = coordinateWiener n := by
    rw [coordinateWiener_eq_pi, Measure.pi_map_pi (fun _ =>
      (measurable_relativeFuture t).aemeasurable)]
    simp only [scalarWiener_map_relativeFuture]
  rw [euclideanWiener_eq_map, euclideanWiener_eq_map,
    Measure.map_map (measurable_relativeFuture t) (measurable_assemblePaths pole),
    he, ← Measure.map_map (measurable_assemblePaths 0) hX, hmap]

end Harmonic
