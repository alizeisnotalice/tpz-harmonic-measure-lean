module

public import Harmonic.GaussianExit
public import Harmonic.Wiener
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Euclidean Brownian motion and harmonic measure

The path law is the image of a finite product of scalar Wiener laws under
the map assembling the coordinate paths and adding the pole. The finite
coordinate laws determine this continuous-path law.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

public section

namespace Harmonic

noncomputable section

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev ScalarPaths (n : ℕ) := Fin n → Path ℝ

/-- The product measure of independent scalar Wiener paths. -/
@[expose] def coordinateWiener (n : ℕ) : Measure (ScalarPaths n) :=
  Measure.pi fun _ : Fin n ↦ wienerMeasure

theorem coordinateWiener_eq_pi (n : ℕ) :
    coordinateWiener n = Measure.pi (fun _ : Fin n ↦ wienerMeasure) := rfl

instance (n : ℕ) : IsProbabilityMeasure (coordinateWiener n) := by
  unfold coordinateWiener
  infer_instance

/-- Assemble scalar coordinate paths and translate by the pole. -/
@[expose] def assemblePaths {n : ℕ} (pole : Ambient n) (paths : ScalarPaths n) :
    Path (Ambient n) :=
  ⟨fun t ↦ pole + WithLp.toLp 2 (fun i ↦ paths i t),
    continuous_const.add ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ (paths i).continuous))⟩

lemma assemblePaths_apply {n : ℕ} (pole : Ambient n) (paths : ScalarPaths n) (t : Time) :
    assemblePaths pole paths t = pole + WithLp.toLp 2 (fun i ↦ paths i t) := rfl

lemma assemblePaths_coordinate {n : ℕ} (pole : Ambient n) (paths : ScalarPaths n)
    (t : Time) (i : Fin n) :
    (assemblePaths pole paths t).ofLp i = pole.ofLp i + paths i t := rfl

theorem measurable_assemblePaths {n : ℕ} (pole : Ambient n) :
    Measurable (assemblePaths pole) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t ↦ ?_
  change Measurable (fun paths : ScalarPaths n ↦ pole + WithLp.toLp 2 (fun i ↦ paths i t))
  refine measurable_const.add ((PiLp.continuous_toLp 2 _).measurable.comp ?_)
  exact .of_eval fun i ↦ (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)

/-- Wiener probability on continuous paths in Euclidean space started at the given pole. -/
@[expose] def euclideanWiener (n : ℕ) (pole : Ambient n) : Measure (Path (Ambient n)) :=
  (coordinateWiener n).map (assemblePaths pole)

theorem euclideanWiener_eq_map (n : ℕ) (pole : Ambient n) :
    euclideanWiener n pole = (coordinateWiener n).map (assemblePaths pole) := rfl

instance {n : ℕ} (pole : Ambient n) : IsProbabilityMeasure (euclideanWiener n pole) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_assemblePaths pole).aemeasurable).2
    inferInstance

private theorem measurable_pathCoordinate {n : ℕ} (t : Time) (i : Fin n) :
    Measurable (fun path : Path (Ambient n) ↦ (path t).ofLp i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp
    (ContinuousMap.measurable_eval (Y := Ambient n) t)

/-- At any time each coordinate has the Gaussian law with its initial
coordinate as mean and time as variance. -/
theorem euclideanWiener_coordinate_hasLaw {n : ℕ} (pole : Ambient n) (t : Time) (i : Fin n) :
    HasLaw (fun path : Path (Ambient n) ↦ (path t).ofLp i) (gaussianReal (pole.ofLp i) t)
      (euclideanWiener n pole) := by
  refine ⟨(measurable_pathCoordinate t i).aemeasurable, ?_⟩
  rw [euclideanWiener, Measure.map_map (measurable_pathCoordinate t i)
    (measurable_assemblePaths pole)]
  have hScalar : HasLaw (fun paths : ScalarPaths n ↦ paths i t) (gaussianReal 0 t)
      (coordinateWiener n) :=
    (isBrownianReal_wiener.toIsPreBrownianReal.hasLaw_eval t).comp
      (measurePreserving_eval (fun _ : Fin n ↦ wienerMeasure) i).hasLaw
  have hScalarMeasurable : Measurable (fun paths : ScalarPaths n ↦ paths i t) :=
    (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
  simp only [Function.comp_def, assemblePaths_coordinate]
  rw [show (fun paths : ScalarPaths n ↦ pole.ofLp i + paths i t) =
    (fun x : ℝ ↦ pole.ofLp i + x) ∘ (fun paths : ScalarPaths n ↦ paths i t) from rfl,
    ← Measure.map_map (by fun_prop) hScalarMeasurable,
    hScalar.map_eq, gaussianReal_map_const_add, zero_add]

/-- The joint law at arbitrary finitely many times, in centered coordinates,
is the product of the scalar Brownian projective laws. -/
theorem euclideanWiener_finset_law {n : ℕ} (pole : Ambient n) (times : Finset Time) :
    (euclideanWiener n pole).map
      (fun path i (t : times) ↦ (path t - pole).ofLp i) =
    Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.BrownianReal.projectiveFamily times) := by
  let sample : Path ℝ → (times → ℝ) := fun path t ↦ path t
  have hSample : Measurable sample :=
    .of_eval fun t ↦ ContinuousMap.measurable_eval (Y := ℝ) (t : Time)
  have hRead : Measurable (fun path : Path (Ambient n) ↦
      fun i : Fin n ↦ fun t : times ↦ (path t - pole).ofLp i) :=
    .of_eval fun i ↦ .of_eval fun t ↦
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp
        ((ContinuousMap.measurable_eval (Y := Ambient n) (t : Time)).sub measurable_const)
  have hLaw : wienerMeasure.map sample = ProbabilityTheory.BrownianReal.projectiveFamily times :=
    (isBrownianReal_wiener.hasLaw times).map_eq
  have hSigma : SigmaFinite (wienerMeasure.map sample) := by
    rw [hLaw]
    infer_instance
  have hCompose : (fun path : Path (Ambient n) ↦
      fun i : Fin n ↦ fun t : times ↦ (path t - pole).ofLp i) ∘ assemblePaths pole =
        (fun paths : ScalarPaths n ↦ fun i : Fin n ↦ sample (paths i)) := by
    funext paths i t
    change ((pole + WithLp.toLp 2 (fun j ↦ paths j (t : Time))) - pole).ofLp i =
      paths i (t : Time)
    rw [add_sub_cancel_left]
  rw [euclideanWiener, Measure.map_map hRead (measurable_assemblePaths pole),
    hCompose, coordinateWiener, Measure.pi_map_pi (fun _ ↦ hSample.aemeasurable)]
  simp only [hLaw]

theorem euclideanWiener_ae_start {n : ℕ} (pole : Ambient n) :
    ∀ᵐ path ∂euclideanWiener n pole, path 0 = pole := by
  have hCoord (i : Fin n) :
      ∀ᵐ path ∂euclideanWiener n pole, (path 0).ofLp i = pole.ofLp i := by
    have h := euclideanWiener_coordinate_hasLaw pole 0 i
    rw [gaussianReal_zero_var] at h
    exact h.ae_eq_of_dirac
  filter_upwards [ae_all_iff.mpr hCoord] with path hp
  exact WithLp.ofLp_injective 2 (funext hp)

theorem euclideanWiener_ae_finiteExit {n : ℕ} (hn : 0 < n) (pole : Ambient n)
    {domain : Set (Ambient n)} (hbounded : Bornology.IsBounded domain) :
    ∀ᵐ path ∂euclideanWiener n pole, exitTime domain path ≠ ⊤ := by
  let i : Fin n := ⟨0, hn⟩
  obtain ⟨R, hR⟩ := hbounded.subset_closedBall pole
  refine ae_finiteExit_of_gaussian_coordinate (euclideanWiener n pole)
    (fun x ↦ x.ofLp i) (pole.ofLp i) (le_max_right R 0) ?_
    (fun t ↦ euclideanWiener_coordinate_hasLaw pole t i)
  intro x hx
  calc
    |x.ofLp i - pole.ofLp i| = ‖(x - pole).ofLp i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖x - pole‖ := PiLp.norm_apply_le (x - pole) i
    _ = dist x pole := (dist_eq_norm x pole).symm
    _ ≤ R := Metric.mem_closedBall.mp (hR hx)
    _ ≤ max R 0 := le_max_left _ _

/-- Ordinary harmonic measure defined by the first exit of Euclidean Brownian motion. -/
@[expose] def harmonicMeasure {n : ℕ} (domain : Set (Ambient n)) (pole : Ambient n) :
    Measure (Ambient n) :=
  firstExitLaw domain (euclideanWiener n pole)

theorem harmonicMeasure_eq_firstExitLaw {n : ℕ} (domain : Set (Ambient n)) (pole : Ambient n) :
    harmonicMeasure domain pole = firstExitLaw domain (euclideanWiener n pole) := rfl

theorem harmonicMeasure_isProbabilityMeasure {n : ℕ} (hn : 0 < n) (pole : Ambient n)
    {domain : Set (Ambient n)} (hOpen : IsOpen domain) (hbounded : Bornology.IsBounded domain) :
    IsProbabilityMeasure (harmonicMeasure domain pole) :=
  firstExitLaw_isProbabilityMeasure hOpen _ (euclideanWiener_ae_finiteExit hn pole hbounded)

theorem harmonicMeasure_frontier_compl {n : ℕ} {pole : Ambient n}
    {domain : Set (Ambient n)} (hOpen : IsOpen domain) (hpole : pole ∈ domain) :
    harmonicMeasure domain pole (frontier domain)ᶜ = 0 :=
  firstExitLaw_frontier_compl hOpen _ ((euclideanWiener_ae_start pole).mono
    fun _ hstart ↦ hstart.symm ▸ hpole)

end

end Harmonic
