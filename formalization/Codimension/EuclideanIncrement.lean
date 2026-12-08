module

public import Harmonic.EuclideanWiener
public import Codimension.PastSurvival
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Finite-product assembly of coordinatewise joint laws. -/

open MeasureTheory ProbabilityTheory

namespace Harmonic

/-- If the full coordinate-pair law is the product of its coordinate-pair
laws, and the two assembled marginals are their corresponding products, then
the assembled vectors are independent.  This is the finite reshuffling bridge
needed to lift scalar Brownian past/future independence. -/
public theorem indepFun_assemble_of_pi_pair_law
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {n : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → Fin n → α) (Y : Ω → Fin n → β)
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hpair : μ.map (fun ω ↦ fun i ↦ (X ω i, Y ω i)) =
      Measure.pi (fun i ↦ (μ.map (fun ω ↦ X ω i)).prod (μ.map (fun ω ↦ Y ω i))))
    (hXlaw : μ.map X = Measure.pi (fun i ↦ μ.map (fun ω ↦ X ω i)))
    (hYlaw : μ.map Y = Measure.pi (fun i ↦ μ.map (fun ω ↦ Y ω i))) :
    IndepFun X Y μ := by
  apply (indepFun_iff_map_prod_eq_prod_map_map hX hY).2
  let e := MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n)
  have he : Measurable e := e.measurable
  have hcomp : (fun ω ↦ (X ω, Y ω)) = e ∘ (fun ω ↦ fun i ↦ (X ω i, Y ω i)) := by
    funext ω
    rfl
  have hC : AEMeasurable (fun ω ↦ fun i ↦ (X ω i, Y ω i)) μ := by
    apply AEMeasurable.of_eval
    intro i
    exact (hX.eval i).prodMk (hY.eval i)
  rw [hcomp, ← he.aemeasurable.map_map_of_aemeasurable hC]
  rw [hpair]
  have hreshuffle := measurePreserving_arrowProdEquivProdArrow α β (Fin n)
    (fun i ↦ μ.map (fun ω ↦ X ω i)) (fun i ↦ μ.map (fun ω ↦ Y ω i))
  rw [hreshuffle.map_eq, hXlaw, hYlaw]

end Harmonic


public section

open Set
open scoped ENNReal NNReal

namespace Harmonic

/-- At a deterministic time, a scalar Wiener increment is independent of the
values of the path at all preceding times. -/
theorem scalarWiener_increment_indep_past (t h : Time) :
    IndepFun (fun path : Path ℝ => path (t + h) - path t)
      (fun path (s : Iic t) => path s) wienerMeasure := by
  exact (isBrownianReal_wiener.toIsPreBrownianReal.indepFun_shift t).comp
    (measurable_pi_apply h) measurable_id

/-- The distribution of a scalar Wiener increment over time `h`. -/
theorem scalarWiener_increment_hasLaw (t h : Time) :
    HasLaw (fun path : Path ℝ => path (t + h) - path t) (gaussianReal 0 h) wienerMeasure := by
  have hlaw := isBrownianReal_wiener.toIsPreBrownianReal.hasLaw_sub (t + h) t
  have hdist : nndist (t + h).1 t.1 = h := by
    apply NNReal.coe_injective
    rw [coe_nndist, Real.dist_eq]
    change |(t : ℝ) + (h : ℝ) - (t : ℝ)| = (h : ℝ)
    rw [add_sub_cancel_left, abs_of_nonneg h.coe_nonneg]
  change HasLaw (fun path : Path ℝ => path (t + h) - path t)
    (gaussianReal 0 (nndist (t + h).1 t.1)) wienerMeasure at hlaw
  rwa [hdist] at hlaw

/-- The Euclidean Wiener increment law is a standard Gaussian scaled by
the square root of the elapsed time. -/
theorem euclideanWiener_increment_hasLaw {n : ℕ} (pole : Ambient n) (t h : Time) :
    HasLaw (fun path : Path (Ambient n) => path (t + h) - path t)
      ((stdGaussian (Ambient n)).map (fun z => Real.sqrt (h : ℝ) • z))
      (euclideanWiener n pole) := by
  let X : Path (Ambient n) → Ambient n := fun path => path (t + h) - path t
  let D : ScalarPaths n → (Fin n → ℝ) := fun paths i => paths i (t + h) - paths i t
  let E : (Fin n → ℝ) → Ambient n := WithLp.toLp 2
  have hX : Measurable X := (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hscalar : Measurable (fun path : Path ℝ => path (t + h) - path t) :=
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hD : Measurable D := Measurable.of_eval fun i => hscalar.comp (measurable_pi_apply i)
  have hE : Measurable E := (PiLp.continuous_toLp 2 _).measurable
  have hcomp : X ∘ assemblePaths pole = E ∘ D := by
    funext paths
    apply WithLp.ofLp_injective 2
    funext i
    simp [X, D, E, PiLp.sub_apply, assemblePaths_coordinate]
  have hscale : (gaussianReal 0 1).map (Real.sqrt (h : ℝ) * ·) = gaussianReal 0 h := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.coe_injective
    exact Real.sq_sqrt h.coe_nonneg
  let S : (Fin n → ℝ) → (Fin n → ℝ) := fun q i => Real.sqrt (h : ℝ) * q i
  have hS : Measurable S := by
    apply Measurable.of_eval
    intro i
    exact measurable_const.mul (measurable_pi_apply i)
  have hs : Measurable (fun z : Ambient n => Real.sqrt (h : ℝ) • z) := by fun_prop
  refine ⟨hX.aemeasurable, ?_⟩
  change (euclideanWiener n pole).map X = _
  rw [euclideanWiener_eq_map, Measure.map_map hX (measurable_assemblePaths pole), hcomp,
    ← Measure.map_map hE hD, coordinateWiener_eq_pi]
  have hDlaw : (Measure.pi fun _ : Fin n => wienerMeasure).map D =
      Measure.pi (fun _ : Fin n => gaussianReal 0 h) := by
    rw [show D = (fun paths i => (fun path : Path ℝ => path (t + h) - path t) (paths i)) from rfl,
      Measure.pi_map_pi (fun _ => hscalar.aemeasurable), (scalarWiener_increment_hasLaw t h).map_eq]
  rw [hDlaw, ← map_pi_eq_stdGaussian (ι := Fin n), Measure.map_map hs hE]
  have haxis : (fun z : Ambient n => Real.sqrt (h : ℝ) • z) ∘ E = E ∘ S := by
    funext q
    apply WithLp.ofLp_injective 2
    funext i
    rfl
  rw [haxis, ← Measure.map_map hE hS]
  have hSlaw : (Measure.pi fun _ : Fin n => gaussianReal 0 1).map S =
      Measure.pi (fun _ : Fin n => gaussianReal 0 h) := by
    have hscalarMeas : AEMeasurable (fun x : ℝ => Real.sqrt (h : ℝ) * x) (gaussianReal 0 1) :=
      (measurable_const.mul measurable_id).aemeasurable
    calc
      _ = Measure.pi (fun _ : Fin n => (gaussianReal 0 1).map (Real.sqrt (h : ℝ) * ·)) :=
        Measure.pi_map_pi (fun _ => hscalarMeas)
      _ = _ := by rw [hscale]
  rw [hSlaw]

/-- A Euclidean Wiener increment is independent of the sampled past. -/
theorem euclideanWiener_increment_indep_past {n : ℕ} (pole : Ambient n) (t h : Time) :
    IndepFun (fun path : Path (Ambient n) => path (t + h) - path t)
      (fun path (s : Iic t) => path s) (euclideanWiener n pole) := by
  let f : Path ℝ → ℝ := fun path => path (t + h) - path t
  let g : Path ℝ → (Iic t → ℝ) := fun path s => path s
  have hf : Measurable f := (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hg : Measurable g := Measurable.of_eval fun s => ContinuousMap.measurable_eval (s : Time)
  let X : ScalarPaths n → Fin n → ℝ := fun paths i => f (paths i)
  let Y : ScalarPaths n → Fin n → (Iic t → ℝ) := fun paths i => g (paths i)
  let μ := coordinateWiener n
  have hX : Measurable X := Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
  have hY : Measurable Y := Measurable.of_eval fun i => hg.comp (measurable_pi_apply i)
  have hpair_scalar := (scalarWiener_increment_indep_past t h).map_prod_eq_prod_map_map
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
  let φ : (Fin n → ℝ) → Ambient n := WithLp.toLp 2
  let ψ : (Fin n → (Iic t → ℝ)) → (Iic t → Ambient n) :=
    fun w s => pole + WithLp.toLp 2 (fun i => w i s)
  have hφ : Measurable φ := (PiLp.continuous_toLp 2 _).measurable
  have hψ : Measurable ψ := by
    apply Measurable.of_eval
    intro s
    apply measurable_const.add
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    exact Measurable.of_eval fun i => (measurable_pi_apply s).comp (measurable_pi_apply i)
  let A : Path (Ambient n) → Ambient n := fun path => path (t + h) - path t
  let B : Path (Ambient n) → (Iic t → Ambient n) := fun path s => path s
  have hA : Measurable A := (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hB : Measurable B := Measurable.of_eval fun s => ContinuousMap.measurable_eval (s : Time)
  have heqA : A ∘ assemblePaths pole = φ ∘ X := by
    funext paths
    apply WithLp.ofLp_injective 2
    funext i
    simp [A, φ, X, f, PiLp.sub_apply, assemblePaths_coordinate]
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
/-- The expected test-function increment on a past event is obtained by
integrating the increment against its free one-time law. -/
theorem euclideanWiener_integral_step_on_past {n : ℕ}
    (pole : Ambient n) (t h : Time) (S : Set (Iic t → Ambient n))
    (hS : MeasurableSet S) (f : Ambient n → ℝ) (hf : Measurable f)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, ‖f x‖ ≤ M) :
    let μ := euclideanWiener n pole
    let ν := μ.map (fun path => path (t + h) - path t)
    (∫ path, if (fun s : Iic t => path s) ∈ S then f (path (t + h)) - f (path t) else 0 ∂μ) =
      ∫ path, (∫ z, if (fun s : Iic t => path s) ∈ S then
        f (path t + z) - f (path t) else 0 ∂ν) ∂μ := by
  classical
  let μ := euclideanWiener n pole
  let X : Path (Ambient n) → Ambient n := fun path => path (t + h) - path t
  let Y : Path (Ambient n) → (Iic t → Ambient n) := fun path s => path s
  let t₀ : Iic t := ⟨t, le_rfl⟩
  let F : Ambient n × (Iic t → Ambient n) → ℝ :=
    fun z => if z.2 ∈ S then f (z.2 t₀ + z.1) - f (z.2 t₀) else 0
  have hX : Measurable X := (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hY : Measurable Y := Measurable.of_eval fun s => ContinuousMap.measurable_eval (s : Time)
  have hF : Measurable F := by
    apply Measurable.ite (measurable_snd hS)
    · have hpast : Measurable (fun z : Ambient n × (Iic t → Ambient n) => z.2 t₀) :=
        (measurable_pi_apply t₀).comp measurable_snd
      exact (hf.comp (hpast.add measurable_fst)).sub (hf.comp hpast)
    · exact measurable_const
  let ν := μ.map X
  let pastLaw := μ.map Y
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure pastLaw := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hFi : Integrable F (ν.prod pastLaw) := by
    refine (integrable_const (M + M)).mono' hF.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    change ‖if z.2 ∈ S then f (z.2 t₀ + z.1) - f (z.2 t₀) else 0‖ ≤ M + M
    by_cases hz : z.2 ∈ S
    · rw [ite_eq_left hz]
      exact (norm_sub_le _ _).trans (add_le_add (hbound _) (hbound _))
    · rw [ite_eq_right hz, norm_zero]
      exact add_nonneg hM hM
  have hInd : IndepFun X Y μ := euclideanWiener_increment_indep_past pole t h
  have hMap := hInd.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hL : (fun path => F (X path, Y path)) =
      fun path => if (fun s : Iic t => path s) ∈ S then f (path (t + h)) - f (path t) else 0 := by
    funext path
    have heq : path t + (path (t + h) - path t) = path (t + h) := by abel
    simp only [F, X, Y, t₀, heq]
  change _ = ∫ path, (∫ z, F (z, Y path) ∂ν) ∂μ
  rw [← hL, ← integral_map (hX.prodMk hY).aemeasurable hF.aestronglyMeasurable, hMap]
  change (∫ z, F z ∂ν.prod pastLaw) = _
  rw [integral_prod_symm F hFi, integral_map hY.aemeasurable
    hF.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable]

theorem euclideanWiener_integral_step_beforeExit {n : ℕ}
    (pole : Ambient n) (t h : Time) {D : Set (Ambient n)} (hD : IsOpen D)
    (f : Ambient n → ℝ) (hf : Measurable f)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, ‖f x‖ ≤ M) :
    let μ := euclideanWiener n pole
    let ν := μ.map (fun path => path (t + h) - path t)
    (∫ path, if (t : ℝ≥0∞) < exitTime D path then f (path (t + h)) - f (path t) else 0 ∂μ) =
      ∫ path, (∫ z, if (t : ℝ≥0∞) < exitTime D path then
        f (path t + z) - f (path t) else 0 ∂ν) ∂μ := by
  obtain ⟨S, hS, hEq⟩ := MeasurableSpace.measurableSet_comap.mp (measurableSet_survival_past hD t)
  have hmem (path : Path (Ambient n)) :
      (fun s : Iic t => path s) ∈ S ↔ (t : ℝ≥0∞) < exitTime D path := by
    change path ∈ pastValues t ⁻¹' S ↔ _
    rw [hEq]
    rfl
  have hstep := euclideanWiener_integral_step_on_past pole t h S hS f hf M hM hbound
  simpa only [hmem] using hstep

end Harmonic
