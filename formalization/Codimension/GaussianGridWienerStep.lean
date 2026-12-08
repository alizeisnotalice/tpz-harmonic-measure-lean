module

public import Codimension.ReversibleGaussianGrid
public import Codimension.GridMarkov
import Mathlib.Tactic

@[expose] public section

open MeasureTheory ProbabilityTheory Set Harmonic
open scoped ENNReal NNReal

namespace Codimension

/-- The reversible core kernel is the actual one-step Wiener expectation,
with the terminal test killed off the prescribed measurable core. -/
theorem coreGaussianStep_eq_wiener_lintegral {n : ℕ} {C : Set (Ambient n)}
    (hC : MeasurableSet C) {t : Time} (ht : t ≠ 0) (x : Ambient n)
    {f : Ambient n → ℝ≥0∞} (hf : Measurable f) :
    coreGaussianStep C t f x =
      ∫⁻ path : Path (Ambient n), C.indicator f (path t) ∂euclideanWiener n x := by
  let F := C.indicator f
  have hF : Measurable F := hf.indicator hC
  let k := fun y : Ambient n => ENNReal.ofReal (gaussianHeatKernel n t (y-x))
  have hk : Measurable k := by unfold k gaussianHeatKernel; fun_prop
  symm
  change (∫⁻ path : Path (Ambient n), F (path t) ∂euclideanWiener n x) = _
  rw [← lintegral_map hF (ContinuousMap.measurable_eval t),
    (euclideanWiener_eval_hasLaw_gaussianHeatKernel x ht).map_eq]
  change (∫⁻ y, F y ∂volume.withDensity k) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hk hF]
  unfold coreGaussianStep
  rw [← lintegral_indicator hC]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ C <;> simp [F, k, hy, gaussianHeatKernel, norm_sub_rev x y]

open Classical in
/-- In a deterministic time step, a test killed at the next core position
has the Gaussian core transition conditional on each measurable past event. -/
theorem euclideanWiener_lintegral_core_on_past {n : ℕ} (pole : Ambient n)
    (s : Time) {t : Time} (ht : t ≠ 0) {C : Set (Ambient n)} (hC : MeasurableSet C)
    (S : Set (Iic s → Ambient n)) (hS : MeasurableSet S) {f : Ambient n → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ path : Path (Ambient n),
      (if pastValues s path ∈ S then C.indicator f (path (s+t)) else 0)
        ∂euclideanWiener n pole) =
    ∫⁻ path : Path (Ambient n),
      (if pastValues s path ∈ S then coreGaussianStep C t f (path s) else 0)
        ∂euclideanWiener n pole := by
  let μ := euclideanWiener n pole
  let X : Path (Ambient n) → Ambient n := fun path => path (s+t)-path s
  let Y : Path (Ambient n) → (Iic s → Ambient n) := fun path r => path r
  let s₀ : Iic s := ⟨s, le_rfl⟩
  let F : Ambient n × (Iic s → Ambient n) → ℝ≥0∞ :=
    fun q => if q.2 ∈ S then C.indicator f (q.2 s₀ + q.1) else 0
  have hX : Measurable X := (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hY : Measurable Y := Measurable.of_eval fun r => ContinuousMap.measurable_eval (r : Time)
  have hF : Measurable F := by
    have hpos : Measurable (fun q : Ambient n × (Iic s → Ambient n) => q.2 s₀) :=
      (measurable_pi_apply s₀).comp measurable_snd
    exact Measurable.ite (measurable_snd hS)
      ((hf.indicator hC).comp (hpos.add measurable_fst)) measurable_const
  let ν := μ.map X
  let pastLaw := μ.map Y
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure pastLaw := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hInd : IndepFun X Y μ := euclideanWiener_increment_indep_past pole s t
  have hMap := hInd.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hL (path : Path (Ambient n)) : F (X path, Y path) =
      if pastValues s path ∈ S then C.indicator f (path (s+t)) else 0 := by
    have heq : path s + (path (s+t) - path s) = path (s+t) := by abel
    simp only [F, X, Y, s₀, heq]
    rfl
  calc
    _ = ∫⁻ path, F (X path, Y path) ∂μ := lintegral_congr fun path => (hL path).symm
    _ = ∫⁻ q, F q ∂ν.prod pastLaw := by
      rw [← lintegral_map hF (hX.prodMk hY), hMap]
    _ = ∫⁻ path, (∫⁻ z, F (z, Y path) ∂ν) ∂μ := by
      rw [lintegral_prod_symm F hF.aemeasurable, ← lintegral_map hF.lintegral_prod_left' hY]
    _ = _ := by
      apply lintegral_congr
      intro path
      change (∫⁻ z, F (z, Y path) ∂ν) =
        if Y path ∈ S then coreGaussianStep C t f (path s) else 0
      by_cases hp : Y path ∈ S
      · rw [ite_eq_left hp, coreGaussianStep_eq_wiener_lintegral hC ht (path s) hf]
        have htest : Measurable (C.indicator f) := hf.indicator hC
        have heval := (euclideanWiener_eval_hasLaw_scaled_stdGaussian (path s) t).map_eq
        have hinc := (euclideanWiener_increment_hasLaw pole s t).map_eq
        have hz : Measurable (fun z : Ambient n => C.indicator f (path s + z)) :=
          htest.comp (measurable_const.add measurable_id)
        simp only [F, hp, ite_true, Y, s₀]
        rw [show ν = (stdGaussian (Ambient n)).map
            (fun z => Real.sqrt (t : ℝ) • z) from hinc,
          lintegral_map hz (by fun_prop),
          ← lintegral_map htest (ContinuousMap.measurable_eval t), heval,
          lintegral_map htest (by fun_prop)]
      · simp [F, hp]

/-- The (m) positive-time grid samples of a path lie in the core. -/
def coreGridSurvives {n : ℕ} (C : Set (Ambient n)) (t : Time) (m : ℕ)
    (path : Path (Ambient n)) : Prop :=
  ∀ j : Fin m, path (((j.1 + 1 : ℕ) : Time) * t) ∈ C

open Classical in
/-- The kernel iterate represents genuine Wiener survival at every grid
position; the initial point's core restriction is not included in this test. -/
theorem coreGaussianStep_iterate_eq_wiener_grid {n : ℕ} {C : Set (Ambient n)}
    (hC : MeasurableSet C) {t : Time} (ht : t ≠ 0) (pole : Ambient n)
    (m : ℕ) {f : Ambient n → ℝ≥0∞} (hf : Measurable f) :
    (coreGaussianStep C t)^[m] f pole =
      ∫⁻ path : Path (Ambient n), (if coreGridSurvives C t m path
        then f (path ((m : Time) * t)) else 0) ∂euclideanWiener n pole := by
  induction m generalizing f with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul]
    have htotal (path : Path (Ambient n)) : coreGridSurvives C t 0 path := fun j => Fin.elim0 j
    simp_rw [ite_eq_left (htotal _)]
    rw [lintegral_congr_ae ((euclideanWiener_ae_start pole).mono
      (fun path hp => congrArg f hp)), lintegral_const, measure_univ, mul_one]
  | succ m ih =>
    let s : Time := (m : Time) * t
    let jtime (j : Fin m) : Iic s :=
      ⟨((j.1 + 1 : ℕ) : Time) * t, by
        change ((j.1 + 1 : ℕ) : Time) * t ≤ (m : Time) * t
        have hj : ((j.1 + 1 : ℕ) : Time) ≤ (m : Time) :=
          Nat.cast_le.mpr (Nat.succ_le_of_lt j.isLt)
        exact mul_le_mul_of_nonneg_right hj (show (0 : Time) ≤ t from zero_le)⟩
    let S : Set (Iic s → Ambient n) := ⋂ j : Fin m, (fun q => q (jtime j)) ⁻¹' C
    have hS : MeasurableSet S := MeasurableSet.iInter fun j => measurable_pi_apply (jtime j) hC
    have hmem (path : Path (Ambient n)) : pastValues s path ∈ S ↔ coreGridSurvives C t m path := by
      simp only [S, mem_iInter, mem_preimage, jtime, coreGridSurvives]
      rfl
    have htime : ((m.succ : ℕ) : Time) * t = s+t := by
      rw [Nat.cast_succ, add_mul, one_mul]
    have hsplit (path : Path (Ambient n)) : coreGridSurvives C t (m+1) path ↔
        coreGridSurvives C t m path ∧ path (s+t) ∈ C := by
      refine ⟨fun h => ⟨fun j => h j.castSucc, ?_⟩, ?_⟩
      · rw [← htime]
        exact h (Fin.last m)
      · rintro ⟨h₁, h₂⟩ j
        refine Fin.lastCases ?_ (fun j' => h₁ j') j
        rw [show (((Fin.last m).1 + 1 : ℕ) : Time) * t = s+t from htime]
        exact h₂
    rw [Function.iterate_succ_apply, ih (measurable_coreGaussianStep C t hf)]
    have h := euclideanWiener_lintegral_core_on_past pole s ht hC S hS hf
    simp_rw [hmem] at h
    rw [← h]
    apply lintegral_congr
    intro path
    rw [hsplit, htime]
    by_cases hp : coreGridSurvives C t m path <;>
      by_cases hy : path (s+t) ∈ C <;> simp [hp, hy]

open Classical in
/-- The actual sampled Wiener path with both end positions in the core
has symmetric endpoint testing. This is a finite-grid statement. -/
theorem lintegral_wiener_coreGrid_endpoint_symm {n : ℕ} {C : Set (Ambient n)}
    (hC : MeasurableSet C) {t : Time} (ht : t ≠ 0) (m : ℕ)
    {f g : Ambient n → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x in C, f x * (∫⁻ path : Path (Ambient n),
      (if coreGridSurvives C t m path then g (path ((m : Time)*t)) else 0)
        ∂euclideanWiener n x)) =
    ∫⁻ x in C, (∫⁻ path : Path (Ambient n),
      (if coreGridSurvives C t m path then f (path ((m : Time)*t)) else 0)
        ∂euclideanWiener n x) * g x := by
  simp_rw [← coreGaussianStep_iterate_eq_wiener_grid hC ht _ m hg,
    ← coreGaussianStep_iterate_eq_wiener_grid hC ht _ m hf]
  exact lintegral_coreGaussianStep_iterate_mul C t m hf hg

end Codimension
