module

public import Codimension.EuclideanIncrement
public import Codimension.GaussianGenerator
public import Codimension.DiscreteDynkin
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

public section

/-! The uniform one-step error in the stopped Brownian generator. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Laplacian ENNReal NNReal

namespace Codimension

theorem abs_euclideanWiener_step_sub_generator_le {n : ℕ}
    (pole : Ambient n) (t h : Harmonic.Time) {D : Set (Ambient n)} (hD : IsOpen D)
    (f : Ambient n → ℝ) (hf : ContDiff ℝ 3 f)
    {M₀ M₂ M₃ : ℝ} (h₀ : 0 ≤ M₀) (h₂ : 0 ≤ M₂) (h₃ : 0 ≤ M₃)
    (hf₀ : ∀ x, ‖f x‖ ≤ M₀) (hLapMeas : Measurable (Δ f)) (hf₂ : ∀ x, ‖(Δ f) x‖ ≤ M₂)
    (hf₃ : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M₃) :
    let μ := Harmonic.euclideanWiener n pole
    |(∫ path, if (t : ℝ≥0∞) < Harmonic.exitTime D path then
        f (path (t + h)) - f (path t) else 0 ∂μ) -
      (∫ path, if (t : ℝ≥0∞) < Harmonic.exitTime D path then
        ((h : ℝ) / 2) * (Δ f) (path t) else 0 ∂μ)| ≤
      (M₃ / 2) * (Real.sqrt (h : ℝ)) ^ 3 *
        (∫ z : Ambient n, ‖z‖ ^ 3 ∂stdGaussian (Ambient n)) := by
  let μ := Harmonic.euclideanWiener n pole
  let γ := stdGaussian (Ambient n)
  let a := Real.sqrt (h : ℝ)
  let B : Harmonic.Path (Ambient n) → Ambient n := fun path => path t
  let C := (M₃ / 2) * a ^ 3 * (∫ z : Ambient n, ‖z‖ ^ 3 ∂γ)
  let K : Set (Harmonic.Path (Ambient n)) :=
    {path | (t : ℝ≥0∞) < Harmonic.exitTime D path}
  have hK : MeasurableSet K := measurableSet_Ioi.preimage (Harmonic.measurable_exitTime hD)
  have hB : Measurable B := ContinuousMap.measurable_eval t
  let F : Ambient n → ℝ := fun x => ∫ z, f (x + a • z) ∂γ
  let L := K.indicator (fun path => F (B path) - f (B path))
  let R := K.indicator (fun path => ((h : ℝ) / 2) * (Δ f) (B path))
  have hfMeas : Measurable f := hf.continuous.measurable
  have hF : Measurable F :=
    (show StronglyMeasurable (fun p : Ambient n × Ambient n => f (p.1 + a • p.2)) from
      (hfMeas.comp (by fun_prop)).stronglyMeasurable).integral_prod_right'.measurable
  have hFbound (x : Ambient n) : ‖F x‖ ≤ M₀ := by
    change ‖∫ z, f (x + a • z) ∂γ‖ ≤ M₀
    exact (norm_integral_le_of_norm_le_const (ae_of_all γ fun z => hf₀ _)).trans_eq (by simp)
  have hL : Integrable L μ := by
    refine (integrable_const (M₀ + M₀)).mono'
      ((hF.comp hB).sub (hfMeas.comp hB) |>.indicator hK).aestronglyMeasurable ?_
    exact ae_of_all μ fun path => by
      by_cases hp : path ∈ K
      · dsimp only [L]
        rw [indicator_of_mem hp]
        exact (norm_sub_le _ _).trans (add_le_add (hFbound _) (hf₀ _))
      · dsimp only [L]
        rw [indicator_of_notMem hp, norm_zero]
        exact add_nonneg h₀ h₀
  have hR : Integrable R μ := by
    refine (integrable_const (((h : ℝ) / 2) * M₂)).mono'
      ((measurable_const.mul (hLapMeas.comp hB)).indicator hK).aestronglyMeasurable ?_
    exact ae_of_all μ fun path => by
      have hh : (0 : ℝ) ≤ (h : ℝ) / 2 := by positivity
      by_cases hp : path ∈ K
      · dsimp only [R]
        rw [indicator_of_mem hp, norm_mul, Real.norm_of_nonneg hh]
        exact mul_le_mul_of_nonneg_left (hf₂ _) hh
      · dsimp only [R]
        rw [indicator_of_notMem hp, norm_zero]
        exact mul_nonneg hh h₂
  have hstep := Harmonic.euclideanWiener_integral_step_beforeExit pole t h hD f hfMeas M₀ h₀ hf₀
  have hEq : (∫ path, if (t : ℝ≥0∞) < Harmonic.exitTime D path then
          f (path (t + h)) - f (path t) else 0 ∂μ) =
      ∫ path, L path ∂μ := by
    change (∫ path, if (t : ℝ≥0∞) < Harmonic.exitTime D path then
      f (path (t + h)) - f (path t) else 0 ∂Harmonic.euclideanWiener n pole) = _
    rw [hstep]
    apply integral_congr_ae
    refine ae_of_all μ fun path => ?_
    have hmap := (Harmonic.euclideanWiener_increment_hasLaw pole t h).map_eq
    change (∫ z, if (t : ℝ≥0∞) < Harmonic.exitTime D path then
      f (path t + z) - f (path t) else 0
        ∂(Harmonic.euclideanWiener n pole).map (fun p => p (t + h) - p t)) = L path
    rw [hmap]
    by_cases hp : path ∈ K
    · dsimp only [L]
      rw [indicator_of_mem hp]
      have hsurv : (t : ℝ≥0∞) < Harmonic.exitTime D path := hp
      simp only [ite_eq_left hsurv]
      have hmeas : Measurable (fun z : Ambient n => f (path t + z) - f (path t)) :=
        (hfMeas.comp (measurable_const.add measurable_id)).sub measurable_const
      rw [integral_map (by fun_prop : Measurable (fun z : Ambient n => a • z)).aemeasurable
        hmeas.aestronglyMeasurable]
      have hint : Integrable (fun z : Ambient n => f (path t + a • z)) γ :=
        (integrable_const M₀).mono' (hfMeas.comp (by fun_prop)).aestronglyMeasurable
          (ae_of_all _ fun z => hf₀ _)
      rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
    · dsimp only [L]
      rw [indicator_of_notMem hp]
      have hsurv : ¬ (t : ℝ≥0∞) < Harmonic.exitTime D path := hp
      simp only [ite_eq_right hsurv, integral_zero]
  have hpoint (path : Harmonic.Path (Ambient n)) : ‖L path - R path‖ ≤ C := by
    by_cases hp : path ∈ K
    · dsimp only [L, R]
      rw [indicator_of_mem hp, indicator_of_mem hp, Real.norm_eq_abs]
      exact abs_gaussianStep_sub_laplacian_le f hf hf₃ h.coe_nonneg (B path)
    · dsimp only [L, R]
      rw [indicator_of_notMem hp, indicator_of_notMem hp, sub_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (integral_nonneg fun _ => by positivity)
  have hRfun : (fun path : Harmonic.Path (Ambient n) =>
      if (t : ℝ≥0∞) < Harmonic.exitTime D path then ((h : ℝ) / 2) * (Δ f) (path t) else 0) = R := by
    funext path
    by_cases hp : path ∈ K
    · have hs : (t : ℝ≥0∞) < Harmonic.exitTime D path := hp
      dsimp only [R, B]
      rw [ite_eq_left hs, indicator_of_mem hp]
    · have hs : ¬ (t : ℝ≥0∞) < Harmonic.exitTime D path := hp
      dsimp only [R]
      rw [ite_eq_right hs, indicator_of_notMem hp]
  dsimp only
  rw [hEq, hRfun, ← integral_sub hL hR, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (ae_of_all μ hpoint)).trans_eq (by simp [C, a, γ])

theorem abs_euclideanWiener_grid_sub_generator_le {n : ℕ}
    (pole : Ambient n) (horizon : ℕ) {h : Harmonic.Time} (hh : 0 < h)
    {D : Set (Ambient n)} (hD : IsOpen D) (f : Ambient n → ℝ) (hf : ContDiff ℝ 3 f)
    {M₀ M₂ M₃ : ℝ} (h₀ : 0 ≤ M₀) (h₂ : 0 ≤ M₂) (h₃ : 0 ≤ M₃)
    (hf₀ : ∀ x, ‖f x‖ ≤ M₀) (hLapMeas : Measurable (Δ f)) (hf₂ : ∀ x, ‖(Δ f) x‖ ≤ M₂)
    (hf₃ : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M₃) :
    let μ := Harmonic.euclideanWiener n pole
    |(∫ path, f (path ((gridExitIndex (Harmonic.exitTime D path) h horizon : ℝ≥0) * h)) -
        f (path 0) ∂μ) -
      ∑ k ∈ Finset.range horizon, ∫ path,
        if (((k : ℝ≥0) * h) : ℝ≥0∞) < Harmonic.exitTime D path then
          ((h : ℝ) / 2) * (Δ f) (path ((k : ℝ≥0) * h)) else 0 ∂μ| ≤
      horizon * ((M₃ / 2) * (Real.sqrt (h : ℝ)) ^ 3 *
        (∫ z : Ambient n, ‖z‖ ^ 3 ∂stdGaussian (Ambient n))) := by
  let μ := Harmonic.euclideanWiener n pole
  let t (k : ℕ) : Harmonic.Time := (k : ℝ≥0) * h
  let E := (M₃ / 2) * (Real.sqrt (h : ℝ)) ^ 3 *
        (∫ z : Ambient n, ‖z‖ ^ 3 ∂stdGaussian (Ambient n))
  let U (k : ℕ) (path : Harmonic.Path (Ambient n)) :=
    if (t k : ℝ≥0∞) < Harmonic.exitTime D path then f (path (t k + h)) - f (path (t k)) else 0
  let V (k : ℕ) (path : Harmonic.Path (Ambient n)) :=
    if (t k : ℝ≥0∞) < Harmonic.exitTime D path then ((h : ℝ) / 2) * (Δ f) (path (t k)) else 0
  have hU (k : ℕ) : Integrable (U k) μ := by
    have hK : MeasurableSet {path | (t k : ℝ≥0∞) < Harmonic.exitTime D path} :=
      measurableSet_Ioi.preimage (Harmonic.measurable_exitTime hD)
    have hmeas (s : Harmonic.Time) : Measurable (fun path : Harmonic.Path (Ambient n) => f (path s)) :=
      hf.continuous.measurable.comp (ContinuousMap.measurable_eval s)
    refine (integrable_const (M₀ + M₀)).mono'
      (Measurable.ite hK ((hmeas (t k + h)).sub (hmeas (t k))) measurable_const).aestronglyMeasurable ?_
    refine ae_of_all μ fun path => ?_
    dsimp only [U]
    split
    · exact (norm_sub_le _ _).trans (add_le_add (hf₀ _) (hf₀ _))
    · exact norm_zero.trans_le (add_nonneg h₀ h₀)
  have hsum :
      (∫ path, f (path (t (gridExitIndex (Harmonic.exitTime D path) h horizon))) -
        f (path 0) ∂μ) = ∑ k ∈ Finset.range horizon, ∫ path, U k path ∂μ := by
    rw [← integral_finsetSum _ (fun k _ => hU k)]
    apply integral_congr_ae
    refine ae_of_all μ fun path => ?_
    have hgrid := stopped_clock_grid_telescoping (fun j => f (path (t j)))
      (Harmonic.exitTime D path) hh horizon
    change f (path (t (gridExitIndex (Harmonic.exitTime D path) h horizon))) - f (path 0) = _
    rw [show (0 : Harmonic.Time) = t 0 by simp [t], hgrid]
    apply Finset.sum_congr rfl
    intro k _
    have hshift : t (k + 1) = t k + h := by simp [t, add_mul]
    rw [hshift]
    dsimp only [U]
    apply if_congr _ rfl rfl
    rw [show t k = (k : ℝ≥0) * h from rfl, ENNReal.coe_mul]
  change |(∫ path, f (path (t (gridExitIndex (Harmonic.exitTime D path) h horizon))) -
    f (path 0) ∂μ) - (∑ k ∈ Finset.range horizon, ∫ path, V k path ∂μ)| ≤ horizon * E
  rw [hsum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ Finset.range horizon, |(∫ path, U k path ∂μ) - (∫ path, V k path ∂μ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range horizon, E := by
      apply Finset.sum_le_sum
      intro k _
      exact abs_euclideanWiener_step_sub_generator_le pole (t k) h hD f hf
        h₀ h₂ h₃ hf₀ hLapMeas hf₂ hf₃
    _ = _ := by simp [nsmul_eq_mul]

end Codimension
