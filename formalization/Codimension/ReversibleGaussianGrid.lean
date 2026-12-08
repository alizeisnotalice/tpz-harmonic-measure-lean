module

public import Codimension.NewtonHeatSmooth
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Codimension

/-- One Gaussian step, integrating the next position only in the core. -/
noncomputable def coreGaussianStep {n : ℕ} (C : Set (Ambient n)) (t : ℝ)
    (f : Ambient n → ℝ≥0∞) (x : Ambient n) : ℝ≥0∞ :=
  ∫⁻ y in C, ENNReal.ofReal (gaussianHeatKernel n t (x-y)) * f y

theorem measurable_coreGaussianStep {n : ℕ} (C : Set (Ambient n)) (t : ℝ)
    {f : Ambient n → ℝ≥0∞} (hf : Measurable f) :
    Measurable (coreGaussianStep C t f) := by
  have h : Measurable (fun q : Ambient n × Ambient n =>
      ENNReal.ofReal (gaussianHeatKernel n t (q.1-q.2)) * f q.2) := by
    apply Measurable.mul _ (hf.comp measurable_snd)
    unfold gaussianHeatKernel
    fun_prop
  exact h.lintegral_prod_right'

set_option maxHeartbeats 400000 in
/-- The one-step killed Gaussian bilinear form is reversible. -/
theorem lintegral_coreGaussianStep_mul {n : ℕ} (C : Set (Ambient n)) (t : ℝ)
    {f g : Ambient n → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x in C, f x * coreGaussianStep C t g x) =
      ∫⁻ x in C, coreGaussianStep C t f x * g x := by
  let ν := (volume : Measure (Ambient n)).restrict C
  let k := fun (x y : Ambient n) => ENNReal.ofReal (gaussianHeatKernel n t (x-y))
  have hK : Measurable (Function.uncurry k) := by unfold k gaussianHeatKernel; fun_prop
  have hKsym (x y : Ambient n) : k x y = k y x := by
    unfold k gaussianHeatKernel
    rw [norm_sub_rev x y]
  have hkx (x : Ambient n) : Measurable (k x) := by
    unfold k gaussianHeatKernel
    fun_prop
  have hky (y : Ambient n) : Measurable (fun x => k x y) := by
    unfold k gaussianHeatKernel
    fun_prop
  have hFK : Measurable (Function.uncurry (fun x y => (f x * k x y) * g y)) :=
    ((hf.comp measurable_fst).mul hK).mul (hg.comp measurable_snd)
  change (∫⁻ x, f x * (∫⁻ y, k x y * g y ∂ν) ∂ν) =
    ∫⁻ x, (∫⁻ y, k x y * f y ∂ν) * g x ∂ν
  calc
    _ = ∫⁻ x, ∫⁻ y, (f x * k x y) * g y ∂ν ∂ν := by
      apply lintegral_congr
      intro x
      have hkg : Measurable (fun y => k x y * g y) := (hkx x).mul hg
      rw [← lintegral_const_mul (μ := ν) (f x) hkg]
      simp_rw [mul_assoc]
    _ = ∫⁻ y, ∫⁻ x, (f x * k x y) * g y ∂ν ∂ν :=
      lintegral_lintegral_swap hFK.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      have hfk : Measurable (fun x => f x * k x y) := hf.mul (hky y)
      rw [lintegral_mul_const (μ := ν) (g y) hfk]
      congr 1
      apply lintegral_congr
      intro x
      rw [hKsym x y, mul_comm]

theorem lintegral_coreGaussianStep_iterate_mul {n : ℕ} (C : Set (Ambient n)) (t : ℝ)
    (m : ℕ) {f g : Ambient n → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x in C, f x * (coreGaussianStep C t)^[m] g x) =
      ∫⁻ x in C, (coreGaussianStep C t)^[m] f x * g x := by
  have hm (i : ℕ) (j : Ambient n → ℝ≥0∞) (hj : Measurable j) :
      Measurable ((coreGaussianStep C t)^[i] j) := by
    induction i with
    | zero => exact hj
    | succ i hi =>
      rw [Function.iterate_succ_apply']
      exact measurable_coreGaussianStep C t hi
  induction m generalizing f g with
  | zero => rfl
  | succ i hi =>
    rw [Function.iterate_succ_apply' (coreGaussianStep C t) i g,
      lintegral_coreGaussianStep_mul C t hf (hm i g hg),
      hi (measurable_coreGaussianStep C t hf) hg,
      Function.iterate_succ_apply]

end Codimension
