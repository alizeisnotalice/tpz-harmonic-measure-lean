module

public import Codimension.GaussianMoment
public import Codimension.GlobalTaylor
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic

@[expose] public section

/-! A Gaussian Taylor estimate for the discrete Brownian generator. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Laplacian

namespace Codimension

theorem stdGaussian_integrable_norm_cube (n : ℕ) :
    Integrable (fun z : Ambient n => ‖z‖ ^ 3) (stdGaussian (Ambient n)) := by
  have h : MemLp (id : Ambient n → Ambient n) 3 (stdGaussian (Ambient n)) :=
    IsGaussian.memLp_id _ _ (by simp)
  simpa only [id_eq] using h.integrable_norm_pow' (p := 3)

theorem stdGaussian_integrable_quadratic {n : ℕ}
    (Q : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Ambient n) ℝ) :
    Integrable (fun z : Ambient n => Q ![z, z]) (stdGaussian (Ambient n)) := by
  have h2 : MemLp (id : Ambient n → Ambient n) 2 (stdGaussian (Ambient n)) :=
    IsGaussian.memLp_two_id
  refine (h2.integrable_norm_pow').const_mul ‖Q‖ |>.mono' (by fun_prop) ?_
  refine ae_of_all _ fun z => ?_
  simpa [Fin.prod_univ_two, pow_two] using Q.le_opNorm ![z, z]

/-- A cubic Taylor remainder bounds the error between the averaged increment
and its exact quadratic Gaussian contribution. -/
theorem abs_gaussianIncrement_sub_trace_le {n : ℕ}
    (f : Ambient n → ℝ) (hf : Measurable f) (x : Ambient n)
    (g : Ambient n →L[ℝ] ℝ)
    (Q : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Ambient n) ℝ)
    {a C : ℝ}
    (hTaylor : ∀ z : Ambient n, |f (x + a • z) - f x - a * g z -
      a ^ 2 / 2 * Q ![z, z]| ≤ C * a ^ 3 * ‖z‖ ^ 3) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    |(∫ z : Ambient n, f (x + a • z) ∂stdGaussian (Ambient n)) - f x -
      a ^ 2 / 2 * ∑ i, Q ![b i, b i]| ≤
      C * a ^ 3 * (∫ z : Ambient n, ‖z‖ ^ 3 ∂stdGaussian (Ambient n)) := by
  let μ := stdGaussian (Ambient n)
  let F : Ambient n → ℝ := fun z => f (x + a • z)
  let R : Ambient n → ℝ := fun z => F z - f x - a * g z - a ^ 2 / 2 * Q ![z, z]
  have hg : Integrable g μ :=
    g.integrable_comp (IsGaussian.integrable_id (μ := μ))
  have hQ := stdGaussian_integrable_quadratic Q
  have hR : Integrable R μ := by
    refine ((stdGaussian_integrable_norm_cube n).const_mul (C * a ^ 3)).mono' ?_ ?_
    · have hF : Measurable F := hf.comp (by fun_prop)
      exact (hF.sub measurable_const |>.sub (by fun_prop) |>.sub (by fun_prop)).aestronglyMeasurable
    · exact ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hTaylor z
  have hF : Integrable F μ := by
    have h := ((hR.add (hQ.const_mul (a ^ 2 / 2))).add (hg.const_mul a)).add (integrable_const (f x))
    refine h.congr (ae_of_all _ fun z => ?_)
    dsimp [R]
    ring
  have hmean : ∫ z : Ambient n, g z ∂μ = 0 := by
    rw [IsGaussian.integral_dual (μ := μ) g]
    change g (∫ z : Ambient n, z ∂stdGaussian (Ambient n)) = 0
    rw [integral_id_stdGaussian, map_zero]
  have hsum : ∫ z, R z ∂μ = (∫ z, F z ∂μ) - f x -
      a ^ 2 / 2 * ∑ i : Fin n, Q ![EuclideanSpace.basisFun (Fin n) ℝ i,
        EuclideanSpace.basisFun (Fin n) ℝ i] := by
    have h1 : Integrable (fun z => F z - f x) μ := hF.sub (integrable_const _)
    have h2 : Integrable (fun z => F z - f x - a * g z) μ := h1.sub (hg.const_mul _)
    have h3 : Integrable (fun z => a ^ 2 / 2 * Q ![z, z]) μ := hQ.const_mul _
    have h4 : Integrable (fun z => a * g z) μ := hg.const_mul _
    unfold R
    rw [integral_sub h2 h3, integral_sub h1 h4, integral_sub hF (integrable_const (f x)),
      integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul, hmean, mul_zero, sub_zero,
      standardGaussian_quadratic_moment]
  change |(∫ z, F z ∂μ) - f x - _| ≤ _
  rw [← hsum, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans
    (integral_mono hR.abs ((stdGaussian_integrable_norm_cube n).const_mul _)
      (fun z => hTaylor z))

/-- The mean of a Gaussian step of variance `h` is the Brownian generator step,
up to a uniform error controlled by the third derivatives of the test. -/
theorem abs_gaussianStep_sub_laplacian_le {n : ℕ} (f : Ambient n → ℝ)
    (hf : ContDiff ℝ 3 f) {M : ℝ} (hM : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M)
    {h : ℝ} (hh : 0 ≤ h) (x : Ambient n) :
    |(∫ z : Ambient n, f (x + Real.sqrt h • z) ∂stdGaussian (Ambient n)) - f x -
      (h / 2) * (Δ f) x| ≤
      (M / 2) * (Real.sqrt h) ^ 3 *
        (∫ z : Ambient n, ‖z‖ ^ 3 ∂stdGaussian (Ambient n)) := by
  let a := Real.sqrt h
  let Q := iteratedFDeriv ℝ 2 f x
  have hTaylor (z : Ambient n) :
      |f (x + a • z) - f x - a * fderiv ℝ f x z - a ^ 2 / 2 * Q ![z, z]| ≤
        (M / 2) * a ^ 3 * ‖z‖ ^ 3 := by
    have h := global_cubic_taylor_bound hf hM x (a • z)
    have htuple : (fun i : Fin 2 => a • (![z, z] : Fin 2 → Ambient n) i) = ![a • z, a • z] := by
      ext i
      fin_cases i <;> rfl
    change |f (x + a • z) - f x - fderiv ℝ f x (a • z) - Q ![a • z, a • z] / 2| ≤ _ at h
    rw [map_smul, smul_eq_mul, ← htuple, Q.map_smul_univ, Fin.prod_univ_two, smul_eq_mul,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h
    convert h using 1 <;> dsimp [a] <;> ring
  have hb := abs_gaussianIncrement_sub_trace_le f hf.continuous.measurable x (fderiv ℝ f x) Q hTaylor
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  have ha : a ^ 2 = h := Real.sq_sqrt hh
  simpa only [ha, Q] using hb

end Codimension
