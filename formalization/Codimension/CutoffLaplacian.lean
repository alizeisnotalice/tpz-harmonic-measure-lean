module

public import Codimension.LaplacianProduct
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

@[expose] public section

/-! A reusable cutoff-to-global integration layer for Laplacians. -/

open MeasureTheory Filter
open scoped Laplacian Topology

namespace Codimension

/-- The standard exhaustion cutoff associated to a fixed bump at the origin.
The scale is `R = k + 1`, so its argument is `R⁻¹ x`. -/
noncomputable def scaledCutoff {n : ℕ} (φ : ContDiffBump (0 : Ambient n))
    (k : ℕ) : Ambient n → ℝ := fun x => φ (((k + 1 : ℕ) : ℝ)⁻¹ • x)

theorem scaledCutoff_contDiff {n : ℕ} (φ : ContDiffBump (0 : Ambient n))
    (k : ℕ) : ContDiff ℝ 2 (scaledCutoff φ k) := by
  unfold scaledCutoff
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x : Ambient n =>
      φ (((k + 1 : ℕ) : ℝ)⁻¹ • x)) :=
    (φ.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const_smul (((k + 1 : ℕ) : ℝ)⁻¹))
  exact hs.of_le (by norm_num)

theorem scaledCutoff_hasCompactSupport {n : ℕ} (φ : ContDiffBump (0 : Ambient n))
    (k : ℕ) : HasCompactSupport (scaledCutoff φ k) := by
  unfold scaledCutoff
  apply φ.hasCompactSupport.comp_smul
  exact inv_ne_zero (by positivity)

theorem scaledCutoff_mul_hasCompactSupport {n : ℕ} (φ : ContDiffBump (0 : Ambient n))
    (k : ℕ) (H : Ambient n → ℝ) :
    HasCompactSupport (fun x => scaledCutoff φ k x * H x) :=
  (scaledCutoff_hasCompactSupport φ k).mul_right

/-- Exact scaling of every iterated derivative of the standard cutoff. -/
theorem iteratedFDeriv_scaledCutoff {n i : ℕ} (φ : ContDiffBump (0 : Ambient n))
    (k : ℕ) :
    iteratedFDeriv ℝ i (scaledCutoff φ k) = fun x =>
      (((k + 1 : ℕ) : ℝ)⁻¹) ^ i •
        iteratedFDeriv ℝ i φ ((((k + 1 : ℕ) : ℝ)⁻¹) • x) := by
  unfold scaledCutoff
  exact iteratedFDeriv_comp_const_smul (((k + 1 : ℕ) : ℝ)⁻¹)
    ((φ.contDiff (n := (⊤ : ℕ∞))).of_le (by simp))

/-- Uniform derivative bounds for the scaled cutoff.  Orders one and two
give the `R⁻¹` and `R⁻²` estimates used by the cutoff errors. -/
theorem exists_bound_iteratedFDeriv_scaledCutoff {n m : ℕ}
    (φ : ContDiffBump (0 : Ambient n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ m, ∀ k x,
      ‖iteratedFDeriv ℝ i (scaledCutoff φ k) x‖ ≤
        abs (((k + 1 : ℕ) : ℝ)⁻¹) ^ i * C := by
  obtain ⟨C, hC, hbound⟩ := φ.hasCompactSupport.exists_bound_iteratedFDeriv
    (φ.contDiff (n := (⊤ : ℕ∞))) m
  refine ⟨C, hC, ?_⟩
  intro i hi k x
  rw [iteratedFDeriv_scaledCutoff]
  rw [norm_smul, Real.norm_eq_abs, abs_pow]
  simpa only [norm_smul, Real.norm_eq_abs] using
    mul_le_mul_of_nonneg_left (hbound i hi ((((k + 1 : ℕ) : ℝ)⁻¹) • x))
      (by positivity : 0 ≤ abs (((k + 1 : ℕ) : ℝ)⁻¹) ^ i)

/--
Cutoff reduction for the integrated Laplacian.

For each cutoff `χ k`, the compact-support theorem supplies `hzero`.  The
three convergence hypotheses are exactly the main term and the two error
terms arising from the Laplacian product rule.  In applications they are
normally discharged by dominated convergence together with the scale bounds
`‖D χ_R‖ = O(R⁻¹)` and `|Δχ_R| = O(R⁻²)`.
-/
theorem integral_laplacian_eq_zero_of_cutoff
    {n : ℕ} (H : Ambient n → ℝ) (hH : ContDiff ℝ 2 H)
    (χ : ℕ → Ambient n → ℝ) (hχ : ∀ k, ContDiff ℝ 2 (χ k))
    (hzero : ∀ k, (∫ x, Δ (fun z => χ k z * H z) x) = 0)
    (hmain_int : ∀ k, Integrable (fun x => χ k x * Δ H x))
    (hcut_int : ∀ k, Integrable (fun x => H x * Δ (χ k) x))
    (hcross_int : ∀ k, Integrable (fun x => 2 * ∑ i,
      (fderiv ℝ (χ k) x) (EuclideanSpace.basisFun (Fin n) ℝ i) *
        (fderiv ℝ H x) (EuclideanSpace.basisFun (Fin n) ℝ i)))
    (hmain : Tendsto (fun k => ∫ x, χ k x * Δ H x) atTop (𝓝 (∫ x, Δ H x)))
    (hcut : Tendsto (fun k => ∫ x, H x * Δ (χ k) x) atTop (𝓝 0))
    (hcross : Tendsto (fun k => ∫ x, 2 * ∑ i,
      (fderiv ℝ (χ k) x) (EuclideanSpace.basisFun (Fin n) ℝ i) *
        (fderiv ℝ H x) (EuclideanSpace.basisFun (Fin n) ℝ i)) atTop (𝓝 0)) :
    (∫ x, Δ H x) = 0 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hsum (k : ℕ) :
      (∫ x, Δ (fun z => χ k z * H z) x) =
        (∫ x, χ k x * Δ H x) +
          (∫ x, H x * Δ (χ k) x) +
            (∫ x, 2 * ∑ i, (fderiv ℝ (χ k) x) (b i) * (fderiv ℝ H x) (b i)) := by
    calc
      (∫ x, Δ (fun z => χ k z * H z) x) =
          ∫ x, χ k x * Δ H x + H x * Δ (χ k) x +
            2 * ∑ i, (fderiv ℝ (χ k) x) (b i) * (fderiv ℝ H x) (b i) := by
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by simpa [b] using laplacian_mul_l2 (χ k) H (hχ k) hH)
      _ = _ := by
        have hcross_int' : Integrable (fun x => 2 * ∑ i,
            (fderiv ℝ (χ k) x) (b i) * (fderiv ℝ H x) (b i)) := by
          simpa [b] using hcross_int k
        change (∫ x, (χ k x * Δ H x + H x * Δ (χ k) x) +
          (2 * ∑ i, (fderiv ℝ (χ k) x) (b i) * (fderiv ℝ H x) (b i))) = _
        exact (integral_add ((hmain_int k).add (hcut_int k)) hcross_int').trans
          (congrArg (fun q : ℝ => q + ∫ x, 2 * ∑ i,
            (fderiv ℝ (χ k) x) (b i) * (fderiv ℝ H x) (b i))
            (integral_add (hmain_int k) (hcut_int k)))
  have hzero_sum : (fun k : ℕ =>
      (∫ x, χ k x * Δ H x) + (∫ x, H x * Δ (χ k) x) +
        (∫ x, 2 * ∑ i, (fderiv ℝ (χ k) x) (b i) * (fderiv ℝ H x) (b i))) =
      fun _ => 0 := by
    funext k
    rw [← hsum k, hzero k]
  have htend : Tendsto (fun k : ℕ =>
      (∫ x, χ k x * Δ H x) + (∫ x, H x * Δ (χ k) x) +
        (∫ x, 2 * ∑ i, (fderiv ℝ (χ k) x) (b i) * (fderiv ℝ H x) (b i)))
      atTop (𝓝 ((∫ x, Δ H x) + 0 + 0)) := by
    exact (hmain.add hcut).add (by simpa [b] using hcross)
  have htozero : Tendsto (fun k : ℕ =>
      (∫ x, χ k x * Δ H x) + (∫ x, H x * Δ (χ k) x) +
        (∫ x, 2 * ∑ i, (fderiv ℝ (χ k) x) (b i) * (fderiv ℝ H x) (b i)))
      atTop (𝓝 0) := by
    rw [hzero_sum]
    exact tendsto_const_nhds
  simpa using tendsto_nhds_unique htend htozero

/-- A dominated-convergence interface for the cutoff reduction.  It separates
the analytic scaling estimates from the exact product-rule and compact-flux
calculus: a bounded cutoff controls the main term by `|ΔH|`, while the two
vanishing cutoff errors are controlled by `|H|` and `‖DH‖`. -/
theorem integral_laplacian_eq_zero_of_cutoff_dominated
    {n : ℕ} (H : Ambient n → ℝ) (hH : ContDiff ℝ 2 H)
    (χ : ℕ → Ambient n → ℝ) (hχ : ∀ k, ContDiff ℝ 2 (χ k))
    (hzero : ∀ k, (∫ x, Δ (fun z => χ k z * H z) x) = 0)
    (hDelta : Integrable (fun x => Δ H x))
    (hval : Integrable H) (hgrad : Integrable (fun x => ‖fderiv ℝ H x‖))
    (hmain_meas : ∀ k, AEStronglyMeasurable (fun x => χ k x * Δ H x))
    (hcut_meas : ∀ k, AEStronglyMeasurable (fun x => H x * Δ (χ k) x))
    (hcross_meas : ∀ k, AEStronglyMeasurable (fun x => 2 * ∑ i,
      (fderiv ℝ (χ k) x) (EuclideanSpace.basisFun (Fin n) ℝ i) *
        (fderiv ℝ H x) (EuclideanSpace.basisFun (Fin n) ℝ i)))
    (hmain_bound : ∀ k x, ‖χ k x * Δ H x‖ ≤ ‖Δ H x‖)
    (hcut_bound : ∀ k x, ‖H x * Δ (χ k) x‖ ≤ ‖H x‖)
    (hcross_bound : ∀ k x, ‖2 * ∑ i,
      (fderiv ℝ (χ k) x) (EuclideanSpace.basisFun (Fin n) ℝ i) *
        (fderiv ℝ H x) (EuclideanSpace.basisFun (Fin n) ℝ i)‖ ≤ ‖fderiv ℝ H x‖)
    (hmain_lim : ∀ᵐ x, Tendsto (fun k => χ k x * Δ H x) atTop (𝓝 (Δ H x)))
    (hcut_lim : ∀ᵐ x, Tendsto (fun k => H x * Δ (χ k) x) atTop (𝓝 0))
    (hcross_lim : ∀ᵐ x, Tendsto (fun k => 2 * ∑ i,
      (fderiv ℝ (χ k) x) (EuclideanSpace.basisFun (Fin n) ℝ i) *
        (fderiv ℝ H x) (EuclideanSpace.basisFun (Fin n) ℝ i)) atTop (𝓝 0)) :
    (∫ x, Δ H x) = 0 := by
  have hmain_int (k : ℕ) : Integrable (fun x => χ k x * Δ H x) :=
    hDelta.norm.mono' (hmain_meas k) (ae_of_all _ (hmain_bound k))
  have hcut_int (k : ℕ) : Integrable (fun x => H x * Δ (χ k) x) :=
    hval.norm.mono' (hcut_meas k) (ae_of_all _ (hcut_bound k))
  have hcross_int (k : ℕ) : Integrable (fun x => 2 * ∑ i,
      (fderiv ℝ (χ k) x) (EuclideanSpace.basisFun (Fin n) ℝ i) *
        (fderiv ℝ H x) (EuclideanSpace.basisFun (Fin n) ℝ i)) :=
    hgrad.mono' (hcross_meas k) (ae_of_all _ (hcross_bound k))
  apply integral_laplacian_eq_zero_of_cutoff H hH χ hχ hzero hmain_int hcut_int hcross_int
  · exact tendsto_integral_of_dominated_convergence (fun x => ‖Δ H x‖)
      hmain_meas hDelta.norm (fun k => ae_of_all _ (hmain_bound k)) hmain_lim
  · simpa using tendsto_integral_of_dominated_convergence (fun x => ‖H x‖)
      hcut_meas hval.norm (fun k => ae_of_all _ (hcut_bound k)) hcut_lim
  · simpa using tendsto_integral_of_dominated_convergence (fun x => ‖fderiv ℝ H x‖)
      hcross_meas hgrad (fun k => ae_of_all _ (hcross_bound k)) hcross_lim

end Codimension
