module

public import Codimension.GaussianDerivative
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

@[expose] public section

/-! Time differentiation of Gaussian convolutions over finite sources. -/

open MeasureTheory Filter Set
open scoped Topology

namespace Codimension

/-- The pointwise time derivative appearing in the heat equation. -/
noncomputable def gaussianHeatKernelTimeDeriv {n : ℕ} (t : ℝ) (z : Ambient n) : ℝ :=
  gaussianHeatKernel n t z * (‖z‖ ^ 2 / (2 * t ^ 2) - (n : ℝ) / (2 * t))

theorem hasDerivAt_gaussianHeatKernel_time' {n : ℕ} {t : ℝ} (ht : 0 < t)
    (z : Ambient n) :
    HasDerivAt (fun s ↦ gaussianHeatKernel n s z) (gaussianHeatKernelTimeDeriv t z) t := by
  exact hasDerivAt_gaussianHeatKernel_time ht z

/-- The elementary estimate `u e^{-u} ≤ 1` for nonnegative `u`. -/
theorem gaussian_u_mul_exp_neg_le_one (u : ℝ) :
    u * Real.exp (-u) ≤ 1 := by
  have hpos : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have hmain : (u + 1) * Real.exp (-u) ≤ 1 := by
    calc
      (u + 1) * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) hpos
      _ = 1 := by rw [← Real.exp_add]; ring_nf; simp
  calc
    u * Real.exp (-u) ≤ (u + 1) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right (by linarith) hpos
    _ ≤ 1 := hmain

/-- On the half-line `t ≥ v/2`, the Gaussian normalizing prefactor is bounded
by its value at `v/2`. -/
theorem gaussian_prefactor_le_of_half_le {n : ℕ} {v t : ℝ} (hv : 0 < v)
    (ht : v / 2 ≤ t) :
    (2 * Real.pi * t) ^ (-((n : ℝ) / 2)) ≤ (Real.pi * v) ^ (-((n : ℝ) / 2)) := by
  have hbase : Real.pi * v ≤ 2 * Real.pi * t := by nlinarith [Real.pi_pos]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos Real.pi_pos hv) hbase
    (neg_nonpos.mpr (by positivity))

/-- A global time-neighbourhood majorant for the Gaussian time derivative.
Only `t ≥ v/2` is needed; it therefore applies on the requested interval
`[v/2, 2v]` in particular. -/
theorem abs_gaussianHeatKernelTimeDeriv_le {n : ℕ} {v t : ℝ} (hv : 0 < v)
    (ht : v / 2 ≤ t) (z : Ambient n) :
    |gaussianHeatKernelTimeDeriv t z| ≤
      (Real.pi * v) ^ (-((n : ℝ) / 2)) * ((n : ℝ) + 2) / v := by
  let P : ℝ := (2 * Real.pi * t) ^ (-((n : ℝ) / 2))
  let P₀ : ℝ := (Real.pi * v) ^ (-((n : ℝ) / 2))
  let u : ℝ := ‖z‖ ^ 2 / (2 * t)
  have htpos : 0 < t := by linarith
  have hP : 0 ≤ P := Real.rpow_nonneg (by positivity) _
  have hP₀ : 0 ≤ P₀ := Real.rpow_nonneg (by positivity) _
  have hP_le : P ≤ P₀ := gaussian_prefactor_le_of_half_le hv ht
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have he : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have he_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  have hue : u * Real.exp (-u) ≤ 1 := gaussian_u_mul_exp_neg_le_one u
  have hinv : 1 / t ≤ 2 / v := by
    calc
      1 / t = t⁻¹ := by rw [one_div]
      _ ≤ (v / 2)⁻¹ := (inv_le_inv₀ htpos (by positivity)).mpr ht
      _ = 2 / v := by field_simp [hv.ne']
  have hPt : P / t ≤ P₀ * (2 / v) := by
    calc
      P / t = P * (1 / t) := by ring
      _ ≤ P₀ * (2 / v) := mul_le_mul hP_le hinv (by positivity) hP₀
  have hinter : u * Real.exp (-u) + ((n : ℝ) / 2) * Real.exp (-u) ≤ 1 + (n : ℝ) / 2 := by
    apply add_le_add hue
    simpa using mul_le_mul_of_nonneg_left he_le (by positivity : 0 ≤ (n : ℝ) / 2)
  have hcore :
      P * Real.exp (-u) * (‖z‖ ^ 2 / (2 * t ^ 2) + (n : ℝ) / (2 * t)) ≤
        (P₀ * (2 / v)) * (1 + (n : ℝ) / 2) := by
    have heq :
        P * Real.exp (-u) * (‖z‖ ^ 2 / (2 * t ^ 2) + (n : ℝ) / (2 * t)) =
          (P / t) * (u * Real.exp (-u) + ((n : ℝ) / 2) * Real.exp (-u)) := by
      dsimp [u]
      field_simp [htpos.ne']
    rw [heq]
    exact mul_le_mul hPt hinter (by positivity) (by positivity)
  unfold gaussianHeatKernelTimeDeriv gaussianHeatKernel
  have harg : -(‖z‖ ^ 2 / 2) / t = -u := by
    dsimp [u]
    field_simp [htpos.ne']
  rw [harg]
  change |P * Real.exp (-u) *
    (‖z‖ ^ 2 / (2 * t ^ 2) - (n : ℝ) / (2 * t))| ≤ P₀ * ((n : ℝ) + 2) / v
  calc
    |P * Real.exp (-u) * (‖z‖ ^ 2 / (2 * t ^ 2) - (n : ℝ) / (2 * t))| ≤
        P * Real.exp (-u) * (‖z‖ ^ 2 / (2 * t ^ 2) + (n : ℝ) / (2 * t)) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hP he)]
      apply mul_le_mul_of_nonneg_left
      · calc
          |‖z‖ ^ 2 / (2 * t ^ 2) - (n : ℝ) / (2 * t)| ≤
              |‖z‖ ^ 2 / (2 * t ^ 2)| + |(n : ℝ) / (2 * t)| := abs_sub _ _
          _ = ‖z‖ ^ 2 / (2 * t ^ 2) + (n : ℝ) / (2 * t) := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      · exact mul_nonneg hP he
    _ ≤ (P₀ * (2 / v)) * (1 + (n : ℝ) / 2) := hcore
    _ = P₀ * ((n : ℝ) + 2) / v := by ring

theorem continuous_gaussianHeatKernelTimeDeriv_translate_right {n : ℕ} (t : ℝ)
    (x : Ambient n) :
    Continuous (fun y ↦ gaussianHeatKernelTimeDeriv t (x - y)) := by
  unfold gaussianHeatKernelTimeDeriv
  apply Continuous.mul
  · exact (continuous_gaussianHeatKernel n t).comp (continuous_const.sub continuous_id)
  · fun_prop

/-- Time differentiation under a finite Gaussian convolution.  The proof
uses a single integrable constant majorant on the neighborhood `t > v/2`.
-/
theorem hasDerivAt_gaussianConvolution_time_of_finite {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] {v : ℝ} (hv : 0 < v)
    (x : Ambient n) :
    Integrable (fun y ↦ gaussianHeatKernelTimeDeriv v (x - y)) μ ∧
      HasDerivAt (fun t ↦ gaussianConvolution μ t x)
        (∫ y, gaussianHeatKernelTimeDeriv v (x - y) ∂μ) v := by
  let B : ℝ := (Real.pi * v) ^ (-((n : ℝ) / 2)) * ((n : ℝ) + 2) / v
  have hs : Ioi (v / 2) ∈ 𝓝 v := Ioi_mem_nhds (by linarith)
  have hmeas (t : ℝ) :
      AEStronglyMeasurable (fun y ↦ gaussianHeatKernel n t (x - y)) μ := by
    have hcont : Continuous (fun y : Ambient n ↦ gaussianHeatKernel n t (x - y)) := by
      rw [show (fun y : Ambient n ↦ gaussianHeatKernel n t (x - y)) =
        gaussianHeatKernel n t ∘ ((fun _ : Ambient n ↦ x) - id) by rfl]
      exact (continuous_gaussianHeatKernel n t).comp (continuous_const.sub continuous_id)
    exact hcont.aestronglyMeasurable
  have hbound : ∀ᵐ y ∂μ, ∀ t ∈ Ioi (v / 2),
      ‖gaussianHeatKernelTimeDeriv t (x - y)‖ ≤ (fun _ : Ambient n ↦ B) y :=
    ae_of_all μ fun y t ht => by
      rw [Real.norm_eq_abs]
      exact abs_gaussianHeatKernelTimeDeriv_le hv ht.le (x - y)
  have hbound_int : Integrable (fun _ : Ambient n ↦ B) μ := integrable_const B
  unfold gaussianConvolution
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioi (v / 2)) hs
    (Eventually.of_forall hmeas) (gaussianHeatKernel_translate_integrable μ hv x)
    (continuous_gaussianHeatKernelTimeDeriv_translate_right v x).aestronglyMeasurable hbound
    hbound_int (ae_of_all μ fun y t ht =>
      hasDerivAt_gaussianHeatKernel_time' (by
        have ht' : v / 2 < t := ht
        linarith) (x - y))

end Codimension
