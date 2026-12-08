module

public import Codimension.LaplacianScalarChain
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public section

/-! Integration of the Green flux against a continuous height weight. -/

open MeasureTheory Set Filter
open scoped Laplacian

namespace Codimension

/-- A nonnegative compactly supported (C^2) height with
`Δ V = source - pole` has integrated energy bounded by the integral
of the height weight when the pole has mass one. The sole integration
by parts input is the zero integral of the Laplacian of a compact test. -/
theorem integrated_flux_smooth_of_integral_laplacian {n : ℕ}
    (V source pole : Ambient n → ℝ)
    (hV : ContDiff ℝ 2 V) (hVc : HasCompactSupport V) (hV₀ : ∀ x, 0 ≤ V x)
    (hs : Integrable source) (hp : Integrable pole)
    (hs₀ : ∀ x, 0 ≤ source x) (hp₀ : ∀ x, 0 ≤ pole x)
    (hp₁ : ∫ x, pole x = 1) (hΔ : ∀ x, Δ V x = source x - pole x)
    (hzero : ∀ H : Ambient n → ℝ, ContDiff ℝ 2 H → HasCompactSupport H →
      (∫ x, (Δ H) x) = 0)
    (w : ℝ → ℝ) (hw : Continuous w) (hw₀ : ∀ t, 0 ≤ w t)
    (hwi : IntegrableOn w (Ioi 0)) :
    (∫ x, w (V x) * ‖fderiv ℝ V x‖ ^ 2) ≤ ∫ t in Ioi 0, w t := by
  let q (u : ℝ) := ∫ t in 0..u, w t
  let F (u : ℝ) := ∫ t in 0..u, q t
  let M := ∫ t in Ioi (0 : ℝ), w t
  have hq (u : ℝ) : HasDerivAt q (w u) u := (hw.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hqc : Continuous q := continuous_iff_continuousAt.mpr fun u => (hq u).continuousAt
  have hF (u : ℝ) : HasDerivAt F (q u) u := (hqc.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hq' : deriv q = w := funext fun u => (hq u).deriv
  have hF' : deriv F = q := funext fun u => (hF u).deriv
  have hF₂ : ContDiff ℝ 2 F := by
    apply (contDiff_succ_iff_deriv (n := 1)).mpr
    refine ⟨fun u => (hF u).differentiableAt, by simp, ?_⟩
    rw [hF', contDiff_one_iff_deriv, hq']
    exact ⟨fun u => (hq u).differentiableAt, hw⟩
  have hFc : HasCompactSupport (F ∘ V) := hVc.comp_left (by simp [F])
  have henergy := hzero (F ∘ V) (hF₂.comp hV) hFc
  have hq₀ (u : ℝ) (hu : 0 ≤ u) : 0 ≤ q u :=
    intervalIntegral.integral_nonneg hu (fun t _ => hw₀ t)
  have hqM (u : ℝ) (hu : 0 ≤ u) : q u ≤ M := by
    change (∫ t in 0..u, w t) ≤ M
    rw [intervalIntegral.integral_of_le hu]
    exact setIntegral_mono_set hwi (ae_of_all _ hw₀) (Eventually.of_forall fun _ hx => hx.1)
  have hsplit (x : Ambient n) :
      Δ (F ∘ V) x =
        (w (V x) * ‖fderiv ℝ V x‖ ^ 2 + q (V x) * source x) - q (V x) * pole x := by
    rw [laplacian_scalar_comp F V hF₂ hV, hF', hq', hΔ]
    ring
  have hqcV : Continuous (fun x => q (V x)) := hqc.comp hV.continuous
  have hmul (sp : Ambient n → ℝ) (hsp : Integrable sp) (hsp₀ : ∀ x, 0 ≤ sp x) :
      Integrable (fun x => q (V x) * sp x) := by
    refine (hsp.const_mul M).mono' (hqcV.measurable.aemeasurable.mul hsp.aemeasurable
      |>.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hq₀ _ (hV₀ x)) (hsp₀ x))]
    exact mul_le_mul_of_nonneg_right (hqM _ (hV₀ x)) (hsp₀ x)
  have hE : Integrable (fun x => w (V x) * ‖fderiv ℝ V x‖ ^ 2) := by
    have hD : Continuous (fderiv ℝ V) := hV.continuous_fderiv (by norm_num)
    refine ((hw.comp hV.continuous).mul (hD.norm.pow 2)).integrable_of_hasCompactSupport ?_
    have hcD : HasCompactSupport (fun x => ‖fderiv ℝ V x‖ ^ 2) :=
      (hVc.fderiv (𝕜 := ℝ)).comp_left (g := fun z : Ambient n →L[ℝ] ℝ => ‖z‖ ^ 2) (by simp)
    exact hcD.mul_left
  simp_rw [hsplit] at henergy
  let E := fun x => w (V x) * ‖fderiv ℝ V x‖ ^ 2
  let S := fun x => q (V x) * source x
  let P := fun x => q (V x) * pole x
  change (∫ x, ((E + S) - P) x) = 0 at henergy
  have hEi : Integrable E := hE
  have hSi : Integrable S := hmul source hs hs₀
  have hPi : Integrable P := hmul pole hp hp₀
  rw [show (∫ x, (E + S - P) x) = ∫ x, (E + S) x - P x from rfl,
    integral_sub (hEi.add hSi) hPi,
    show (∫ x, (E + S) x) = ∫ x, E x + S x from rfl, integral_add hEi hSi] at henergy
  dsimp only [E, S, P] at henergy
  have hsource : 0 ≤ ∫ x, q (V x) * source x :=
    integral_nonneg fun x => mul_nonneg (hq₀ _ (hV₀ x)) (hs₀ x)
  have hpole : (∫ x, q (V x) * pole x) ≤ M := by
    calc
      _ ≤ ∫ x, M * pole x := integral_mono (hmul pole hp hp₀) (hp.const_mul M)
        (fun x => mul_le_mul_of_nonneg_right (hqM _ (hV₀ x)) (hp₀ x))
      _ = M := by rw [integral_const_mul, hp₁, mul_one]
  change _ ≤ M
  linarith

end Codimension
