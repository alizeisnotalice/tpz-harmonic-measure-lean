module

public import Codimension.GreenIntegratedFlux
public import Codimension.CompactDivergence
import Codimension.LaplacianTranslateReflect
import Codimension.ParametricLaplacian
import Codimension.StoppedDynkin
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

@[expose] public section

/-! The exact equation for the smoothed Green density and the resulting flux bound. -/

open ContinuousLinearMap MeasureTheory Set Harmonic
open scoped ENNReal Convolution Laplacian Topology

namespace Codimension

/-- Convolving the Green density with a compact smooth kernel gives a smooth
function whose Laplacian is the exit-measure convolution minus the pole
kernel. This is the mollified Green equation in Lemma 2.3. -/
theorem laplacian_convolution_occupationGreenDensity {n : ℕ}
    (hn : 0 < n) {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (p : Ambient n) (η : Ambient n → ℝ)
    (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η)
    (hcη : HasCompactSupport η) (x : Ambient n) :
    (Δ (η ⋆[lsmul ℝ ℝ, volume] occupationGreenDensity D p)) x =
      (∫ y, η (x - y) ∂harmonicMeasure D p) - η (x - p) := by
  let κ := killedOccupation D p
  let K := closure D
  let H (z : Ambient n) := ∫ y, η (z - y) ∂κ
  let V := η ⋆[lsmul ℝ ℝ, volume] occupationGreenDensity D p
  let : IsFiniteMeasure κ := killedOccupation_isFiniteMeasure hn p hD hb
  have hK : IsCompact K := hb.isCompact_closure
  have hcarrier : κ Kᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr subset_closure) (killedOccupation_compl_domain p hD)
  have hrestriction : κ.restrict K = κ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcarrier)
  have hη₂ : ContDiff ℝ 2 η := hη.of_le (by simp)
  have hJ : ContDiff ℝ 2 (Function.uncurry (fun z y : Ambient n => η (z - y))) :=
    hη₂.comp (by fun_prop)
  have hH : ContDiff ℝ 2 H := by
    have h := hJ.parametric_integral (μ := κ) (s₀ := K) hK Subset.rfl (measure_ne_top κ K)
    change ContDiff ℝ 2 (fun z => ∫ y, η (z - y) ∂κ.restrict K) at h
    rwa [hrestriction] at h
  have hEq : V = (1 / 2 : ℝ) • H := by
    funext z
    have h := integral_killedOccupation_eq_twice_greenDensity hn p hD hb
      (fun y => η (z - y))
    change (η ⋆[lsmul ℝ ℝ, volume] occupationGreenDensity D p) z =
      (1 / 2 : ℝ) * (∫ y, η (z - y) ∂κ)
    rw [← convolution_flip, convolution_def]
    simp only [flip_apply, lsmul_apply, smul_eq_mul]
    rw [show (fun y : Ambient n => η (z - y) * occupationGreenDensity D p y) =
      (fun y : Ambient n => occupationGreenDensity D p y * η (z - y)) by funext y; ring]
    change (∫ y, occupationGreenDensity D p y * η (z - y)) = (1 / 2 : ℝ) * (∫ y, η (z - y) ∂κ)
    linarith
  have hLap : Δ H x = ∫ y, Δ (fun z : Ambient n => η (z - y)) x ∂κ :=
    laplacian_integral_eq_integral_laplacian κ hK hcarrier isOpen_univ
      (fun z y => η (z - y)) hJ.contDiffOn (mem_univ x)
  have htest : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Ambient n => η (x - y)) :=
    hη.comp (by fun_prop)
  have htestc : HasCompactSupport (fun y : Ambient n => η (x - y)) := by
    simpa [Function.comp_def, sub_eq_add_neg] using hcη.comp_homeomorph
      ((Homeomorph.neg (Ambient n)).trans (Homeomorph.addLeft x))
  have hdist := occupationGreenDensity_distribution hn p hD hb
    (fun y : Ambient n => η (x - y)) htest htestc
  have hocc := integral_killedOccupation_eq_twice_greenDensity hn p hD hb
    (fun y : Ambient n => Δ η (x - y))
  simp_rw [laplacian_const_sub η hη₂] at hdist
  simp_rw [laplacian_sub_const η] at hLap
  change Δ V x = _
  rw [hEq, InnerProductSpace.laplacian_smul _ hH.contDiffAt, smul_eq_mul, hLap]
  change (1 / 2 : ℝ) * (∫ y, Δ η (x - y) ∂κ) = _
  linarith

/-- Integrated flux for the Green height, Section 2.3, for every
nonnegative Borel weight. The proof uses the smooth equation and a
primitive of the height weight in place of a coarea estimate. -/
theorem green_integrated_flux_borel {n : ℕ} (hn : 3 ≤ n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {p : Ambient n} (hp : p ∈ D) (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    let G := greenNewton D p
    (∫⁻ x in D \ {p}, w (G x) * ENNReal.ofReal (‖fderiv ℝ G x‖ ^ 2)) ≤
      ∫⁻ t in Ioi 0, w t := by
  apply green_integrated_flux_borel_of_mollified_equation hn hD hb hp
  · exact integral_laplacian_eq_zero_of_hasCompactSupport
  · intro φ x
    exact laplacian_convolution_occupationGreenDensity (show 0 < n by omega) hD hb p
      (φ.normed volume) φ.contDiff_normed φ.hasCompactSupport_normed x
  · exact hw

end Codimension
