module

public import Codimension.NewtonPotentialHarmonic
public import Codimension.LocalBumpApproximation
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section

/-! The compact smooth approximants to the Green density. -/

open ContinuousLinearMap MeasureTheory Set Filter Harmonic
open scoped ENNReal Convolution Topology

namespace Codimension

private theorem integrable_occupationGreenDensity {n : ℕ} (hn : 0 < n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D) (p : Ambient n) :
    Integrable (occupationGreenDensity D p) := by
  let := killedOccupation_isFiniteMeasure hn p hD hb
  let ν : Measure (Ambient n) := volume
  have h := Measure.integrable_toReal_rnDeriv (μ := killedOccupation D p) (ν := ν)
  have hEq : (fun x => ((killedOccupation D p).rnDeriv ν x).toReal / 2) =
      occupationGreenDensity D p := funext fun _ => rfl
  have hi := h.div_const (2 : ℝ)
  rwa [hEq] at hi

private theorem indicator_greenDensity_ae_eq {n : ℕ} (hn : 0 < n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D) (p : Ambient n) :
    D.indicator (occupationGreenDensity D p) =ᵐ[(volume : Measure (Ambient n))]
      occupationGreenDensity D p := by
  have h := ae_imp_of_ae_restrict (occupationGreenDensity_eq_zero_ae_off hn p hD hb)
  filter_upwards [h] with x hx
  by_cases hmem : x ∈ D
  · rw [indicator_of_mem hmem]
  · rw [indicator_of_notMem hmem]
    exact (hx hmem).symm

/-- The normalized smooth bumps have outer radius (1/(j+1)). -/
noncomputable def shrinkingGreenBump (n j : ℕ) : ContDiffBump (0 : Ambient n) :=
  let r := ((j : ℝ) + 1)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  ⟨r / 2, r, half_pos hr, half_lt_self hr⟩

theorem tendsto_shrinkingGreenBump_radius (n : ℕ) :
    Tendsto (fun j => (shrinkingGreenBump n j).rOut) atTop (𝓝 0) := by
  have hnat : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp hnat

/-- The normalized bump convolution of the Green density is smooth and
compactly supported. -/
theorem green_bump_convolution_smooth_compact {n : ℕ} (hn : 0 < n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D) (p : Ambient n)
    (φ : ContDiffBump (0 : Ambient n)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (φ.normed volume ⋆[lsmul ℝ ℝ, volume] occupationGreenDensity D p) ∧
    HasCompactSupport (φ.normed volume ⋆[lsmul ℝ ℝ, volume] occupationGreenDensity D p) := by
  have hφ := φ.hasCompactSupport_normed (μ := (volume : Measure (Ambient n)))
  have hDi := integrable_occupationGreenDensity hn hD hb p
  have hcomp : HasCompactSupport (D.indicator (occupationGreenDensity D p)) := by
    apply HasCompactSupport.intro hb.isCompact_closure
    intro x hx
    exact indicator_of_notMem (fun h => hx (subset_closure h)) _
  refine ⟨hφ.contDiff_convolution_left (lsmul ℝ ℝ) φ.contDiff_normed hDi.locallyIntegrable, ?_⟩
  have he := convolution_congr (L := lsmul ℝ ℝ)
    (EventuallyEq.rfl (f := φ.normed (volume : Measure (Ambient n)))) (indicator_greenDensity_ae_eq hn hD hb p)
  rw [← he]
  exact hφ.convolution (lsmul ℝ ℝ) hcomp

theorem green_bump_convolution_nonneg {n : ℕ} (φ : ContDiffBump (0 : Ambient n))
    (D : Set (Ambient n)) (p x : Ambient n) :
    0 ≤ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] occupationGreenDensity D p) x := by
  rw [convolution_def]
  apply integral_nonneg
  intro y
  change 0 ≤ φ.normed volume y * occupationGreenDensity D p (x - y)
  apply mul_nonneg (φ.nonneg_normed y)
  unfold occupationGreenDensity
  positivity

/-- The mollifications converge to the smooth representative, together with
their first derivatives, at every point off frontier and pole. -/
theorem tendsto_green_bump_convolution_and_fderiv {n : ℕ} (hn : 3 ≤ n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D) {p : Ambient n}
    (hp : p ∈ D) {x : Ambient n} (hx : x ∈ (frontier D ∪ {p})ᶜ) :
    let V (j : ℕ) := (shrinkingGreenBump n j).normed volume ⋆[lsmul ℝ ℝ, volume]
      occupationGreenDensity D p
    Tendsto (fun j => V j x) atTop (𝓝 (greenNewton D p x)) ∧
      Tendsto (fun j => fderiv ℝ (V j) x) atTop (𝓝 (fderiv ℝ (greenNewton D p) x)) := by
  have hOp : IsOpen (frontier D ∪ {p})ᶜ :=
    (isClosed_frontier.union isClosed_singleton).isOpen_compl
  have hG := contDiffOn_infty_greenNewton_off_frontier (show 0 < n by omega) hD hb hp
  have h := tendsto_normedBump_convolution_and_fderiv (shrinkingGreenBump n)
    (tendsto_shrinkingGreenBump_radius n) hOp hG hx
  have heq (j : ℕ) :
      (shrinkingGreenBump n j).normed volume ⋆[lsmul ℝ ℝ, volume] occupationGreenDensity D p =
      (shrinkingGreenBump n j).normed volume ⋆[lsmul ℝ ℝ, volume] greenNewton D p :=
    convolution_congr (L := lsmul ℝ ℝ) EventuallyEq.rfl
      (occupationGreenDensity_eq_newton_ae hn p hD hb)
  dsimp only
  simp_rw [heq]
  exact h

end Codimension
