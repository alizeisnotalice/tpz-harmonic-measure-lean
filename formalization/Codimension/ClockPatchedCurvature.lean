module

public import Codimension.ClockPositivePartIBP
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory Filter Function ContinuousLinearMap InnerProductSpace
open scoped Laplacian Gradient Topology

namespace Codimension

/-- Smooth positive height, equal to the original height above the
lower cutoff. -/
noncomputable def clockHeightFloor (t s : ℝ) : ℝ :=
  s + clockSmoothPos (t/2) (t-s)

theorem clockHeightFloor_pos {t : ℝ} (ht : 0 < t) (s : ℝ) :
    0 < clockHeightFloor t s := by
  have hb := clockSmoothPos_close (s := t-s) (by positivity : 0 < t/2)
  have hm : t-s ≤ max 0 (t-s) := le_max_right _ _
  unfold clockHeightFloor
  linarith

theorem clockHeightFloor_eq {t s : ℝ} (ht : 0 < t) (hs : t ≤ s) :
    clockHeightFloor t s = s := by
  simp [clockHeightFloor,clockSmoothPos_eq_zero_of_nonpos (by positivity : 0 < t/2) (sub_nonpos.mpr hs)]

theorem contDiff_clockHeightFloor (t : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (clockHeightFloor t) :=
  contDiff_id.add ((contDiff_clockSmoothPos (t/2)).comp (contDiff_const.sub contDiff_id))

noncomputable def clockPatchedCurvatureLog {n : ℕ} (V : Ambient n → ℝ)
    (a b t : ℝ) (x : Ambient n) : ℝ :=
  a * Real.log (clockHeightFloor t (V x)) -
    (1/2 : ℝ) * Real.log (‖gradient V x‖^2 + clockHeightFloor t (V x)) + Real.log b

theorem contDiff_clockPatchedCurvatureLog {n : ℕ} {V : Ambient n → ℝ}
    {a b t : ℝ} (ht : 0 < t) (hV : ContDiff ℝ 2 V) :
    ContDiff ℝ 1 (clockPatchedCurvatureLog V a b t) := by
  have hQ : ContDiff ℝ 1 (fun x => clockHeightFloor t (V x)) :=
    ((contDiff_clockHeightFloor t).of_le (by simp)).comp (hV.of_le (by norm_num))
  have hG : ContDiff ℝ 1 (gradient V) :=
    (InnerProductSpace.toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv.contDiff.comp
      ((contDiff_succ_iff_fderiv (n := 1)).mp hV).2.2
  have hD := (hG.norm_sq (𝕜 := ℝ)).add hQ
  exact ((contDiff_const.mul (hQ.log (fun x => (clockHeightFloor_pos ht (V x)).ne'))).sub
    (contDiff_const.mul (hD.log (fun x => (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (clockHeightFloor_pos ht (V x))).ne')))).add contDiff_const

theorem clockPatchedCurvatureLog_eventuallyEq {n : ℕ} {V : Ambient n → ℝ}
    {a b t : ℝ} {x : Ambient n} (ht : 0 < t) (hV : Continuous V) (hx : t < V x) :
    clockPatchedCurvatureLog V a b t =ᶠ[𝓝 x] clockCurvatureLog V a b := by
  filter_upwards [hV.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hx)] with y hy
  rw [clockPatchedCurvatureLog,clockCurvatureLog,clockHeightFloor_eq ht
    (le_of_lt (show t < V y from hy))]

theorem clockCurvature_normalized_direction_upper {n : ℕ} {V : Ambient n → ℝ}
    {x : Ambient n} (hv : 0 < V x) (e₀ : Ambient n) :
    let g := gradient V x
    let e := if g = 0 then e₀ else ‖g‖⁻¹ • g
    let H := fderiv ℝ (fderiv ℝ V) x
    H g g / (‖g‖^2+V x) ≤ max 0 (H e e) := by
  dsimp only
  set g := gradient V x
  set H := fderiv ℝ (fderiv ℝ V) x
  by_cases hg : g = 0
  · simp [hg]
  · rw [ite_eq_right hg]
    have hn : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hD : 0 < ‖g‖^2+V x := by positivity
    let e := ‖g‖⁻¹ • g
    have hge : ‖g‖ • e = g := by dsimp [e]; rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
    change H g g / (‖g‖^2+V x) ≤ max 0 (H e e)
    have heq : H g g = ‖g‖^2 * H e e := by
      conv_lhs => rw [← hge]
      simp only [map_smul,smul_apply,smul_eq_mul]
      ring
    rw [heq]
    apply (div_le_iff₀ hD).mpr
    have h1 := mul_le_mul_of_nonneg_left (le_max_right 0 (H e e)) (sq_nonneg ‖g‖)
    have h2 := mul_nonneg (le_max_left 0 (H e e)) hv.le
    nlinarith only [h1,h2]

/-- The exact whole-space identity of Step 2 with the raw logarithm on
the support of the test. No estimate on the boundary of its positivity
set is required. -/
theorem integral_clock_curvature_identity {n : ℕ} {V W : Ambient n → ℝ}
    {a b t : ℝ} (ht : 0 < t) (hV : ContDiff ℝ 2 V) (hW : ContDiff ℝ 1 W)
    (hVc : HasCompactSupport V) (hWc : HasCompactSupport W)
    (hcut : ∀ x, x ∈ tsupport W → t < V x) :
    let L := clockCurvatureLog V a b
    let g := gradient V
    let H := fderiv ℝ (fderiv ℝ V)
    (∫ x, (if 0 < L x then 1 else 0) * (W x *
        (a*‖g x‖^2/V x - (H x (g x) (g x) + ‖g x‖^2/2)/(‖g x‖^2+V x)))) =
      -(∫ x, max 0 (L x) * fderiv ℝ W x (g x)) -
       (∫ x, max 0 (L x) * (W x * Δ V x)) := by
  dsimp only
  let L₀ := clockPatchedCurvatureLog V a b t
  have h := integral_positivePart_fderiv_gradient
    (contDiff_clockPatchedCurvatureLog (a := a) (b := b) ht hV) hW hV hWc hVc
  change (∫ x, (if 0 < L₀ x then 1 else 0) * (W x * fderiv ℝ L₀ x (gradient V x))) =
    -(∫ x, max 0 (L₀ x) * fderiv ℝ W x (gradient V x)) -
     (∫ x, max 0 (L₀ x) * (W x * Δ V x)) at h
  convert h using 2
  · funext x
    by_cases hx : x ∈ tsupport W
    · have he := clockPatchedCurvatureLog_eventuallyEq (a := a) (b := b) ht hV.continuous (hcut x hx)
      change L₀ =ᶠ[𝓝 x] _ at he
      rw [he.eq_of_nhds,he.fderiv_eq,
        fderiv_clockCurvatureLog_apply_gradient (ht.trans (hcut x hx))
          ((hV.differentiable (by norm_num)) x).hasFDerivAt
          ((((contDiff_succ_iff_fderiv (n := 1)).mp hV).2.2.differentiable
            (by norm_num)) x).hasFDerivAt]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      dsimp only [L₀]
      by_cases hx : x ∈ tsupport W
      · rw [(clockPatchedCurvatureLog_eventuallyEq (a := a) (b := b)
          ht hV.continuous (hcut x hx)).eq_of_nhds]
      · have hd : fderiv ℝ W x = 0 := image_eq_zero_of_notMem_tsupport
          (fun h => hx (tsupport_fderiv_subset ℝ h))
        simp [hd]
  · apply integral_congr_ae
    exact ae_of_all _ fun x => by
      dsimp only [L₀]
      by_cases hx : x ∈ tsupport W
      · rw [(clockPatchedCurvatureLog_eventuallyEq (a := a) (b := b)
          ht hV.continuous (hcut x hx)).eq_of_nhds]
      · simp [image_eq_zero_of_notMem_tsupport hx]

end Codimension
