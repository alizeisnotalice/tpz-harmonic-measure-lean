module

public import Codimension.ClockConcreteSlope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Filter Function InnerProductSpace ContinuousLinearMap
open scoped Laplacian Topology RealInnerProductSpace Gradient

namespace Codimension

/-- The raw logarithm in Step 2, before taking its positive part.
The Hessian term is written with two unnormalized gradient directions,
so the formula has no singularity when the gradient vanishes. -/
noncomputable def clockCurvatureLog {n : ℕ} (V : Ambient n → ℝ) (a b : ℝ)
    (x : Ambient n) : ℝ :=
  a * Real.log (V x) - (1/2 : ℝ)*Real.log (‖gradient V x‖^2+V x) + Real.log b

theorem fderiv_clockCurvatureLog_apply_gradient {n : ℕ}
    {V : Ambient n → ℝ} {x : Ambient n} {a b : ℝ}
    (hv : 0 < V x) (hV : HasFDerivAt V (fderiv ℝ V x) x)
    (hH : HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) x) x) :
    let g := gradient V x
    let H := fderiv ℝ (fderiv ℝ V) x
    fderiv ℝ (clockCurvatureLog V a b) x g =
      a*‖g‖^2/V x - (H g g + ‖g‖^2/2)/(‖g‖^2+V x) := by
  let g := gradient V x
  let H := fderiv ℝ (fderiv ℝ V) x
  let L : (Ambient n →L[ℝ] ℝ) →L[ℝ] Ambient n :=
    (toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hgrad : HasFDerivAt (gradient V) (L.comp H) x :=
    L.hasFDerivAt.comp x hH
  let N := fun y => ‖gradient V y‖^2
  let dN : Ambient n →L[ℝ] ℝ := 2 • (innerSL ℝ g).comp (L.comp H)
  have hN : HasFDerivAt N dN x := hgrad.norm_sq
  have hNg : dN g = 2*H g g := by
    dsimp only [dN]
    simp only [two_smul,add_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply]
    rw [real_inner_comm]
    have hl : ∀ v : Ambient n →L[ℝ] ℝ, ⟪L v,g⟫_ℝ = v g := by
      intro v
      change ⟪(toDual ℝ (Ambient n)).symm v,g⟫_ℝ = _
      rw [← toDual_apply_apply,LinearIsometryEquiv.apply_symm_apply]
    rw [hl]
    ring
  have hVg : (fderiv ℝ V x) g = ‖g‖^2 := by
    rw [← inner_gradient_left,show gradient V x = g from rfl,real_inner_self_eq_norm_sq]
  have hden : 0 < N x + V x := by dsimp [N]; positivity
  have hlogV := (hV.log hv.ne').const_mul a
  have hlogN := ((hN.add hV).log hden.ne').const_mul (1/2:ℝ)
  have hZ := ((hlogV.sub hlogN).add_const (Real.log b)).fderiv
  change fderiv ℝ (clockCurvatureLog V a b) x g = _
  rw [show fderiv ℝ (clockCurvatureLog V a b) x = _ from hZ]
  simp only [sub_apply,smul_apply,smul_eq_mul,add_apply,Pi.add_apply,hNg,hVg]
  change a*((V x)⁻¹*‖g‖^2) - (1/2)*((‖g‖^2+V x)⁻¹*(2*H g g + ‖g‖^2)) =
    a*‖g‖^2/V x - (H g g + ‖g‖^2/2)/(‖g‖^2+V x)
  ring

/-- Uniform cross and upper-height transition bounds for the raw
positive logarithm used in the integration-by-parts argument. The
constants one and one half suffice in place of the sharper e bounds. -/
theorem clock_positive_log_error_bounds {g v b a T : ℝ}
    (hg : 0 ≤ g) (hv : 0 < v) (hb : 0 < b) (ha : 0 ≤ a) (hvT : v ≤ 2*T) :
    let Z := max 0 (Real.log (b*v^a/Real.sqrt (g^2+v)))
    g*Z ≤ b*(2*T)^a ∧ g^2*Z ≤ b^2*(2*T)^(2*a)/2 := by
  let d := Real.sqrt (g^2+v)
  let B := b*v^a
  let Z := max 0 (Real.log (B/d))
  have hd : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hB : 0 < B := by dsimp [B]; positivity
  have hd2 : d^2 = g^2+v := Real.sq_sqrt (by positivity)
  have hgd : g ≤ d := by nlinarith
  have hTT : 0 < 2*T := hv.trans_le hvT
  have hvpow : v^a ≤ (2*T)^a := Real.rpow_le_rpow hv.le hvT ha
  have hpow : 0 ≤ (2*T)^a := Real.rpow_nonneg hTT.le _
  have hBd : B ≤ b*(2*T)^a := mul_le_mul_of_nonneg_left hvpow hb.le
  by_cases h : B/d ≤ 1
  · have hZ : Z = 0 := max_eq_left (Real.log_nonpos (by positivity) h)
    change g*Z ≤ _ ∧ g^2*Z ≤ _
    rw [hZ,mul_zero,mul_zero]
    exact ⟨by positivity,by positivity⟩
  · have hlarge : 1 < B/d := lt_of_not_ge h
    have hL : 0 ≤ Real.log (B/d) := Real.log_nonneg hlarge.le
    have hZ : Z = Real.log (B/d) := max_eq_right hL
    have h1 : d * Z ≤ B := by
      rw [hZ]
      have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < B/d)
      calc
        _ ≤ d*(B/d-1) := mul_le_mul_of_nonneg_left hlog hd.le
        _ ≤ B := by field_simp [hd.ne']; nlinarith
    have h2 : d^2*Z ≤ B^2/2 := by
      rw [hZ,show Real.log (B/d) = Real.log ((B/d)^2)/2 by
        rw [← Real.rpow_two, Real.log_rpow (by positivity : 0 < B/d)]
        ring]
      have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < (B/d)^2)
      calc
        _ ≤ d^2 * (((B/d)^2-1)/2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh (by norm_num)) (sq_nonneg _)
        _ ≤ B^2/2 := by
          have heq : d^2*(((B/d)^2-1)/2) = B^2/2-d^2/2 := by field_simp [hd.ne']
          rw [heq]
          nlinarith [sq_nonneg d]
    change g*Z ≤ _ ∧ g^2*Z ≤ _
    have hZ₀ : 0 ≤ Z := le_max_left _ _
    refine ⟨((mul_le_mul_of_nonneg_right hgd hZ₀).trans h1).trans hBd,?_⟩
    calc
      _ ≤ d^2*Z := mul_le_mul_of_nonneg_right (by nlinarith) hZ₀
      _ ≤ B^2/2 := h2
      _ ≤ (b*(2*T)^a)^2/2 := div_le_div_of_nonneg_right (by nlinarith) (by norm_num)
      _ = _ := by
        rw [mul_pow,← Real.rpow_two ((2*T)^a),← Real.rpow_mul hTT.le]
        ring_nf

theorem clockCurvatureLog_eq_log_div_sqrt {n : ℕ} {V : Ambient n → ℝ}
    {a b : ℝ} {x : Ambient n} (hv : 0 < V x) (hb : 0 < b) :
    clockCurvatureLog V a b x =
      Real.log (b*(V x)^a / Real.sqrt (‖gradient V x‖^2+V x)) := by
  have hd : 0 < ‖gradient V x‖^2+V x := by positivity
  rw [clockCurvatureLog,Real.log_div (mul_pos hb (Real.rpow_pos_of_pos hv _)).ne'
    (Real.sqrt_pos.2 hd).ne', Real.log_mul hb.ne' (Real.rpow_pos_of_pos hv _).ne',
    Real.log_rpow hv,Real.log_sqrt hd.le]
  ring

theorem clockCurvatureLog_pos_iff {n : ℕ} {V : Ambient n → ℝ}
    {a b : ℝ} {x : Ambient n} (hv : 0 < V x) (hb : 0 < b) :
    0 < clockCurvatureLog V a b x ↔ ‖gradient V x‖^2+V x < b^2*(V x)^(2*a) := by
  have hd : 0 < ‖gradient V x‖^2+V x := by positivity
  have hp : 0 < b*(V x)^a := mul_pos hb (Real.rpow_pos_of_pos hv _)
  rw [clockCurvatureLog_eq_log_div_sqrt hv hb,
    Real.log_pos_iff (by positivity),
    one_lt_div (Real.sqrt_pos.2 hd)]
  have heq : (b*(V x)^a)^2 = b^2*(V x)^(2*a) := by
    rw [mul_pow,← Real.rpow_two ((V x)^a),← Real.rpow_mul hv.le]
    ring_nf
  rw [← heq]
  have hs := Real.sq_sqrt hd.le
  have hS := Real.sqrt_nonneg (‖gradient V x‖^2+V x)
  constructor
  · intro h
    calc
      _ = (Real.sqrt (‖gradient V x‖^2+V x))^2 := hs.symm
      _ < _ := by nlinarith
  · intro h
    by_contra hh
    have hn := le_of_not_gt hh
    nlinarith

end Codimension
