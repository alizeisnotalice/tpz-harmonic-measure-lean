module

public import Codimension.ClockCurvatureWindow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory Filter Function InnerProductSpace ContinuousLinearMap
open scoped Laplacian Gradient Topology RealInnerProductSpace

namespace Codimension

theorem clockMollifiedGreen_laplacian_nonneg_away_pole {n : ℕ} (hn : 0 < n)
    {U : Set (Ambient n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {p x : Ambient n} {r : ℝ} (hr : 0 < r) (hx : r ≤ ‖x-p‖) :
    0 ≤ Δ (clockMollifiedGreen U p r) x := by
  rw [laplacian_clockMollifiedGreen hn hU hUb hr, clockRadialKernel_zero_of_le_norm hr hx,
    sub_zero]
  exact integral_nonneg fun _ => clockRadialKernel_nonneg n hr _

/-- Each term on the right of the whole-space curvature identity has
a bound independent of the lower height t. -/
theorem clock_curvature_cross_error {n : ℕ} {V ψ : Ambient n → ℝ} {a b T : ℝ}
    {x : Ambient n} (hv : 0 < V x) (hvT : V x ≤ 2*T)
    (ha : 0 ≤ a) (hb : 0 < b) {w : ℝ} (hw : w ∈ Icc 0 1) :
    let Z := max 0 (clockCurvatureLog V a b x);
    -Z * (w * fderiv ℝ ψ x (gradient V x)) ≤
      b*(2*T)^a * ‖fderiv ℝ ψ x‖ := by
  dsimp only
  let Z := max 0 (clockCurvatureLog V a b x)
  have hz : 0 ≤ Z := le_max_left _ _
  have h₁ := (clock_positive_log_error_bounds (norm_nonneg (gradient V x)) hv hb ha hvT).1
  rw [← clockCurvatureLog_eq_log_div_sqrt hv hb] at h₁
  calc
    -Z * (w * fderiv ℝ ψ x (gradient V x)) =
      Z * w * (- fderiv ℝ ψ x (gradient V x)) := by ring
    _ ≤ Z * w * ‖fderiv ℝ ψ x (gradient V x)‖ := by
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) (mul_nonneg hz hw.1)
    _ ≤ Z * w * (‖fderiv ℝ ψ x‖ * ‖gradient V x‖) :=
      mul_le_mul_of_nonneg_left ((fderiv ℝ ψ x).le_opNorm _) (mul_nonneg hz hw.1)
    _ ≤ Z * 1 * (‖fderiv ℝ ψ x‖ * ‖gradient V x‖) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw.2 hz) (by positivity)
    _ = (‖gradient V x‖ * Z) * ‖fderiv ℝ ψ x‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)

theorem clock_curvature_half_error {g v : ℝ} (hv : 0 < v) :
    g^2/2/(g^2+v) ≤ 1/2 := by
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

/-- Rearrangement of the integrand in the curvature identity.
The left side has only the unweighted strict slope-selected energy
in the middle window. -/
theorem clock_curvature_transfer_pointwise {n : ℕ} {V ψ : Ambient n → ℝ}
    {a b t T C : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (ht : 0 < t) (htT : 2*t < T)
    (hC₀ : 0 ≤ C) (hC : ∀ y, |deriv Real.smoothTransition y| ≤ C)
    (hV : ContDiff ℝ 2 V) (hψ : ContDiff ℝ 1 ψ)
    (hψ01 : ∀ x, ψ x ∈ Icc 0 1)
    (hΔ : ∀ x ∈ tsupport ψ, 0 ≤ Δ V x) (e₀ x : Ambient n) :
    let L := clockCurvatureLog V a b x
    let Z := max 0 L
    let Vx := V x
    let g := gradient V x
    let H := fderiv ℝ (fderiv ℝ V) x
    let e := if g = 0 then e₀ else ‖g‖⁻¹ • g
    let W := fun y => ψ y * clockCurvatureWindow t T (V y)
    let I : ℝ := if 0 < L then 1 else 0
    let A := I * (W x * (a*‖g‖^2/Vx - (H g g + ‖g‖^2/2)/(‖g‖^2+Vx)))
    let B := Z * fderiv ℝ W x g
    let D := Z * (W x * Δ V x)
    let E := if Vx ∈ Ioo (2*t) T ∧ 0 < L then a*(ψ x*‖g‖^2/Vx) else 0
    let J := (tsupport ψ).indicator (fun _ => (1/2:ℝ) +
        (C/(3*T/4))*(b^2*(2*T)^(2*a)/2)) x
    E ≤ A + B + D +
      ({y | t < V y ∧ V y < 2*T} ∩ Function.support ψ).indicator (fun _ => max 0 (H e e)) x +
      b*(2*T)^a * ‖fderiv ℝ ψ x‖ + J := by
  classical
  dsimp only
  let L := clockCurvatureLog V a b x
  let Z := max 0 L
  let g := gradient V x
  let H := fderiv ℝ (fderiv ℝ V) x
  let e := if g = 0 then e₀ else ‖g‖⁻¹ • g
  let θ := clockCurvatureWindow t T
  let W := fun y => ψ y * θ (V y)
  let I : ℝ := if 0 < L then 1 else 0
  let A := I * (W x * (a*‖g‖^2/(V x) - (H g g + ‖g‖^2/2)/(‖g‖^2+V x)))
  let B := Z * fderiv ℝ W x g
  let D := Z * (W x * Δ V x)
  let E := if V x ∈ Ioo (2*t) T ∧ 0 < L then a*(ψ x*‖g‖^2/(V x)) else 0
  let K := (C/(3*T/4))*(b^2*(2*T)^(2*a)/2)
  let S := {y | t < V y ∧ V y < 2*T} ∩ Function.support ψ
  change E ≤ A+B+D+S.indicator (fun _ => max 0 (H e e)) x +
    b*(2*T)^a*‖fderiv ℝ ψ x‖+(tsupport ψ).indicator (fun _ => (1/2:ℝ)+K) x
  have hT : 0 < T := (by positivity : 0 < 2*t).trans htT
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hErr : 0 ≤ b*(2*T)^a*‖fderiv ℝ ψ x‖ := by positivity
  have hCut := tsupport_clockCurvatureWindow_comp_mul (ψ := ψ)
    ht hT hV.continuous
  by_cases hx : x ∈ tsupport W ∧ x ∈ Function.support ψ
  · obtain ⟨hψx,hwin⟩ := hCut hx.1
    have hwin' : V x ∈ Icc (5*t/4) (7*T/4) := hwin
    have hv : t < V x := by linarith [hwin'.1]
    have hvT : V x < 2*T := by linarith [hwin'.2]
    have hv₀ := ht.trans hv
    have hS : x ∈ S := ⟨⟨hv,hvT⟩,hx.2⟩
    rw [indicator_of_mem hS,indicator_of_mem hψx]
    have hθ := clockCurvatureWindow_bounds t T (V x)
    have hψx₀ := (hψ01 x).1
    have hW₀ : 0 ≤ W x := mul_nonneg hψx₀ hθ.1
    have hW₁ : W x ≤ 1 := (mul_le_of_le_one_right hψx₀ hθ.2).trans (hψ01 x).2
    have hI : I ∈ Icc 0 1 := by by_cases h : 0 < L <;> simp [I,h]
    have hz : 0 ≤ Z := le_max_left _ _
    have hd : 0 ≤ D := mul_nonneg hz (mul_nonneg hW₀ (hΔ x hψx))
    have hE_le : E ≤ (I*W x)*(a*‖g‖^2/(V x)) := by
      by_cases hsel : V x ∈ Ioo (2*t) T ∧ 0 < L
      · have hw1 := clockCurvatureWindow_eq_one ht hT ⟨hsel.1.1.le,hsel.1.2.le⟩
        simp only [E,I,W,θ,hsel.1,hsel.2,true_and,ite_true,hw1,mul_one,one_mul]
        ring_nf
        exact le_rfl
      · dsimp only [E]; rw [ite_eq_right hsel]
        exact mul_nonneg (mul_nonneg hI.1 hW₀) (by positivity)
    have hQ : (H g g + ‖g‖^2/2)/(‖g‖^2+V x) ≤ max 0 (H e e) + 1/2 := by
      rw [add_div]
      exact add_le_add (clockCurvature_normalized_direction_upper hv₀ e₀)
        (clock_curvature_half_error hv₀)
    have hQ' : (I*W x)*((H g g + ‖g‖^2/2)/(‖g‖^2+V x)) ≤ max 0 (H e e) + 1/2 :=
      (mul_le_mul_of_nonneg_left hQ (mul_nonneg hI.1 hW₀)).trans
        (mul_le_of_le_one_left (by positivity)
          ((mul_le_of_le_one_left hW₀ hI.2).trans hW₁))
    have hE' : E ≤ A + max 0 (H e e) + 1/2 := by
      dsimp only [A]
      linear_combination hE_le + hQ'
    have hB : -B ≤ b*(2*T)^a*‖fderiv ℝ ψ x‖ + K := by
      have hB₁ := clock_curvature_cross_error (ψ := ψ) hv₀ hvT.le ha hb hθ
      have hB₂ := clock_curvature_height_error ht hT htT ha hb (norm_nonneg g) hv hvT.le hC₀ hC
      rw [← clockCurvatureLog_eq_log_div_sqrt hv₀ hb] at hB₂
      have hB₃ := (mul_le_mul_of_nonneg_left hB₂ hψx₀).trans
        (mul_le_of_le_one_left hK (hψ01 x).2)
      dsimp only [B,g,W,θ]
      rw [fderiv_clockCurvatureWindow_test
        ((hV.differentiable (by norm_num)) x) ((hψ.differentiable (by norm_num)) x)]
      change -(Z * (clockCurvatureWindow t T (V x) * fderiv ℝ ψ x g +
        ψ x * deriv θ (V x) * ‖g‖^2)) ≤ _
      linear_combination hB₁ + hB₃
    linarith
  · have hWz : W x = 0 := by
      by_cases hm : x ∈ tsupport W
      · have hz : ψ x = 0 := notMem_support.mp (fun hs => hx ⟨hm,hs⟩)
        simp [W,hz]
      · exact image_eq_zero_of_notMem_tsupport hm
    have hmin : IsLocalMin W x := Eventually.of_forall fun y => by
      rw [hWz]
      exact mul_nonneg (hψ01 y).1 (clockCurvatureWindow_bounds t T (V y)).1
    have hWdz : fderiv ℝ W x = 0 := hmin.fderiv_eq_zero
    have hEz : E = 0 := by
      by_cases hsel : V x ∈ Ioo (2*t) T ∧ 0 < L
      · have hw1 := clockCurvatureWindow_eq_one ht hT ⟨hsel.1.1.le,hsel.1.2.le⟩
        have hψz : ψ x = 0 := by simpa [W,θ,hw1] using hWz
        simp [E,hψz]
      · exact ite_eq_right hsel
    rw [hEz]
    have hS₀ : 0 ≤ S.indicator (fun _ => max 0 (H e e)) x := indicator_nonneg (fun _ _ => le_max_left _ _) _
    have hJ₀ : 0 ≤ (tsupport ψ).indicator (fun _ => (1/2:ℝ)+K) x :=
      indicator_nonneg (fun _ _ => by positivity) _
    simp only [A,B,D,hWz,hWdz,zero_apply,mul_zero,zero_mul]
    linarith

end Codimension
