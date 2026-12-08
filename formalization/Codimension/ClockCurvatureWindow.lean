module

public import Codimension.ClockPatchedCurvature
import Mathlib.Tactic

@[expose] public section

open Set Filter Function InnerProductSpace ContinuousLinearMap
open scoped Topology Gradient RealInnerProductSpace

namespace Codimension

noncomputable def clockCurvatureWindow (t T s : ℝ) : ℝ :=
  Real.smoothTransition ((s-5*t/4)/(3*t/4)) *
  Real.smoothTransition ((7*T/4-s)/(3*T/4))

theorem contDiff_clockCurvatureWindow (t T : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (clockCurvatureWindow t T) := by
  unfold clockCurvatureWindow
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem clockCurvatureWindow_bounds (t T s : ℝ) :
    clockCurvatureWindow t T s ∈ Icc 0 1 := by
  unfold clockCurvatureWindow
  refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),?_⟩
  simpa using mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) (zero_le_one : (0:ℝ) ≤ 1)

theorem clockCurvatureWindow_eq_one {t T s : ℝ} (ht : 0 < t) (hT : 0 < T)
    (hs : s ∈ Icc (2*t) T) : clockCurvatureWindow t T s = 1 := by
  unfold clockCurvatureWindow
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by linarith [hs.1])),
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by linarith [hs.2])),
    mul_one]

theorem clockCurvatureWindow_eq_zero {t T s : ℝ} (ht : 0 < t) (hT : 0 < T)
    (hs : s ≤ 5*t/4 ∨ 7*T/4 ≤ s) : clockCurvatureWindow t T s = 0 := by
  unfold clockCurvatureWindow
  rcases hs with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h) (by positivity)),zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h) (by positivity)),mul_zero]

theorem tsupport_clockCurvatureWindow_subset {t T : ℝ} (ht : 0 < t) (hT : 0 < T) :
    tsupport (clockCurvatureWindow t T) ⊆ Icc (5*t/4) (7*T/4) := by
  apply closure_minimal _ isClosed_Icc
  intro s hs
  by_contra h
  simp only [mem_Icc, not_and_or, not_le] at h
  exact hs (clockCurvatureWindow_eq_zero ht hT (h.elim
    (fun h => Or.inl h.le) (fun h => Or.inr h.le)))

theorem clockCurvatureWindow_deriv_nonneg_low {t T s : ℝ} (ht : 0 < t)
    (hsep : s < T) (hT : 0 < T) : 0 ≤ deriv (clockCurvatureWindow t T) s := by
  let f := fun y => Real.smoothTransition ((y-5*t/4)/(3*t/4))
  have he : clockCurvatureWindow t T =ᶠ[𝓝 s] f := by
    filter_upwards [Iio_mem_nhds hsep] with y hy
    have hyT : y < T := hy
    simp only [clockCurvatureWindow,f]
    have hh : 1 ≤ (7*T/4-y)/(3*T/4) := (one_le_div (by positivity)).mpr (by linarith)
    rw [Real.smoothTransition.one_of_one_le hh,mul_one]
  rw [he.deriv_eq]
  exact (Real.smoothTransition.monotone.comp (fun x y hxy =>
    div_le_div_of_nonneg_right (sub_le_sub_right hxy _) (by positivity))).deriv_nonneg

/-- A global derivative bound for the fixed transition, which is
constant outside [0,1]. -/
theorem exists_clockTransition_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |deriv Real.smoothTransition s| ≤ C := by
  have h₁ : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hc := h₁.continuous_deriv (by norm_num)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hc.abs.continuousOn
  refine ⟨max 0 C,le_max_left _ _,fun s => ?_⟩
  by_cases hs : s ∈ Icc (0:ℝ) 1
  · exact (hC ⟨s,hs,rfl⟩).trans (le_max_right _ _)
  · have hd : deriv Real.smoothTransition s = 0 := by
      have hs' : s < 0 ∨ 1 < s := by simpa only [mem_Icc,not_and_or,not_le] using hs
      rcases hs' with h | h
      · have he : (Real.smoothTransition : ℝ → ℝ) =ᶠ[𝓝 s] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds h] with y hy
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt (show y < 0 from hy))
        rw [he.deriv_eq,deriv_const]
      · have he : (Real.smoothTransition : ℝ → ℝ) =ᶠ[𝓝 s] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds h] with y hy
          exact Real.smoothTransition.one_of_one_le (le_of_lt (show 1 < y from hy))
        rw [he.deriv_eq,deriv_const]
    simp [hd]

/-- Above the lower transition the derivative has uniform scale 1/T. -/
theorem clockCurvatureWindow_deriv_bound_high {t T s C : ℝ}
    (ht : 0 < t) (hT : 0 < T) (hs : 2*t < s)
    (hC : ∀ y, |deriv Real.smoothTransition y| ≤ C) :
    |deriv (clockCurvatureWindow t T) s| ≤ C/(3*T/4) := by
  let f := fun y => Real.smoothTransition ((7*T/4-y)/(3*T/4))
  have he : clockCurvatureWindow t T =ᶠ[𝓝 s] f := by
    filter_upwards [Ioi_mem_nhds hs] with y hy
    have hyt : 2*t < y := hy
    simp only [clockCurvatureWindow,f]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by linarith)),one_mul]
  rw [he.deriv_eq]
  have hi : HasDerivAt (fun y : ℝ => (7*T/4-y)/(3*T/4)) (-1/(3*T/4)) s := by
    simpa using ((hasDerivAt_const s (7*T/4)).sub (hasDerivAt_id s)).div_const (3*T/4)
  have ho := ((Real.smoothTransition.contDiff.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)) ((7*T/4-s)/(3*T/4))).hasDerivAt
  change |deriv ((Real.smoothTransition : ℝ → ℝ) ∘ (fun y => (7*T/4-y)/(3*T/4))) s| ≤ _
  rw [(ho.comp s hi).deriv,abs_mul,abs_div,abs_neg,abs_one,abs_of_pos (by positivity : 0 < 3*T/4)]
  simpa [div_eq_mul_inv] using
    mul_le_mul_of_nonneg_right (hC ((7*T/4-s)/(3*T/4))) (by positivity : 0 ≤ (3*T/4)⁻¹)

theorem tsupport_clockCurvatureWindow_comp_mul {n : ℕ}
    {V ψ : Ambient n → ℝ} {t T : ℝ} (ht : 0 < t) (hT : 0 < T) (hV : Continuous V) :
    tsupport (fun x => ψ x * clockCurvatureWindow t T (V x)) ⊆
      tsupport ψ ∩ V ⁻¹' Icc (5*t/4) (7*T/4) := by
  apply closure_minimal _ (isClosed_closure.inter (isClosed_Icc.preimage hV))
  intro x hx
  have hm : ψ x * clockCurvatureWindow t T (V x) ≠ 0 := hx
  refine ⟨subset_closure ?_,tsupport_clockCurvatureWindow_subset ht hT (subset_closure ?_)⟩
  · exact fun h => hm (by rw [h,zero_mul])
  · exact fun h => hm (by rw [h,mul_zero])

theorem fderiv_clockCurvatureWindow_test {n : ℕ} {V ψ : Ambient n → ℝ}
    {t T : ℝ} {x : Ambient n} (hV : DifferentiableAt ℝ V x)
    (hψ : DifferentiableAt ℝ ψ x) :
    fderiv ℝ (fun y => ψ y * clockCurvatureWindow t T (V y)) x (gradient V x) =
      clockCurvatureWindow t T (V x) * fderiv ℝ ψ x (gradient V x) +
        ψ x * deriv (clockCurvatureWindow t T) (V x) * ‖gradient V x‖^2 := by
  have hc : ContDiff ℝ 1 (clockCurvatureWindow t T) := (contDiff_clockCurvatureWindow t T).of_le (by simp)
  have hθ := ((hc.differentiable (by norm_num)) (V x)).hasDerivAt
  have hd := (hψ.hasFDerivAt.mul (hθ.comp_hasFDerivAt x hV.hasFDerivAt)).fderiv
  change fderiv ℝ (fun y => ψ y * clockCurvatureWindow t T (V y)) x = _ at hd
  have hg : fderiv ℝ V x (gradient V x) = ‖gradient V x‖^2 := by
    rw [← inner_gradient_left,real_inner_self_eq_norm_sq]
  rw [hd]
  simp only [add_apply,smul_apply,smul_eq_mul,Function.comp_apply,hg]
  ring

theorem clock_curvature_height_error {t T C a b v g : ℝ}
    (ht : 0 < t) (hT : 0 < T) (htT : 2*t < T)
    (ha : 0 ≤ a) (hb : 0 < b) (hg : 0 ≤ g) (hv : t < v) (hvT : v ≤ 2*T)
    (hC₀ : 0 ≤ C) (hC : ∀ y, |deriv Real.smoothTransition y| ≤ C) :
    let Z := max 0 (Real.log (b*v^a/Real.sqrt (g^2+v)));
    -(deriv (clockCurvatureWindow t T) v) * (g^2*Z) ≤
      (C/(3*T/4)) * (b^2*(2*T)^(2*a)/2) := by
  dsimp only
  let Z := max 0 (Real.log (b*v^a/Real.sqrt (g^2+v)))
  have hz : 0 ≤ g^2*Z := mul_nonneg (sq_nonneg _) (le_max_left _ _)
  have hK : 0 ≤ (C/(3*T/4)) * (b^2*(2*T)^(2*a)/2) := by positivity
  by_cases hs : v ≤ 2*t
  · have hd := clockCurvatureWindow_deriv_nonneg_low ht (hs.trans_lt htT) hT
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) hz).trans hK
  · have hD := clockCurvatureWindow_deriv_bound_high ht hT (lt_of_not_ge hs) hC
    have hE := (clock_positive_log_error_bounds hg (ht.trans hv) hb ha hvT).2
    change g^2*Z ≤ _ at hE
    exact (mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hD) hz).trans
      (mul_le_mul_of_nonneg_left hE (by positivity))

end Codimension
