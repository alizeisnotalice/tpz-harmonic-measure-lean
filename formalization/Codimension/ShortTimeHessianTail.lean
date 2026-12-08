module

public import Codimension.CompactGaussianScore
public import Codimension.GaussianNormalization
import Mathlib.Tactic

@[expose] public section

/-! The separated short-time Gaussian Hessian tail. -/

open MeasureTheory Set
open scoped ENNReal

namespace Codimension

private theorem one_add_mul_exp_neg_quarter_le_five {q : ℝ} (hq : 0 ≤ q) :
    (1 + q) * Real.exp (-q / 4) ≤ 5 := by
  let u : ℝ := q / 4
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have he := Real.exp_pos (-u)
  have hmain : (u + 1) * Real.exp (-u) ≤ 1 := by
    calc
      _ ≤ Real.exp u * Real.exp (-u) := mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) he.le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  change (1 + q) * Real.exp (-q / 4) ≤ 5
  rw [show -q / 4 = -u by dsimp [u]; ring, show 1 + q = 4 * (u+1) - 3 by dsimp [u]; ring]
  nlinarith only [hmain, he]

theorem norm_gaussianHeatKernelHessian_le_wider_gaussian {n : ℕ} {v : ℝ}
    (hv : 0 < v) (x : Ambient n) :
    ‖gaussianHeatKernelHessian v x‖ ≤
      (5 * (2 : ℝ) ^ ((n : ℝ) / 2) / v) * gaussianHeatKernel n (2 * v) x := by
  let q := ‖x‖ ^ 2 / v
  let a := (n : ℝ) / 2
  let P := (2 * Real.pi * v) ^ (-a)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hwide : gaussianHeatKernel n (2*v) x =
      (2 : ℝ) ^ (-a) * P * Real.exp (-q / 4) := by
    unfold gaussianHeatKernel
    rw [show 2 * Real.pi * (2 * v) = 2 * (2 * Real.pi * v) by ring,
      Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (by positivity)]
    dsimp [P, a, q]
    congr 2
    ring
  have hsmall : gaussianHeatKernel n v x = P * Real.exp (-q / 4) * Real.exp (-q / 4) := by
    unfold gaussianHeatKernel
    change P * Real.exp (-(‖x‖ ^ 2 / 2) / v) = P * Real.exp (-q / 4) * Real.exp (-q / 4)
    rw [mul_assoc P, ← Real.exp_add]
    dsimp [P, a, q]
    congr 2
    ring
  have hC : (5 * (2 : ℝ) ^ a / v) * gaussianHeatKernel n (2*v) x =
      (5 / v) * P * Real.exp (-q / 4) := by
    rw [hwide]
    have htwo : (2 : ℝ)^a * 2^(-a) = 1 := by
      rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ)), add_neg_cancel, Real.rpow_zero]
    calc
      _ = ((2 : ℝ)^a * 2^(-a)) * ((5 / v) * P * Real.exp (-q / 4)) := by ring
      _ = _ := by rw [htwo, one_mul]
  have hraw := norm_gaussianHeatKernelHessian_le_mul_kernel_of_norm_le
    (x := x) (y := (0 : Ambient n)) (R := 0) hv (by simp)
  simp only [sub_zero, add_zero] at hraw
  rw [hC]
  apply hraw.trans
  rw [hsmall]
  calc
    _ = ((1 + q) * Real.exp (-q / 4)) * (P * Real.exp (-q / 4) / v) := by
      dsimp [q]; ring
    _ ≤ 5 * (P * Real.exp (-q / 4) / v) :=
      mul_le_mul_of_nonneg_right (one_add_mul_exp_neg_quarter_le_five hq)
        (by dsimp [P]; positivity)
    _ = _ := by ring

theorem lintegral_exterior_norm_gaussianHeatKernelHessian_le {n : ℕ}
    (hn : 0 < n) {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    (∫⁻ w in (Metric.ball (0 : Ambient n) r)ᶜ,
      ENNReal.ofReal ‖gaussianHeatKernelHessian v w‖) ≤
      ENNReal.ofReal ((10 * (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2)) / r^2) := by
  let t : NNReal := ⟨2*v, by positivity⟩
  let A := 5 * (2 : ℝ)^((n : ℝ)/2) / v / r^2
  let F (w : Ambient n) := gaussianHeatKernel n (t : ℝ) w * ‖w‖^2
  have ht : t ≠ 0 := by
    intro he
    have ht' : (2 : ℝ) * v = 0 := congrArg NNReal.toReal he
    linarith
  have hF : (∫ w, F w) = (n : ℝ) * (2*v) := integral_gaussianHeatKernel_norm_sq ht
  have hFint : Integrable F := by
    by_contra hi
    have hz := integral_undef hi
    rw [hF] at hz
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    exact (mul_pos hn' (by positivity)).ne' hz
  have hAn : 0 ≤ A := by dsimp [A]; positivity
  have hFn (w : Ambient n) : 0 ≤ F w :=
    mul_nonneg (gaussianHeatKernel_pos (by positivity : 0 < 2*v) w).le (sq_nonneg _)
  calc
    _ ≤ ∫⁻ w in (Metric.ball (0 : Ambient n) r)ᶜ, ENNReal.ofReal (A * F w) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with w hw
      have hd : r ≤ ‖w‖ := by
        simpa only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hw
      have hrw : 1 ≤ ‖w‖^2 / r^2 := (le_div_iff₀ (sq_pos_of_pos hr)).2
        (by simpa only [one_mul] using (sq_le_sq₀ hr.le (norm_nonneg w)).mpr hd)
      have h := norm_gaussianHeatKernelHessian_le_wider_gaussian hv w
      have hpos := gaussianHeatKernel_pos (by positivity : 0 < 2 * v) w
      apply ENNReal.ofReal_le_ofReal
      refine h.trans ((le_mul_of_one_le_right (by positivity) hrw).trans_eq ?_)
      have ht' : (t : ℝ) = 2 * v := rfl
      dsimp only [A, F]
      rw [ht']
      ring
    _ ≤ ∫⁻ w, ENNReal.ofReal (A * F w) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal (A * ((n : ℝ) * (2*v))) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hFint.const_mul A)
        (ae_of_all _ fun w => mul_nonneg hAn (hFn w)), integral_const_mul, hF]
    _ = _ := by
      congr 1
      dsimp [A]
      field_simp [hv.ne']
      ring

theorem lintegral_separated_norm_gaussianHeatKernelHessian_le {n : ℕ}
    (hn : 0 < n) {v r : ℝ} (hv : 0 < v) (hr : 0 < r) (y : Ambient n)
    {E : Set (Ambient n)} (hsep : ∀ x ∈ E, r ≤ dist x y) :
    (∫⁻ x in E, ENNReal.ofReal ‖gaussianHeatKernelHessian v (x-y)‖) ≤
      ENNReal.ofReal ((10 * (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2)) / r^2) := by
  have hm : MeasurePreserving (fun x : Ambient n => x-y) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure (Ambient n)) (-y)
  have he : MeasurableEmbedding (fun x : Ambient n => x-y) := by
    have heq : (fun x : Ambient n => x-y) = ⇑(Homeomorph.addRight (-y)) := by
      funext x
      change x-y = x + -y
      exact sub_eq_add_neg _ _
    rw [heq]
    exact (Homeomorph.addRight (-y)).measurableEmbedding
  rw [hm.setLIntegral_comp_emb he (fun w => ENNReal.ofReal ‖gaussianHeatKernelHessian v w‖) E]
  refine (lintegral_mono_set fun w hw => ?_).trans (lintegral_exterior_norm_gaussianHeatKernelHessian_le hn hv hr)
  obtain ⟨x, hx, rfl⟩ := hw
  simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt, ← dist_eq_norm] using hsep x hx

/-- The short-time Hessian integral over a set separated from the source
remains bounded as the separation radius tends to zero. -/
theorem lintegral_shortTime_separated_norm_gaussianHeatKernelHessian_le {n : ℕ}
    (hn : 0 < n) {r : ℝ} (hr : 0 < r) (y : Ambient n)
    {E : Set (Ambient n)} (hsep : ∀ x ∈ E, r ≤ dist x y) :
    (∫⁻ v in Ioo (0 : ℝ) (r^2), ∫⁻ x in E,
      ENNReal.ofReal ‖gaussianHeatKernelHessian v (x-y)‖) ≤
      ENNReal.ofReal (10 * (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2)) := by
  let C : ℝ := 10 * (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2)
  calc
    _ ≤ ∫⁻ _ in Ioo (0 : ℝ) (r^2), ENNReal.ofReal (C / r^2) :=
      lintegral_mono_ae <| (ae_restrict_mem measurableSet_Ioo).mono fun v hv =>
        lintegral_separated_norm_gaussianHeatKernelHessian_le hn hv.1 hr y hsep
    _ = ENNReal.ofReal C := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
        ← ENNReal.ofReal_mul (by dsimp [C]; positivity)]
      congr 1
      field_simp [hr.ne']

end Codimension
