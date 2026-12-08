module
public import Codimension.ClockNewtonFar
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory ContinuousLinearMap

namespace Codimension

theorem clock_positive_curvature_four_sources {n : ℕ}
    (P M N F : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ) (e : Ambient n) (he : ‖e‖ ≤ 1) :
    max 0 ((P-(M+N+F)) e e) ≤ max 0 (-(M e e)) + ‖P‖ + ‖N‖ + ‖F‖ := by
  have ha (H : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ) : ‖H e e‖ ≤ ‖H‖ := by
    calc
      _ ≤ ‖H e‖ * ‖e‖ := (H e).le_opNorm e
      _ ≤ ‖H e‖ := mul_le_of_le_one_right (opNorm_nonneg _) he
      _ ≤ ‖H‖ * ‖e‖ := H.le_opNorm e
      _ ≤ _ := mul_le_of_le_one_right (opNorm_nonneg _) he
  refine max_le (add_nonneg (add_nonneg (add_nonneg (le_max_left _ _) (opNorm_nonneg _)) (opNorm_nonneg _)) (opNorm_nonneg _)) ?_
  simp only [sub_apply,add_apply]
  have hP := (le_abs_self (P e e)).trans (ha P)
  have hN := (neg_le_abs (N e e)).trans (ha N)
  have hF := (neg_le_abs (F e e)).trans (ha F)
  linarith [le_max_right 0 (-(M e e))]

theorem integral_clock_positive_curvature_four_sources {n : ℕ}
    {P M N F : Ambient n → Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ}
    {e : Ambient n → Ambient n} {A : Set (Ambient n)} (hA : MeasurableSet A)
    (he : ∀ x ∈ A, ‖e x‖ ≤ 1)
    (hL : IntegrableOn (fun x => max 0 ((P x-(M x+N x+F x)) (e x) (e x))) A)
    (hM : IntegrableOn (fun x => max 0 (-(M x (e x) (e x)))) A)
    (hP : IntegrableOn (fun x => ‖P x‖) A)
    (hN : IntegrableOn (fun x => ‖N x‖) A)
    (hF : IntegrableOn (fun x => ‖F x‖) A) :
    (∫ x in A,max 0 ((P x-(M x+N x+F x)) (e x) (e x))) ≤
      (∫ x in A,max 0 (-(M x (e x) (e x)))) +
        (∫ x in A,‖P x‖) + (∫ x in A,‖N x‖) + (∫ x in A,‖F x‖) := by
  have h := integral_mono_ae hL (((hM.add hP).add hN).add hF)
    ((ae_restrict_mem hA).mono fun x hx =>
      clock_positive_curvature_four_sources (P x) (M x) (N x) (F x) (e x) (he x hx))
  exact h.trans_eq ((integral_add ((hM.add hP).add hN) hF).trans
    (congrArg (fun y => y + _) ((integral_add (hM.add hP) hN).trans
      (congrArg (fun y => y + _) (integral_add hM hP)))))

end Codimension
