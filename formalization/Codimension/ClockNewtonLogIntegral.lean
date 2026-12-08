module
public import Codimension.ClockSmoothedKernelBound
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory InnerProductSpace
open scoped Interval

namespace Codimension

/-- Exact radial integral of the clipped inverse nth power. The
inner ball is finite and the outer annulus has logarithmic cost. -/
theorem integral_clipped_newton_hessian_weight {n : ℕ} (hn : 0 < n)
    {r L : ℝ} (hr : 0 < r) (hrL : r ≤ L) :
    (∫ x in Metric.closedBall (0:Ambient n) L, (max r ‖x‖)^(-(n:ℝ))) =
      (n:ℝ) * volume.real (Metric.ball (0:Ambient n) 1) *
        ((n:ℝ)⁻¹+Real.log (L/r)) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  letI : Nontrivial (Ambient n) := inferInstance
  let f : ℝ → ℝ := (Iic L).indicator (fun s => (max r s)^(-(n:ℝ)))
  have he : (Metric.closedBall (0:Ambient n) L).indicator
      (fun x => (max r ‖x‖)^(-(n:ℝ))) = fun x => f ‖x‖ := by
    funext x
    by_cases hx : ‖x‖ ≤ L
    · have hs : x ∈ Metric.closedBall (0:Ambient n) L := by simpa using hx
      simp only [indicator_of_mem hs,f,indicator_of_mem (show ‖x‖ ∈ Iic L from hx)]
    · have hs : x ∉ Metric.closedBall (0:Ambient n) L := by simpa using hx
      simp only [indicator_of_notMem hs,f,indicator_of_notMem (show ‖x‖ ∉ Iic L from hx)]
  rw [← integral_indicator measurableSet_closedBall,he,integral_fun_norm_addHaar]
  simp only [finrank_euclideanSpace_fin,nsmul_eq_mul,smul_eq_mul]
  suffices hi : (∫ s in Ioi (0:ℝ), s^(n-1)*f s) = (n:ℝ)⁻¹+Real.log (L/r) by
    rw [hi]
    ring
  let g₁ := (Ioc (0:ℝ) r).indicator (fun s => s^(n-1) * r^(-(n:ℝ)))
  let g₂ := (Ioc r L).indicator (fun s : ℝ => s⁻¹)
  have hei : EqOn (fun s : ℝ => s^(n-1)*f s) (fun s => g₁ s+g₂ s) (Ioi 0) := by
    intro s hs
    have hs₀ : 0 < s := hs
    by_cases hsr : s ≤ r
    · have hsr' : s ∉ Ioc r L := fun h => h.1.not_ge hsr
      simp [f,g₁,g₂,indicator_of_mem (show s ∈ Ioc 0 r from ⟨hs₀,hsr⟩),
        indicator_of_mem (show s ∈ Iic L from hsr.trans hrL),
        indicator_of_notMem hsr',max_eq_left hsr]
    · have hsr' : r < s := lt_of_not_ge hsr
      by_cases hsL : s ≤ L
      · simp only [f,g₁,g₂,indicator_of_notMem (show s ∉ Ioc 0 r from fun h => hsr h.2),
          indicator_of_mem (show s ∈ Iic L from hsL),
          indicator_of_mem (show s ∈ Ioc r L from ⟨hsr',hsL⟩),max_eq_right hsr'.le,zero_add]
        rw [←Real.rpow_natCast,←Real.rpow_add hs₀,←Real.rpow_neg_one]
        congr 1
        rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
        ring
      · simp [f,g₁,g₂,indicator_of_notMem (show s ∉ Ioc 0 r from fun h => hsr h.2),
          indicator_of_notMem (show s ∉ Ioc r L from fun h => hsL h.2),
          indicator_of_notMem (show s ∉ Iic L from hsL)]
  rw [setIntegral_congr_fun measurableSet_Ioi hei]
  have h₁ : Integrable g₁ := by
    apply (integrable_indicator_iff measurableSet_Ioc).2
    exact (((continuous_id.pow (n-1)).mul continuous_const).intervalIntegrable 0 r).1
  have hInt₂ : IntervalIntegrable (fun s : ℝ => s⁻¹) volume r L := by
    apply (continuousOn_inv₀.mono _).intervalIntegrable
    intro s hs
    rw [uIcc_of_le hrL] at hs
    exact (hr.trans_le hs.1).ne'
  have h₂ : Integrable g₂ := (integrable_indicator_iff measurableSet_Ioc).2 hInt₂.1
  rw [integral_add h₁.integrableOn h₂.integrableOn]
  have hg₁ : (∫ s in Ioi (0:ℝ), g₁ s) = ∫ s in Ioc 0 r, s^(n-1)*r^(-(n:ℝ)) := by
    dsimp only [g₁]; rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (fun x (hx : x ∈ Ioc (0:ℝ) r) => hx.1)]
  have hg₂ : (∫ s in Ioi (0:ℝ), g₂ s) = ∫ s in Ioc r L, s⁻¹ := by
    dsimp only [g₂]; rw [setIntegral_indicator measurableSet_Ioc]
    have hs : Ioi (0:ℝ) ∩ Ioc r L = Ioc r L :=
      inter_eq_right.mpr (fun x hx => show 0 < x from hr.trans hx.1)
    rw [hs]
  rw [hg₁,hg₂,← intervalIntegral.integral_of_le hrL,integral_inv_of_pos hr (hr.trans_le hrL)]
  congr 1
  rw [integral_mul_const,←intervalIntegral.integral_of_le hr.le,integral_pow]
  have hn' : n-1+1 = n := by omega
  have hn'' : ((n-1:ℕ):ℝ)+1 = n := by rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]; ring
  rw [hn',hn'',zero_pow hn.ne',sub_zero,Real.rpow_neg hr.le,Real.rpow_natCast]
  field_simp

end Codimension
