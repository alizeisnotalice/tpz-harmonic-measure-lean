module
public import Codimension.ClockNewtonFubini
public import Codimension.FrostmanRadialDensity
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal

namespace Codimension

/-- Mollification commutes with convolution with the exact Newton kernel.
The proof uses compact support on the source side, never treats the singular
Newton kernel as bounded, and uses Fubini only on an integrable product. -/
theorem integral_frostmanRadialDensity_newton {n : ℕ} (hn : 3 ≤ n)
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] {R r : ℝ} (hr : 0 < r)
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ R) (x : Ambient n) :
    (∫ y, frostmanRadialDensity μ r y * newtonKernel n (x-y)) =
      clockMollifiedNewtonSource μ r x := by
  let S : Set (Ambient n) := Metric.closedBall 0 (R+r)
  let K := clockRadialKernel n r
  let k (y z : Ambient n) := K (y-z)*newtonKernel n (x-y)
  have he (y : Ambient n) : newtonKernel n (x-y) = newtonKernel n (y-x) := by
    unfold newtonKernel
    rw [norm_sub_rev]
  have h0 (y : Ambient n) (hy : y ∉ S) : frostmanRadialDensity μ r y = 0 := by
    apply frostmanRadialDensity_zero_outside hr hμ
    have hh : R+r < ‖y‖ := by simpa [S,Metric.mem_closedBall,dist_zero_right] using hy
    exact hh.le
  have hM := (clockRadialKernel_contDiff n r).continuous
  obtain ⟨M,hM'⟩ := (clockRadialKernel_hasCompactSupport (n:=n) hr).exists_bound_of_continuous hM
  have hN : IntegrableOn (fun y => newtonKernel n (x-y)) S := by
    convert (newtonPotential_integrableOn_isBounded hn (Measure.dirac x)
      (isCompact_closedBall 0 (R+r)).isBounded) using 1
    funext y
    simpa [newtonPotential] using he y
  have hNp : Integrable (fun p : Ambient n × Ambient n => newtonKernel n (x-p.1))
      ((volume.restrict S).prod μ) := hN.comp_fst μ
  have hI : Integrable (uncurry k) ((volume.restrict S).prod μ) := by
    have hm := (hM.comp ((continuous_fst : Continuous (Prod.fst : Ambient n × Ambient n → Ambient n)).sub
      continuous_snd)).aestronglyMeasurable (μ := (volume.restrict S).prod μ)
    have h := hNp.bdd_mul hm (ae_of_all _ fun p => hM' (p.1-p.2))
    change Integrable (fun p : Ambient n × Ambient n => K (p.1-p.2) * newtonKernel n (x-p.1))
      ((volume.restrict S).prod μ) at h
    simpa only [uncurry_def,k,mul_comm] using h
  calc
    _ = ∫ y in S, frostmanRadialDensity μ r y * newtonKernel n (x-y) := by
      rw [← integral_indicator (show MeasurableSet S from measurableSet_closedBall)]
      apply integral_congr_ae
      apply ae_of_all
      intro y
      by_cases hy : y ∈ S
      · simp [indicator_of_mem hy]
      · simp [indicator_of_notMem hy,h0 y hy]
    _ = ∫ y in S, ∫ z, k y z ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by dsimp [frostmanRadialDensity,k,K]; rw [integral_mul_const]
    _ = ∫ z, (∫ y in S, k y z) ∂μ := integral_integral_swap hI
    _ = _ := by
      rw [clockMollifiedNewtonSource_eq_integral_smoothedKernel hn μ x hr]
      apply integral_congr_ae
      filter_upwards [hμ] with z hz
      have hs (y : Ambient n) (hy : y ∉ S) : k y z = 0 := by
        have hh : R+r < ‖y‖ := by simpa [S,Metric.mem_closedBall,dist_zero_right] using hy
        have h := norm_add_le (y-z) z
        rw [sub_add_cancel] at h
        dsimp [k,K]
        rw [clockRadialKernel_zero_of_le_norm hr (by linarith),zero_mul]
      have hfull : (∫ y in S, k y z) = ∫ y, k y z := by
        rw [← integral_indicator (show MeasurableSet S from measurableSet_closedBall)]
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          by_cases hy : y ∈ S
          · simp [indicator_of_mem hy]
          · simp [indicator_of_notMem hy,hs y hy]
      rw [hfull,clockSmoothedKernel_eq_integral]
      conv_rhs => rw [← integral_sub_left_eq_self _ volume x]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        dsimp [k,K]
        rw [show x-z-(x-y) = y-z by abel]

end Codimension
