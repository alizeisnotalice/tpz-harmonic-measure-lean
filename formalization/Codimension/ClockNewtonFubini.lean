module
public import Codimension.ClockNewtonScale
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory Filter Function InnerProductSpace ContinuousLinearMap
open scoped Topology

namespace Codimension

theorem clockNewton_test_integral_restrict_ball {n : ℕ}
    (f : Ambient n → ℝ) (x : Ambient n) {r : ℝ} (hr : 0 < r) :
    (∫ y, clockRadialKernel n r (x-y) * f y) =
      ∫ y in Metric.closedBall x r, clockRadialKernel n r (x-y) * f y := by
  rw [← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    by_cases hy : y ∈ Metric.closedBall x r
    · rw [indicator_of_mem hy]
    · have hh : r < dist y x := lt_of_not_ge (fun h => hy (Metric.mem_closedBall.mpr h))
      have hr' : r ≤ ‖x-y‖ := by rw [←dist_eq_norm,dist_comm]; exact hh.le
      simp [indicator_of_notMem hy,clockRadialKernel_zero_of_le_norm hr hr']

theorem clockMollifiedNewtonSource_eq_integral_smoothedKernel {n : ℕ} (hn : 3 ≤ n)
    (σ : Measure (Ambient n)) [IsFiniteMeasure σ] (x : Ambient n) {r : ℝ} (hr : 0 < r) :
    clockMollifiedNewtonSource σ r x = ∫ z, clockSmoothedKernel n r (x-z) ∂σ := by
  let B := Metric.closedBall x r
  let φ := fun y => clockRadialKernel n r (x-y)
  let k := fun y z : Ambient n => φ y*newtonKernel n (y-z)
  have hc := (clockRadialKernel_contDiff n r).continuous
  obtain ⟨M,hM⟩ := (clockRadialKernel_hasCompactSupport (n := n) hr).exists_bound_of_continuous hc
  have hφ : Continuous φ := hc.comp (by fun_prop)
  have hi : Integrable (Function.uncurry k) ((volume.restrict B).prod σ) :=
    (integrable_newtonKernel_prod_restrict_of_isBounded hn σ
      (isCompact_closedBall x r).isBounded).bdd_mul
        (hφ.measurable.comp measurable_fst).aestronglyMeasurable
        (ae_of_all _ fun z => hM (x-z.1))
  rw [clockMollifiedNewtonSource,clockNewton_test_integral_restrict_ball _ _ hr]
  change (∫ y in B, φ y * (∫ z, newtonKernel n (y-z) ∂σ)) = _
  simp_rw [← integral_const_mul]
  change (∫ y, (∫ z, k y z ∂σ) ∂volume.restrict B) = _
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change (∫ y in Metric.closedBall x r, clockRadialKernel n r (x-y)*newtonKernel n (y-z)) = clockSmoothedKernel n r (x-z)
    rw [clockSmoothedKernel_eq_integral]
    rw [← clockNewton_test_integral_restrict_ball _ _ hr]
    let f := fun w => clockRadialKernel n r ((x-z)-w) * newtonKernel n w
    have he (y : Ambient n) : clockRadialKernel n r (x-y)*newtonKernel n (y-z) = f (y-z) := by
      dsimp only [f]; rw [show x-z-(y-z) = x-y by abel]
    simp_rw [he]
    rw [integral_sub_right_eq_self]

set_option backward.isDefEq.respectTransparency false in
theorem clockMollifiedNewtonSource_hessian_integral_smoothedKernel {n : ℕ} (hn : 3 ≤ n)
    (σ : Measure (Ambient n)) [IsFiniteMeasure σ] {K : Set (Ambient n)}
    (hK : IsCompact K) (hσ : σ Kᶜ = 0)
    (x : Ambient n) {r : ℝ} (hr : 0 < r) :
    fderiv ℝ (fderiv ℝ (clockMollifiedNewtonSource σ r)) x =
      ∫ z, fderiv ℝ (fderiv ℝ (clockSmoothedKernel n r)) (x-z) ∂σ := by
  let f := clockSmoothedKernel n r
  have h₂ : ContDiff ℝ 2 f :=
    (contDiff_clockMollifiedNewtonSource hn (Measure.dirac (0:Ambient n)) hr).of_le (by simp)
  have hc : ContDiff ℝ 2 (Function.uncurry (fun x z : Ambient n => f (x-z))) :=
    h₂.comp (by fun_prop)
  have h := fderiv_fderiv_integral_eq_integral σ hK hσ isOpen_univ
    (fun x z => f (x-z)) hc.contDiffOn (mem_univ x)
  have hE : clockMollifiedNewtonSource σ r = fun y => ∫ z, f (y-z) ∂σ :=
    funext fun y => clockMollifiedNewtonSource_eq_integral_smoothedKernel hn σ y hr
  rw [hE,h]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    have he : fderiv ℝ (fun y => f (y-z)) = fun y => fderiv ℝ f (y-z) :=
      funext fun y => fderiv_comp_sub z
    change fderiv ℝ (fderiv ℝ (fun y => f (y-z))) x = fderiv ℝ (fderiv ℝ f) (x-z)
    rw [he]
    exact fderiv_comp_sub z

end Codimension
