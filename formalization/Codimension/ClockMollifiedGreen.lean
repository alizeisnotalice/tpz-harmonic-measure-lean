module

public import Codimension.ClockRadialGradient
public import Codimension.ParametricLaplacian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Filter Harmonic Function ContinuousLinearMap InnerProductSpace
open scoped Topology Laplacian Convolution

namespace Codimension

noncomputable def clockMollifiedGreen {n : ℕ} (U : Set (Ambient n)) (p : Ambient n)
    (r : ℝ) : Ambient n → ℝ :=
  clockRadialKernel n r ⋆[lsmul ℝ ℝ, volume] occupationGreenDensity U p

theorem clockMollifiedGreen_eq_occupation {n : ℕ} (hn : 0 < n)
    {U : Set (Ambient n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (p x : Ambient n) (r : ℝ) :
    clockMollifiedGreen U p r x =
      (1/2:ℝ) * ∫ y, clockRadialKernel n r (x-y) ∂killedOccupation U p := by
  have h := integral_killedOccupation_eq_twice_greenDensity hn p hU hUb
    (fun y => clockRadialKernel n r (x-y))
  rw [clockMollifiedGreen, ← convolution_flip, convolution_def]
  simp only [flip_apply,lsmul_apply,smul_eq_mul]
  rw [show (fun y : Ambient n => clockRadialKernel n r (x-y)*occupationGreenDensity U p y) =
    (fun y : Ambient n => occupationGreenDensity U p y*clockRadialKernel n r (x-y)) from
      funext fun _ => mul_comm _ _]
  linarith

theorem clockMollifiedGreen_eq_green {n : ℕ} (hn : 3 ≤ n)
    {U : Set (Ambient n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {p x : Ambient n} (hp : p ∈ U) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hBall : Metric.closedBall x R ⊆ U \ {p}) :
    clockMollifiedGreen U p r x = greenNewton U p x := by
  have hUp : IsOpen (U \ {p}) := hU.sdiff isClosed_singleton
  have hsub : U \ {p} ⊆ (frontier U ∪ {p})ᶜ := by
    rintro y ⟨hy,hnp⟩ (hf | he)
    · exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hU) hf) hy
    · exact hnp he
  have hg := (contDiffOn_infty_greenNewton_off_frontier (by omega : 0 < n) hU hUb hp).mono hsub
  have hH := harmonicOnNhd_greenNewton_interior (by omega : 0 < n) hU hUb hp
  have h := integral_clockRadialKernel_mul_harmonic hUp hg hr hrR hBall
    (fun y hy => (hH y hy).2.eq_of_nhds)
  rw [clockMollifiedGreen, convolution_congr (L := lsmul ℝ ℝ) EventuallyEq.rfl
    (occupationGreenDensity_eq_newton_ae hn p hU hUb)]
  rw [← convolution_flip,convolution_def]
  simp only [flip_apply,lsmul_apply,smul_eq_mul]
  exact h

theorem clockMollifiedGreen_eq_fderiv {n : ℕ} (hn : 3 ≤ n)
    {U : Set (Ambient n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {p x : Ambient n} (hp : p ∈ U) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hBall : Metric.closedBall x R ⊆ U \ {p}) :
    clockMollifiedGreen U p r x = greenNewton U p x ∧
      fderiv ℝ (clockMollifiedGreen U p r) x = fderiv ℝ (greenNewton U p) x := by
  let d := (R-r)/3
  have hd : 0 < d := by dsimp [d]; linarith
  have hev : clockMollifiedGreen U p r =ᶠ[𝓝 x] greenNewton U p := by
    filter_upwards [Metric.ball_mem_nhds x hd] with y hy
    have hk : Metric.closedBall y (r+d) ⊆ Metric.closedBall x R :=
      Metric.closedBall_subset_closedBall' (by
        have hh := Metric.mem_ball.mp hy
        dsimp [d] at *
        linarith)
    exact clockMollifiedGreen_eq_green hn hU hUb hp hr (by linarith) (hk.trans hBall)
  exact ⟨hev.eq_of_nhds,hev.fderiv_eq (𝕜 := ℝ)⟩

/-- Smooth Green mollification is differentiated against the positive
and finite killed occupation measure. -/
theorem hasFDerivAt_clockMollifiedGreen {n : ℕ} (hn : 0 < n)
    {U : Set (Ambient n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (p x : Ambient n) (r : ℝ) :
    HasFDerivAt (clockMollifiedGreen U p r)
      ((1/2:ℝ) • ∫ y, fderiv ℝ (clockRadialKernel n r) (x-y) ∂killedOccupation U p) x := by
  let κ := killedOccupation U p
  let K := closure U
  letI : IsFiniteMeasure κ := killedOccupation_isFiniteMeasure hn p hU hUb
  have hK : IsCompact K := hUb.isCompact_closure
  have hcarrier : κ Kᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr subset_closure) (killedOccupation_compl_domain p hU)
  have hre : κ.restrict K = κ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcarrier)
  have hc : ContDiff ℝ 1 (Function.uncurry
      (fun z y : Ambient n => clockRadialKernel n r (z-y))) :=
    ((clockRadialKernel_contDiff n r).of_le (by simp)).comp (by fun_prop)
  have hD := hasFDerivAt_integral_of_contDiffOn (μ := κ) (s := K) (x₀ := x)
    Filter.univ_mem hK (measure_ne_top κ K) Subset.rfl hc.contDiffOn
  simp only [hre] at hD
  have hder (y : Ambient n) :
      fderiv ℝ (fun z : Ambient n => clockRadialKernel n r (z-y)) x =
        fderiv ℝ (clockRadialKernel n r) (x-y) := by
    have hh : DifferentiableAt ℝ (clockRadialKernel n r) (x-y) :=
      ((clockRadialKernel_contDiff n r).differentiable (by simp)) _
    simpa [Function.comp_def] using (hh.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)).fderiv
  simp_rw [hder] at hD
  have he : clockMollifiedGreen U p r = fun z =>
      (1/2:ℝ)*∫ y, clockRadialKernel n r (z-y) ∂κ :=
    funext fun z => clockMollifiedGreen_eq_occupation hn hU hUb p z r
  rw [he]
  exact hD.const_mul _

/-- Relative interior gradient bound, derived using two nonnegative
radial kernels with one kernel dominating the derivative of the other. -/
theorem greenNewton_interior_gradient_relative {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {U : Set (Ambient n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
      {p x : Ambient n} (hp : p ∈ U) {r R : ℝ} (hr : 0 < r) (hrR : 2*r < R)
      (hBall : Metric.closedBall x R ⊆ U \ {p}),
      ‖fderiv ℝ (greenNewton U p) x‖ ≤ (C/r)*greenNewton U p x := by
  obtain ⟨C,hC,hdom⟩ := clockRadialKernel_gradient_domination n
  refine ⟨C,hC,?_⟩
  intro U hU hUb p x hp r R hr hrR hBall
  let κ := killedOccupation U p
  letI : IsFiniteMeasure κ := killedOccupation_isFiniteMeasure (by omega : 0 < n) p hU hUb
  have h := hasFDerivAt_clockMollifiedGreen (by omega : 0 < n) hU hUb p x r
  have hsmall := (clockMollifiedGreen_eq_fderiv hn hU hUb hp hr
    (by linarith : r < R) hBall).2
  have hlarge := clockMollifiedGreen_eq_green hn hU hUb hp (by positivity : 0 < 2*r) hrR hBall
  have hC' : 0 ≤ C/r := div_nonneg hC hr.le
  have hk : Integrable (fun y => clockRadialKernel n (2*r) (x-y)) κ := by
    have hcont : Continuous (clockRadialKernel n (2*r)) :=
      (clockRadialKernel_contDiff n (2*r)).continuous
    have hcomp : HasCompactSupport (clockRadialKernel n (2*r)) :=
      clockRadialKernel_hasCompactSupport (by positivity)
    obtain ⟨M,hM⟩ := hcomp.exists_bound_of_continuous hcont
    exact (integrable_const M).mono' (hcont.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun y => hM (x-y))
  have hc1 : ContDiff ℝ 1 (clockRadialKernel n r) :=
    (clockRadialKernel_contDiff n r).of_le (by simp)
  have hcN : Continuous (fun y => ‖fderiv ℝ (clockRadialKernel n r) (x-y)‖) :=
    (hc1.continuous_fderiv (by norm_num)).norm.comp (by fun_prop)
  have hiN : Integrable (fun y => ‖fderiv ℝ (clockRadialKernel n r) (x-y)‖) κ := by
    apply (hk.const_mul (C/r)).mono' hcN.aestronglyMeasurable
    apply ae_of_all
    intro y
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact hdom hr (x-y)
  have hI := integral_mono_ae hiN (hk.const_mul (C/r))
    (ae_of_all κ fun y => hdom hr (x-y))
  rw [← hsmall, h.fderiv, norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    ← hlarge, clockMollifiedGreen_eq_occupation (by omega : 0 < n) hU hUb]
  calc
    _ ≤ (1/2:ℝ) * ∫ y, ‖fderiv ℝ (clockRadialKernel n r) (x-y)‖ ∂κ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by norm_num)
    _ ≤ (1/2:ℝ) * ∫ y, (C/r)*clockRadialKernel n (2*r) (x-y) ∂κ :=
      mul_le_mul_of_nonneg_left hI (by norm_num)
    _ = _ := by rw [integral_const_mul]; ring

theorem contDiff_clockMollifiedGreen {n : ℕ} (hn : 0 < n)
    {U : Set (Ambient n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (p : Ambient n) (r : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (clockMollifiedGreen U p r) := by
  let κ := killedOccupation U p
  let K := closure U
  letI : IsFiniteMeasure κ := killedOccupation_isFiniteMeasure hn p hU hUb
  have hK : IsCompact K := hUb.isCompact_closure
  have hcarrier : κ Kᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr subset_closure) (killedOccupation_compl_domain p hU)
  have hre : κ.restrict K = κ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcarrier)
  have he : clockMollifiedGreen U p r = fun z =>
      (1/2:ℝ)*∫ y, clockRadialKernel n r (z-y) ∂κ :=
    funext fun z => clockMollifiedGreen_eq_occupation hn hU hUb p z r
  rw [he]
  apply contDiff_const.mul
  apply contDiffOn_univ.mp
  apply contDiffOn_infty.mpr
  intro k
  have hc : ContDiff ℝ (k : ℕ∞) (Function.uncurry
      (fun z y : Ambient n => clockRadialKernel n r (z-y))) :=
    ((clockRadialKernel_contDiff n r).of_le (by simp)).comp (by fun_prop)
  have hh := ContDiffOn.parametric_integral (μ := κ) (s₀ := K)
    (f := fun z y : Ambient n => clockRadialKernel n r (z-y)) (n := (k : ℕ∞))
    isOpen_univ hK Subset.rfl hc.contDiffOn (measure_ne_top κ K)
  rwa [hre] at hh

theorem laplacian_clockMollifiedGreen {n : ℕ} (hn : 0 < n)
    {U : Set (Ambient n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {p x : Ambient n} {r : ℝ} (hr : 0 < r) :
    Δ (clockMollifiedGreen U p r) x =
      (∫ y, clockRadialKernel n r (x-y) ∂harmonicMeasure U p) -
        clockRadialKernel n r (x-p) :=
  laplacian_convolution_occupationGreenDensity hn hU hUb p (clockRadialKernel n r)
    (clockRadialKernel_contDiff n r) (clockRadialKernel_hasCompactSupport hr) x

theorem hasCompactSupport_clockMollifiedGreen {n : ℕ} (hn : 0 < n)
    {U : Set (Ambient n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (p : Ambient n) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (clockMollifiedGreen U p r) := by
  let K := closure U
  have hK : IsCompact K := hUb.isCompact_closure
  apply (hK.cthickening (r := r)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_cthickening
  intro x hx
  by_contra hxo
  have hcarrier : (killedOccupation U p) Kᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr subset_closure) (killedOccupation_compl_domain p hU)
  have hg0 : (∫ y, clockRadialKernel n r (x-y) ∂killedOccupation U p) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_iff.mpr hcarrier] with y hy
    apply clockRadialKernel_zero_of_le_norm hr
    by_contra hh
    apply hxo
    rw [hK.cthickening_eq_biUnion_closedBall hr.le]
    exact mem_biUnion hy (by simpa only [Metric.mem_closedBall,dist_eq_norm] using (lt_of_not_ge hh).le)
  exact (mem_support.mp hx) (by
    rw [clockMollifiedGreen_eq_occupation hn hU hUb,hg0,mul_zero])

end Codimension
