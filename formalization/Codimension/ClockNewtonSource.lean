module
public import Codimension.ClockMollifiedGreen
import Codimension.NewtonLocalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory Filter Harmonic Function ContinuousLinearMap InnerProductSpace
open scoped Topology Laplacian Convolution

namespace Codimension

noncomputable def clockMollifiedNewtonSource {n : ℕ} (σ : Measure (Ambient n)) (r : ℝ) :
    Ambient n → ℝ := fun x => ∫ y, clockRadialKernel n r (x-y) * newtonPotential σ y

/-- On an open ball strictly separated from the source, exact radial
reproduction holds on a neighborhood, and therefore for the Hessian. -/
theorem clockMollifiedNewtonSource_eventuallyEq {n : ℕ}
    (σ : Measure (Ambient n)) [IsFiniteMeasure σ] {K : Set (Ambient n)}
    (hK : IsCompact K) (hσ : σ Kᶜ = 0)
    {x : Ambient n} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hBall : Metric.closedBall x R ⊆ Kᶜ) :
    clockMollifiedNewtonSource σ r =ᶠ[𝓝 x] newtonPotential σ := by
  let d := (R-r)/3
  have hd : 0 < d := by dsimp [d]; linarith
  have hC := contDiffOn_infty_newtonPotential_off_compact σ hK hσ
  have hH := harmonicOnNhd_newtonPotential_off_compact σ hK hσ
  filter_upwards [Metric.ball_mem_nhds x hd] with y hy
  have hy' := Metric.mem_ball.mp hy
  have hs : Metric.closedBall y (r+d) ⊆ Metric.closedBall x R :=
    Metric.closedBall_subset_closedBall' (by dsimp [d] at *; linarith)
  exact integral_clockRadialKernel_mul_harmonic hK.isClosed.isOpen_compl hC hr
    (lt_add_of_pos_right _ hd) (hs.trans hBall) (fun z hz => (hH z hz).2.eq_of_nhds)

theorem clockMollifiedNewtonSource_eq_hessian {n : ℕ}
    (σ : Measure (Ambient n)) [IsFiniteMeasure σ] {K : Set (Ambient n)}
    (hK : IsCompact K) (hσ : σ Kᶜ = 0)
    {x : Ambient n} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hBall : Metric.closedBall x R ⊆ Kᶜ) :
    fderiv ℝ (fderiv ℝ (clockMollifiedNewtonSource σ r)) x =
      fderiv ℝ (fderiv ℝ (newtonPotential σ)) x := by
  have h := clockMollifiedNewtonSource_eventuallyEq σ hK hσ hr hrR hBall
  exact (h.fderiv (𝕜 := ℝ)).fderiv_eq

theorem clockNewtonSource_integrable_test {n : ℕ} (hn : 3 ≤ n)
    (σ : Measure (Ambient n)) [IsFiniteMeasure σ] (x : Ambient n) {r : ℝ} (hr : 0 < r) :
    Integrable (fun y => clockRadialKernel n r (x-y) * newtonPotential σ y) := by
  let S := Metric.closedBall x r
  let φ := fun y => clockRadialKernel n r (x-y)
  have hφ : Continuous φ := (clockRadialKernel_contDiff n r).continuous.comp (by fun_prop)
  have hS : IsCompact S := isCompact_closedBall _ _
  obtain ⟨M,hM⟩ := hS.bddAbove_image hφ.norm.continuousOn
  have hi : IntegrableOn (fun y => φ y * newtonPotential σ y) S :=
    (newtonPotential_integrableOn_isBounded hn σ hS.isBounded).bdd_mul hφ.aestronglyMeasurable
      ((ae_restrict_mem hS.isClosed.measurableSet).mono fun y hy => hM ⟨y,hy,rfl⟩)
  apply ((integrable_indicator_iff hS.isClosed.measurableSet).2 hi).congr
  exact ae_of_all _ fun y => by
    by_cases hy : y ∈ S
    · exact indicator_of_mem hy _
    · have hd : r ≤ ‖x-y‖ := by
        have hh : r < dist y x := lt_of_not_ge (fun h => hy (Metric.mem_closedBall.mpr h))
        rw [←dist_eq_norm,dist_comm]; exact hh.le
      rw [indicator_of_notMem hy]
      change 0 = φ y * _
      simp [φ,clockRadialKernel_zero_of_le_norm hr hd]

theorem clockMollifiedNewtonSource_add {n : ℕ} (hn : 3 ≤ n)
    (σ τ : Measure (Ambient n)) [IsFiniteMeasure σ] [IsFiniteMeasure τ]
    (x : Ambient n) {r : ℝ} (hr : 0 < r) :
    clockMollifiedNewtonSource (σ+τ) r x =
      clockMollifiedNewtonSource σ r x + clockMollifiedNewtonSource τ r x := by
  let S := Metric.closedBall x r
  let φ := fun y => clockRadialKernel n r (x-y)
  have hS : IsCompact S := isCompact_closedBall _ _
  unfold clockMollifiedNewtonSource
  rw [← integral_add (clockNewtonSource_integrable_test hn σ x hr)
    (clockNewtonSource_integrable_test hn τ x hr)]
  apply integral_congr_ae
  have hAE : ∀ᵐ y ∂volume.restrict S,
    φ y * newtonPotential (σ+τ) y = φ y * newtonPotential σ y + φ y * newtonPotential τ y := by
    filter_upwards [ae_integrable_newtonKernel_translate_of_isBounded hn σ hS.isBounded,
      ae_integrable_newtonKernel_translate_of_isBounded hn τ hS.isBounded] with y hyσ hyτ
    unfold newtonPotential
    rw [integral_add_measure hyσ hyτ,mul_add]
  rw [ae_restrict_iff' hS.isClosed.measurableSet] at hAE
  filter_upwards [hAE] with y hy
  by_cases hyS : y ∈ S
  · exact hy hyS
  · have hd : r ≤ ‖x-y‖ := by
      have hh : r < dist y x := lt_of_not_ge (fun h => hyS (Metric.mem_closedBall.mpr h))
      rw [←dist_eq_norm,dist_comm]; exact hh.le
    simp [clockRadialKernel_zero_of_le_norm hr hd]

theorem clockMollifiedGreen_eq_newton_sources {n : ℕ} (hn : 3 ≤ n)
    {U : Set (Ambient n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (p x : Ambient n) {r : ℝ} (hr : 0 < r) :
    clockMollifiedGreen U p r x = clockMollifiedNewtonSource (Measure.dirac p) r x -
      clockMollifiedNewtonSource (harmonicMeasure U p) r x := by
  letI : IsFiniteMeasure (harmonicMeasure U p) :=
    ⟨(harmonicMeasure_apply_le_one U univ p hU).trans_lt (by simp)⟩
  have hp (y : Ambient n) : newtonPotential (Measure.dirac p) y = newtonKernel n (y-p) := by
    simp [newtonPotential]
  rw [clockMollifiedGreen, convolution_congr (L := lsmul ℝ ℝ) EventuallyEq.rfl
    (occupationGreenDensity_eq_newton_ae hn p hU hUb)]
  rw [← convolution_flip,convolution_def]
  simp only [flip_apply,lsmul_apply,smul_eq_mul]
  unfold clockMollifiedNewtonSource
  rw [← integral_sub (clockNewtonSource_integrable_test hn (Measure.dirac p) x hr)
    (clockNewtonSource_integrable_test hn (harmonicMeasure U p) x hr)]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [hp,mul_sub])

/-- Split the exact smoothed ambient potential into the pole, the
source on F, and the near and far parts of its complement. -/
theorem clockMollifiedGreen_source_split {n : ℕ} (hn : 3 ≤ n)
    {U F N : Set (Ambient n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hF : MeasurableSet F) (hN : MeasurableSet N) (hFN : F ⊆ N)
    (p x : Ambient n) {r : ℝ} (hr : 0 < r) :
    let μ := harmonicMeasure U p
    clockMollifiedGreen U p r x = clockMollifiedNewtonSource (Measure.dirac p) r x -
      (clockMollifiedNewtonSource (μ.restrict F) r x +
        clockMollifiedNewtonSource (μ.restrict (N \ F)) r x +
        clockMollifiedNewtonSource (μ.restrict Nᶜ) r x) := by
  let μ := harmonicMeasure U p
  letI : IsFiniteMeasure μ :=
    ⟨(harmonicMeasure_apply_le_one U univ p hU).trans_lt (by simp)⟩
  have h₁ : μ.restrict F + μ.restrict (N \ F) = μ.restrict N := by
    have h := Measure.restrict_add_restrict_compl (μ := μ.restrict N) hF
    rw [Measure.restrict_restrict_of_subset hFN,Measure.restrict_restrict hF.compl] at h
    simpa [sdiff_eq,inter_comm] using h
  have h₂ : μ.restrict N + μ.restrict Nᶜ = μ :=
    Measure.restrict_add_restrict_compl hN
  have hx := clockMollifiedGreen_eq_newton_sources hn hU hUb p x hr
  change _ = clockMollifiedNewtonSource (Measure.dirac p) r x -
    (clockMollifiedNewtonSource (μ.restrict F) r x + clockMollifiedNewtonSource (μ.restrict (N \ F)) r x +
      clockMollifiedNewtonSource (μ.restrict Nᶜ) r x)
  rw [← clockMollifiedNewtonSource_add hn _ _ x hr,h₁,
    ← clockMollifiedNewtonSource_add hn _ _ x hr,h₂]
  exact hx

theorem contDiff_clockMollifiedNewtonSource {n : ℕ} (hn : 3 ≤ n)
    (σ : Measure (Ambient n)) [IsFiniteMeasure σ] {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (clockMollifiedNewtonSource σ r) := by
  have hloc : LocallyIntegrable (newtonPotential σ) :=
    locallyIntegrable_iff.mpr fun _ hk => newtonPotential_integrableOn_isBounded hn σ hk.isBounded
  have heq : clockMollifiedNewtonSource σ r =
      clockRadialKernel n r ⋆[lsmul ℝ ℝ, volume] newtonPotential σ := by
    funext x
    rw [← convolution_flip,convolution_def,clockMollifiedNewtonSource]
    simp only [flip_apply,lsmul_apply,smul_eq_mul,mul_comm]
  rw [heq]
  exact (clockRadialKernel_hasCompactSupport hr).contDiff_convolution_left _
    (clockRadialKernel_contDiff n r) hloc

theorem fderiv_fderiv_add_real {n : ℕ} {f g : Ambient n → ℝ} {x : Ambient n}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    fderiv ℝ (fderiv ℝ (fun y => f y + g y)) x =
      fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x := by
  have he : fderiv ℝ (fun y => f y + g y) = fun y => fderiv ℝ f y + fderiv ℝ g y :=
    funext fun y => fderiv_add ((hf.differentiable (by norm_num)) y)
      ((hg.differentiable (by norm_num)) y)
  rw [he]
  exact fderiv_add
    ((((contDiff_succ_iff_fderiv (n := 1)).mp hf).2.2.differentiable (by norm_num)) x)
    ((((contDiff_succ_iff_fderiv (n := 1)).mp hg).2.2.differentiable (by norm_num)) x)

theorem fderiv_fderiv_sub_real {n : ℕ} {f g : Ambient n → ℝ} {x : Ambient n}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    fderiv ℝ (fderiv ℝ (fun y => f y - g y)) x =
      fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x := by
  have he : fderiv ℝ (fun y => f y - g y) = fun y => fderiv ℝ f y - fderiv ℝ g y :=
    funext fun y => fderiv_sub ((hf.differentiable (by norm_num)) y)
      ((hg.differentiable (by norm_num)) y)
  rw [he]
  exact fderiv_sub
    ((((contDiff_succ_iff_fderiv (n := 1)).mp hf).2.2.differentiable (by norm_num)) x)
    ((((contDiff_succ_iff_fderiv (n := 1)).mp hg).2.2.differentiable (by norm_num)) x)

theorem clockMollifiedGreen_source_Hessian_split {n : ℕ} (hn : 3 ≤ n)
    {U F N : Set (Ambient n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hF : MeasurableSet F) (hN : MeasurableSet N) (hFN : F ⊆ N)
    (p x : Ambient n) {r : ℝ} (hr : 0 < r) :
    let μ := harmonicMeasure U p
    let H := fun f : Ambient n → ℝ => fderiv ℝ (fderiv ℝ f) x
    H (clockMollifiedGreen U p r) = H (clockMollifiedNewtonSource (Measure.dirac p) r) -
      (H (clockMollifiedNewtonSource (μ.restrict F) r) +
        H (clockMollifiedNewtonSource (μ.restrict (N \ F)) r) +
        H (clockMollifiedNewtonSource (μ.restrict Nᶜ) r)) := by
  let μ := harmonicMeasure U p
  letI : IsFiniteMeasure μ :=
    ⟨(harmonicMeasure_apply_le_one U univ p hU).trans_lt (by simp)⟩
  let f₀ := clockMollifiedNewtonSource (Measure.dirac p) r
  let f₁ := clockMollifiedNewtonSource (μ.restrict F) r
  let f₂ := clockMollifiedNewtonSource (μ.restrict (N \ F)) r
  let f₃ := clockMollifiedNewtonSource (μ.restrict Nᶜ) r
  have h₂ (σ : Measure (Ambient n)) [IsFiniteMeasure σ] :
      ContDiff ℝ 2 (clockMollifiedNewtonSource σ r) :=
    (contDiff_clockMollifiedNewtonSource hn σ hr).of_le (by simp)
  have h₀ : ContDiff ℝ 2 f₀ := h₂ _
  have h₁ : ContDiff ℝ 2 f₁ := h₂ _
  have h₂' : ContDiff ℝ 2 f₂ := h₂ _
  have h₃ : ContDiff ℝ 2 f₃ := h₂ _
  have he : clockMollifiedGreen U p r = fun y => f₀ y - (f₁ y+f₂ y+f₃ y) :=
    funext fun y => clockMollifiedGreen_source_split hn hU hUb hF hN hFN p y hr
  dsimp only
  rw [he,fderiv_fderiv_sub_real h₀ ((h₁.add h₂').add h₃),
    fderiv_fderiv_add_real (h₁.add h₂') h₃, fderiv_fderiv_add_real h₁ h₂']

end Codimension
