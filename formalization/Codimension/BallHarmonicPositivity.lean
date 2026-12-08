module

public import Codimension.BallHarmonicMean
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic

@[expose] public section

/-! The effect of sphere support on the harmonic mean identity. -/

open Filter MeasureTheory Set Harmonic InnerProductSpace
open scoped ENNReal Topology

namespace Codimension

/-- A nonnegative harmonic function whose value at the center is zero
vanishes at each support point of the centered ball exit law. -/
theorem eq_zero_of_mem_ball_exit_support {n : ℕ} (hn : 0 < n)
    {x y : Ambient n} {r R : ℝ} (hr : 0 < r) (hrR : r < R) {U : Set (Ambient n)}
    (hU : IsOpen U) (hball : Metric.closedBall x R ⊆ U) {f : Ambient n → ℝ}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U) (hf₀ : ∀ z ∈ U, 0 ≤ f z)
    (hh : HarmonicOnNhd f (Metric.ball x r)) (hzero : f x = 0) (hy : y ∈ U)
    (hs : y ∈ (harmonicMeasure (Metric.ball x r) x).support) :
    f y = 0 := by
  let B := Metric.ball x r
  let σ := harmonicMeasure B x
  let : IsProbabilityMeasure σ := harmonicMeasure_isProbabilityMeasure hn x
    Metric.isOpen_ball Metric.isBounded_ball
  have hfront : ∀ᵐ z ∂σ, z ∈ frontier B :=
    ae_iff.mpr (harmonicMeasure_frontier_compl Metric.isOpen_ball (Metric.mem_ball_self hr))
  have hsub : frontier B ⊆ Metric.closedBall x R :=
    frontier_subset_closure.trans (closure_minimal
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrR.le))
      Metric.isClosed_closedBall)
  have hfi : Integrable f σ := by
    have hI : IntegrableOn f (Metric.closedBall x R) σ :=
      (hf.continuousOn.mono hball).integrableOn_compact (isCompact_closedBall x R)
    have hσ : σ.restrict (Metric.closedBall x R) = σ :=
      Measure.restrict_eq_self_of_ae_mem (hfront.mono fun _ hz => hsub hz)
    simpa only [IntegrableOn, hσ] using hI
  have hnonneg : 0 ≤ᵐ[σ] f := hfront.mono fun z hz => hf₀ z (hball (hsub hz))
  have hmean := integral_harmonicMeasure_ball_eq_of_harmonic hn hr hrR hU hball hf hh
  change (∫ z, f z ∂σ) = f x at hmean
  by_contra hne
  have hpos : 0 < f y := lt_of_le_of_ne (hf₀ y hy) (Ne.symm hne)
  have hc : ContinuousAt f y := (hf.continuousOn y hy).continuousAt (hU.mem_nhds hy)
  have hnhds : {z | 0 < f z} ∈ 𝓝 y := hc.tendsto (Ioi_mem_nhds hpos)
  have hsupp : 0 < σ (Function.support f) := by
    refine (Measure.mem_support_iff_forall y |>.mp hs) _ ?_
    exact Filter.mem_of_superset hnhds (fun _ h => h.ne')
  have hposInt := (integral_pos_iff_support_of_nonneg_ae hnonneg hfi).mpr hsupp
  linarith

/-- If every centered sphere lies in the support of its ball exit law, the
zero set of a smooth nonnegative harmonic function is open. -/
theorem isOpen_zeroSet_of_sphere_exit_support {n : ℕ} (hn : 0 < n)
    (hSphere : ∀ (x : Ambient n) (r : ℝ), 0 < r →
      Metric.sphere x r ⊆ (harmonicMeasure (Metric.ball x r) x).support)
    {U : Set (Ambient n)} (hU : IsOpen U) {f : Ambient n → ℝ}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U) (hf₀ : ∀ z ∈ U, 0 ≤ f z)
    (hh : HarmonicOnNhd f U) :
    IsOpen (U ∩ f ⁻¹' {0}) := by
  refine Metric.isOpen_iff.mpr fun x hx => ?_
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU x hx.1
  refine ⟨R / 2, half_pos hR, ?_⟩
  intro y hy
  have hyU : y ∈ U := hRU (Metric.ball_subset_ball (half_le_self hR.le) hy)
  refine ⟨hyU, ?_⟩
  change f y = 0
  have hzero : f x = 0 := hx.2
  rcases eq_or_ne y x with rfl | hne
  · exact hzero
  let r := dist y x
  have hr : 0 < r := dist_pos.mpr hne
  have hr' : r < R / 2 := hy
  have hsmall : Metric.closedBall x (R / 2) ⊆ U := by
    intro z hz
    exact hRU (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hR)))
  have hmono : Metric.ball x r ⊆ U :=
    Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall hr'.le).trans hsmall)
  have hsr : y ∈ Metric.sphere x r := Metric.mem_sphere.mpr rfl
  exact eq_zero_of_mem_ball_exit_support hn hr hr' hU hsmall hf hf₀
    (hh.mono hmono) hzero hyU (hSphere x r hr hsr)

/-- A harmonic test separating the center from the complement of a
spherical cap forces positive exit mass on that cap. -/
theorem harmonicMeasure_ball_pos_of_harmonic_test {n : ℕ} (hn : 0 < n)
    {x : Ambient n} {r R : ℝ} (hr : 0 < r) (hrR : r < R) {U : Set (Ambient n)}
    (hU : IsOpen U) (hball : Metric.closedBall x R ⊆ U) {f : Ambient n → ℝ}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U)
    (hh : HarmonicOnNhd f (Metric.ball x r)) {A : Set (Ambient n)} {c : ℝ}
    (hsep : ∀ z ∈ Metric.sphere x r, z ∉ A → f z ≤ c) (hc : c < f x) :
    0 < harmonicMeasure (Metric.ball x r) x A := by
  let σ := harmonicMeasure (Metric.ball x r) x
  let : IsProbabilityMeasure σ := harmonicMeasure_isProbabilityMeasure hn x
    Metric.isOpen_ball Metric.isBounded_ball
  have hae : ∀ᵐ z ∂σ, z ∈ Metric.sphere x r :=
    (ae_iff.mpr (harmonicMeasure_frontier_compl Metric.isOpen_ball (Metric.mem_ball_self hr))).mono
      (fun _ hz => Metric.frontier_ball_subset_sphere hz)
  have hfi : Integrable f σ := by
    have hI : IntegrableOn f (Metric.closedBall x R) σ :=
      (hf.continuousOn.mono hball).integrableOn_compact (isCompact_closedBall x R)
    have hσ : σ.restrict (Metric.closedBall x R) = σ :=
      Measure.restrict_eq_self_of_ae_mem (hae.mono fun z hz =>
        Metric.mem_closedBall.mpr ((Metric.mem_sphere.mp hz).le.trans hrR.le))
    simpa only [IntegrableOn, hσ] using hI
  by_contra hnot
  have hzero : σ A = 0 := le_antisymm (le_of_not_gt hnot) bot_le
  have hoa : ∀ᵐ z ∂σ, z ∉ A := by
    rwa [ae_iff, show {z : Ambient n | ¬ z ∉ A} = A by ext z; simp]
  have hb : ∀ᵐ z ∂σ, f z ≤ c := (hae.and hoa).mono fun z hz => hsep z hz.1 hz.2
  have hi : (∫ z, f z ∂σ) ≤ ∫ _ : Ambient n, c ∂σ :=
    integral_mono_ae hfi (integrable_const c) hb
  have hm : (∫ z, f z ∂σ) = f x :=
    integral_harmonicMeasure_ball_eq_of_harmonic hn hr hrR hU hball hf hh
  rw [hm, integral_const, probReal_univ, one_smul] at hi
  exact (not_le_of_gt hc) hi

end Codimension
