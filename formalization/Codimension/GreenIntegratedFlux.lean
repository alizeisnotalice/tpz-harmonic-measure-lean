module

public import Codimension.GreenBumpApproximation
public import Codimension.HeightFluxLimit
public import Codimension.HeightMeasureDomination
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

/-! Combining the smooth height estimate with Green bump approximation. -/

open ContinuousLinearMap MeasureTheory Set Filter Harmonic
open scoped ENNReal CompactlySupported Convolution Laplacian Topology

namespace Codimension

private theorem volumePreserving_sub_right {n : ℕ} (y : Ambient n) :
    MeasurePreserving (fun x => x - y) volume volume := by
  simpa only [sub_eq_add_neg, add_comm] using
    (measurePreserving_add_left (volume : Measure (Ambient n)) (-y))

private theorem integral_normedBump_translate {n : ℕ} (φ : ContDiffBump (0 : Ambient n))
    (y : Ambient n) : ∫ x, φ.normed volume (x - y) = 1 := by
  have he : MeasurableEmbedding (fun x : Ambient n => x - y) := by
    simpa only [sub_eq_add_neg, Homeomorph.coe_addRight] using
      (Homeomorph.addRight (-y)).measurableEmbedding
  rw [(volumePreserving_sub_right y).integral_comp he, φ.integral_normed]

private theorem integrable_normedBump_translate {n : ℕ} (φ : ContDiffBump (0 : Ambient n))
    (y : Ambient n) : Integrable (fun x => φ.normed volume (x - y)) := by
  have hi := ((φ.contDiff_normed (n := 0)).continuous).integrable_of_hasCompactSupport (μ := volume)
    (φ.hasCompactSupport_normed (μ := (volume : Measure (Ambient n))))
  exact (volumePreserving_sub_right y).integrable_comp_of_integrable hi

private theorem integrable_normedBump_averaged {n : ℕ} (φ : ContDiffBump (0 : Ambient n))
    (σ : Measure (Ambient n)) [IsFiniteMeasure σ] :
    Integrable (fun x => ∫ y, φ.normed volume (x - y) ∂σ) := by
  let f := fun z : Ambient n × Ambient n => φ.normed volume (z.1 - z.2)
  have hf : Measurable f := ((φ.contDiff_normed (n := 0)).continuous.measurable).comp
    (measurable_fst.sub measurable_snd)
  have hi : Integrable f ((volume : Measure (Ambient n)).prod σ) := by
    apply (integrable_prod_iff' hf.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun y => integrable_normedBump_translate φ y), ?_⟩
    have hEq (y : Ambient n) : (∫ x, ‖f (x, y)‖) = 1 := by
      have hnonneg (x : Ambient n) : 0 ≤ f (x, y) := φ.nonneg_normed _
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)]
      exact integral_normedBump_translate φ y
    exact (integrable_const 1).congr (ae_of_all _ (fun y => (hEq y).symm))
  exact hi.integral_prod_left

/-- A continuous positive-height test satisfies the integrated Green flux
estimate once the compact-test integration and mollified Green equation
have been established. -/
theorem green_integrated_flux_continuous_of_mollified_equation {n : ℕ} (hn : 3 ≤ n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {p : Ambient n} (hp : p ∈ D)
    (hzero : ∀ H : Ambient n → ℝ, ContDiff ℝ 2 H → HasCompactSupport H →
      (∫ x, (Δ H) x) = 0)
    (hΔ : ∀ (φ : ContDiffBump (0 : Ambient n)) x,
      (Δ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] occupationGreenDensity D p)) x =
        (∫ y, φ.normed volume (x - y) ∂harmonicMeasure D p) - φ.normed volume (x - p))
    (w : ℝ → ℝ) (hw : Continuous w) (hw₀ : ∀ t, 0 ≤ w t)
    (hwi : IntegrableOn w (Ioi 0)) :
    let G := greenNewton D p
    (∫⁻ x in D \ {p}, ENNReal.ofReal (w (G x) * ‖fderiv ℝ G x‖ ^ 2)) ≤
      ENNReal.ofReal (∫ t in Ioi 0, w t) := by
  let φ := shrinkingGreenBump n
  let V (j : ℕ) := (φ j).normed volume ⋆[lsmul ℝ ℝ, volume] occupationGreenDensity D p
  let G := greenNewton D p
  let σ := harmonicMeasure D p
  have hn₀ : 0 < n := by omega
  let : IsProbabilityMeasure σ := harmonicMeasure_isProbabilityMeasure hn₀ p hD hb
  have hVall j := green_bump_convolution_smooth_compact hn₀ hD hb p (φ j)
  have hV (j : ℕ) : ContDiff ℝ 2 (V j) := (hVall j).1.of_le (by simp)
  change (∫⁻ x in D \ {p}, ENNReal.ofReal (w (G x) * ‖fderiv ℝ G x‖ ^ 2)) ≤ _
  refine height_flux_le_of_pointwise_limit V G hV
    (hD.measurableSet.diff (measurableSet_singleton _)) ?_ ?_ w hw _ ?_
  · intro x hx
    have hmem : x ∈ (frontier D ∪ {p})ᶜ := by
      rintro (hf | he)
      · exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hD) hf hx.1
      · exact hx.2 he
    exact (tendsto_green_bump_convolution_and_fderiv hn hD hb hp hmem).1
  · intro x hx
    have hmem : x ∈ (frontier D ∪ {p})ᶜ := by
      rintro (hf | he)
      · exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hD) hf hx.1
      · exact hx.2 he
    exact (tendsto_green_bump_convolution_and_fderiv hn hD hb hp hmem).2
  · intro j
    have hE : Integrable (fun x => w (V j x) * ‖fderiv ℝ (V j) x‖ ^ 2) := by
      have hD' : Continuous (fderiv ℝ (V j)) := (hV j).continuous_fderiv (by norm_num)
      refine ((hw.comp (hV j).continuous).mul (hD'.norm.pow 2)).integrable_of_hasCompactSupport ?_
      have hc : HasCompactSupport (fun x => ‖fderiv ℝ (V j) x‖ ^ 2) :=
        ((hVall j).2.fderiv (𝕜 := ℝ)).comp_left
          (g := fun v : Ambient n →L[ℝ] ℝ => ‖v‖ ^ 2) (by simp)
      exact hc.mul_left
    rw [← ofReal_integral_eq_lintegral_ofReal hE (ae_of_all _ fun x =>
      mul_nonneg (hw₀ _) (sq_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    exact integrated_flux_smooth_of_integral_laplacian (V j)
      (fun x => ∫ y, (φ j).normed volume (x - y) ∂σ)
      (fun x => (φ j).normed volume (x - p)) (hV j) (hVall j).2
      (green_bump_convolution_nonneg (φ j) D p)
      (integrable_normedBump_averaged (φ j) σ) (integrable_normedBump_translate (φ j) p)
      (fun x => integral_nonneg (fun y => (φ j).nonneg_normed (x - y))) (fun _ => (φ j).nonneg_normed _)
      (integral_normedBump_translate (φ j) p) (hΔ (φ j)) hzero w hw hw₀ hwi

/-- Borel-weight version of the integrated flux estimate. The energy
pushforward is controlled by positive Lebesgue measure on height. -/
theorem green_integrated_flux_borel_of_mollified_equation {n : ℕ} (hn : 3 ≤ n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {p : Ambient n} (hp : p ∈ D)
    (hzero : ∀ H : Ambient n → ℝ, ContDiff ℝ 2 H → HasCompactSupport H →
      (∫ x, (Δ H) x) = 0)
    (hΔ : ∀ (φ : ContDiffBump (0 : Ambient n)) x,
      (Δ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] occupationGreenDensity D p)) x =
        (∫ y, φ.normed volume (x - y) ∂harmonicMeasure D p) - φ.normed volume (x - p))
    (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    let G := greenNewton D p
    (∫⁻ x in D \ {p}, w (G x) * ENNReal.ofReal (‖fderiv ℝ G x‖ ^ 2)) ≤
      ∫⁻ t in Ioi 0, w t := by
  classical
  let G := greenNewton D p
  let U := D \ {p}
  let e (x : Ambient n) := ENNReal.ofReal (‖fderiv ℝ G x‖ ^ 2)
  let g := U.piecewise G (fun _ => 0)
  let L := U.piecewise e (fun _ => 0)
  let μ := Measure.map g ((volume.restrict U).withDensity L)
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  have hU : IsOpen U := hD.sdiff isClosed_singleton
  have hsub : U ⊆ (frontier D ∪ {p})ᶜ := by
    rintro x ⟨hx, hpole⟩ (hf | he)
    · exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hD) hf hx
    · exact hpole he
  have hG : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G U :=
    (contDiffOn_infty_greenNewton_off_frontier (show 0 < n by omega) hD hb hp).mono hsub
  have he : ContinuousOn e U := ENNReal.continuous_ofReal.comp_continuousOn
    (((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hG).2.continuousOn.norm.pow 2)
  have hg : Measurable g :=
    hG.continuousOn.measurable_piecewise continuousOn_const hU.measurableSet
  have hL : Measurable L := he.measurable_piecewise continuousOn_const hU.measurableSet
  have hpush (w' : ℝ → ℝ≥0∞) (hw' : Measurable w') :
      (∫⁻ t, w' t ∂μ) = ∫⁻ x in U, w' (G x) * e x := by
    change (∫⁻ t, w' t ∂Measure.map g ((volume.restrict U).withDensity L)) = _
    rw [lintegral_map hw' hg]
    have hm : Measurable (fun x => w' (g x)) := hw'.comp hg
    rw [lintegral_withDensity_eq_lintegral_mul _ hL hm]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    change L x * w' (g x) = w' (G x) * e x
    rw [show L x = e x from piecewise_eq_of_mem _ _ _ hx,
      show g x = G x from piecewise_eq_of_mem _ _ _ hx, mul_comm]
  have hμ : μ ≤ ν := by
    apply measure_le_of_nonneg_compactlySupported_lintegral
    intro f hf
    have hfi : IntegrableOn (fun t => f t) (Ioi 0) := f.integrable
    have hm : Measurable (fun t => ENNReal.ofReal (f t)) :=
      f.continuous.measurable.ennreal_ofReal
    change (∫⁻ t, ENNReal.ofReal (f t) ∂μ) ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f t)
    rw [hpush _ hm, ← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf)]
    calc
      _ = ∫⁻ x in U, ENNReal.ofReal (f (G x) * ‖fderiv ℝ G x‖ ^ 2) := by
        apply lintegral_congr
        intro x
        rw [ENNReal.ofReal_mul (hf _)]
      _ ≤ _ := green_integrated_flux_continuous_of_mollified_equation hn hD hb hp hzero hΔ
        f f.continuous hf hfi
  change (∫⁻ x in U, w (G x) * e x) ≤ ∫⁻ t, w t ∂ν
  rw [← hpush _ hw]
  exact lintegral_mono' hμ le_rfl

end Codimension
