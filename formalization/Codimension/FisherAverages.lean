module

public import Codimension.CompactFisherDissipation
public import Codimension.IntegratedDeBruijn
public import Codimension.FisherTime
public import Codimension.FisherGradient
public import Codimension.FrostmanGaussian
import Mathlib.Tactic

@[expose] public section

/-! Time-averaged compact-source de Bruijn and Fisher dissipation identities. -/

open MeasureTheory Filter Set
open scoped Interval Laplacian Topology NNReal ENNReal

namespace Codimension

/-- The logarithmic length of the manuscript time slab `[a,1]`. -/
noncomputable def fisherSlabLength (a : ℝ) : ℝ := Real.log (1 / a)

/-- The time-averaged Fisher information on the slab `[a,1]`. -/
noncomputable def fisherSlabAverage {n : ℕ} (μ : Measure (Ambient n)) (a : ℝ) : ℝ :=
  (∫ v in a..1, ∫ x : Ambient n, fisherDensity (gaussianConvolution μ v) x) /
    fisherSlabLength a

/-- The time-averaged Hessian-energy dissipation on the slab `[a,1]`. -/
noncomputable def hessianEnergySlabAverage {n : ℕ} (μ : Measure (Ambient n)) (a : ℝ) : ℝ :=
  (∫ v in a..1, v * ∫ x : Ambient n,
    gaussianConvolution μ v x * logHessianEnergy (gaussianConvolution μ v) x) /
    fisherSlabLength a

private theorem fisherDensity_eq_gaussian_density_mul_sq_gradient_log
    {n : ℕ} (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {v : ℝ} (hv : 0 < v) (x : Ambient n) :
    fisherDensity (gaussianConvolution μ v) x = gaussianConvolution μ v x *
      ‖gradient (fun z => Real.log (gaussianConvolution μ v z)) x‖ ^ 2 := by
  let ρ := gaussianConvolution μ v
  have hpos : 0 < ρ x := gaussianConvolution_pos μ hμ hv x
  have hderiv := hasFDerivAt_gaussianConvolution_of_finite μ hv x
  have hnorm (f : Ambient n → ℝ) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
    rw [← toDual_gradient (𝕜 := ℝ), (InnerProductSpace.toDual ℝ (Ambient n)).norm_map]
  rw [fisherDensity, hnorm, hnorm, (hderiv.log hpos.ne').fderiv]
  rw [← hderiv.fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  dsimp only [ρ] at hpos ⊢
  field_simp [hpos.ne']

/-- The real integrated Fisher density agrees with the `ℝ≥0∞` Fisher
information whenever the source is compact and nonzero. -/
theorem integratedGaussianFisher_eq_toReal_gaussianFisherInformation
    {n : ℕ} (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {v R : ℝ} (hv : 0 < v)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    (∫ x : Ambient n, fisherDensity (gaussianConvolution μ v) x) =
      (gaussianFisherInformation μ v).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae]
  · rw [gaussianFisherInformation_eq_gradient_lintegral]
    apply congrArg ENNReal.toReal
    apply lintegral_congr
    intro x
    rw [fisherDensity_eq_gaussian_density_mul_sq_gradient_log μ hμ hv x]
  · exact ae_of_all _ fun x => div_nonneg (sq_nonneg _) (gaussianConvolution_pos μ hμ hv x).le
  · exact (contDiff_two_gaussianFisherDensity μ hμ hv hsupp).continuous.aestronglyMeasurable

/-- The real Fisher integral inherits the probability-source `n / v` bound
from the `ℝ≥0∞` Fisher-information estimate. -/
theorem integratedGaussianFisher_le_dimension_div_time
    {n : ℕ} (μ : Measure (Ambient n)) [IsProbabilityMeasure μ]
    {v R : ℝ} (hv : 0 < v)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    (∫ x : Ambient n, fisherDensity (gaussianConvolution μ v) x) ≤ (n : ℝ) / v := by
  have hμ : μ ≠ 0 := Measure.measure_univ_ne_zero.mp (by simp)
  rw [integratedGaussianFisher_eq_toReal_gaussianFisherInformation μ hμ hv hsupp]
  let w : ℝ≥0 := ⟨v, hv.le⟩
  have hw : w ≠ 0 := by
    intro hw
    have : v = 0 := by
      have hz := congrArg NNReal.toReal hw
      dsimp [w] at hz
      exact hz
    exact hv.ne' this
  have h := gaussianFisherInformation_le μ hw
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  change (gaussianFisherInformation μ (w : ℝ)).toReal ≤ (n : ℝ) / (w : ℝ)
  have hratio : 0 ≤ (n : ℝ) / (w : ℝ) := by positivity
  have hre : (ENNReal.ofReal ((n : ℝ) / (w : ℝ))).toReal = (n : ℝ) / (w : ℝ) :=
    ENNReal.toReal_ofReal hratio
  rw [← hre]
  exact ht

/-- Equivalently, the Fisher information has the scale-invariant bound
`v I(v) ≤ n` for probability sources. -/
theorem time_mul_integratedGaussianFisher_le_dimension
    {n : ℕ} (μ : Measure (Ambient n)) [IsProbabilityMeasure μ]
    {v R : ℝ} (hv : 0 < v)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    v * (∫ x : Ambient n, fisherDensity (gaussianConvolution μ v) x) ≤ n := by
  have h := integratedGaussianFisher_le_dimension_div_time μ hv hsupp
  calc
    _ ≤ v * ((n : ℝ) / v) := mul_le_mul_of_nonneg_left h hv.le
    _ = n := by field_simp [hv.ne']

/-- On every compact positive time interval, the first de Bruijn identity
integrates to the entropy drop. -/
theorem compactSource_entropy_increment_from_fisher
    {n : ℕ} (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    let I : ℝ → ℝ := fun t => ∫ x : Ambient n,
      fisherDensity (gaussianConvolution μ t) x
    let Ent : ℝ → ℝ := fun t => ∫ x : Ambient n,
      gaussianConvolution μ t x * Real.log (gaussianConvolution μ t x)
    (∫ t in a..1, I t) = 2 * (Ent a - Ent 1) := by
  dsimp only
  let I : ℝ → ℝ := fun t => ∫ x : Ambient n,
    fisherDensity (gaussianConvolution μ t) x
  let Ent : ℝ → ℝ := fun t => ∫ x : Ambient n,
    gaussianConvolution μ t x * Real.log (gaussianConvolution μ t x)
  have hIderiv (t : ℝ) (ht : t ∈ uIcc a 1) :
      HasDerivAt I (-(∫ x : Ambient n, gaussianConvolution μ t x *
        logHessianEnergy (gaussianConvolution μ t) x)) t := by
    have ht' : t ∈ Icc a 1 := by simpa only [uIcc_of_le ha1] using ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht'.1
    simpa only [I] using
      hasDerivAt_integratedGaussianFisher_eq_neg_hessianEnergy_of_compactSource
        μ hμ ht0 hR hsupp
  have hIcont : ContinuousOn I (uIcc a 1) := fun t ht =>
    (hIderiv t ht).continuousAt.continuousWithinAt
  have hIint : IntervalIntegrable I volume a 1 := hIcont.intervalIntegrable
  have hEderiv (t : ℝ) (ht : t ∈ uIcc a 1) :
      HasDerivAt (fun s => -Ent s) (I t / 2) t := by
    have ht' : t ∈ Icc a 1 := by simpa only [uIcc_of_le ha1] using ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht'.1
    have h := hasDerivAt_gaussianEntropyIntegral_eq_neg_half_fisher_of_compactSource
      μ hμ ht0 hR hsupp
    change HasDerivAt (-(fun s => ∫ x : Ambient n,
      gaussianConvolution μ s x * Real.log (gaussianConvolution μ s x)))
      ((∫ x : Ambient n, ‖gradient (gaussianConvolution μ t) x‖ ^ 2 /
        gaussianConvolution μ t x) / 2) t
    convert h.neg using 1 <;> ring
  have h := entropy_increment_from_fisher hEderiv hIint
  change (∫ t in a..1, I t) = 2 * (Ent a - Ent 1)
  linarith

/-- The dissipation density is integrable in time on `[a,1]`, and so is its
time-weighted version.  The proof uses monotonicity of negative Fisher information. -/
theorem compactSource_intervalIntegrable_hessianEnergy
    {n : ℕ} (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    let J : ℝ → ℝ := fun t => ∫ x : Ambient n,
      gaussianConvolution μ t x * logHessianEnergy (gaussianConvolution μ t) x
    IntervalIntegrable J volume a 1 ∧
      IntervalIntegrable (fun t => t * J t) volume a 1 := by
  dsimp only
  let I : ℝ → ℝ := fun t => ∫ x : Ambient n,
    fisherDensity (gaussianConvolution μ t) x
  let J : ℝ → ℝ := fun t => ∫ x : Ambient n,
    gaussianConvolution μ t x * logHessianEnergy (gaussianConvolution μ t) x
  have hIderiv (t : ℝ) (ht : 0 < t) : HasDerivAt I (-J t) t := by
    simpa only [I, J] using
      hasDerivAt_integratedGaussianFisher_eq_neg_hessianEnergy_of_compactSource
        μ hμ ht hR hsupp
  have hJnonneg (t : ℝ) (ht : 0 < t) : 0 ≤ J t := by
    apply integral_nonneg
    intro x
    apply mul_nonneg (gaussianConvolution_pos μ hμ ht x).le
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hJint : IntervalIntegrable J volume a 1 := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := -I)
    · intro t ht
      have ht' : t ∈ Icc a 1 := by simpa only [uIcc_of_le ha1] using ht
      have ht0 : 0 < t := lt_of_lt_of_le ha ht'.1
      exact ((hIderiv t ht0).neg.continuousAt).continuousWithinAt
    · intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le ha (by simpa [min_eq_left ha1, max_eq_right ha1] using ht.1.le)
      simpa only [neg_neg] using (hIderiv t ht0).neg
    · intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le ha (by simpa [min_eq_left ha1, max_eq_right ha1] using ht.1.le)
      exact hJnonneg t ht0
  refine ⟨hJint, ?_⟩
  exact hJint.continuousOn_mul continuousOn_id

/-- Integrating Fisher dissipation gives the exact time-weighted identity of
Section 3 for a compact source. -/
theorem compactSource_fisher_dissipation_time_identity
    {n : ℕ} (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    let I : ℝ → ℝ := fun t => ∫ x : Ambient n,
      fisherDensity (gaussianConvolution μ t) x
    let J : ℝ → ℝ := fun t => ∫ x : Ambient n,
      gaussianConvolution μ t x * logHessianEnergy (gaussianConvolution μ t) x
    (∫ t in a..1, t * J t) = a * I a - I 1 + ∫ t in a..1, I t := by
  dsimp only
  let I : ℝ → ℝ := fun t => ∫ x : Ambient n,
    fisherDensity (gaussianConvolution μ t) x
  let J : ℝ → ℝ := fun t => ∫ x : Ambient n,
    gaussianConvolution μ t x * logHessianEnergy (gaussianConvolution μ t) x
  have hderiv (t : ℝ) (ht : t ∈ uIcc a 1) : HasDerivAt I (-J t) t := by
    have ht' : t ∈ Icc a 1 := by simpa only [uIcc_of_le ha1] using ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht'.1
    simpa only [I, J] using
      hasDerivAt_integratedGaussianFisher_eq_neg_hessianEnergy_of_compactSource
        μ hμ ht0 hR hsupp
  have hIcont : ContinuousOn I (uIcc a 1) := fun t ht =>
    (hderiv t ht).continuousAt.continuousWithinAt
  have hI : IntervalIntegrable I volume a 1 := hIcont.intervalIntegrable
  have hJ := compactSource_intervalIntegrable_hessianEnergy μ hμ ha ha1 hR hsupp
  simpa only [I, J, one_mul] using fisher_dissipation_time_identity hderiv hI hJ.2

/-- The manuscript's averaged Hessian-energy estimate.  The compact-source
identity and the endpoint Fisher bound give `q ≤ d + n/L`. -/
theorem compactProbability_hessianEnergySlabAverage_le_fisherSlabAverage_add_dimension_div_length
    {n : ℕ} (μ : Measure (Ambient n)) [IsProbabilityMeasure μ]
    {a R : ℝ} (ha : 0 < a) (ha1 : a < 1) (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    hessianEnergySlabAverage μ a ≤ fisherSlabAverage μ a + n / fisherSlabLength a := by
  have hμ : μ ≠ 0 := Measure.measure_univ_ne_zero.mp (by simp)
  have ha1' : a ≤ 1 := ha1.le
  have hL : 0 < fisherSlabLength a := by
    rw [fisherSlabLength]
    exact Real.log_pos (one_lt_one_div ha ha1)
  let I : ℝ → ℝ := fun t => ∫ x : Ambient n,
    fisherDensity (gaussianConvolution μ t) x
  let J : ℝ → ℝ := fun t => ∫ x : Ambient n,
    gaussianConvolution μ t x * logHessianEnergy (gaussianConvolution μ t) x
  have hI1 : 0 ≤ I 1 := by
    apply integral_nonneg
    intro x
    exact div_nonneg (sq_nonneg _) (gaussianConvolution_pos μ hμ one_pos x).le
  have hend : a * I a ≤ n := by
    simpa only [I] using time_mul_integratedGaussianFisher_le_dimension μ ha hsupp
  have hid := compactSource_fisher_dissipation_time_identity μ hμ ha ha1' hR hsupp
  have hmain : (∫ t in a..1, t * J t) ≤ (∫ t in a..1, I t) + n := by
    rw [show (∫ t in a..1, t * J t) = a * I a - I 1 + ∫ t in a..1, I t by
      simpa only [I, J] using hid]
    linarith
  unfold hessianEnergySlabAverage fisherSlabAverage
  change (∫ t in a..1, t * J t) / fisherSlabLength a ≤
    (∫ t in a..1, I t) / fisherSlabLength a + n / fisherSlabLength a
  apply (div_le_iff₀ hL).2
  calc
    _ ≤ (∫ t in a..1, I t) + n := hmain
    _ = ((∫ t in a..1, I t) / fisherSlabLength a + n / fisherSlabLength a) *
        fisherSlabLength a := by field_simp [hL.ne']

/-- The Frostman entropy estimate implies the manuscript's averaged Fisher
bound `d ≤ n - s + O(1)/L`, with an explicit existential constant. -/
theorem compactFrostman_uniform_fisherSlabAverage_bound
    {n : ℕ} (μ : Measure (Ambient n)) [IsProbabilityMeasure μ]
    {s R : ℝ} (hs : 0 ≤ s) (hFrost : IsFrostman s μ) (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℝ}, 0 < a → a < 1 →
      fisherSlabAverage μ a ≤ (n : ℝ) - s + C / fisherSlabLength a := by
  have hμ : μ ≠ 0 := Measure.measure_univ_ne_zero.mp (by simp)
  obtain ⟨M, hM⟩ := exists_integral_gaussianEntropy_le_frostman_log μ hμ hs hFrost hR hsupp
  let Ent : ℝ → ℝ := fun t => ∫ x : Ambient n,
    gaussianConvolution μ t x * Real.log (gaussianConvolution μ t x)
  let C : ℝ := max 0 (2 * (M - Ent 1))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro a ha ha1
  have ha1' : a ≤ 1 := ha1.le
  have hL : 0 < fisherSlabLength a := by
    rw [fisherSlabLength]
    exact Real.log_pos (one_lt_one_div ha ha1)
  have hmass : μ.real univ = 1 := by simp [Measure.real]
  have henta : Ent a ≤ M + ((s - (n : ℝ)) / 2) * Real.log a := by
    rw [hmass] at hM
    simpa only [Ent, one_mul] using hM a ha
  have hid := compactSource_entropy_increment_from_fisher μ hμ ha ha1' hR hsupp
  unfold fisherSlabAverage
  change (∫ t in a..1, ∫ x : Ambient n,
    fisherDensity (gaussianConvolution μ t) x) / fisherSlabLength a ≤ _
  apply (div_le_iff₀ hL).2
  have hraw : (∫ t in a..1, ∫ x : Ambient n,
      fisherDensity (gaussianConvolution μ t) x) ≤ ((n : ℝ) - s) * fisherSlabLength a + C := by
    rw [show (∫ t in a..1, ∫ x : Ambient n,
      fisherDensity (gaussianConvolution μ t) x) = 2 * (Ent a - Ent 1) by
      simpa only [Ent] using hid]
    rw [fisherSlabLength, one_div, Real.log_inv]
    linarith [le_max_right 0 (2 * (M - Ent 1))]
  convert hraw using 1
  field_simp [hL.ne']

theorem compactFrostman_fisherSlabAverage_le_dimension_sub_frostman_add_const_div_length
    {n : ℕ} (μ : Measure (Ambient n)) [IsProbabilityMeasure μ]
    {s a R : ℝ} (hs : 0 ≤ s) (hFrost : IsFrostman s μ)
    (ha : 0 < a) (ha1 : a < 1) (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    ∃ C : ℝ, fisherSlabAverage μ a ≤ (n : ℝ) - s + C / fisherSlabLength a := by
  obtain ⟨C,_,hC⟩ := compactFrostman_uniform_fisherSlabAverage_bound μ hs hFrost hR hsupp
  exact ⟨C,hC ha ha1⟩

end Codimension
