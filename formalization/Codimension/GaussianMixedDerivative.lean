module

public import Codimension.GaussianConvolutionHeat
import Codimension.LaplacianProduct
import Codimension.LaplacianTranslateReflect
import Codimension.ParametricLaplacian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

@[expose] public section

/-! Pointwise commutation formula for the time and spatial derivatives of the
Gaussian kernel and its finite-source convolution. -/

open MeasureTheory Filter Set
open scoped Laplacian RealInnerProductSpace Topology

namespace Codimension

/-- The time derivative of the translated spatial Gaussian derivative. -/
noncomputable def gaussianHeatKernelSpatialTimeDeriv {n : ℕ} (t : ℝ)
    (x y : Ambient n) : Ambient n →L[ℝ] ℝ :=
  (gaussianHeatKernel n t (x - y) / t ^ 2 -
      gaussianHeatKernelTimeDeriv t (x - y) / t) • innerSL ℝ (x - y)

/-- At positive time, differentiating the translated spatial Gaussian
derivative in time gives the displayed closed form. -/
theorem hasDerivAt_gaussianHeatKernelSpatialDeriv_time {n : ℕ} {t : ℝ}
    (ht : 0 < t) (x y : Ambient n) :
    HasDerivAt (fun s => gaussianHeatKernelSpatialDeriv s x y)
      (gaussianHeatKernelSpatialTimeDeriv t x y) t := by
  have hK := hasDerivAt_gaussianHeatKernel_time ht (x - y)
  have hcoeff := hK.neg.div (hasDerivAt_id t) ht.ne'
  have hcoeff₀ : HasDerivAt
      (fun s => -gaussianHeatKernel n s (x - y) / s)
      ((-(gaussianHeatKernel n t (x - y) *
          (‖x - y‖ ^ 2 / (2 * t ^ 2) - (n : ℝ) / (2 * t))) * t -
          (-gaussianHeatKernel n t (x - y)) * 1) / t ^ 2) t := by
    convert hcoeff using 1
    · funext s
      simp
    · simp
  have hform :
      (-(gaussianHeatKernel n t (x - y) *
          (‖x - y‖ ^ 2 / (2 * t ^ 2) - (n : ℝ) / (2 * t))) * t -
          (-gaussianHeatKernel n t (x - y)) * 1) / t ^ 2 =
        gaussianHeatKernel n t (x - y) / t ^ 2 -
          gaussianHeatKernelTimeDeriv t (x - y) / t := by
    rw [gaussianHeatKernelTimeDeriv]
    field_simp [ht.ne']
    ring
  rw [hform] at hcoeff₀
  simpa only [gaussianHeatKernelSpatialDeriv, gaussianHeatKernelSpatialTimeDeriv] using
    hcoeff₀.smul_const (innerSL ℝ (x - y))

/-- The same mixed kernel is obtained by first differentiating the Gaussian
in time and then taking its spatial Frechet derivative. -/
theorem hasFDerivAt_gaussianHeatKernelTimeDeriv {n : ℕ} {t : ℝ} (ht : 0 < t)
    (z : Ambient n) :
    HasFDerivAt (gaussianHeatKernelTimeDeriv t)
      ((gaussianHeatKernel n t z / t ^ 2 -
        gaussianHeatKernelTimeDeriv t z / t) • innerSL ℝ z) z := by
  let q : Ambient n → ℝ := fun w => ‖w‖ ^ 2 / (2 * t ^ 2) - (n : ℝ) / (2 * t)
  have hq : HasFDerivAt q ((1 / t ^ 2) • innerSL ℝ z) z := by
    have h := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul
      (1 / (2 * t ^ 2))).sub_const ((n : ℝ) / (2 * t))
    convert h using 1
    · funext w
      simp only [q]
      ring
    · ext w
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
      ring
  have hp := hasFDerivAt_gaussianHeatKernel ht z
  have hprod := hp.mul hq
  have hfun : gaussianHeatKernelTimeDeriv t = fun w => gaussianHeatKernel n t w * q w := by
    funext w
    rfl
  rw [hfun]
  convert hprod using 1
  ext w
  simp only [q, smul_apply, smul_eq_mul, add_apply, innerSL_apply_apply]
  field_simp [ht.ne']
  ring

theorem laplacian_gaussianHeatKernelSpatialDeriv_apply {n : ℕ} {t : ℝ}
    (ht : 0 < t) (x y h : Ambient n) :
    (Δ (fun z => gaussianHeatKernelSpatialDeriv t z y h)) x =
      2 * gaussianHeatKernelSpatialTimeDeriv t x y h := by
  let f : Ambient n → ℝ := fun z => gaussianHeatKernel n t (z - y)
  let g : Ambient n → ℝ := fun z => inner ℝ (z - y) h
  have hf : ContDiff ℝ 2 f := by
    have hquad : ContDiff ℝ 2 (fun z : Ambient n =>
        (-1 / (2 * t)) • ‖z - y‖ ^ 2) :=
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).const_smul
        (-1 / (2 * t))
    have hexp := hquad.exp
    let P : ℝ := (2 * Real.pi * t) ^ (-((n : ℝ) / 2))
    have hfun : f = fun z => P * Real.exp ((-1 / (2 * t)) * ‖z - y‖ ^ 2) := by
      funext z
      dsimp [f, P, gaussianHeatKernel]
      congr 2
      field_simp [ht.ne']
    rw [hfun]
    simpa only [smul_eq_mul] using contDiff_const.mul hexp
  have hg : ContDiff ℝ 2 g := by
    exact (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
  have hfd : fderiv ℝ f x = gaussianHeatKernelSpatialDeriv t x y :=
    (hasFDerivAt_gaussianHeatKernel_translate ht x y).fderiv
  have hgd : fderiv ℝ g x = innerSL ℝ h := by
    let ℓ : Ambient n →L[ℝ] ℝ := innerSL ℝ h
    have hderiv : HasFDerivAt (fun z : Ambient n => ℓ z - ℓ y) ℓ x :=
      ℓ.hasFDerivAt.sub_const (ℓ y)
    have heq : g = fun z : Ambient n => ℓ z - ℓ y := by
      funext z
      simp only [g, ℓ, innerSL_apply_apply]
      rw [inner_sub_left, real_inner_comm z h, real_inner_comm y h]
    rw [heq]
    exact hderiv.fderiv
  have hglap : (Δ g) x = 0 := by
    let ℓ : Ambient n →L[ℝ] ℝ := innerSL ℝ h
    have heq : g = fun z : Ambient n => ℓ z - ℓ y := by
      funext z
      simp only [g, ℓ, innerSL_apply_apply]
      rw [inner_sub_left, real_inner_comm z h, real_inner_comm y h]
    rw [heq]
    have hlin : (Δ (fun z : Ambient n => ℓ z)) x = 0 := by
      have hfderiv : fderiv ℝ (fun z : Ambient n => ℓ z) = fun _ => ℓ := by
        funext z
        exact ℓ.hasFDerivAt.fderiv
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
        (fun z : Ambient n => ℓ z) (EuclideanSpace.basisFun (Fin n) ℝ)]
      simp_rw [iteratedFDeriv_two_apply, hfderiv]
      simp
    calc
      _ = (Δ (fun z : Ambient n => ℓ z)) x - Δ (fun _ : Ambient n => ℓ y) x :=
        ℓ.contDiff.contDiffAt.laplacian_sub contDiffAt_const
      _ = 0 := by rw [hlin, InnerProductSpace.laplacian_const]; simp
  have hflap : (Δ f) x = (Δ (gaussianHeatKernel n t)) (x - y) := by
    dsimp [f]
    exact laplacian_sub_const (gaussianHeatKernel n t) y x
  have hsum :
      (∑ i : Fin n, (fderiv ℝ f x) (EuclideanSpace.basisFun (Fin n) ℝ i) *
        (fderiv ℝ g x) (EuclideanSpace.basisFun (Fin n) ℝ i)) =
      (-gaussianHeatKernel n t (x - y) / t) * inner ℝ (x - y) h := by
    rw [hfd, hgd]
    simp only [gaussianHeatKernelSpatialDeriv, smul_apply, smul_eq_mul,
      innerSL_apply_apply]
    rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_inner_mul_inner (x - y) h,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm h]
    ring
  have hrepr : (fun z => gaussianHeatKernelSpatialDeriv t z y h) =
      (-1 / t) • fun z => f z * g z := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, f, g, gaussianHeatKernelSpatialDeriv,
      smul_apply, innerSL_apply_apply]
    rw [real_inner_comm]
    ring
  rw [hrepr, InnerProductSpace.laplacian_smul (-1 / t) (hf.mul hg).contDiffAt,
    smul_eq_mul, laplacian_mul_l2 f g hf hg, hglap, hflap,
    laplacian_gaussianHeatKernel ht, hsum]
  simp only [gaussianHeatKernelSpatialTimeDeriv, smul_apply, smul_eq_mul]
  dsimp [f, g]
  rw [gaussianHeatKernelTimeDeriv]
  field_simp [ht.ne']
  ring

/-- The fixed-direction spatial Gaussian derivative is jointly `C²` in the
observation and source variables. -/
theorem contDiff_uncurry_gaussianHeatKernelSpatialDeriv_apply {n : ℕ} {t : ℝ}
    (ht : 0 < t) (h : Ambient n) :
    ContDiff ℝ 2 (Function.uncurry fun z y => gaussianHeatKernelSpatialDeriv t z y h) := by
  let q : Ambient n × Ambient n → Ambient n := fun p => p.1 - p.2
  have hq : ContDiff ℝ 2 q := contDiff_fst.sub contDiff_snd
  have hquad : ContDiff ℝ 2 (fun p : Ambient n × Ambient n =>
      (-1 / (2 * t)) • ‖q p‖ ^ 2) :=
    ((contDiff_norm_sq ℝ).comp hq).const_smul (-1 / (2 * t))
  have hkernel : ContDiff ℝ 2 (fun p : Ambient n × Ambient n =>
      gaussianHeatKernel n t (q p)) := by
    let P : ℝ := (2 * Real.pi * t) ^ (-((n : ℝ) / 2))
    have hform : (fun p : Ambient n × Ambient n => gaussianHeatKernel n t (q p)) =
        fun p => P * Real.exp ((-1 / (2 * t)) * ‖q p‖ ^ 2) := by
      funext p
      dsimp [P, q, gaussianHeatKernel]
      congr 2
      field_simp [ht.ne']
    rw [hform]
    simpa only [smul_eq_mul] using contDiff_const.mul hquad.exp
  have hlinear : ContDiff ℝ 2 (fun p : Ambient n × Ambient n => inner ℝ (q p) h) :=
    hq.inner ℝ contDiff_const
  have hform : (Function.uncurry fun z y => gaussianHeatKernelSpatialDeriv t z y h) =
      fun p : Ambient n × Ambient n => (-1 / t) *
        (gaussianHeatKernel n t (q p) * inner ℝ (q p) h) := by
    funext p
    rw [Function.uncurry_def]
    simp only [gaussianHeatKernelSpatialDeriv, smul_apply, smul_eq_mul,
      innerSL_apply_apply, q]
    field_simp [ht.ne']
  rw [hform]
  exact contDiff_const.mul (hkernel.mul hlinear)

/-- A finite source carried by a closed ball has a twice continuously
differentiable directional spatial derivative at every positive heat time. -/
theorem contDiff_fderiv_gaussianConvolution_apply_of_closedBall_compl_eq_zero
    {n : ℕ} (μ : Measure (Ambient n)) [IsFiniteMeasure μ] {t R : ℝ}
    (ht : 0 < t) (h : Ambient n)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    ContDiff ℝ 2 (fun z => fderiv ℝ (gaussianConvolution μ t) z h) := by
  let K : Set (Ambient n) := Metric.closedBall 0 R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hkernel := contDiff_uncurry_gaussianHeatKernelSpatialDeriv_apply ht h
  have hparam : ContDiff ℝ 2 (fun z => ∫ y in K,
      gaussianHeatKernelSpatialDeriv t z y h ∂μ) :=
    hkernel.parametric_integral hK Subset.rfl (measure_ne_top μ K)
  have hrestrict : μ.restrict K = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)
  have hrepr : (fun z => ∫ y in K, gaussianHeatKernelSpatialDeriv t z y h ∂μ) =
      fun z => fderiv ℝ (gaussianConvolution μ t) z h := by
    funext z
    rw [hrestrict, (hasFDerivAt_gaussianConvolution_of_finite μ ht z).fderiv]
    exact (ContinuousLinearMap.integral_apply
      (integrable_gaussianHeatKernelSpatialDeriv μ ht z) h).symm
  rw [hrepr] at hparam
  exact hparam

/-- A compactly carried finite source inherits the heat equation in every
fixed spatial derivative direction. -/
theorem laplacian_fderiv_gaussianConvolution_apply_eq_mixedIntegral
    {n : ℕ} (μ : Measure (Ambient n)) [IsFiniteMeasure μ] {t R : ℝ}
    (ht : 0 < t) (x h : Ambient n)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    (Δ (fun z => fderiv ℝ (gaussianConvolution μ t) z h)) x =
      2 * (∫ y, gaussianHeatKernelSpatialTimeDeriv t x y h ∂μ) := by
  have hC := contDiff_uncurry_gaussianHeatKernelSpatialDeriv_apply ht h
  have hK : IsCompact (Metric.closedBall (0 : Ambient n) R) := isCompact_closedBall _ _
  have hparam := laplacian_integral_eq_integral_laplacian μ hK hsupp isOpen_univ
    (fun z y => gaussianHeatKernelSpatialDeriv t z y h) hC.contDiffOn (mem_univ x)
  have hrepr : (fun z => fderiv ℝ (gaussianConvolution μ t) z h) =
      fun z => ∫ y, gaussianHeatKernelSpatialDeriv t z y h ∂μ := by
    funext z
    rw [(hasFDerivAt_gaussianConvolution_of_finite μ ht z).fderiv]
    exact ContinuousLinearMap.integral_apply
      (integrable_gaussianHeatKernelSpatialDeriv μ ht z) h
  rw [hrepr, hparam]
  calc
    (∫ y, (Δ (fun z => gaussianHeatKernelSpatialDeriv t z y h)) x ∂μ) =
        ∫ y, 2 * gaussianHeatKernelSpatialTimeDeriv t x y h ∂μ := by
      apply integral_congr_ae
      exact ae_of_all μ fun y => laplacian_gaussianHeatKernelSpatialDeriv_apply ht x y h
    _ = 2 * (∫ y, gaussianHeatKernelSpatialTimeDeriv t x y h ∂μ) := by
      rw [integral_const_mul]

theorem continuous_gaussianHeatKernelSpatialTimeDeriv_right {n : ℕ} (t : ℝ)
    (x : Ambient n) :
    Continuous (fun y => gaussianHeatKernelSpatialTimeDeriv t x y) := by
  unfold gaussianHeatKernelSpatialTimeDeriv
  exact
    (((continuous_gaussianHeatKernel n t).comp
        (continuous_const.sub continuous_id)).div_const (t ^ 2)).sub
      ((continuous_gaussianHeatKernelTimeDeriv_translate_right t x).div_const t) |>.smul
      ((innerSL ℝ).continuous.comp (continuous_const.sub continuous_id))

/-- A coarse, spatially fixed time-window envelope for the mixed Gaussian
kernel on sources in the radius-`R` ball. -/
noncomputable def gaussianHeatKernelSpatialTimeBound (n : ℕ) (v R : ℝ)
    (x : Ambient n) : ℝ :=
  let P := (Real.pi * v) ^ (-((n : ℝ) / 2))
  (P * (4 / v ^ 2) + (P * ((n : ℝ) + 2) / v) * (2 / v)) * (‖x‖ + R)

theorem norm_gaussianHeatKernelSpatialTimeDeriv_le_timeWindow_of_norm_le
    {n : ℕ} {v t R : ℝ} (hv : 0 < v) (ht : v / 2 ≤ t)
    {x y : Ambient n} (hy : ‖y‖ ≤ R) :
    ‖gaussianHeatKernelSpatialTimeDeriv t x y‖ ≤
      gaussianHeatKernelSpatialTimeBound n v R x := by
  let P : ℝ := (Real.pi * v) ^ (-((n : ℝ) / 2))
  let B : ℝ := P * ((n : ℝ) + 2) / v
  let Z : ℝ := ‖x‖ + R
  have htpos : 0 < t := by linarith
  have hR : 0 ≤ R := (norm_nonneg y).trans hy
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hxy : ‖x - y‖ ≤ Z := by
    dsimp [Z]
    calc
      ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ ‖x‖ + R := by linarith
  have hP : 0 ≤ P := Real.rpow_nonneg (by positivity) _
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hK : gaussianHeatKernel n t (x - y) ≤ P := by
    exact (gaussianHeatKernel_le_prefactor htpos (x - y)).trans
      (gaussian_prefactor_le_of_half_le hv ht)
  have hKnonneg : 0 ≤ gaussianHeatKernel n t (x - y) / t ^ 2 :=
    div_nonneg (gaussianHeatKernel_pos htpos (x - y)).le (sq_nonneg _)
  have hD : |gaussianHeatKernelTimeDeriv t (x - y)| ≤ B := by
    exact abs_gaussianHeatKernelTimeDeriv_le hv ht (x - y)
  have hinv : 1 / t ≤ 2 / v := by
    calc
      1 / t = t⁻¹ := by rw [one_div]
      _ ≤ (v / 2)⁻¹ := (inv_le_inv₀ htpos (by positivity)).mpr ht
      _ = 2 / v := by field_simp [hv.ne']
  have hinv₀ : 0 ≤ 1 / t := by positivity
  have hinv₁ : 0 ≤ 2 / v := by positivity
  have hinvSq : 1 / t ^ 2 ≤ 4 / v ^ 2 := by
    have hsq : (1 / t) ^ 2 ≤ (2 / v) ^ 2 :=
      (sq_le_sq₀ hinv₀ hinv₁).mpr hinv
    convert hsq using 1
    · field_simp [htpos.ne']
    · field_simp [hv.ne']
      norm_num
  have hfirst : gaussianHeatKernel n t (x - y) / t ^ 2 ≤ P * (4 / v ^ 2) := by
    rw [show gaussianHeatKernel n t (x - y) / t ^ 2 =
      gaussianHeatKernel n t (x - y) * (1 / t ^ 2) by field_simp [htpos.ne']]
    exact mul_le_mul hK hinvSq (by positivity) hP
  have hsecond : |gaussianHeatKernelTimeDeriv t (x - y) / t| ≤ B * (2 / v) := by
    rw [abs_div, abs_of_pos htpos]
    calc
      |gaussianHeatKernelTimeDeriv t (x - y)| / t =
          |gaussianHeatKernelTimeDeriv t (x - y)| * (1 / t) := by ring
      _ ≤ B * (2 / v) := mul_le_mul hD hinv hinv₀ hB
  have hcoef :
      |gaussianHeatKernel n t (x - y) / t ^ 2 -
          gaussianHeatKernelTimeDeriv t (x - y) / t| ≤
        P * (4 / v ^ 2) + B * (2 / v) := by
    calc
      _ ≤ |gaussianHeatKernel n t (x - y) / t ^ 2| +
          |gaussianHeatKernelTimeDeriv t (x - y) / t| := abs_sub _ _
      _ = gaussianHeatKernel n t (x - y) / t ^ 2 +
          |gaussianHeatKernelTimeDeriv t (x - y) / t| := by
        rw [abs_of_nonneg hKnonneg]
      _ ≤ _ := add_le_add hfirst hsecond
  have hC : 0 ≤ P * (4 / v ^ 2) + B * (2 / v) := by positivity
  rw [gaussianHeatKernelSpatialTimeDeriv, norm_smul, innerSL_apply_norm,
    Real.norm_eq_abs]
  calc
    _ ≤ (P * (4 / v ^ 2) + B * (2 / v)) * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
    _ ≤ (P * (4 / v ^ 2) + B * (2 / v)) * Z :=
      mul_le_mul_of_nonneg_left hxy hC
    _ = gaussianHeatKernelSpatialTimeBound n v R x := by
      simp only [gaussianHeatKernelSpatialTimeBound, P, B, Z]


/-- A reusable dominated-differentiation bridge: any integrable time-window
majorant for the mixed Gaussian kernel derivative yields commutation of the
time derivative with the convolved spatial gradient. -/
theorem hasDerivAt_fderiv_gaussianConvolution_time_of_dominated {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] {v : ℝ} (hv : 0 < v)
    (x : Ambient n) {bound : Ambient n → ℝ}
    (hbound : ∀ᵐ y ∂μ, ∀ t ∈ Ioi (v / 2),
      ‖gaussianHeatKernelSpatialTimeDeriv t x y‖ ≤ bound y)
    (hbound_int : Integrable bound μ) :
    Integrable (fun y => gaussianHeatKernelSpatialTimeDeriv v x y) μ ∧
      HasDerivAt (fun t => fderiv ℝ (gaussianConvolution μ t) x)
        (∫ y, gaussianHeatKernelSpatialTimeDeriv v x y ∂μ) v := by
  have hs : Ioi (v / 2) ∈ 𝓝 v := Ioi_mem_nhds (by linarith)
  have hraw := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioi (v / 2)) hs
    (Eventually.of_forall fun t =>
      (continuous_gaussianHeatKernelSpatialDeriv_right t x).aestronglyMeasurable)
    (integrable_gaussianHeatKernelSpatialDeriv μ hv x)
    (continuous_gaussianHeatKernelSpatialTimeDeriv_right v x).aestronglyMeasurable
    hbound hbound_int
    (ae_of_all μ fun y t ht => by
      change v / 2 < t at ht
      have htpos : 0 < t := by linarith [hv]
      exact hasDerivAt_gaussianHeatKernelSpatialDeriv_time htpos x y)
  refine ⟨hraw.1, hraw.2.congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioi_mem_nhds (show v / 2 < v by linarith)] with t ht
  change v / 2 < t at ht
  have htpos : 0 < t := by linarith [hv]
  exact (hasFDerivAt_gaussianConvolution_of_finite μ htpos x).fderiv

/-- For a finite source supported in a closed ball, the preceding fixed
envelope is integrable and therefore the time derivative commutes with the
spatial Frechet derivative at every positive time. -/
theorem hasDerivAt_fderiv_gaussianConvolution_time_of_closedBall_compl_eq_zero
    {n : ℕ} (μ : Measure (Ambient n)) [IsFiniteMeasure μ] {v R : ℝ}
    (hv : 0 < v) (x : Ambient n)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    Integrable (fun y => gaussianHeatKernelSpatialTimeDeriv v x y) μ ∧
      HasDerivAt (fun t => fderiv ℝ (gaussianConvolution μ t) x)
        (∫ y, gaussianHeatKernelSpatialTimeDeriv v x y ∂μ) v := by
  apply hasDerivAt_fderiv_gaussianConvolution_time_of_dominated μ hv x
  · filter_upwards [mem_ae_iff.mpr hsupp] with y hy t ht
    change v / 2 < t at ht
    apply norm_gaussianHeatKernelSpatialTimeDeriv_le_timeWindow_of_norm_le hv ht.le
    simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  · exact integrable_const _

/-- Combining the compact-source mixed-derivative interchange with the
directional Laplacian formula gives the genuine heat equation for the spatial
derivative of the Gaussian convolution. -/
theorem hasDerivAt_fderiv_gaussianConvolution_apply_heat_equation
    {n : ℕ} (μ : Measure (Ambient n)) [IsFiniteMeasure μ] {t R : ℝ}
    (ht : 0 < t) (x h : Ambient n)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    HasDerivAt (fun s => fderiv ℝ (gaussianConvolution μ s) x h)
      ((Δ (fun z => fderiv ℝ (gaussianConvolution μ t) z h)) x / 2) t := by
  have htimeAll := hasDerivAt_fderiv_gaussianConvolution_time_of_closedBall_compl_eq_zero
    μ ht x hsupp
  have htime := htimeAll.2
  have happ := htime.clm_apply (hasDerivAt_const (x := t) (c := h))
  rw [ContinuousLinearMap.integral_apply htimeAll.1 h] at happ
  have happ₀ : HasDerivAt (fun s => fderiv ℝ (gaussianConvolution μ s) x h)
      (∫ y, gaussianHeatKernelSpatialTimeDeriv t x y h ∂μ) t := by
    simpa only [ContinuousLinearMap.map_zero, add_zero] using happ
  have hkernel := laplacian_fderiv_gaussianConvolution_apply_eq_mixedIntegral
    μ ht x h hsupp
  rw [hkernel]
  convert happ₀ using 1
  ring

/-- Pointwise compact-source relative majorant for the mixed Gaussian kernel. -/
theorem norm_gaussianHeatKernelSpatialTimeDeriv_le_relative_of_norm_le
    {n : ℕ} {t R : ℝ} (ht : 0 < t) {x y : Ambient n} (hy : ‖y‖ ≤ R) :
    ‖gaussianHeatKernelSpatialTimeDeriv t x y‖ ≤
      ((‖x‖ + R) / t ^ 2 +
        ((‖x‖ + R) ^ 3 / (2 * t ^ 3) + (n : ℝ) * (‖x‖ + R) / (2 * t ^ 2))) *
        gaussianHeatKernel n t (x - y) := by
  let r : ℝ := ‖x - y‖
  let A : ℝ := ‖x‖ + R
  let p : ℝ := gaussianHeatKernel n t (x - y)
  have hA : 0 ≤ A := by
    have hR : 0 ≤ R := (norm_nonneg y).trans hy
    dsimp [A]
    positivity
  have hr : 0 ≤ r := norm_nonneg _
  have hrA : r ≤ A := by
    dsimp [r, A]
    calc
      ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ ‖x‖ + R := by linarith
  have hp : 0 < p := by dsimp [p]; exact gaussianHeatKernel_pos ht _
  have hq :
      |1 / t ^ 2 - (r ^ 2 / (2 * t ^ 2) - (n : ℝ) / (2 * t)) / t| ≤
        1 / t ^ 2 + r ^ 2 / (2 * t ^ 3) + (n : ℝ) / (2 * t ^ 2) := by
    have ha : 0 ≤ 1 / t ^ 2 := by positivity
    have hb : 0 ≤ r ^ 2 / (2 * t ^ 3) := by positivity
    have hc : 0 ≤ (n : ℝ) / (2 * t ^ 2) := by positivity
    rw [show (r ^ 2 / (2 * t ^ 2) - (n : ℝ) / (2 * t)) / t =
      r ^ 2 / (2 * t ^ 3) - (n : ℝ) / (2 * t ^ 2) by field_simp [ht.ne']]
    calc
      _ ≤ |1 / t ^ 2| + |r ^ 2 / (2 * t ^ 3) - (n : ℝ) / (2 * t ^ 2)| := abs_sub _ _
      _ ≤ 1 / t ^ 2 +
          (|r ^ 2 / (2 * t ^ 3)| + |(n : ℝ) / (2 * t ^ 2)|) := by
        rw [abs_of_nonneg ha]
        linarith [abs_sub (r ^ 2 / (2 * t ^ 3)) ((n : ℝ) / (2 * t ^ 2))]
      _ = _ := by rw [abs_of_nonneg hb, abs_of_nonneg hc]
      _ = _ := by ring
  have hcoef :
      |p / t ^ 2 - gaussianHeatKernelTimeDeriv t (x - y) / t| ≤
        p * (1 / t ^ 2 + r ^ 2 / (2 * t ^ 3) + (n : ℝ) / (2 * t ^ 2)) := by
    rw [gaussianHeatKernelTimeDeriv]
    have heq : p / t ^ 2 - p * (r ^ 2 / (2 * t ^ 2) - (n : ℝ) / (2 * t)) / t =
        p * (1 / t ^ 2 - (r ^ 2 / (2 * t ^ 2) - (n : ℝ) / (2 * t)) / t) := by
      field_simp [ht.ne']
    rw [heq, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left hq hp.le
  rw [gaussianHeatKernelSpatialTimeDeriv, norm_smul, innerSL_apply_norm,
    Real.norm_eq_abs]
  change |p / t ^ 2 - gaussianHeatKernelTimeDeriv t (x - y) / t| * r ≤ _
  have hbase : 0 ≤ 1 / t ^ 2 + r ^ 2 / (2 * t ^ 3) + (n : ℝ) / (2 * t ^ 2) := by positivity
  calc
    _ ≤ (p * (1 / t ^ 2 + r ^ 2 / (2 * t ^ 3) + (n : ℝ) / (2 * t ^ 2))) * r :=
      mul_le_mul_of_nonneg_right hcoef hr
    _ = p * (r / t ^ 2 + r ^ 3 / (2 * t ^ 3) + (n : ℝ) * r / (2 * t ^ 2)) := by ring
    _ ≤ p * (A / t ^ 2 + A ^ 3 / (2 * t ^ 3) + (n : ℝ) * A / (2 * t ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      have hsq : r ^ 2 ≤ A ^ 2 := (sq_le_sq₀ hr hA).mpr hrA
      have hcube : r ^ 3 ≤ A ^ 3 := by
        have h := mul_le_mul hrA hsq (sq_nonneg r) hA
        simpa only [pow_three, pow_two] using h
      gcongr
    _ = _ := by ring

/-- Integrating the relative mixed-kernel bound over a compactly supported
finite source preserves the Gaussian-convolution density factor. -/
theorem norm_integral_gaussianHeatKernelSpatialTimeDeriv_le_relative
    {n : ℕ} (μ : Measure (Ambient n)) [IsFiniteMeasure μ] {t R : ℝ}
    (ht : 0 < t) (x : Ambient n)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    ‖∫ y, gaussianHeatKernelSpatialTimeDeriv t x y ∂μ‖ ≤
      ((‖x‖ + R) / t ^ 2 +
        ((‖x‖ + R) ^ 3 / (2 * t ^ 3) + (n : ℝ) * (‖x‖ + R) / (2 * t ^ 2))) *
        gaussianConvolution μ t x := by
  let C : ℝ := (‖x‖ + R) / t ^ 2 +
    ((‖x‖ + R) ^ 3 / (2 * t ^ 3) + (n : ℝ) * (‖x‖ + R) / (2 * t ^ 2))
  have hk : Integrable (fun y => gaussianHeatKernel n t (x - y)) μ :=
    gaussianHeatKernel_translate_integrable μ ht x
  have hCK : Integrable (fun y => C * gaussianHeatKernel n t (x - y)) μ := hk.const_mul C
  calc
    ‖∫ y, gaussianHeatKernelSpatialTimeDeriv t x y ∂μ‖ ≤
        ∫ y, C * gaussianHeatKernel n t (x - y) ∂μ := by
      apply norm_integral_le_of_norm_le hCK
      filter_upwards [mem_ae_iff.mpr hsupp] with y hy
      have hy' : ‖y‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hy
      simpa only [C] using
        norm_gaussianHeatKernelSpatialTimeDeriv_le_relative_of_norm_le ht hy'
    _ = C * gaussianConvolution μ t x := by
      rw [integral_const_mul]
      rfl
    _ = _ := by rfl

end Codimension
