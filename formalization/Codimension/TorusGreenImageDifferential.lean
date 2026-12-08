module
public import Codimension.TorusGreenImageMajorant
public import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology

namespace Codimension

/-- Twice differentiate a locally uniformly dominated series on an open
connected patch. The hypotheses only concern that patch, not lattice poles. -/
theorem hasFDerivAt_tsum_and_fderiv_of_local_bounds
    {ι E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {S : Set E} (hS : IsOpen S) (hSc : IsPreconnected S)
    (f : ι → E → Y) (D : ι → E → E →L[ℝ] Y)
    (H : ι → E → E →L[ℝ] E →L[ℝ] Y)
    (B : ι → ℝ) (hB : Summable B)
    (hdf : ∀ i x, x ∈ S → HasFDerivAt (f i) (D i x) x)
    (hdD : ∀ i x, x ∈ S → HasFDerivAt (D i) (H i x) x)
    (hb : ∀ i x, x ∈ S → ‖f i x‖ ≤ B i ∧ ‖D i x‖ ≤ B i ∧ ‖H i x‖ ≤ B i)
    {x : E} (hx : x ∈ S) :
    HasFDerivAt (fun y => ∑' i, f i y) (∑' i, D i x) x ∧
      HasFDerivAt (fderiv ℝ (fun y => ∑' i, f i y)) (∑' i, H i x) x := by
  have h0 : Summable (fun i => f i x) := Summable.of_norm_bounded hB fun i => (hb i x hx).1
  have h1 : Summable (fun i => D i x) := Summable.of_norm_bounded hB fun i => (hb i x hx).2.1
  have hh (y : E) (hy : y ∈ S) : HasFDerivAt (fun y => ∑' i, f i y) (∑' i, D i y) y :=
    hasFDerivAt_tsum_of_isPreconnected hB hS hSc hdf (fun i x hx => (hb i x hx).2.1)
      hx h0 hy
  have h2 : HasFDerivAt (fun y => ∑' i, D i y) (∑' i, H i x) x :=
    hasFDerivAt_tsum_of_isPreconnected hB hS hSc hdD (fun i x hx => (hb i x hx).2.2)
      hx h1 hx
  have he : (fun y => ∑' i, D i y) =ᶠ[𝓝 x] fderiv ℝ (fun y => ∑' i, f i y) :=
    (show ∀ᶠ y in 𝓝 x, y ∈ S from hS.mem_nhds hx).mono fun y hy => (hh y hy).fderiv.symm
  exact ⟨hh x hx,h2.congr_of_eventuallyEq he.symm⟩

/-- Small central Euclidean ball lies inside the coordinate half-cube. -/
theorem central_ball_coord_le (x : Ambient 3) (hx : x ∈ Metric.ball 0 (1/2:ℝ)) :
    ∀ i, |x i| ≤ 1/2 := by
  have hn : ‖x‖ < 1/2 := by simpa [Metric.mem_ball,dist_zero_right] using hx
  intro i
  have hh : (x i)^2 ≤ ‖x‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have hh' : |x i| ≤ ‖x‖ := by nlinarith only [hh,sq_abs (x i),abs_nonneg (x i),norm_nonneg x]
  exact hh'.trans hn.le

open scoped RealInnerProductSpace
open ContinuousLinearMap

local notation "HessianOp" n => (Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ)
noncomputable local instance imageDiffHessianNormedGroup {n : ℕ} : NormedAddCommGroup (HessianOp n) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance imageDiffHessianNormedSpace {n : ℕ} : NormedSpace ℝ (HessianOp n) :=
  ContinuousLinearMap.toNormedSpace

theorem hasFDerivAt_fderiv_gaussianHeatKernel {n : ℕ} {t : ℝ} (ht : 0 < t) (x : Ambient n) :
    HasFDerivAt (fderiv ℝ (gaussianHeatKernel n t)) (gaussianHeatKernelHessian t x) x := by
  have he : fderiv ℝ (gaussianHeatKernel n t) = fun y => gaussianHeatKernelSpatialDeriv t y 0 := by
    funext y
    rw [(hasFDerivAt_gaussianHeatKernel ht y).fderiv]
    simp [gaussianHeatKernelSpatialDeriv]
  rw [he]
  simpa only [sub_zero] using hasFDerivAt_gaussianHeatKernelSpatialDeriv ht x (0 : Ambient n)

noncomputable def torusShortImageKernel (m : Fin 3 → ℤ) (t : ℝ) (x : Ambient 3) : ℝ :=
  if m = 0 then 0 else gaussianHeatKernel 3 t (torusLatticeVec m+x)

noncomputable def torusShortImageDerivative (m : Fin 3 → ℤ) (t : ℝ) (x : Ambient 3) :
    Ambient 3 →L[ℝ] ℝ :=
  if m = 0 then 0 else fderiv ℝ (gaussianHeatKernel 3 t) (torusLatticeVec m+x)

noncomputable def torusShortImageHessian (m : Fin 3 → ℤ) (t : ℝ) (x : Ambient 3) : HessianOp 3 :=
  if m = 0 then 0 else gaussianHeatKernelHessian t (torusLatticeVec m+x)

theorem hasFDerivAt_torusShortImageKernel (m : Fin 3 → ℤ) {t : ℝ}
    (ht : 0 < t) (x : Ambient 3) :
    HasFDerivAt (torusShortImageKernel m t) (torusShortImageDerivative m t x) x := by
  classical
  unfold torusShortImageKernel torusShortImageDerivative
  by_cases hm : m = 0
  · simp only [if_pos hm]
    exact hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) x
  · have h := (hasFDerivAt_gaussianHeatKernel ht (torusLatticeVec m+x)).comp x
      ((hasFDerivAt_id x).const_add (torusLatticeVec m))
    simpa only [Function.comp_def,torusShortImageKernel,torusShortImageDerivative,
      if_neg hm,ContinuousLinearMap.comp_id,(hasFDerivAt_gaussianHeatKernel ht _).fderiv] using h

theorem hasFDerivAt_torusShortImageDerivative (m : Fin 3 → ℤ) {t : ℝ}
    (ht : 0 < t) (x : Ambient 3) :
    HasFDerivAt (torusShortImageDerivative m t) (torusShortImageHessian m t x) x := by
  classical
  unfold torusShortImageDerivative torusShortImageHessian
  by_cases hm : m = 0
  · simp only [if_pos hm]
    exact hasFDerivAt_const (𝕜 := ℝ) (0 : Ambient 3 →L[ℝ] ℝ) x
  · have h := (hasFDerivAt_fderiv_gaussianHeatKernel ht (torusLatticeVec m+x)).comp x
      ((hasFDerivAt_id x).const_add (torusLatticeVec m))
    simpa only [Function.comp_def,torusShortImageDerivative,torusShortImageHessian,
      if_neg hm,ContinuousLinearMap.comp_id] using h

theorem torusShortImageSum_hasFDerivAt_twice {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (x : Ambient 3) (hx : x ∈ Metric.ball 0 (1/2:ℝ)) :
    HasFDerivAt (fun y => ∑' m : Fin 3 → ℤ, torusShortImageKernel m t y)
      (∑' m, torusShortImageDerivative m t x) x ∧
    HasFDerivAt (fderiv ℝ (fun y => ∑' m : Fin 3 → ℤ, torusShortImageKernel m t y))
      (∑' m, torusShortImageHessian m t x) x := by
  classical
  obtain ⟨B,hB,hB₀,hBb⟩ := exists_torusGreen_image_majorant
  apply hasFDerivAt_tsum_and_fderiv_of_local_bounds Metric.isOpen_ball
    ((convex_ball (0:Ambient 3) (1/2:ℝ)).isPreconnected)
    (fun m => torusShortImageKernel m t) (fun m => torusShortImageDerivative m t)
    (fun m => torusShortImageHessian m t) B hB
    (fun m y _ => hasFDerivAt_torusShortImageKernel m ht y)
    (fun m y _ => hasFDerivAt_torusShortImageDerivative m ht y) _ hx
  intro m y hy
  by_cases hm : m = 0
  · simpa only [torusShortImageKernel,torusShortImageDerivative,torusShortImageHessian,
      if_pos hm,norm_zero,and_self] using hB₀ m
  · simpa only [torusShortImageKernel,torusShortImageDerivative,torusShortImageHessian,
      if_neg hm] using hBb m hm y (central_ball_coord_le y hy) t ht ht'

/-- A common integrable envelope differentiates the correction twice under
the short-time average; the two Bochner derivatives are the true ones. -/
theorem hasFDerivAt_integral_and_fderiv_of_local_bounds
    {T E Y : Type*} [MeasurableSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {ν : Measure T} {S : Set E} (hS : IsOpen S)
    (f : E → T → Y) (D : E → T → E →L[ℝ] Y)
    (H : E → T → E →L[ℝ] E →L[ℝ] Y) (B : T → ℝ) (hB : Integrable B ν)
    (hf : ∀ x ∈ S, AEStronglyMeasurable (f x) ν)
    (hD : ∀ x ∈ S, AEStronglyMeasurable (D x) ν)
    (hH : ∀ x ∈ S, AEStronglyMeasurable (H x) ν)
    (hdf : ∀ᵐ t ∂ν, ∀ x ∈ S, HasFDerivAt (fun y => f y t) (D x t) x)
    (hdD : ∀ᵐ t ∂ν, ∀ x ∈ S, HasFDerivAt (fun y => D y t) (H x t) x)
    (hbd : ∀ᵐ t ∂ν, ∀ x ∈ S, ‖f x t‖ ≤ B t ∧ ‖D x t‖ ≤ B t ∧ ‖H x t‖ ≤ B t)
    {x : E} (hx : x ∈ S) :
    HasFDerivAt (fun y => ∫ t, f y t ∂ν) (∫ t, D x t ∂ν) x ∧
      HasFDerivAt (fderiv ℝ (fun y => ∫ t, f y t ∂ν)) (∫ t, H x t ∂ν) x := by
  have HH (y : E) (hy : y ∈ S) :
      HasFDerivAt (fun z => ∫ t, f z t ∂ν) (∫ t, D y t ∂ν) y := by
    have hs := hS.mem_nhds hy
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le hs
      (Filter.Eventually.mono hs hf)
      (hB.mono' (hf y hy) (hbd.mono fun t ht => (ht y hy).1))
      (hD y hy) (hbd.mono fun t ht z hz => (ht z hz).2.1) hB hdf
  have hs := hS.mem_nhds hx
  have hh₂ : HasFDerivAt (fun z => ∫ t, D z t ∂ν) (∫ t, H x t ∂ν) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le hs
      (Filter.Eventually.mono hs hD)
      (hB.mono' (hD x hx) (hbd.mono fun t ht => (ht x hx).2.1))
      (hH x hx) (hbd.mono fun t ht z hz => (ht z hz).2.2) hB hdD
  have he : (fun y => ∫ t, D y t ∂ν) =ᶠ[𝓝 x] fderiv ℝ (fun y => ∫ t, f y t ∂ν) :=
    (show ∀ᶠ y in 𝓝 x, y ∈ S from hs).mono fun y hy => (HH y hy).fderiv.symm
  exact ⟨HH x hx,hh₂.congr_of_eventuallyEq he.symm⟩

end Codimension
