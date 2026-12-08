module

public import Codimension.DeBruijnPointwise
public import Codimension.FisherGradient
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section

/-! Pointwise spatial chain rule for the entropy density. -/

open MeasureTheory Filter
open scoped Laplacian RealInnerProductSpace Topology

namespace Codimension

private theorem fderiv_mul_log_eventually {n : ℕ} {f : Ambient n → ℝ}
    {x : Ambient n} (hdiff : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z)
    (hdf : HasFDerivAt f (fderiv ℝ f x) x) (hpos : 0 < f x) :
    fderiv ℝ (fun z => f z * Real.log (f z)) =ᶠ[𝓝 x]
      fun z => (Real.log (f z) + 1) • fderiv ℝ f z := by
  have hpositive : ∀ᶠ z in 𝓝 x, 0 < f z :=
    hdf.continuousAt.tendsto.eventually (Ioi_mem_nhds hpos)
  filter_upwards [hpositive, hdiff] with z hz hs
  have hd : HasFDerivAt f (fderiv ℝ f z) z :=
    hs.hasFDerivAt
  have hmul : HasFDerivAt (fun w => f w * Real.log (f w))
      (f z • ((f z)⁻¹ • fderiv ℝ f z) + Real.log (f z) • fderiv ℝ f z) z :=
    hd.mul (hd.log hz.ne')
  rw [hmul.fderiv]
  ext q
  simp only [add_apply, smul_apply, smul_eq_mul]
  field_simp [hz.ne']
  ring

/-- The Laplacian chain rule for `f log f` at a positive, twice continuously
differentientiable point. -/
theorem laplacian_mul_log {n : ℕ} {f : Ambient n → ℝ} {x : Ambient n}
    (hdiff : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z)
    (hdf : HasFDerivAt f (fderiv ℝ f x) x)
    (hH : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x)
    (hpos : 0 < f x) :
    Δ (fun z => f z * Real.log (f z)) x =
      (Δ f x) * (Real.log (f x) + 1) +
        ‖gradient f x‖ ^ 2 / f x := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let df := fderiv ℝ f x
  let H := fderiv ℝ (fderiv ℝ f) x
  change HasFDerivAt f df x at hdf
  change HasFDerivAt (fderiv ℝ f) H x at hH
  have hlog : HasFDerivAt (fun z => Real.log (f z) + 1)
      ((f x)⁻¹ • df) x := by
    exact (hdf.log hpos.ne').add_const 1
  have hq := hlog.smul hH
  have hnear := fderiv_mul_log_eventually hdiff hdf hpos
  have hsecond : HasFDerivAt (fderiv ℝ (fun z => f z * Real.log (f z)))
      ((Real.log (f x) + 1) • H + ((f x)⁻¹ • df).smulRight df) x :=
    hq.congr_of_eventuallyEq hnear
  have hdiag (i : Fin n) :
      iteratedFDeriv ℝ 2 (fun z => f z * Real.log (f z)) x ![b i, b i] =
        (Real.log (f x) + 1) * H (b i) (b i) +
          (f x)⁻¹ * (df (b i)) ^ 2 := by
    rw [iteratedFDeriv_two_apply, hsecond.fderiv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply]
    ring
  have htrace : Δ f x = ∑ i, H (b i) (b i) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
    simp only [iteratedFDeriv_two_apply, hH.fderiv, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hnorm : ‖gradient f x‖ ^ 2 = ∑ i, (df (b i)) ^ 2 := by
    have hnorm0 : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
      rw [← toDual_gradient (𝕜 := ℝ), (InnerProductSpace.toDual ℝ (Ambient n)).norm_map]
    calc
      ‖gradient f x‖ ^ 2 = ‖df‖ ^ 2 := by
        simpa only [df] using congrArg (fun q : ℝ => q ^ 2) hnorm0
      _ = _ := b.norm_dual df
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp_rw [hdiag]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← htrace, ← Finset.mul_sum, ← hnorm]
  field_simp [hpos.ne']

/-- The finite-source entropy density satisfies the local de Bruijn heat
identity. This is the unintegrated form of the first entropy dissipation
formula in Section 3. -/
theorem gaussianConvolution_entropy_heat_identity {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {v : ℝ} (hv : 0 < v) (x : Ambient n) :
    HasDerivAt (fun t => gaussianConvolution μ t x * Real.log (gaussianConvolution μ t x))
      (((Δ (fun z => gaussianConvolution μ v z * Real.log (gaussianConvolution μ v z))) x -
        ‖gradient (gaussianConvolution μ v) x‖ ^ 2 / gaussianConvolution μ v x) / 2) v := by
  have ht := hasDerivAt_gaussianConvolution_mul_log μ hμ hv x
  rw [laplacian_mul_log
    (Eventually.of_forall fun z =>
      (hasFDerivAt_gaussianConvolution_of_finite μ hv z).differentiableAt)
    (by
      have hdf := hasFDerivAt_gaussianConvolution_of_finite μ hv x
      rw [← hdf.fderiv] at hdf
      exact hdf)
    (by
      have hH := hasFDerivAt_fderiv_gaussianConvolution μ hv x
      rw [← hH.fderiv] at hH
      exact hH)
    (gaussianConvolution_pos μ hμ hv x)]
  · convert ht using 1
    field_simp [gaussianConvolution_pos μ hμ hv x |>.ne']
    ring

end Codimension
