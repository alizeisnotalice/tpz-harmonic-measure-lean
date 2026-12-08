module

public import Codimension.NewtonKernelRegularity
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

public section

open Filter Set
open scoped Laplacian

namespace Codimension

/-- Translating the pole of the Newton kernel translates its Laplacian.  In
particular, it vanishes at every point distinct from the translated pole. -/
theorem laplacian_newtonKernel_translate_eq_zero {n : ℕ} {x y : Ambient n}
    (hxy : x ≠ y) :
    Δ (fun z : Ambient n ↦ newtonKernel n (z - y)) x = 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  change (∑ i, iteratedFDeriv ℝ 2 (fun z : Ambient n ↦ newtonKernel n (z - y)) x
    ![(stdOrthonormalBasis ℝ (Ambient n)) i, (stdOrthonormalBasis ℝ (Ambient n)) i]) = 0
  simp_rw [iteratedFDeriv_comp_sub]
  have hsum : (∑ i, iteratedFDeriv ℝ 2 (newtonKernel n) (x - y)
      ![(stdOrthonormalBasis ℝ (Ambient n)) i, (stdOrthonormalBasis ℝ (Ambient n)) i]) =
      Δ (newtonKernel n) (x - y) := by
    simpa using
      (congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis
        (newtonKernel n)) (x - y)).symm
  rw [hsum]
  exact laplacian_newtonKernel_eq_zero (sub_ne_zero.mpr hxy)

/-- The Newton kernel with pole translated to `y` is harmonic off `y`. -/
theorem harmonicOnNhd_newtonKernel_translate {n : ℕ} (y : Ambient n) :
    InnerProductSpace.HarmonicOnNhd (fun z : Ambient n ↦ newtonKernel n (z - y)) ({y}ᶜ) := by
  intro x hx
  have hxy : x ≠ y := by simpa using hx
  constructor
  · simpa [Function.comp_def] using
      (contDiffAt_newtonKernel (k := 2) (sub_ne_zero.mpr hxy)).comp x
        (contDiffAt_id.sub contDiffAt_const)
  · filter_upwards [isOpen_compl_singleton.mem_nhds hx] with z hz
    exact laplacian_newtonKernel_translate_eq_zero (by simpa using hz)

end Codimension
