module

public import Codimension.LaplacianProduct
public import Codimension.CompactEntropyDerivative
public import Codimension.GaussianMixedDerivative
import Mathlib.Tactic

@[expose] public section

/-! The heat operator applied to a directional Fisher density. -/

open MeasureTheory
open scoped Laplacian

namespace Codimension

theorem laplacian_sq_div {n : ℕ} {u ρ : Ambient n → ℝ}
    (hu : ContDiff ℝ 2 u) (hρ : ContDiff ℝ 2 ρ) (hpos : ∀ x, 0 < ρ x)
    (x : Ambient n) :
    Δ (fun z => (u z)^2 / ρ z) x =
      2 * (u x / ρ x) * Δ u x - (u x / ρ x)^2 * Δ ρ x +
        2 * ρ x * ‖fderiv ℝ (fun z => u z / ρ z) x‖^2 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let w (z : Ambient n) := u z / ρ z
  let S (z : Ambient n) := w z * w z
  let Dw := fderiv ℝ w x
  let Dρ := fderiv ℝ ρ x
  have hw : ContDiff ℝ 2 w := hu.div hρ fun z => (hpos z).ne'
  have hS : ContDiff ℝ 2 S := hw.mul hw
  have hU : u = fun z => ρ z * w z := by
    funext z
    dsimp [w]
    field_simp [(hpos z).ne']
  have hQ : (fun z => (u z)^2 / ρ z) = fun z => ρ z * S z := by
    funext z
    dsimp [S, w]
    field_simp [(hpos z).ne']
  have h₁ := laplacian_mul_l2 ρ w (x := x) hρ hw
  change Δ (fun z => ρ z * w z) x = ρ x * Δ w x + w x * Δ ρ x +
    2 * (∑ i, Dρ (b i) * Dw (b i)) at h₁
  rw [← hU] at h₁
  have h₂ := laplacian_mul_l2 w w (x := x) hw hw
  change (Δ S) x = w x * Δ w x + w x * Δ w x + 2 * (∑ i, Dw (b i) * Dw (b i)) at h₂
  have hself : (∑ i, Dw (b i) * Dw (b i)) = ‖Dw‖^2 := by
    rw [b.norm_dual]
    exact Finset.sum_congr rfl fun _ _ => (pow_two _).symm
  rw [hself] at h₂
  have hwD := (hw.differentiable (by norm_num) x).hasFDerivAt
  have hDS (i : Fin n) : fderiv ℝ S x (b i) = 2 * w x * Dw (b i) := by
    change fderiv ℝ (w * w) x (b i) = _
    rw [(hwD.mul hwD).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, Dw]
    ring
  have hsum : (∑ i, Dρ (b i) * fderiv ℝ S x (b i)) =
      (2 * w x) * ∑ i, Dρ (b i) * Dw (b i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hDS]; ring
  have h₃ := laplacian_mul_l2 ρ S (x := x) hρ hS
  change Δ (fun z => ρ z * S z) x = ρ x * Δ S x + S x * Δ ρ x +
    2 * (∑ i, Dρ (b i) * fderiv ℝ S x (b i)) at h₃
  rw [hsum] at h₃
  rw [hQ]
  change _ = 2 * w x * Δ u x - (w x)^2 * Δ ρ x + 2 * ρ x * ‖Dw‖^2
  change Δ (fun z => ρ z * S z) x = _ at h₃
  dsimp only [S] at h₃
  linear_combination h₃ + (ρ x) * h₂ - (2 * w x) * h₁

/-- If both the density and its numerator solve the half-Laplacian heat
equation, the directional Fisher density dissipates by a square. -/
theorem hasDerivAt_sq_div_of_heat {n : ℕ} (u ρ : ℝ → Ambient n → ℝ)
    (t : ℝ) (x : Ambient n)
    (hu : ContDiff ℝ 2 (u t)) (hρ : ContDiff ℝ 2 (ρ t)) (hpos : ∀ z, 0 < ρ t z)
    (htu : HasDerivAt (fun v => u v x) (Δ (u t) x / 2) t)
    (htρ : HasDerivAt (fun v => ρ v x) (Δ (ρ t) x / 2) t) :
    HasDerivAt (fun v => (u v x)^2 / ρ v x)
      (Δ (fun z => (u t z)^2 / ρ t z) x / 2 -
        ρ t x * ‖fderiv ℝ (fun z => u t z / ρ t z) x‖^2) t := by
  have ht := (htu.pow 2).div htρ (hpos x).ne'
  rw [laplacian_sq_div hu hρ hpos]
  convert ht using 1
  simp only [Pi.pow_apply]
  field_simp [(hpos x).ne']
  ring

/-- Squared Hilbert–Schmidt norm of the log-density Hessian, calculated
as the sum of squared norms of the derivatives of its directional scores. -/
noncomputable def logHessianEnergy {n : ℕ} (ρ : Ambient n → ℝ) (x : Ambient n) : ℝ :=
  ∑ i : Fin n, ‖fderiv ℝ (fun z =>
    fderiv ℝ (fun w => Real.log (ρ w)) z (EuclideanSpace.basisFun (Fin n) ℝ i)) x‖^2

set_option maxHeartbeats 500000 in
/-- The Gaussian Fisher density satisfies the pointwise dissipative heat
equation at every positive time for a nonzero compact finite source. -/
theorem gaussianFisherDensity_heat_identity {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {v R : ℝ} (hv : 0 < v) (x : Ambient n)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    HasDerivAt (fun t => ‖gradient (gaussianConvolution μ t) x‖^2 /
      gaussianConvolution μ t x)
      (Δ (fun z => ‖gradient (gaussianConvolution μ v) z‖^2 /
        gaussianConvolution μ v z) x / 2 -
        gaussianConvolution μ v x * logHessianEnergy (gaussianConvolution μ v) x) v := by
  let ρ := gaussianConvolution μ
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let u (i : Fin n) (t : ℝ) (z : Ambient n) := fderiv ℝ (ρ t) z (b i)
  let Q (i : Fin n) (t : ℝ) (z : Ambient n) := (u i t z)^2 / ρ t z
  let W (i : Fin n) (z : Ambient n) := u i v z / ρ v z
  have hpos := gaussianConvolution_pos μ hμ hv
  have hρ := contDiff_two_gaussianConvolution μ hv
  have hU (i : Fin n) : ContDiff ℝ 2 (u i v) :=
    contDiff_fderiv_gaussianConvolution_apply_of_closedBall_compl_eq_zero μ hv (b i) hsupp
  have hQ (i : Fin n) : ContDiff ℝ 2 (Q i v) := ((hU i).pow 2).div hρ
    (fun z => (hpos z).ne')
  have hW (i : Fin n) : W i = fun z => fderiv ℝ (fun w => Real.log (ρ v w)) z (b i) := by
    funext z
    have hd := (hρ.differentiable (by norm_num) z).hasFDerivAt
    rw [(hd.log (hpos z).ne').fderiv]
    simp only [W, u, ρ, smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hfisher (t : ℝ) : (fun z => ‖gradient (ρ t) z‖^2 / ρ t z) = fun z => ∑ i, Q i t z := by
    funext z
    have hnorm : ‖gradient (ρ t) z‖ = ‖fderiv ℝ (ρ t) z‖ := by
      rw [← toDual_gradient (𝕜 := ℝ), (InnerProductSpace.toDual ℝ (Ambient n)).norm_map]
    rw [hnorm, b.norm_dual, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (div_eq_mul_inv _ _).symm
  have htime (i : Fin n) : HasDerivAt (fun t => Q i t x)
      ((Δ (Q i v)) x / 2 - ρ v x * ‖fderiv ℝ (W i) x‖^2) v :=
    hasDerivAt_sq_div_of_heat (u i) ρ v x (hU i) hρ hpos
      (hasDerivAt_fderiv_gaussianConvolution_apply_heat_equation μ hv x (b i) hsupp)
      (gaussianConvolution_heat_equation μ hv x)
  have hLap : Δ (fun z => ∑ i, Q i v z) x = ∑ i, Δ (Q i v) x := by
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
    rw [iteratedFDeriv_fun_sum_apply (fun i _ => (hQ i).contDiffAt)]
    simp only [sum_apply]
    exact Finset.sum_comm
  have ht := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => htime i
  simp only [Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum,
    ← hLap] at ht
  simp_rw [hW] at ht
  change HasDerivAt (fun t => ‖gradient (ρ t) x‖^2 / ρ t x)
    (Δ (fun z => ‖gradient (ρ v) z‖^2 / ρ v z) x / 2 - ρ v x * logHessianEnergy (ρ v) x) v
  rw [hfisher v]
  have hre : (fun t => ‖gradient (ρ t) x‖^2 / ρ t x) = fun t => ∑ i, Q i t x :=
    funext fun t => congrFun (hfisher t) x
  rw [hre]
  exact ht

end Codimension
