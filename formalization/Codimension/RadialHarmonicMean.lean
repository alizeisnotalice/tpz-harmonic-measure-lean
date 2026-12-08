module

public import Codimension.RadialMeanPrimitive
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped Topology Laplacian RealInnerProductSpace

namespace Codimension

theorem laplacian_add_scale {n : ℕ} (f : Ambient n → ℝ)
    (hf : ContDiff ℝ 2 f) (x z : Ambient n) (r : ℝ) :
    Δ (fun y : Ambient n => f (x + r • y)) z = r^2 * Δ f (x+r • z) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let L : Ambient n →L[ℝ] Ambient n := r • ContinuousLinearMap.id ℝ _
  let F := fun y : Ambient n => f (x+y)
  have hF : ContDiff ℝ 2 F := hf.comp (by fun_prop)
  have he : (fun y : Ambient n => f (x+r • y)) = F ∘ L := by
    funext y
    simp [F,L]
  rw [he,laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [L.iteratedFDeriv_comp_right hF z (by norm_num : (2 : ℕ) ≤ (2 : WithTop ℕ∞))]
  change iteratedFDeriv ℝ 2 F (L z) (fun j => L (![b i,b i] j)) = _
  change iteratedFDeriv ℝ 2 (fun y => f (x+y)) (L z) _ = _
  rw [iteratedFDeriv_comp_add_left]
  have heval : (fun j => L (![b i,b i] j)) =
      fun j => r • (![b i,b i] j) := by funext j; simp [L]
  rw [heval,ContinuousMultilinearMap.map_smul_univ]
  simp [Fin.prod_univ_two,L,pow_two,smul_eq_mul]

/-- The centered average against a smooth squared-radius profile is
independent of radius as long as the whole dilated kernel is in a
harmonic ball. This proof differentiates the radius and uses compact
Euclidean integration by parts, not polar coordinates. -/
theorem integral_radial_profile_harmonic {n : ℕ} {f : Ambient n → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    {x : Ambient n} {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hhar : ∀ y ∈ Metric.closedBall x R, Δ f y = 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ0 : ∀ s : ℝ, 1 ≤ s → φ s = 0) :
    (∫ z, φ (‖z‖^2) * f (x+r • z)) = (∫ z : Ambient n, φ (‖z‖^2)) * f x := by
  let K := Metric.closedBall (0 : Ambient n) 1
  let η := fun z : Ambient n => φ (‖z‖^2)
  let H := fun t : ℝ => ∫ z in K, η z * f (x+t • z)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hη0 (z : Ambient n) (hz : z ∉ K) : η z = 0 := by
    have hz' : 1 < ‖z‖ := by simpa [K] using hz
    exact hφ0 _ (by nlinarith [norm_nonneg z])
  have hη : ContDiff ℝ 1 η := hφ.comp (contDiff_norm_sq ℝ)
  have hJ : ContDiff ℝ 1 (Function.uncurry (fun (t : ℝ) (z : Ambient n) => η z * f (x+t • z))) :=
    (hη.comp contDiff_snd).mul ((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp
      (by fun_prop))
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hder (t : ℝ) :
      HasDerivAt H (∫ z in K, η z * fderiv ℝ f (x+t • z) z) t := by
    have hD := hasFDerivAt_integral_of_contDiffOn (μ := volume) (s := K) (x₀ := t)
      Filter.univ_mem hK (hK.measure_lt_top.ne) Subset.rfl
      hJ.contDiffOn
    have hd (z : Ambient n) :
        HasDerivAt (fun t : ℝ => η z * f (x+t • z))
          (η z * fderiv ℝ f (x+t • z) z) t := by
      have hlin : HasDerivAt (fun t : ℝ => x+t • z) z t := by
        simpa using ((hasDerivAt_id t).smul_const z).const_add x
      exact ((((hf₁.differentiable (by norm_num)) (x+t • z)).hasFDerivAt.comp_hasDerivAt t
        hlin).const_mul (η z))
    have hdc (z : Ambient n) :
        fderiv ℝ (fun y : ℝ => η z * f (x+y • z)) t =
          (1 : ℝ →L[ℝ] ℝ).smulRight (η z * fderiv ℝ f (x+t • z) z) := by
      exact (hd z).hasFDerivAt.fderiv
    have hcont : Continuous (fun z => η z * fderiv ℝ f (x+t • z) z) :=
      hη.continuous.mul (((hf₁.continuous_fderiv (by norm_num)).comp
        (by fun_prop : Continuous fun z : Ambient n => x+t • z)).clm_apply continuous_id)
    have hLi : IntegrableOn (fun z => (1 : ℝ →L[ℝ] ℝ).smulRight
        (η z * fderiv ℝ f (x+t • z) z)) K := by
      have heq : (fun z => (1 : ℝ →L[ℝ] ℝ).smulRight
          (η z * fderiv ℝ f (x+t • z) z)) =
          fun z => (η z * fderiv ℝ f (x+t • z) z) • (1 : ℝ →L[ℝ] ℝ) := by
        funext z
        ext v
        simp [mul_comm]
      rw [heq]
      exact ContinuousOn.integrableOn_compact hK (hcont.smul continuous_const).continuousOn
    have hF := hD.hasDerivAt
    change HasDerivAt H
      ((∫ z in K, fderiv ℝ (fun y : ℝ => η z * f (x+y • z)) t) 1) t at hF
    simp_rw [hdc] at hF
    rw [ContinuousLinearMap.integral_apply hLi] at hF
    simpa only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply,one_smul] using hF
  have hzero (t : ℝ) (ht : t ∈ Ioo 0 R) : deriv H t = 0 := by
    let g := fun z : Ambient n => f (x+t • z)
    have hg : ContDiff ℝ 2 g := hf.comp (by fun_prop)
    have hgc : HasCompactSupport g :=
      hfc.comp_homeomorph ((Homeomorph.smulOfNeZero t ht.1.ne').trans (Homeomorph.addLeft x))
    have hgh (z : Ambient n) (hz : z ∈ K) : Δ g z = 0 := by
      change Δ (fun z : Ambient n => f (x+t • z)) z = 0
      rw [laplacian_add_scale f hf x z t, hhar _ ?_,mul_zero]
      rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg ht.1.le]
      have hz' : ‖z‖ ≤ 1 := by simpa [K] using hz
      exact (mul_le_of_le_one_right ht.1.le hz').trans ht.2.le
    have hZ := integral_profile_radial_fderiv_eq_zero hg hgc hgh hφ hφ0
    have hgder (z : Ambient n) : fderiv ℝ g z z = t * fderiv ℝ f (x+t • z) z := by
      let L : Ambient n →L[ℝ] Ambient n := t • ContinuousLinearMap.id ℝ _
      have hL : HasFDerivAt (fun y : Ambient n => x+t • y) L z := by
        simpa only [L,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply] using
          (L.hasFDerivAt (x := z)).const_add x
      have h := (((hf₁.differentiable (by norm_num)) (x+t • z)).hasFDerivAt.comp z hL).fderiv
      change fderiv ℝ g z z = _
      rw [show fderiv ℝ g z = _ from h]
      simp [L,smul_eq_mul]
    simp_rw [hgder] at hZ
    have hre : (∫ z, φ (‖z‖^2) * (t * fderiv ℝ f (x+t • z) z)) =
        ∫ z in K, t * (η z * fderiv ℝ f (x+t • z) z) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by simp [hη0 z hz])]
      apply integral_congr_ae
      exact ae_of_all _ fun z => by dsimp [η]; ring
    rw [hre,integral_const_mul] at hZ
    rw [(hder t).deriv]
    exact (mul_eq_zero.mp hZ).resolve_left ht.1.ne'
  have hc : H r = H 0 := by
    have hconst (t : ℝ) (ht : t ∈ Ioo 0 R) : H t = H r :=
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun s _ => (hder s).differentiableAt.differentiableWithinAt) hzero ht ⟨hr,hrR⟩
    have hev : H =ᶠ[𝓝[>] (0 : ℝ)] fun _ => H r := by
      filter_upwards [Ioo_mem_nhdsGT (hr.trans hrR)] with t ht
      exact hconst t ht
    have htend : Tendsto H (𝓝[>] (0:ℝ)) (𝓝 (H 0)) :=
      (hder 0).continuousAt.continuousWithinAt.tendsto
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) htend
  have hEq (t : ℝ) : H t = ∫ z, η z * f (x+t • z) := by
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by rw [hη0 z hz,zero_mul])
  rw [hEq r,hEq 0] at hc
  simp only [zero_smul,add_zero,integral_mul_const] at hc
  exact hc

end Codimension
