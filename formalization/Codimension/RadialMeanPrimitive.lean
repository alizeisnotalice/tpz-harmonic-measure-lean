module

public import Codimension.LogClockRetainedSector
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Filter Set Function InnerProductSpace
open scoped Topology Laplacian RealInnerProductSpace

namespace Codimension

/-- Integration by parts in a constant direction, specialized to smooth
compactly supported Euclidean functions. -/
theorem integral_directional_fderiv_mul_eq_neg {n : ℕ}
    {f g : Ambient n → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (v : Ambient n) :
    (∫ x, (fderiv ℝ f x) v * g x) = -(∫ x, f x * (fderiv ℝ g x) v) := by
  obtain ⟨C,hCf⟩ := hf.lipschitzWith_of_hasCompactSupport hfc (by norm_num)
  obtain ⟨D,hDg⟩ := hg.lipschitzWith_of_hasCompactSupport hgc (by norm_num)
  have h := LipschitzWith.integral_lineDeriv_mul_eq (μ := volume) hCf hDg hgc v
  simp_rw [(hf.differentiable (by norm_num) _).lineDeriv_eq_fderiv,
    (hg.differentiable (by norm_num) _).lineDeriv_eq_fderiv,
    map_neg,neg_mul,integral_neg] at h
  rw [h]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun _ => mul_comm _ _

/-- A compact primitive for a smooth radial profile in the squared radius.
Its gradient pairing is the profile times the radial vector pairing. -/
theorem exists_radial_profile_primitive {n : ℕ} (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hzero : ∀ s : ℝ, 1 ≤ s → φ s = 0) :
    ∃ W : Ambient n → ℝ, ContDiff ℝ 1 W ∧
      tsupport W ⊆ Metric.closedBall (0 : Ambient n) 1 ∧
      ∀ z v, fderiv ℝ W z v = φ (‖z‖^2) * ⟪z,v⟫_ℝ := by
  let w : ℝ → ℝ := fun s => (1/2 : ℝ) * ∫ q in 1..s, φ q
  let W : Ambient n → ℝ := fun z => w (‖z‖^2)
  have hw (s : ℝ) : HasDerivAt w ((1/2 : ℝ)*φ s) s :=
    (hφ.continuous.integral_hasStrictDerivAt 1 s).hasDerivAt.const_mul _
  have hw' : ContDiff ℝ 1 w :=
    contDiff_one_iff_deriv.mpr ⟨fun s => (hw s).differentiableAt,
      (show deriv w = fun s => (1/2 : ℝ)*φ s by funext s; exact (hw s).deriv) ▸
        continuous_const.mul hφ.continuous⟩
  refine ⟨W,hw'.comp (contDiff_norm_sq ℝ),?_,?_⟩
  · apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    by_contra hxb
    simp only [Metric.mem_closedBall,dist_zero_right,not_le] at hxb
    have hsq : 1 ≤ ‖x‖^2 := by nlinarith [norm_nonneg x]
    have hW : W x = 0 := by
      dsimp [W,w]
      rw [intervalIntegral.integral_of_le hsq]
      have hz : (∫ s in Ioc (1:ℝ) (‖x‖^2), φ s) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hzero s hs.1.le
      rw [hz,mul_zero]
    exact (mem_support.mp hx) hW
  · intro z v
    have hd := ((hw (‖z‖^2)).comp_hasFDerivAt z ((hasStrictFDerivAt_norm_sq z).hasFDerivAt)).fderiv
    change fderiv ℝ W z v = _
    rw [show fderiv ℝ W z = _ from hd]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply]
    ring

/-- For a harmonic test on the unit ball, integrating its radial derivative
against a compact squared-radius profile gives zero. This avoids a
sphere-area or polar integration calculation. -/
theorem integral_profile_radial_fderiv_eq_zero {n : ℕ}
    {f : Ambient n → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hhar : ∀ z ∈ Metric.closedBall (0 : Ambient n) 1, Δ f z = 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ0 : ∀ s : ℝ, 1 ≤ s → φ s = 0) :
    (∫ z, φ (‖z‖^2) * fderiv ℝ f z z) = 0 := by
  obtain ⟨W,hW,hWs,hWdiff⟩ := exists_radial_profile_primitive (n := n) φ hφ hφ0
  have hWc : HasCompactSupport W := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) hWs
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let df (z : Ambient n) := fderiv ℝ f z
  let H (z : Ambient n) := fderiv ℝ df z
  have hdf : ContDiff ℝ 1 df := ((contDiff_succ_iff_fderiv (n := 1)).mp hf).2.2
  let F (i : Fin n) (z : Ambient n) := df z (b i)
  have hF (i : Fin n) : ContDiff ℝ 1 (F i) :=
    hdf.clm_apply contDiff_const
  have hFc (i : Fin n) : HasCompactSupport (F i) :=
    hfc.fderiv_apply (𝕜 := ℝ) (b i)
  have hdiag (i : Fin n) (z : Ambient n) :
      (fderiv ℝ (F i) z) (b i) = H z (b i) (b i) := by
    have h := (((hdf.differentiable (by norm_num)) z).hasFDerivAt.clm_apply
      (hasFDerivAt_const (b i) z)).fderiv
    change (fderiv ℝ (F i) z) (b i) = _
    rw [show fderiv ℝ (F i) z = _ from h]
    simp [H]
  have hIBP (i : Fin n) :
      (∫ z, fderiv ℝ W z (b i) * F i z) = -(∫ z, W z * H z (b i) (b i)) := by
    rw [integral_directional_fderiv_mul_eq_neg hW (hF i) hWc (hFc i) (b i)]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      change W z * fderiv ℝ (F i) z (b i) = W z * H z (b i) (b i)
      rw [hdiag]
  have hi1 (i : Fin n) : Integrable (fun z => fderiv ℝ W z (b i)* F i z) :=
    Continuous.integrable_of_hasCompactSupport
      (((hW.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul (hF i).continuous)
      (hWc.fderiv_apply (𝕜 := ℝ) (b i)).mul_right
  have hi2 (i : Fin n) : Integrable (fun z => W z * H z (b i) (b i)) := by
    have hHi : Continuous (fun z => H z (b i) (b i)) :=
      (((hdf.continuous_fderiv (by norm_num)).clm_apply continuous_const).clm_apply continuous_const)
    exact (hW.continuous.mul hHi).integrable_of_hasCompactSupport hWc.mul_right
  have heq (z : Ambient n) :
      φ (‖z‖^2) * df z z = ∑ i, fderiv ℝ W z (b i)*F i z := by
    simp_rw [hWdiff, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    calc
      df z z = df z (∑ i, ⟪b i,z⟫_ℝ • b i) := congrArg (df z) (b.sum_repr' z).symm
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [map_smul,smul_eq_mul, real_inner_comm z (b i)]
  have htrace (z : Ambient n) : Δ f z = ∑ i, H z (b i) (b i) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,H,df]
  have hz (z : Ambient n) : W z * Δ f z = 0 := by
    by_cases hz : z ∈ Metric.closedBall (0 : Ambient n) 1
    · rw [hhar z hz,mul_zero]
    · rw [show W z = 0 from notMem_support.mp (fun h => hz (hWs (subset_tsupport _ h))),zero_mul]
  change (∫ z, φ (‖z‖^2) * df z z) = 0
  calc
    _ = ∫ z, ∑ i, fderiv ℝ W z (b i)*F i z := by simp_rw [heq]
    _ = ∑ i, ∫ z, fderiv ℝ W z (b i)*F i z := integral_finsetSum _ (fun i _ => hi1 i)
    _ = -(∑ i, ∫ z, W z * H z (b i) (b i)) := by simp_rw [hIBP,Finset.sum_neg_distrib]
    _ = -(∫ z, W z * Δ f z) := by
      rw [← integral_finsetSum _ (fun i _ => hi2 i)]
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        change (∑ i, W z * H z (b i) (b i)) = W z * Δ f z
        rw [htrace,Finset.mul_sum]
    _ = _ := by simp only [hz,integral_zero,neg_zero]

end Codimension
