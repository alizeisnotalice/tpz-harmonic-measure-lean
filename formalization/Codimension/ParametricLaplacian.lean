module

public import Codimension.Statements
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

@[expose] public section

/-! Parametric Laplacians for a finite measure carried by a compact set. -/

open MeasureTheory Set Filter InnerProductSpace
open scoped ENNReal Laplacian Topology

namespace Codimension

set_option backward.isDefEq.respectTransparency false in
/-- The spatial Hessian commutes with integration in a compactly
carried parameter under joint C² regularity. -/
theorem fderiv_fderiv_integral_eq_integral {n : ℕ} (σ : Measure (Ambient n))
    [IsFiniteMeasure σ] {K V : Set (Ambient n)} (hK : IsCompact K) (hσ : σ Kᶜ = 0)
    (hV : IsOpen V) (f : Ambient n → Ambient n → ℝ)
    (hc : ContDiffOn ℝ 2 (Function.uncurry f) (V ×ˢ K)) {x : Ambient n} (hx : x ∈ V) :
    fderiv ℝ (fderiv ℝ (fun z => ∫ y, f z y ∂σ)) x =
      ∫ y, fderiv ℝ (fderiv ℝ (fun z => f z y)) x ∂σ := by
  let P (z : Ambient n) := ∫ y, f z y ∂σ
  let F (z y : Ambient n) := fderiv ℝ (fun u => f u y) z
  let : NormedAddCommGroup (Ambient n →L[ℝ] ℝ) := inferInstance
  let : NormedAddCommGroup (Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ) := inferInstance
  let L (y : Ambient n) := fderiv ℝ (fun z => F z y) x
  have hF : ContDiffOn ℝ 1 (Function.uncurry F) (V ×ˢ K) := hc.fderiv_left hV
  have hrestrict : σ.restrict K = σ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hσ)
  have hEq : (fun z => ∫ y in K, f z y ∂σ) = P := by
    funext z
    rw [hrestrict]
  have hderiv (z : Ambient n) (hz : z ∈ V) :
      HasFDerivAt P (∫ y in K, F z y ∂σ) z := by
    have h := hasFDerivAt_integral_of_contDiffOn (μ := σ) (s := K)
      (hV.mem_nhds hz) hK (measure_ne_top σ K) Subset.rfl
      (hc.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
    change HasFDerivAt (fun z => ∫ y in K, f z y ∂σ) (∫ y in K, F z y ∂σ) z at h
    rwa [hEq] at h
  have h1 : fderiv ℝ P =ᶠ[𝓝 x] fun z => ∫ y in K, F z y ∂σ := by
    filter_upwards [hV.mem_nhds hx] with z hz
    exact (hderiv z hz).fderiv
  have h2 : HasFDerivAt (fun z => ∫ y in K, F z y ∂σ) (∫ y in K, L y ∂σ) x :=
    hasFDerivAt_integral_of_contDiffOn (hV.mem_nhds hx) hK (measure_ne_top σ K) Subset.rfl hF
  change fderiv ℝ (fderiv ℝ P) x = ∫ y, L y ∂σ
  rw [(h2.congr_of_eventuallyEq h1).fderiv, hrestrict]

set_option backward.isDefEq.respectTransparency false in
/-- The Laplacian commutes with integrating in a compactly carried parameter
when the integrand and its first two spatial derivatives are continuous. -/
theorem laplacian_integral_eq_integral_laplacian {n : ℕ} (σ : Measure (Ambient n))
    [IsFiniteMeasure σ] {K V : Set (Ambient n)} (hK : IsCompact K) (hσ : σ Kᶜ = 0)
    (hV : IsOpen V) (f : Ambient n → Ambient n → ℝ)
    (hc : ContDiffOn ℝ 2 (Function.uncurry f) (V ×ˢ K)) {x : Ambient n} (hx : x ∈ V) :
    Δ (fun z => ∫ y, f z y ∂σ) x = ∫ y, Δ (fun z => f z y) x ∂σ := by
  let P (z : Ambient n) := ∫ y, f z y ∂σ
  let F (z y : Ambient n) := fderiv ℝ (fun u => f u y) z
  let : NormedAddCommGroup (Ambient n →L[ℝ] ℝ) := inferInstance
  let : NormedAddCommGroup (Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ) := inferInstance
  let L (y : Ambient n) := fderiv ℝ (fun z => F z y) x
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hF : ContDiffOn ℝ 1 (Function.uncurry F) (V ×ˢ K) := hc.fderiv_left hV
  have hrestrict : σ.restrict K = σ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hσ)
  have h2' : fderiv ℝ (fderiv ℝ P) x = ∫ y in K, L y ∂σ := by
    rw [hrestrict]
    exact fderiv_fderiv_integral_eq_integral σ hK hσ hV f hc hx
  have hLc : ContinuousOn L K := by
    have h : ContinuousOn (fun q : Ambient n × Ambient n =>
        fderiv ℝ (fun z => F z q.2) q.1) (V ×ˢ K) :=
      (hF.fderiv_left (n := 0) hV).continuousOn
    have hc_pair : ContinuousOn (fun y : Ambient n => (x, y)) K := by fun_prop
    have hmap : MapsTo (fun y : Ambient n => (x, y)) K (V ×ˢ K) := fun _ hy => ⟨hx, hy⟩
    have hComp := ContinuousOn.comp' (f := fun y : Ambient n => (x, y)) h hc_pair hmap
    change ContinuousOn L K at hComp
    exact hComp
  have hLi := ContinuousOn.integrableOn_compact
    (E := Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ) (μ := σ) hK hLc
  have hLi' (i : Fin n) := ContinuousOn.integrableOn_compact
    (E := Ambient n →L[ℝ] ℝ) (μ := σ) hK (hLc.clm_apply (continuousOn_const (c := b i)))
  have hdiag (i : Fin n) :
      iteratedFDeriv ℝ 2 P x ![b i, b i] =
      ∫ y in K, iteratedFDeriv ℝ 2 (fun z => f z y) x ![b i, b i] ∂σ := by
    simp_rw [iteratedFDeriv_two_apply]
    rw [h2']
    change ((∫ y in K, L y ∂σ) (b i)) (b i) = ∫ y in K, L y (b i) (b i) ∂σ
    rw [ContinuousLinearMap.integral_apply hLi, ContinuousLinearMap.integral_apply (hLi' i)]
  have hdiag_int (i : Fin n) :
      IntegrableOn (fun y => iteratedFDeriv ℝ 2 (fun z => f z y) x ![b i, b i]) K σ := by
    simp_rw [iteratedFDeriv_two_apply]
    have hscalar : ContinuousOn (fun y => L y (b i) (b i)) K :=
      (hLc.clm_apply continuousOn_const).clm_apply continuousOn_const
    exact ContinuousOn.integrableOn_compact (μ := σ) hK hscalar
  change Δ P x = ∫ y, Δ (fun z => f z y) x ∂σ
  calc
    _ = ∑ i, ∫ y in K, iteratedFDeriv ℝ 2 (fun z => f z y) x ![b i, b i] ∂σ := by
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
      exact Finset.sum_congr rfl (fun i _ => hdiag i)
    _ = ∫ y in K, ∑ i, iteratedFDeriv ℝ 2 (fun z => f z y) x ![b i, b i] ∂σ :=
      (integral_finsetSum _ (fun i _ => hdiag_int i)).symm
    _ = _ := by
      rw [hrestrict]
      apply integral_congr_ae
      exact ae_of_all _ (fun y => (congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (fun z => f z y) b) x).symm)

end Codimension
