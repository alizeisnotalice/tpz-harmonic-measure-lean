module
public import Codimension.FisherMatrixField
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory Filter Function
open scoped Topology

namespace Codimension

/-- Joint measurability of a directional spatial derivative, without requiring
time continuity or any regularity on the complement of the positive time axis. -/
theorem measurable_spatialDirection {n : ℕ} (f : ℝ × Ambient n → ℝ)
    (hf : Measurable f) (hd : ∀ t > 0, Differentiable ℝ (fun x => f (t,x)))
    (e : Ambient n) :
    Measurable (fun p : ℝ × Ambient n =>
      if 0 < p.1 then fderiv ℝ (fun x => f (p.1,x)) p.2 e else 0) := by
  let h : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  let g : ℕ → ℝ × Ambient n → ℝ := fun k p =>
    if 0 < p.1 then (f (p.1, p.2 + h k • e) - f p) / h k else 0
  apply measurable_of_tendsto_metrizable (f := g)
  · intro k
    have hshift : Measurable (fun p : ℝ × Ambient n => (p.1,p.2 + h k • e)) :=
      measurable_fst.prodMk (measurable_snd.add_const _)
    exact ((hf.comp hshift).sub hf |>.div_const _).ite
      (measurableSet_Ioi.preimage measurable_fst) measurable_const
  · apply tendsto_pi_nhds.mpr
    intro p
    by_cases hp : 0 < p.1
    · have hlim : Tendsto h atTop (𝓝[≠] (0 : ℝ)) := by
        apply tendsto_nhdsWithin_iff.mpr
        exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Eventually.of_forall (fun k => by simp [h,show (k:ℝ)+1 ≠ 0 by positivity])⟩
      have ha : HasDerivAt (fun a : ℝ => p.2 + a • e) e 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p.2)
      have hz := ((show HasFDerivAt (fun x => f (p.1,x))
        (fderiv ℝ (fun x => f (p.1,x)) p.2) (p.2 + (0:ℝ) • e) from by
        simpa only [zero_smul,add_zero] using (hd p.1 hp p.2).hasFDerivAt).comp_hasDerivAt (0 : ℝ) ha)
      have H := hz.tendsto_slope_zero.comp hlim
      simpa only [g,ite_eq_left hp,Function.comp_def,div_eq_inv_mul,smul_eq_mul,zero_add,zero_smul,add_zero,Prod.mk.eta] using H
    · simp only [g,ite_eq_right hp]
      exact tendsto_const_nhds

theorem contDiff_two_log_gaussianConvolution {n : ℕ}
    (μ : Measure (Ambient n)) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 2 (fun x => Real.log (gaussianConvolution μ t x)) :=
  (contDiff_two_gaussianConvolution μ ht).log
    (fun x => (gaussianConvolution_pos μ (NeZero.ne μ) ht x).ne')

/-- Actual scaled logarithmic heat Hessian, with a zero extension at nonpositive
times. The slab measure is supported in positive times. -/
noncomputable def fisherHeatField {n : ℕ} (μ : Measure (Ambient n))
    (p : ℝ × Ambient n) : FisherMatrix n :=
  if 0 < p.1 then -p.1 • fisherMatrixOfHessian
    (fderiv ℝ (fderiv ℝ (fun x => Real.log (gaussianConvolution μ p.1 x))) p.2)
  else 0

theorem measurable_fisherHeatField {n : ℕ}
    (μ : Measure (Ambient n)) [IsProbabilityMeasure μ] :
    Measurable (fisherHeatField μ) := by
  let f : ℝ × Ambient n → ℝ := fun p => Real.log (gaussianConvolution μ p.1 p.2)
  have hf : Measurable f := Real.measurable_log.comp (measurable_gaussianConvolution_joint μ)
  have hcoord (i j : Fin n) : Measurable (fun p : ℝ × Ambient n =>
      if 0 < p.1 then (fderiv ℝ (fderiv ℝ (fun x => f (p.1,x))) p.2)
        (fisherBasis n i) (fisherBasis n j) else 0) := by
    let Dj : ℝ × Ambient n → ℝ := fun p => if 0 < p.1 then
      fderiv ℝ (fun x => f (p.1,x)) p.2 (fisherBasis n j) else 0
    have hDj : Measurable Dj := measurable_spatialDirection f hf
      (fun t ht => (contDiff_two_log_gaussianConvolution μ ht).differentiable (by norm_num)) _
    have hDjEq (t : ℝ) (ht : 0 < t) :
        (fun x => Dj (t,x)) =
        fun x => fderiv ℝ (fun z => f (t,z)) x (fisherBasis n j) := by
      funext x
      exact ite_eq_left ht
    have hFD (t : ℝ) (ht : 0 < t) :
        Differentiable ℝ (fderiv ℝ (fun x => f (t,x))) :=
      (((contDiff_succ_iff_fderiv (n := 1)).mp
        (contDiff_two_log_gaussianConvolution μ ht)).2.2).differentiable (by norm_num)
    let ev := ContinuousLinearMap.apply ℝ ℝ (fisherBasis n j)
    have hDjd (t : ℝ) (ht : 0 < t) : Differentiable ℝ (fun x => Dj (t,x)) := by
      rw [hDjEq t ht]
      exact ev.differentiable.comp (hFD t ht)
    convert measurable_spatialDirection Dj hDj hDjd (fisherBasis n i) using 1
    funext p
    by_cases hp : 0 < p.1
    · rw [ite_eq_left hp,ite_eq_left hp,hDjEq _ hp]
      have H := ev.hasFDerivAt.comp p.2 ((hFD p.1 hp p.2).hasFDerivAt)
      exact (congrArg (fun L : Ambient n →L[ℝ] ℝ => L (fisherBasis n i)) H.fderiv).symm
    · simp [hp]
  let B : ℝ × Ambient n → Fin n × Fin n → ℝ := fun p ij =>
    if 0 < p.1 then (fderiv ℝ (fderiv ℝ (fun x => f (p.1,x))) p.2)
      (fisherBasis n ij.1) (fisherBasis n ij.2) else 0
  have hB : Measurable B := measurable_pi_iff.mpr (fun ij => hcoord ij.1 ij.2)
  have hLp : Continuous (WithLp.toLp 2 : (Fin n × Fin n → ℝ) → FisherMatrix n) :=
    (PiLp.continuous_toLp 2 _)
  have hh := measurable_fst.neg.smul (hLp.measurable.comp hB)
  convert hh using 1
  funext p
  by_cases hp : 0 < p.1
  · simp [fisherHeatField,hp,B,f,fisherMatrixOfHessian]
  · simp [fisherHeatField,hp,B,Pi.zero_def]

end Codimension
