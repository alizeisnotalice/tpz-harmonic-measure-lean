module
public import Codimension.SpectralObserverNewton
public import Codimension.TorusCentralChart
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal InnerProductSpace

noncomputable local instance spectralTraceFreeHaar : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩
noncomputable local instance spectralTraceFreeProb : IsProbabilityMeasure
    (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

noncomputable local instance spectralTraceFreeDecidable (p : Prop) : Decidable p := Classical.propDecidable p

namespace Codimension

local notation "SpectralHessian" => (Ambient 3 →L[ℝ] Ambient 3 →L[ℝ] ℝ)
noncomputable local instance spectralTraceFreeHessGroup : NormedAddCommGroup SpectralHessian :=
  ContinuousLinearMap.toNormedAddCommGroup

theorem spectralHessian_apply_apply_bound (H : SpectralHessian) (u v : Ambient 3)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖H u v‖ ≤ ‖H‖ := by
  exact ((le_opNorm (H u) v).trans_eq (by rw [hv,mul_one])).trans
    ((le_opNorm H u).trans_eq (by rw [hu,mul_one]))

theorem spectralHessian_contraction_of_mask {X : Type*} (S : Set X)
    (u : S → Ambient 3) (x : X) (H : SpectralHessian) :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    (∑ i : Fin 3, ∑ j : Fin 3, spectralObservationMask S u x i j * H (e i) (e j)) -
      (1/3:ℝ)*(∑ i : Fin 3, H (e i) (e i)) =
      if hx : x ∈ S then H (u ⟨x,hx⟩) (u ⟨x,hx⟩) -
        (1/3:ℝ)*(∑ i : Fin 3, H (e i) (e i)) else 0 := by
  classical
  dsimp only
  by_cases hx : x ∈ S
  · rw [dif_pos hx]
    congr 1
    simpa only [spectralObservationMask,dif_pos hx,Matrix.vecMulVec_apply] using
      sum_rankOne_hessian_three (u ⟨x,hx⟩) H
  · rw [dif_neg hx]
    apply sub_eq_zero.mpr
    simp only [spectralObservationMask,dif_neg hx,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp only [mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
    have hh (i : Fin 3) : (∑ j : Fin 3, if i = j then
        (1/3:ℝ) * H (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)
        else 0) = (1/3:ℝ) * H (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
      simp [Finset.sum_ite_eq]
    simp_rw [hh]
    rw [Finset.mul_sum]

/-- Pointwise comparison: the unit directional error and the mean trace
error each cost at most C, with no loss in the coefficient of the pairing. -/
theorem spectralTraceFreeMask_pointwise (P : Set (Ambient 3)) (u : Ambient 3 → Ambient 3)
    (hU : ∀ z ∈ P, ‖u z‖ = 1) (N G : Ambient 3 → SpectralHessian)
    (hTr : ∀ z ∈ P, ∑ i : Fin 3, N z (EuclideanSpace.basisFun _ ℝ i)
      (EuclideanSpace.basisFun _ ℝ i) = 0)
    {C : ℝ} (hC : 0 ≤ C) (hD : ∀ z ∈ P, ‖G z-N z‖ ≤ C)
    (w : UnitAddTorus (Fin 3)) :
    let z := unitTorusCentralSection 3 w
    let S := unitTorusCentralSection 3 ⁻¹' P
    let v := fun t : S => u (unitTorusCentralSection 3 t)
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    P.indicator (fun x => N x (u x) (u x)) z ≤
      (∑ i : Fin 3, ∑ j : Fin 3, spectralObservationMask S v w i j * G z (e i) (e j)) -
        (1/3:ℝ)*(∑ i : Fin 3, G z (e i) (e i)) + 2*C := by
  classical
  dsimp only
  rw [spectralHessian_contraction_of_mask]
  let z := unitTorusCentralSection 3 w
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  by_cases hz : z ∈ P
  · rw [indicator_of_mem hz,dif_pos (show w ∈ unitTorusCentralSection 3 ⁻¹' P from hz)]
    change N z (u z) (u z) ≤ G z (u z) (u z) -
      (1/3:ℝ)*(∑ i : Fin 3, G z (e i) (e i)) + 2*C
    have huv := spectralHessian_apply_apply_bound (G z-N z) (u z) (u z) (hU z hz) (hU z hz)
    have hDir : N z (u z) (u z) - G z (u z) (u z) ≤ C := by
      have h := huv.trans (hD z hz)
      change ‖G z (u z) (u z) - N z (u z) (u z)‖ ≤ C at h
      rw [Real.norm_eq_abs,abs_le] at h
      linarith [h.1]
    have hEach (i : Fin 3) : G z (e i) (e i) - N z (e i) (e i) ≤ C := by
      have hn : ‖e i‖ = 1 := e.orthonormal.norm_eq_one i
      have h := (spectralHessian_apply_apply_bound (G z-N z) (e i) (e i) hn hn).trans (hD z hz)
      change ‖G z (e i) (e i) - N z (e i) (e i)‖ ≤ C at h
      exact le_of_abs_le h
    have htrace := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hEach i)
    rw [Finset.sum_sub_distrib,hTr z hz] at htrace
    simp at htrace
    linarith
  · rw [indicator_of_notMem hz,dif_neg (show w ∉ unitTorusCentralSection 3 ⁻¹' P from hz)]
    linarith

/-- The actual Euclidean positive integral, not a toroidal surrogate,
is bounded by the real torus matrix pairing up to the uniform error. -/
theorem spectralTraceFreeMask_integrated (P : Set (Ambient 3)) (hP : MeasurableSet P)
    (hCube : P ⊆ unitTorusCentralCube 3) (u : Ambient 3 → Ambient 3)
    (hU : ∀ z ∈ P, ‖u z‖ = 1) (N G : Ambient 3 → SpectralHessian)
    (hMeas : Measurable (fun z => N z (u z) (u z)))
    (hPos : ∀ z ∈ P, 0 ≤ N z (u z) (u z))
    (hTr : ∀ z ∈ P, ∑ i : Fin 3, N z (EuclideanSpace.basisFun _ ℝ i)
      (EuclideanSpace.basisFun _ ℝ i) = 0)
    {C : ℝ} (hC : 0 ≤ C) (hD : ∀ z ∈ P, ‖G z-N z‖ ≤ C)
    :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    let S := unitTorusCentralSection 3 ⁻¹' P
    let v := fun t : S => u (unitTorusCentralSection 3 t)
    let A := fun w => ∑ i : Fin 3, ∑ j : Fin 3, spectralObservationMask S v w i j *
      G (unitTorusCentralSection 3 w) (e i) (e j)
    let T := fun w => ∑ i : Fin 3, G (unitTorusCentralSection 3 w) (e i) (e i)
    ∀ (hA : Integrable A) (hT : Integrable T) (hT₀ : (∫ w, T w) = 0),
    (∫⁻ z in P, ENNReal.ofReal (N z (u z) (u z))) ≤
      ENNReal.ofReal ((∫ w, A w) + 2*C) := by
  classical
  intro e S v A T hA hT hT₀
  let V (z : Ambient 3) := P.indicator (fun z => N z (u z) (u z)) z
  let U (w : UnitAddTorus (Fin 3)) := V (unitTorusCentralSection 3 w)
  let B (w : UnitAddTorus (Fin 3)) := A w - (1/3:ℝ)*T w + 2*C
  have hU₀ (w : UnitAddTorus (Fin 3)) : 0 ≤ U w := by
    unfold U V
    by_cases hw : unitTorusCentralSection 3 w ∈ P
    · rw [indicator_of_mem hw]; exact hPos _ hw
    · rw [indicator_of_notMem hw]
  have hUb (w : UnitAddTorus (Fin 3)) : U w ≤ B w :=
    spectralTraceFreeMask_pointwise P u hU N G hTr hC hD w
  have hB : Integrable B := (hA.sub (hT.const_mul (1/3:ℝ))).add (integrable_const (2*C))
  have hV : Measurable V := hMeas.indicator hP
  have hUM : Measurable U := hV.comp (measurable_unitTorusCentralSection 3)
  have hUI : Integrable U := by
    refine hB.mono hUM.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (hU₀ w),Real.norm_of_nonneg ((hU₀ w).trans (hUb w))]
    exact hUb w
  have hIB : (∫ w, B w) = (∫ w, A w)+2*C := by
    change (∫ w, (A - (fun u => (1/3:ℝ)*T u)) w + 2*C) = _
    rw [integral_add (hA.sub (hT.const_mul (1/3:ℝ))) (integrable_const _)]
    change (∫ w, A w-(1/3:ℝ)*T w) + (∫ _ : UnitAddTorus (Fin 3), 2*C) = _
    rw [integral_sub hA (hT.const_mul (1/3:ℝ)),integral_const_mul,hT₀,mul_zero,sub_zero]
    simp [Measure.real]
  have hL : (∫⁻ z in P, ENNReal.ofReal (N z (u z) (u z))) = ∫⁻ z, ENNReal.ofReal (V z) := by
    rw [← lintegral_indicator hP]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ P
    · rw [indicator_of_mem hz]
      change ENNReal.ofReal (N z (u z) (u z)) = ENNReal.ofReal (P.indicator _ z)
      rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]; change 0 = ENNReal.ofReal (P.indicator _ z)
      rw [indicator_of_notMem hz,ENNReal.ofReal_zero]
  have hv₀ (z : Ambient 3) (hz : z ∉ unitTorusCentralCube 3) : ENNReal.ofReal (V z) = 0 := by
    change ENNReal.ofReal (P.indicator _ z) = _
    rw [indicator_of_notMem (fun hp => hz (hCube hp)),ENNReal.ofReal_zero]
  rw [hL,← lintegral_unitTorusCentralSection _ hV.ennreal_ofReal hv₀]
  change (∫⁻ w, ENNReal.ofReal (U w)) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hUI (ae_of_all _ hU₀),← hIB]
  exact ENNReal.ofReal_le_ofReal (integral_mono hUI hB hUb)

end Codimension
