module
public import Codimension.TorusBrownianLaw
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory Function
open scoped Interval ENNReal

noncomputable local instance torusPeriodicIBPHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusPeriodicIBPHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

/-- Product probability measure on the half-open unit cube. -/
noncomputable def unitCubeMeasure (d : Type*) [Fintype d] : Measure (d → ℝ) :=
  Measure.pi fun _ : d => (volume : Measure ℝ).restrict (Ioc 0 1)

noncomputable instance unitCubeMeasure_isFinite (d : Type*) [Fintype d] :
    IsFiniteMeasure (unitCubeMeasure d) := by
  unfold unitCubeMeasure
  infer_instance

theorem measurePreserving_unitTorusQuotient (d : Type*) [Fintype d] :
    MeasurePreserving (unitTorusQuotient d) (unitCubeMeasure d)
      (volume : Measure (UnitAddTorus d)) := by
  change MeasurePreserving (unitTorusQuotient d) (unitCubeMeasure d)
    (Measure.pi (fun _ : d => (volume : Measure UnitAddCircle)))
  apply measurePreserving_pi
  intro i
  change MeasurePreserving ((↑) : ℝ → UnitAddCircle) ((volume : Measure ℝ).restrict (Ioc 0 1)) AddCircle.haarAddCircle
  simpa only [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul, zero_add] using
    UnitAddCircle.measurePreserving_mk 0

/-- A coordinate derivative integrates to zero on the cube if its
primitive has matching face values. -/
theorem integral_unitCube_coordinateDerivative_eq_zero {n : ℕ}
    (i : Fin (n+1)) (F DF : (Fin (n+1) → ℝ) → ℝ)
    (hI : Integrable DF (unitCubeMeasure (Fin (n+1))))
    (hder : ∀ (y : Fin n → ℝ) (s : ℝ), s ∈ Icc 0 1 →
      HasDerivAt (fun u => F (i.insertNth u y)) (DF (i.insertNth s y)) s)
    (hper : ∀ y : Fin n → ℝ, F (i.insertNth 1 y) = F (i.insertNth 0 y)) :
    (∫ x, DF x ∂unitCubeMeasure (Fin (n+1))) = 0 := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
  have hPres : MeasurePreserving E (ν.prod (unitCubeMeasure (Fin n))) (unitCubeMeasure (Fin (n+1))) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) i).symm _
  have hIE : Integrable (fun x => DF (E x)) (ν.prod (unitCubeMeasure (Fin n))) :=
    hPres.integrable_comp_of_integrable hI
  rw [← hPres.integral_comp' DF,integral_prod_symm _ hIE]
  have hLeft : ∀ᵐ y ∂unitCubeMeasure (Fin n), Integrable (fun s => DF (i.insertNth s y)) ν := by
    simpa only [E,MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk] using hIE.prod_left_ae
  have hZero : ∀ᵐ y ∂unitCubeMeasure (Fin n), (∫ s, DF (E (s,y)) ∂ν) = 0 := by
    filter_upwards [hLeft] with y hy
    change (∫ s in Ioc (0:ℝ) 1, DF (i.insertNth s y)) = 0
    have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)).mpr hy
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hder y s (by simpa only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hs)) hint,
      hper y,sub_self]
  simpa using integral_congr_ae hZero

theorem integral_unitCube_coordinate_integration_by_parts {n : ℕ}
    (i : Fin (n+1)) (F G DF DG : (Fin (n+1) → ℝ) → ℝ)
    (hI₁ : Integrable (fun x => DF x * G x) (unitCubeMeasure (Fin (n+1))))
    (hI₂ : Integrable (fun x => F x * DG x) (unitCubeMeasure (Fin (n+1))))
    (hF : ∀ (y : Fin n → ℝ) (s : ℝ), s ∈ Icc 0 1 →
      HasDerivAt (fun u => F (i.insertNth u y)) (DF (i.insertNth s y)) s)
    (hG : ∀ (y : Fin n → ℝ) (s : ℝ), s ∈ Icc 0 1 →
      HasDerivAt (fun u => G (i.insertNth u y)) (DG (i.insertNth s y)) s)
    (hperF : ∀ y : Fin n → ℝ, F (i.insertNth 1 y) = F (i.insertNth 0 y))
    (hperG : ∀ y : Fin n → ℝ, G (i.insertNth 1 y) = G (i.insertNth 0 y)) :
    (∫ x, F x * DG x ∂unitCubeMeasure (Fin (n+1))) =
      -(∫ x, DF x * G x ∂unitCubeMeasure (Fin (n+1))) := by
  have h := integral_unitCube_coordinateDerivative_eq_zero i (fun x => F x * G x)
    (fun x => DF x * G x + F x * DG x) (hI₁.add hI₂)
    (fun y s hs => (hF y s hs).mul (hG y s hs))
    (fun y => by rw [hperF y,hperG y])
  rw [integral_add hI₁ hI₂] at h
  linarith

theorem unitTorusQuotient_insertNth_one_eq_zero {n : ℕ}
    (i : Fin (n+1)) (y : Fin n → ℝ) :
    unitTorusQuotient (Fin (n+1)) (i.insertNth 1 y) =
      unitTorusQuotient (Fin (n+1)) (i.insertNth 0 y) := by
  funext j
  refine (Fin.forall_iff_succAbove (P := fun j => unitTorusQuotient (Fin (n+1)) (i.insertNth 1 y) j =
    unitTorusQuotient (Fin (n+1)) (i.insertNth 0 y) j) i).mpr ⟨?_,?_⟩ j
  · simp only [unitTorusQuotient,Fin.insertNth_apply_same]
    rw [AddCircle.coe_period,AddCircle.coe_zero]
  · intro k
    simp only [unitTorusQuotient,Fin.insertNth_apply_succAbove]

theorem continuous_integrable_unitCube {d : Type*} [Fintype d]
    {F : (d → ℝ) → ℝ} (hF : Continuous F) :
    Integrable F (unitCubeMeasure d) := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  let _ : IsProbabilityMeasure ν := ⟨by simp [ν,Real.volume_Ioc]⟩
  have hcoord (i : d) : ∀ᵐ x ∂unitCubeMeasure d, x i ∈ Ioc (0:ℝ) 1 := by
    let μ : d → Measure ℝ := fun _ => ν
    have hμ := measurePreserving_eval μ i
    apply ae_of_ae_map hμ.aemeasurable
    rw [hμ.map_eq]
    exact ae_restrict_mem measurableSet_Ioc
  have hs : ∀ᵐ x ∂unitCubeMeasure d, x ∈ Icc (fun _ => (0:ℝ)) (fun _ => 1) := by
    filter_upwards [ae_all_iff.mpr hcoord] with x hx
    exact ⟨fun i => (hx i).1.le, fun i => (hx i).2⟩
  obtain ⟨B,hB⟩ := (isCompact_Icc (α := d → ℝ)).exists_bound_of_continuousOn hF.continuousOn
  exact (integrable_const B).mono' hF.aestronglyMeasurable (hs.mono hB)

end Codimension
