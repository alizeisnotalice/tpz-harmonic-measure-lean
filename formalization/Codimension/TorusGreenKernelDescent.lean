module
public import Codimension.TorusPeriodizedSource
public import Codimension.TorusGreenLocalHessian
public import Codimension.TorusGreenConvolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal

noncomputable local instance greenKernelDescentHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance greenKernelDescentHaarInvariant : Measure.IsAddHaarMeasure
    (volume : Measure UnitAddCircle) := inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

namespace Codimension

theorem measurable_unitEuclideanShortHeatDensity (d : Type*) [Fintype d] :
    Measurable (unitEuclideanShortHeatDensity d) :=
  (measurable_productGaussianDensity_joint d).stronglyMeasurable.integral_prod_left'.measurable

theorem measurable_torusGreenDensityOnCube (d : Type*) [Fintype d] :
    Measurable (torusGreenDensityOnCube (d:=d)) := by
  unfold torusGreenDensityOnCube
  refine ((measurable_const.mul (Measurable.tsum fun m => ?_)).sub measurable_const).add ?_
  · exact (Complex.continuous_ofReal.measurable.comp (measurable_unitEuclideanShortHeatDensity d)).comp
      (measurable_id.add measurable_const)
  · exact torusLateGreenRep.continuous.measurable.comp (measurable_unitTorusQuotient d)

theorem torusGreenDensityOnCube_periodic {d : Type*} [Fintype d]
    (x : d → ℝ) (p : d → ℤ) :
    torusGreenDensityOnCube (x + fun i => (p i : ℝ)) = torusGreenDensityOnCube x := by
  unfold torusGreenDensityOnCube
  rw [unitTorusQuotient_add_lattice]
  congr 3
  let e := Equiv.addLeft p
  have h := e.tsum_eq fun m : d → ℤ => (unitEuclideanShortHeatDensity d
    (x+fun i => (m i : ℝ)) : ℂ)
  change (∑' m : d → ℤ, (unitEuclideanShortHeatDensity d (x+fun i => ((p+m) i : ℝ)) : ℂ)) = _ at h
  simpa only [Pi.add_apply, Int.cast_add,Pi.add_def,← add_assoc] using h

noncomputable def torusGreenKernel {d : Type*} [Fintype d] (x : UnitAddTorus d) : ℂ :=
  torusGreenDensityOnCube (unitTorusSection d x)

theorem measurable_torusGreenKernel (d : Type*) [Fintype d] :
    Measurable (torusGreenKernel (d:=d)) :=
  (measurable_torusGreenDensityOnCube d).comp (measurable_unitTorusSection d)

theorem torusGreenKernel_lift {d : Type*} [Fintype d] (x : d → ℝ) :
    torusGreenKernel (unitTorusQuotient d x) = torusGreenDensityOnCube x := by
  obtain ⟨m,hm⟩ := unitTorusQuotient_eq_implies_lattice x
    (unitTorusSection d (unitTorusQuotient d x)) (unitTorusQuotient_unitTorusSection d _).symm
  unfold torusGreenKernel
  conv_rhs => rw [hm]
  exact (torusGreenDensityOnCube_periodic _ m).symm

theorem integrable_torusGreenKernel (d : Type*) [Fintype d] :
    Integrable (torusGreenKernel (d:=d)) := by
  apply (measurePreserving_unitTorusQuotient d).integrable_comp
    (measurable_torusGreenKernel d).aestronglyMeasurable |>.mp
  have he : torusGreenKernel (d:=d) ∘ unitTorusQuotient d = torusGreenDensityOnCube :=
    funext torusGreenKernel_lift
  rw [he]
  exact torusGreenDensityOnCube_integrable

theorem torusGreenConvolution_eq_integral_torus {d : Type*} [Fintype d]
    (f : UnitAddTorus d → ℂ) (hf : Measurable f) (x : UnitAddTorus d) :
    torusGreenConvolution f x = ∫ y, torusGreenKernel y * f (x-y) := by
  have hQ := measurePreserving_unitTorusQuotient d
  have h : Measurable (fun y => torusGreenKernel y * f (x-y)) :=
    (measurable_torusGreenKernel d).mul (hf.comp (measurable_const.sub measurable_id))
  calc
    _ = ∫ y, (torusGreenKernel (unitTorusQuotient d y)) * f (x-unitTorusQuotient d y)
          ∂unitCubeMeasure d := by simp only [torusGreenConvolution,torusGreenKernel_lift]
    _ = ∫ y, torusGreenKernel y * f (x-y) ∂Measure.map (unitTorusQuotient d) (unitCubeMeasure d) :=
      (integral_map hQ.measurable.aemeasurable h.aestronglyMeasurable).symm
    _ = _ := by rw [hQ.map_eq]

/-- The identity uses exactly the descended kernel (including its zero mode)
on the torus and the unperiodized source on Euclidean space. -/
theorem torusGreenConvolution_re_periodizedSource {n : ℕ}
    (F : Ambient n → ℝ) (hF : ContDiff ℝ 0 F) (R B : ℝ)
    (hR : ∀ y, R < ‖y‖ → F y = 0) (hB : ∀ y, ‖torusPeriodizedSource F y‖ ≤ B)
    (x : Ambient n)
    (hI : Integrable (fun y : Ambient n => F y *
      (torusGreenDensityOnCube (WithLp.ofLp (x-y))).re)) :
    (torusGreenConvolution (fun u => (torusPeriodizedSource F u : ℂ))
      (unitTorusQuotient _ (WithLp.ofLp x))).re =
      ∫ y, F y * (torusGreenDensityOnCube (WithLp.ofLp (x-y))).re := by
  let q := unitTorusQuotient (Fin n)
  let u := q (WithLp.ofLp x)
  let ρ := torusPeriodizedSource F
  let K := torusGreenKernel (d:=Fin n)
  have hρ : Measurable ρ := measurable_torusPeriodizedSource F hF R hR
  have hK := measurable_torusGreenKernel (Fin n)
  have hCK : Integrable K := integrable_torusGreenKernel _
  have hbig : Integrable (fun y => K y * (ρ (u-y) : ℂ)) := by
    refine (hCK.norm.mul_const B).mono'
      (hK.mul (Complex.continuous_ofReal.measurable.comp
        (hρ.comp (measurable_const.sub measurable_id)))).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  have hreal : (fun y : UnitAddTorus (Fin n) => (K y * (ρ (u-y) : ℂ)).re) =
      fun y => ρ (u-y) * (K y).re := by
    funext y
    simp [Complex.mul_re,mul_comm]
  have hsub : Measurable (fun y : UnitAddTorus (Fin n) => u-y) := (measurable_const (a := u)).sub measurable_id
  have hg : Measurable (fun y => (K (u-y)).re) :=
    Complex.continuous_re.measurable.comp (hK.comp hsub)
  have he (y : Ambient n) : K (u-q (WithLp.ofLp y)) =
      torusGreenDensityOnCube (WithLp.ofLp (x-y)) := by
    change K (q (WithLp.ofLp x)-q (WithLp.ofLp y)) = _
    rw [← unitTorusQuotient_sub]
    exact torusGreenKernel_lift _
  change (torusGreenConvolution (Complex.ofReal ∘ ρ) u).re = _
  rw [torusGreenConvolution_eq_integral_torus _ (Complex.continuous_ofReal.measurable.comp hρ),
    show (∫ y, torusGreenKernel y * (Complex.ofReal ∘ ρ) (u-y)).re =
      ∫ y, (K y * (ρ (u-y) : ℂ)).re from (integral_re hbig).symm,hreal]
  have hs (y : UnitAddTorus (Fin n)) : u - (u-y) = y := by abel
  trans ∫ y, ρ y * (K (u-y)).re
  · haveI : (volume : Measure (UnitAddTorus (Fin n))).IsNegInvariant := by
      constructor
      change Measure.map (fun y : UnitAddTorus (Fin n) => -y) _ = _
      exact (measurePreserving_pi (fun _ : Fin n => (volume : Measure UnitAddCircle)) _ (fun _ : Fin n =>
        Measure.measurePreserving_neg (volume : Measure UnitAddCircle))).map_eq
    rw [← integral_sub_left_eq_self (fun y => ρ y * (K (u-y)).re) volume u]
    simp only [hs]
  · have hi' : Integrable (fun y : Ambient n => F y * (K (u-q (WithLp.ofLp y))).re) := by
      simpa only [he] using hI
    have hh := integral_torusPeriodizedSource_mul F hF R hR (fun y => (K (u-y)).re) hg hi'
    rw [hh]
    apply integral_congr_ae
    exact ae_of_all _ fun y => congrArg (fun z : ℂ => F y * z.re) (he y)

end Codimension
