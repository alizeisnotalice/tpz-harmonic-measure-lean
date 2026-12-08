module
public import Codimension.TorusHeatClosedRange
public import Codimension.TorusBrownianMask
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory Filter
open scoped NNReal ENNReal Matrix

noncomputable local instance torusRealBoundsHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusRealBoundsHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance torusRealBoundsHaarInvariant : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

namespace Codimension

theorem memLp_bounded_real_to_complex {d : Type*} [Fintype d]
    (f : UnitAddTorus d → ℝ) (hf : Measurable f) (B : ℝ) (hb : ∀ x, ‖f x‖ ≤ B) :
    MemLp (fun x => (f x : ℂ)) 2 (volume : Measure (UnitAddTorus d)) :=
  MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hf).aestronglyMeasurable B
    (ae_of_all _ fun x => by simpa only [Complex.norm_real] using hb x)

noncomputable def torusRealHeatRep {d : Type*} [Fintype d] (t : ℝ≥0)
    (f : UnitAddTorus d → ℝ) (hf : Measurable f) (B : ℝ) (hb : ∀ x, ‖f x‖ ≤ B)
    (x : UnitAddTorus d) : ℝ :=
  (unitAddTorusHeatFourierRepresentative multiTorusFrequencySq ((t:ℝ)/2)
    ((memLp_bounded_real_to_complex f hf B hb).toLp (fun y => (f y : ℂ))) x).re

theorem continuous_torusRealHeatRep {d : Type*} [Fintype d] (t : ℝ≥0)
    (f : UnitAddTorus d → ℝ) (hf : Measurable f) (B : ℝ) (hb : ∀ x, ‖f x‖ ≤ B) :
    Continuous (torusRealHeatRep t f hf B hb) :=
  Complex.continuous_re.comp (ContinuousMap.continuous _)

theorem torusRealHeatRep_ae_eq_average {d : Type*} [Fintype d]
    {t : ℝ≥0} (ht : 0 < (t:ℝ)) (f : UnitAddTorus d → ℝ) (hf : Measurable f)
    (B : ℝ) (hb : ∀ x, ‖f x‖ ≤ B) :
    torusRealHeatRep t f hf B hb =ᵐ[volume] unitTorusBrownianAverage t f := by
  let ν := unitTorusBrownianLaw d t
  let _ : IsProbabilityMeasure ν := unitTorusBrownianLaw_isProbabilityMeasure d t
  have h := unitTorusBrownian_continuous_ae_eq ht (fun x => (f x : ℂ))
    (Complex.continuous_ofReal.measurable.comp hf) B
      (fun x => by simpa only [Complex.norm_real] using hb x)
      (memLp_bounded_real_to_complex f hf B hb)
  filter_upwards [h] with x hx
  change _ = (∫ y, f (x-y) ∂ν)
  unfold torusRealHeatRep
  rw [hx]
  have hi : Integrable (fun y => (f (x-y) : ℂ)) ν := by
    apply (integrable_const B).mono'
    · exact (Complex.continuous_ofReal.measurable.comp
        (hf.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    · exact ae_of_all _ fun y => by simpa only [Complex.norm_real] using hb (x-y)
  exact (integral_re hi).symm

theorem torusRealHeatRep_bounds {d : Type*} [Fintype d] {t : ℝ≥0}
    (ht : 0 < (t:ℝ)) (f : UnitAddTorus d → ℝ) (hf : Measurable f)
    (B : ℝ) (hb : ∀ x, ‖f x‖ ≤ B) {lo hi : ℝ} (hh : ∀ x, lo ≤ f x ∧ f x ≤ hi)
    (x : UnitAddTorus d) : torusRealHeatRep t f hf B hb x ∈ Icc lo hi := by
  apply continuous_mem_closed_of_ae volume (continuous_torusRealHeatRep t f hf B hb) isClosed_Icc
  filter_upwards [torusRealHeatRep_ae_eq_average ht f hf B hb] with y hy
  exact hy ▸ unitTorusBrownianAverage_bounds t hf hh y

theorem torusRealHeatRep_matrix_floor {d : Type*} [Fintype d] {t : ℝ≥0}
    (ht : 0 < (t:ℝ)) (M : UnitAddTorus d → Matrix (Fin 3) (Fin 3) ℝ)
    {ell B : ℝ} (h₀ : 0 ≤ ell) (h₁ : ell < 1)
    (hM : ∀ y, (M y).PosSemidef ∧ (M y).trace = 1)
    (hm : ∀ i j, Measurable (fun y => M y i j))
    (hb : ∀ y i j, ‖M y i j‖ ≤ B) (x : UnitAddTorus d) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
      torusRealHeatRep t (fun y => M y i j) (hm i j) B (fun y => hb y i j) x
    let U := spectralFloorMask ell A
    U.PosDef ∧ U.trace = 1 ∧
      (U - ((1-ell)/3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef := by
  let A (x : UnitAddTorus d) : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
    torusRealHeatRep t (fun y => M y i j) (hm i j) B (fun y => hb y i j) x
  have hA : Continuous A := continuous_pi fun i => continuous_pi fun j =>
    continuous_torusRealHeatRep t (fun y => M y i j) (hm i j) B (fun y => hb y i j)
  have hclosed : IsClosed {T : Matrix (Fin 3) (Fin 3) ℝ | T.PosSemidef ∧ T.trace = 1} := by
    have hc : IsClosed {T : Matrix (Fin 3) (Fin 3) ℝ | T.PosSemidef} := isClosed_setOfPred_posSemidef
    have hh : Continuous (Matrix.trace : Matrix (Fin 3) (Fin 3) ℝ → ℝ) := by
      unfold Matrix.trace
      fun_prop
    exact hc.inter (isClosed_eq hh continuous_const)
  have hAE : ∀ᵐ y ∂volume, A y ∈ {T : Matrix (Fin 3) (Fin 3) ℝ | T.PosSemidef ∧ T.trace = 1} := by
    have h := ae_all_iff.mpr (fun i : Fin 3 => ae_all_iff.mpr (fun j : Fin 3 =>
      torusRealHeatRep_ae_eq_average ht (fun y => M y i j) (hm i j) B (fun y => hb y i j)))
    filter_upwards [h] with y hy
    let ν := unitTorusBrownianLaw d t
    let _ : IsProbabilityMeasure ν := unitTorusBrownianLaw_isProbabilityMeasure d t
    have hI (i j : Fin 3) : Integrable (fun z => M (y-z) i j) ν :=
      (integrable_const B).mono' ((hm i j).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        (ae_of_all _ (fun z => hb (y-z) i j))
    have hAy : A y = fun i j => ∫ z, M (y-z) i j ∂ν := by ext i j; exact hy i j
    rw [hAy]
    exact spectral_average_traceOne_mask ν (fun z => M (y-z)) (ae_of_all _ (fun z => hM (y-z))) hI
  have hAx := continuous_mem_closed_of_ae volume hA hclosed hAE x
  exact ⟨spectralFloorMask_posDef hAx.1 h₀ h₁,spectralFloorMask_trace hAx.2 ell,
    spectralFloorMask_lower hAx.1 h₀⟩

end Codimension
