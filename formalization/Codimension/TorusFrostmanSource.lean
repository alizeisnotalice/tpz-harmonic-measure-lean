module
public import Codimension.FrostmanRadialDensity
public import Codimension.TorusPeriodizedSource
public import Codimension.FrostmanEntropyTransfer
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal

noncomputable local instance torusFrostmanSourceHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusFrostmanSourceProbability : IsProbabilityMeasure
    (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

/-- Periodization of the actual radial probability mollification used in
Theorem 4.1, including the uniform Frostman growth rate in its radius. -/
theorem torusFrostmanSource_probability {n : ℕ} {μ : Measure (Ambient n)}
    [IsProbabilityMeasure μ] {s R : ℝ} (hμ : IsFrostman s μ)
    (hR : ∀ᵐ y ∂μ, ‖y‖ ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r ∈ Ioc (0:ℝ) 1, R+r < 1/2 →
      let ρ := torusPeriodizedSource (frostmanRadialDensity μ r)
      Measurable ρ ∧ Integrable ρ ∧ (∫ x, ρ x) = 1 ∧
      (∀ x, ρ x ∈ Icc 0 (B*r^(s-(n:ℝ)))) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (unitPeriodize (frostmanRadialDensity μ r)) := by
  obtain ⟨B,hB,hF⟩ := frostmanRadialDensity_le hμ
  refine ⟨B,hB,?_⟩
  intro r hr hsmall
  dsimp only
  let F := frostmanRadialDensity μ r
  let A := B*r^(s-(n:ℝ))
  have hA : 0 ≤ A := mul_nonneg hB (Real.rpow_nonneg hr.1.le _)
  have hzero (x : Ambient n) (hx : R+r < ‖x‖) : F x = 0 :=
    frostmanRadialDensity_zero_outside hr.1 hR hx.le
  have hc := contDiff_frostmanRadialDensity μ hr.1
  have hc0 : ContDiff ℝ 0 F := hc.of_le (by simp)
  have hm := measurable_torusPeriodizedSource F hc0 (R+r) hzero
  have hb (x : UnitAddTorus (Fin n)) : torusPeriodizedSource F x ∈ Icc 0 A :=
    unitPeriodize_mem_Icc F hsmall hA hzero
      (fun y => ⟨frostmanRadialDensity_nonneg μ hr.1 y,hF r hr y⟩) _
  obtain ⟨hI,hMass⟩ := frostmanRadialDensity_integral_mass μ hr.1
  have hi : Integrable (torusPeriodizedSource F) :=
    (integrable_const A).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hb x).1]; exact (hb x).2)
  refine ⟨hm,hi,?_,hb,contDiff_unitPeriodize F hc (R+r) hzero⟩
  rw [integral_torusPeriodizedSource F hI hc0 (R+r) hzero,hMass,measure_univ,ENNReal.toReal_one]

end Codimension
