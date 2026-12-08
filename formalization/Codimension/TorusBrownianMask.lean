module
public import Codimension.TorusBrownianLaw
public import Codimension.SpectralMaskAverage
import Mathlib.Tactic

@[expose] public section
open MeasureTheory
open scoped Matrix NNReal

namespace Codimension

/-- The positive Gaussian representation retains the matrix floor and unit
trace at every observer point. -/
theorem unitTorusBrownian_mask_floor {d : Type*} [Fintype d] (t : ℝ≥0)
    (M : UnitAddTorus d → Matrix (Fin 3) (Fin 3) ℝ) (x : UnitAddTorus d)
    {ell B : ℝ} (h₀ : 0 ≤ ell) (h₁ : ell < 1)
    (hM : ∀ y, (M y).PosSemidef ∧ (M y).trace = 1)
    (hm : ∀ i j, Measurable (fun y => M y i j))
    (hb : ∀ y i j, ‖M y i j‖ ≤ B) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j => unitTorusBrownianAverage t (fun y => M y i j) x
    let U := spectralFloorMask ell A
    U.PosDef ∧ U.trace = 1 ∧
      (U - ((1-ell)/3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef := by
  let ν := unitTorusBrownianLaw d t
  let _ : IsProbabilityMeasure ν := unitTorusBrownianLaw_isProbabilityMeasure d t
  have hi (i j : Fin 3) : Integrable (fun y => M (x-y) i j) ν :=
    (integrable_const B).mono' ((hm i j).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (ae_of_all _ (fun y => hb (x-y) i j))
  exact spectral_average_floored_mask ν (fun y => M (x-y))
    (ae_of_all _ (fun y => hM (x-y))) hi h₀ h₁

end Codimension
