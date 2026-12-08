module
public import Codimension.TorusModePDE
public import Codimension.SpectralTimePairing
import Mathlib.Tactic

@[expose] public section
open MeasureTheory
open scoped ENNReal

noncomputable local instance spectralRieszHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance spectralRieszHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

noncomputable def torusRealFrequency {d : Type*} (k : d → ℤ) (i : d) : ℝ :=
  2*Real.pi*k i

theorem sq_torusRealFrequency_le {d : Type*} [Fintype d] (k : d → ℤ) (i : d) :
    (torusRealFrequency k i)^2 ≤ multiTorusFrequencySq k := by
  unfold multiTorusFrequencySq
  change unitCircleFrequencySq (k i) ≤ ∑ j, unitCircleFrequencySq (k j)
  exact Finset.single_le_sum (fun j _ => sq_nonneg (2*Real.pi*(k j:ℝ))) (Finset.mem_univ i)

/-- Symbol of -∂ᵢⱼ(-Δ)⁻¹, with the zero mode annihilated. The sign is
positive because the two Fourier derivatives contribute i². -/
noncomputable def torusRieszSymbol {d : Type*} [Fintype d] (i j : d) (k : d → ℤ) : ℂ :=
  (torusRealFrequency k i * torusRealFrequency k j / multiTorusFrequencySq k : ℝ)

theorem norm_torusRieszSymbol_le_one {d : Type*} [Fintype d] (i j : d) (k : d → ℤ) :
    ‖torusRieszSymbol i j k‖ ≤ 1 := by
  have hq := multiTorusFrequencySq_nonneg k
  rcases hq.eq_or_lt with hz|hp
  · simp [torusRieszSymbol,hz.symm]
  · rw [torusRieszSymbol,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp,
      one_mul,abs_mul]
    have hi := sq_torusRealFrequency_le k i
    have hj := sq_torusRealFrequency_le k j
    nlinarith only [hi,hj,sq_nonneg (|torusRealFrequency k i|-|torusRealFrequency k j|),
      sq_abs (torusRealFrequency k i),sq_abs (torusRealFrequency k j)]

@[simp] theorem torusRieszSymbol_zero {d : Type*} [Fintype d] (i j : d) :
    torusRieszSymbol i j (0 : d → ℤ) = 0 := by simp [torusRieszSymbol,torusRealFrequency]

/-- The actual L² Riesz pairing operator on matrix fields. -/
noncomputable def unitTorusMatrixRiesz {d : Type*} [Fintype d]
    (M : d → d → Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus d)) :=
  ∑ i, ∑ j, unitAddTorusFourierMultiplier (torusRieszSymbol i j)
    (norm_torusRieszSymbol_le_one i j) (M i j)

theorem mFourierCoeff_unitTorusMatrixRiesz {d : Type*} [Fintype d]
    (M : d → d → Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (k : d → ℤ) :
    UnitAddTorus.mFourierCoeff (unitTorusMatrixRiesz M) k =
      ∑ i, ∑ j, torusRieszSymbol i j k * UnitAddTorus.mFourierCoeff (M i j) k := by
  simp only [← UnitAddTorus.mFourierBasis_repr,unitTorusMatrixRiesz,map_sum]
  simp only [lp.coeFn_sum,Finset.sum_apply,mFourierBasis_repr_unitAddTorusFourierMultiplier]

@[simp] theorem mFourierCoeff_unitTorusMatrixRiesz_zero {d : Type*} [Fintype d]
    (M : d → d → Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    UnitAddTorus.mFourierCoeff (unitTorusMatrixRiesz M) (0 : d → ℤ) = 0 := by
  simp [mFourierCoeff_unitTorusMatrixRiesz]

end Codimension
