module

public import Codimension.FourierL2Bridge

@[expose] public section

open scoped ENNReal
open MeasureTheory

noncomputable section

/- Match the normalised measure convention in `AddCircleMulti`. -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

namespace Codimension

/-- Pointwise multiplication by a contractive symbol on the coefficient
`ℓ²` space. -/
def coefficientMultiplier
    {ι : Type*} (m : ι → ℂ) (hm : ∀ k, ‖m k‖ ≤ 1)
    (c : lp (fun _ : ι => ℂ) 2) : lp (fun _ : ι => ℂ) 2 :=
  let g : ι → ℂ := fun k => m k * c k
  have hg : Memℓp g 2 := (lp.memℓp c).norm.mono (fun k => by
    change ‖g k‖ ≤ ‖c k‖
    dsimp [g]
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hm k) (norm_nonneg _)).trans_eq (one_mul _))
  ⟨g, hg⟩

/-- The actual `L²(UnitAddTorus)` Fourier multiplier, constructed by conjugating
coefficientwise multiplication with Mathlib's multivariate Fourier Hilbert basis. -/
def unitAddTorusFourierMultiplier
    {d : Type*} [Fintype d] (m : (d → ℤ) → ℂ) (hm : ∀ k, ‖m k‖ ≤ 1) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus d)) →
      Lp ℂ 2 (volume : Measure (UnitAddTorus d)) :=
  fun f => (UnitAddTorus.mFourierBasis.repr).symm
    (coefficientMultiplier m hm (UnitAddTorus.mFourierBasis.repr f))

/-- The Fourier-basis coordinates of the constructed multiplier are exactly
the prescribed pointwise product. -/
theorem mFourierBasis_repr_unitAddTorusFourierMultiplier
    {d : Type*} [Fintype d] (m : (d → ℤ) → ℂ) (hm : ∀ k, ‖m k‖ ≤ 1)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (k : d → ℤ) :
    UnitAddTorus.mFourierBasis.repr (unitAddTorusFourierMultiplier m hm f) k =
      m k * UnitAddTorus.mFourierBasis.repr f k := by
  simp only [unitAddTorusFourierMultiplier, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- The preceding coordinate formula written with the concrete multivariate
Fourier coefficients used in the torus Parseval theorem. -/
theorem mFourierCoeff_unitAddTorusFourierMultiplier
    {d : Type*} [Fintype d] (m : (d → ℤ) → ℂ) (hm : ∀ k, ‖m k‖ ≤ 1)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (k : d → ℤ) :
    UnitAddTorus.mFourierCoeff (unitAddTorusFourierMultiplier m hm f) k =
      m k * UnitAddTorus.mFourierCoeff f k := by
  rw [← UnitAddTorus.mFourierBasis_repr,
    mFourierBasis_repr_unitAddTorusFourierMultiplier,
    UnitAddTorus.mFourierBasis_repr]

/-- The coefficient-space multiplier is an `ℓ²` contraction. -/
theorem norm_coefficientMultiplier_le
    {ι : Type*} (m : ι → ℂ) (hm : ∀ k, ‖m k‖ ≤ 1)
    (c : lp (fun _ : ι => ℂ) 2) :
    ‖coefficientMultiplier m hm c‖ ≤ ‖c‖ := by
  have hc : HasSum (fun k => ‖c k‖ ^ 2) (‖c‖ ^ 2) := by
    simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) c
  obtain ⟨B, hB, hB_le⟩ := hasSum_sq_mul_multiplier_le (fun k => c k) m hc hm
  refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg c) ?_
  have hsum : ∑' k, ‖m k * c k‖ ^ 2 ≤ ‖c‖ ^ 2 := by
    rw [hB.tsum_eq]
    exact hB_le
  simpa only [coefficientMultiplier, Real.toNNReal_ofNat, ENNReal.toReal_ofNat,
    Nat.cast_ofNat, ← Real.rpow_two] using hsum

/-- The constructed torus Fourier multiplier is an actual `L²` contraction. -/
theorem norm_unitAddTorusFourierMultiplier_le
    {d : Type*} [Fintype d] (m : (d → ℤ) → ℂ) (hm : ∀ k, ‖m k‖ ≤ 1)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    ‖unitAddTorusFourierMultiplier m hm f‖ ≤ ‖f‖ := by
  calc
    ‖unitAddTorusFourierMultiplier m hm f‖ =
        ‖coefficientMultiplier m hm (UnitAddTorus.mFourierBasis.repr f)‖ :=
      (UnitAddTorus.mFourierBasis.repr.symm.norm_map _)
    _ ≤ ‖UnitAddTorus.mFourierBasis.repr f‖ := norm_coefficientMultiplier_le m hm _
    _ = ‖f‖ := UnitAddTorus.mFourierBasis.repr.norm_map f

end Codimension

end
