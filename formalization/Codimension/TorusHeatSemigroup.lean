module

public import Codimension.FourierMultiplierOperator

@[expose] public section

open scoped ENNReal
open MeasureTheory
open Filter
open Topology

noncomputable section

/- Match the normalised Haar convention of `AddCircleMulti`. -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

namespace Codimension

/-- The scalar Fourier multiplier for a heat semigroup with nonnegative
frequency symbol `q`. -/
def torusHeatSymbol {d : Type*} (q : (d → ℤ) → ℝ) (t : ℝ) (k : d → ℤ) : ℂ :=
  Real.exp (-t * q k)

theorem norm_torusHeatSymbol_le_one
    {d : Type*} (q : (d → ℤ) → ℝ) {t : ℝ}
    (hq : ∀ k, 0 ≤ q k) (ht : 0 ≤ t) (k : d → ℤ) :
    ‖torusHeatSymbol q t k‖ ≤ 1 :=
  heat_multiplier_norm_le_one (hq k) ht

/-- The `L²` heat operator on a unit additive torus, defined by its Fourier
multiplier. -/
def unitAddTorusHeat
    {d : Type*} [Fintype d] (q : (d → ℤ) → ℝ)
    (hq : ∀ k, 0 ≤ q k) (t : ℝ) (ht : 0 ≤ t) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus d)) →
      Lp ℂ 2 (volume : Measure (UnitAddTorus d)) :=
  unitAddTorusFourierMultiplier (torusHeatSymbol q t)
    (norm_torusHeatSymbol_le_one q hq ht)

/-- Fourier coefficient formula for the actual torus heat operator. -/
theorem mFourierCoeff_unitAddTorusHeat
    {d : Type*} [Fintype d] (q : (d → ℤ) → ℝ)
    (hq : ∀ k, 0 ≤ q k) (t : ℝ) (ht : 0 ≤ t)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (k : d → ℤ) :
    UnitAddTorus.mFourierCoeff (unitAddTorusHeat q hq t ht f) k =
      torusHeatSymbol q t k * UnitAddTorus.mFourierCoeff f k :=
  mFourierCoeff_unitAddTorusFourierMultiplier _ _ _ _

/-- Contractivity of the actual heat operator in `L²`. -/
theorem norm_unitAddTorusHeat_le
    {d : Type*} [Fintype d] (q : (d → ℤ) → ℝ)
    (hq : ∀ k, 0 ≤ q k) (t : ℝ) (ht : 0 ≤ t)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    ‖unitAddTorusHeat q hq t ht f‖ ≤ ‖f‖ :=
  norm_unitAddTorusFourierMultiplier_le _ _ _

/-- The heat multiplier is the identity at time zero. -/
theorem unitAddTorusHeat_zero
    {d : Type*} [Fintype d] (q : (d → ℤ) → ℝ)
    (hq : ∀ k, 0 ≤ q k)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    unitAddTorusHeat q hq 0 (by norm_num) f = f := by
  apply UnitAddTorus.mFourierBasis.repr.injective
  ext k
  change UnitAddTorus.mFourierBasis.repr
      (unitAddTorusFourierMultiplier (torusHeatSymbol q 0)
        (norm_torusHeatSymbol_le_one q hq (by norm_num)) f) k =
    UnitAddTorus.mFourierBasis.repr f k
  rw [mFourierBasis_repr_unitAddTorusFourierMultiplier]
  simp [torusHeatSymbol]

/-- Pointwise product law for heat symbols. -/
theorem torusHeatSymbol_add
    {d : Type*} (q : (d → ℤ) → ℝ) (s t : ℝ) (k : d → ℤ) :
    torusHeatSymbol q (s + t) k =
      torusHeatSymbol q s k * torusHeatSymbol q t k := by
  change ((Real.exp (-(s + t) * q k) : ℝ) : ℂ) =
    ((Real.exp (-s * q k) : ℝ) : ℂ) * ((Real.exp (-t * q k) : ℝ) : ℂ)
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 1
  ring_nf

/-- Semigroup law for the torus heat operators. -/
theorem unitAddTorusHeat_add
    {d : Type*} [Fintype d] (q : (d → ℤ) → ℝ) (hq : ∀ k, 0 ≤ q k)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    unitAddTorusHeat q hq (s + t) (add_nonneg hs ht) f =
      unitAddTorusHeat q hq s hs (unitAddTorusHeat q hq t ht f) := by
  apply UnitAddTorus.mFourierBasis.repr.injective
  ext k
  change UnitAddTorus.mFourierBasis.repr
      (unitAddTorusFourierMultiplier (torusHeatSymbol q (s + t))
        (norm_torusHeatSymbol_le_one q hq (add_nonneg hs ht)) f) k =
    UnitAddTorus.mFourierBasis.repr
      (unitAddTorusFourierMultiplier (torusHeatSymbol q s)
        (norm_torusHeatSymbol_le_one q hq hs)
        (unitAddTorusFourierMultiplier (torusHeatSymbol q t)
          (norm_torusHeatSymbol_le_one q hq ht) f)) k
  rw [mFourierBasis_repr_unitAddTorusFourierMultiplier,
    mFourierBasis_repr_unitAddTorusFourierMultiplier]
  rw [mFourierBasis_repr_unitAddTorusFourierMultiplier, ← mul_assoc,
    ← torusHeatSymbol_add]

/-- The multiplier selecting the zero Fourier mode. -/
noncomputable def zeroModeSymbol {d : Type*} (k : d → ℤ) : ℂ := by
  classical
  exact if k = 0 then 1 else 0

theorem norm_zeroModeSymbol_le_one {d : Type*} (k : d → ℤ) :
    ‖zeroModeSymbol k‖ ≤ 1 := by
  classical
  by_cases hk : k = 0 <;> simp [zeroModeSymbol, hk]

/-- The Fourier-side mean projection: it retains exactly the constant mode. -/
def unitAddTorusMeanProjection
    {d : Type*} [Fintype d] :
    Lp ℂ 2 (volume : Measure (UnitAddTorus d)) →
      Lp ℂ 2 (volume : Measure (UnitAddTorus d)) :=
  unitAddTorusFourierMultiplier zeroModeSymbol norm_zeroModeSymbol_le_one

theorem mFourierCoeff_unitAddTorusMeanProjection
    {d : Type*} [Fintype d]
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (k : d → ℤ) :
    UnitAddTorus.mFourierCoeff (unitAddTorusMeanProjection f) k =
      zeroModeSymbol k * UnitAddTorus.mFourierCoeff f k :=
  mFourierCoeff_unitAddTorusFourierMultiplier _ _ _ _

/-- Each positive spectral frequency is damped to zero as time tends to
infinity. -/
theorem tendsto_torusHeatSymbol_atTop_zero
    {d : Type*} (q : (d → ℤ) → ℝ) (k : d → ℤ) (hk : 0 < q k) :
    Tendsto (fun t : ℝ => torusHeatSymbol q t k) atTop (𝓝 0) := by
  have harg : Tendsto (fun t : ℝ => -t * q k) atTop atBot := by
    refine (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hk)).congr' ?_
    filter_upwards [] with x
    simp only [id_eq]
    ring_nf
  have hreal : Tendsto (fun t : ℝ => Real.exp (-t * q k)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp harg
  exact Complex.continuous_ofReal.tendsto 0 |>.comp hreal


end Codimension

end
