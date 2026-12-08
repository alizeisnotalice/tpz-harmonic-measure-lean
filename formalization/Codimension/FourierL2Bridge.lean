module

public import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Parseval transport for contractive Fourier multipliers

The preceding frequency calculation is pointwise in `k`.  This file supplies the
summation step needed to use it on the (normalised) additive torus.  It is kept
separate from the analytic construction of the heat flow: the conclusion only
needs the multiplier bound and Mathlib's `UnitAddTorus` Parseval theorem.
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory

noncomputable section

/- `UnitAddTorus` Fourier theory is stated for the product of the normalised
Haar measures, not the default (length-one) circle volume.  Match the local
instance used by `Mathlib.Analysis.Fourier.AddCircleMulti` exactly. -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

namespace Codimension

/-- A pointwise contractive complex multiplier contracts the square-summable
coefficient energy.  The formulation retains `HasSum`, rather than hiding the
infinite sum in a definition, so it composes directly with Parseval. -/
theorem hasSum_sq_mul_multiplier_le
    {ι : Type*} (a m : ι → ℂ) {A : ℝ}
    (ha : HasSum (fun i => ‖a i‖ ^ 2) A)
    (hm : ∀ i, ‖m i‖ ≤ 1) :
    ∃ B : ℝ, HasSum (fun i => ‖m i * a i‖ ^ 2) B ∧ B ≤ A := by
  have hpoint : ∀ i, ‖m i * a i‖ ^ 2 ≤ ‖a i‖ ^ 2 := by
    intro i
    rw [norm_mul]
    have hm0 : 0 ≤ ‖m i‖ := norm_nonneg _
    have hm_sq : ‖m i‖ ^ 2 ≤ 1 := by
      nlinarith [hm i]
    calc
      (‖m i‖ * ‖a i‖) ^ 2 = ‖m i‖ ^ 2 * ‖a i‖ ^ 2 := by ring
      _ ≤ 1 * ‖a i‖ ^ 2 := mul_le_mul_of_nonneg_right hm_sq (sq_nonneg _)
      _ = ‖a i‖ ^ 2 := one_mul _
  have hsum : Summable (fun i => ‖m i * a i‖ ^ 2) :=
    Summable.of_norm_bounded ha.summable (by
      intro i
      have hnonneg : 0 ≤ ‖m i * a i‖ ^ 2 := sq_nonneg _
      simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hpoint i)
  refine ⟨∑' i, ‖m i * a i‖ ^ 2, hsum.hasSum, ?_⟩
  exact hasSum_le hpoint hsum.hasSum ha

/-- Parseval bounds the energy of multiplied Fourier coefficients by the input
energy on the finite-dimensional unit torus. -/
theorem unitAddTorus_hasSum_sq_multiplier_le
    {d : Type*} [Fintype d]
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d)))
    (m : (d → ℤ) → ℂ)
    (hm : ∀ k, ‖m k‖ ≤ 1) :
    ∃ B : ℝ,
      HasSum (fun k => ‖m k * UnitAddTorus.mFourierCoeff f k‖ ^ 2) B ∧
      B ≤ ∫ x, ‖f x‖ ^ 2 := by
  let hparseval := @UnitAddTorus.hasSum_sq_mFourierCoeff d _ f
  exact hasSum_sq_mul_multiplier_le
    (a := fun k => UnitAddTorus.mFourierCoeff f k) (m := m) hparseval hm

/-- The heat multiplier at a nonnegative spectral parameter has modulus at
most one.  This is the frequencywise input for the Parseval transport. -/
theorem heat_multiplier_norm_le_one {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) :
    ‖(Real.exp (-t * q) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

/-- The unconditional heat-multiplier energy bound on the actual unit additive
torus, obtained from Mathlib's multivariate Parseval identity. -/
theorem unitAddTorus_hasSum_sq_heat_multiplier_le
    {d : Type*} [Fintype d]
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d)))
    (q : (d → ℤ) → ℝ) {t : ℝ}
    (hq : ∀ k, 0 ≤ q k) (ht : 0 ≤ t) :
    ∃ B : ℝ,
      HasSum (fun k => ‖(Real.exp (-t * q k) : ℂ) * UnitAddTorus.mFourierCoeff f k‖ ^ 2) B ∧
      B ≤ ∫ x, ‖f x‖ ^ 2 := by
  exact unitAddTorus_hasSum_sq_multiplier_le f _
    (fun k => heat_multiplier_norm_le_one (hq k) ht)

end Codimension

end
