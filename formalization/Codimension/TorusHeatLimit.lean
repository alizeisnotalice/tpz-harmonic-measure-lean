module

public import Codimension.TorusHeatSemigroup
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

open Filter Topology
open MeasureTheory
open scoped ENNReal

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

namespace Codimension

/-- A dominated-convergence lemma for the square Fourier energy.  It is the
tail-control component needed for strong `L²` convergence of a multiplier. -/
theorem tendsto_tsum_sq_mul_of_dominated
    {ι : Type*} (a : ι → ℂ) (b : ℝ → ι → ℂ)
    (ha : Summable (fun k => ‖a k‖ ^ 2))
    (hlim : ∀ k, Tendsto (fun t : ℝ => b t k) atTop (𝓝 0))
    (hbound : ∀ t k, ‖b t k‖ ≤ 2) :
    Tendsto (fun t : ℝ => ∑' k, ‖b t k * a k‖ ^ 2) atTop (𝓝 0) := by
  have hsum : Summable (fun k => 4 * ‖a k‖ ^ 2) := ha.mul_left 4
  have hpoint (k : ι) : Tendsto (fun t : ℝ => ‖b t k * a k‖ ^ 2) atTop (𝓝 0) := by
    have hmul := (hlim k).mul (tendsto_const_nhds (x := a k))
    simpa using hmul.norm.pow 2
  have hdom : ∀ᶠ t : ℝ in atTop, ∀ k, ‖‖b t k * a k‖ ^ 2‖ ≤ 4 * ‖a k‖ ^ 2 := by
    filter_upwards [] with t k
    have hnonneg : 0 ≤ ‖b t k * a k‖ ^ 2 := sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, norm_mul]
    have hb2 : ‖b t k‖ ^ 2 ≤ 4 := by
      calc
        ‖b t k‖ ^ 2 ≤ (2 : ℝ) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mpr (hbound t k)
        _ = 4 := by norm_num
    calc
      (‖b t k‖ * ‖a k‖) ^ 2 = ‖b t k‖ ^ 2 * ‖a k‖ ^ 2 := by ring
      _ ≤ 4 * ‖a k‖ ^ 2 := mul_le_mul_of_nonneg_right hb2 (sq_nonneg _)
  simpa using tendsto_tsum_of_dominated_convergence hsum hpoint hdom

/-- Strong convergence to the zero-mode projection for a heat symbol whose
only vanishing frequency is zero. -/
theorem tendsto_unitAddTorusHeat_atTop {d : Type*} [Fintype d]
    (q : (d → ℤ) → ℝ) (hq : ∀ k, 0 ≤ q k) (hq0 : q 0 = 0)
    (hqpos : ∀ k ≠ 0, 0 < q k)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    Tendsto (fun t : ℝ => unitAddTorusHeat q hq (max t 0) (le_max_right _ _) f)
      atTop (𝓝 (unitAddTorusMeanProjection f)) := by
  classical
  let L := UnitAddTorus.mFourierBasis (d := d) |>.repr
  let b (t : ℝ) (k : d → ℤ) := torusHeatSymbol q (max t 0) k - zeroModeSymbol k
  let P (t : ℝ) := unitAddTorusHeat q hq (max t 0) (le_max_right _ _) f -
    unitAddTorusMeanProjection f
  have hb : ∀ k, Tendsto (fun t => b t k) atTop (𝓝 0) := by
    intro k
    by_cases hk : k = 0
    · subst k
      simp [b, torusHeatSymbol, hq0, zeroModeSymbol]
    · refine (tendsto_torusHeatSymbol_atTop_zero q k (hqpos k hk)).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      simp [b, max_eq_left ht, zeroModeSymbol, hk]
  have hbound : ∀ t k, ‖b t k‖ ≤ 2 := fun t k =>
    (norm_sub_le _ _).trans (by
      have ha := norm_torusHeatSymbol_le_one q hq (le_max_right t 0) k
      have hb' := norm_zeroModeSymbol_le_one k
      linarith)
  have ha : Summable (fun k => ‖L f k‖ ^ 2) := by
    have h := (lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (L f)).summable
    simpa only [ENNReal.toReal_ofNat, ← Real.rpow_two] using h
  have henergy := tendsto_tsum_sq_mul_of_dominated (fun k => L f k) b ha hb hbound
  have hnorm (t : ℝ) : (∑' k, ‖b t k * L f k‖ ^ 2) = ‖P t‖ ^ 2 := by
    have h := (lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (L (P t))).tsum_eq
    have hpoint (k : d → ℤ) : L (P t) k = b t k * L f k := by
      change UnitAddTorus.mFourierBasis.repr
        (unitAddTorusFourierMultiplier (torusHeatSymbol q (max t 0))
          (norm_torusHeatSymbol_le_one q hq (le_max_right _ _)) f -
          unitAddTorusFourierMultiplier zeroModeSymbol norm_zeroModeSymbol_le_one f) k = _
      simp only [map_sub, lp.coeFn_sub, Pi.sub_apply]
      rw [mFourierBasis_repr_unitAddTorusFourierMultiplier,
        mFourierBasis_repr_unitAddTorusFourierMultiplier]
      exact (sub_mul _ _ _).symm
    simpa only [ENNReal.toReal_ofNat, ← Real.rpow_two, hpoint, L.norm_map] using h
  simp_rw [hnorm] at henergy
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp henergy
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  change Tendsto (fun t => ‖P t‖) atTop (𝓝 0)
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

end Codimension
