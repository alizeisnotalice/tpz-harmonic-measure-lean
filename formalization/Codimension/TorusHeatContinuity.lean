module

public import Codimension.TorusHeatLimit
public import Codimension.HeatStrongContinuity

@[expose] public section

open Filter Topology MeasureTheory
open scoped ENNReal Topology

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

namespace Codimension

/-- Strong right-continuity of the actual Fourier-defined torus heat semigroup
at time zero. -/
theorem tendsto_unitAddTorusHeat_nhdsWithin_zero
    {d : Type*} [Fintype d] (q : (d → ℤ) → ℝ) (hq : ∀ k, 0 ≤ q k)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    Tendsto (fun t : ℝ => unitAddTorusHeat q hq (max t 0) (le_max_right _ _) f)
      (𝓝[≥] 0) (𝓝 f) := by
  let L := UnitAddTorus.mFourierBasis (d := d) |>.repr
  let b (t : ℝ) (k : d → ℤ) := torusHeatSymbol q (max t 0) k - 1
  let P (t : ℝ) := unitAddTorusHeat q hq (max t 0) (le_max_right _ _) f - f
  have hb : ∀ k, Tendsto (fun t => b t k) (𝓝[≥] 0) (𝓝 0) := by
    intro k
    have hc : Continuous fun t : ℝ => torusHeatSymbol q t k := by
      change Continuous fun t : ℝ => (Real.exp (-t * q k) : ℂ)
      fun_prop
    have hzero : Tendsto (fun t : ℝ => torusHeatSymbol q t k) (𝓝[≥] 0) (𝓝 1) := by
      have h := hc.tendsto 0
      have h' := h.mono_left (nhdsWithin_le_nhds (s := Set.Ici (0 : ℝ)))
      convert h' using 1; simp [torusHeatSymbol]
    have hmax : (fun t : ℝ => torusHeatSymbol q (max t 0) k) =ᶠ[𝓝[≥] 0]
        fun t => torusHeatSymbol q t k := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact congrArg (fun s => torusHeatSymbol q s k) (max_eq_left ht)
    change Tendsto (fun t : ℝ => torusHeatSymbol q (max t 0) k - 1) (𝓝[≥] 0) (𝓝 0)
    have hsub := (hzero.congr' hmax.symm).sub (tendsto_const_nhds (x := (1 : ℂ)))
    convert hsub using 1; norm_num
  have hbound : ∀ᶠ t : ℝ in 𝓝[≥] 0, ∀ k, ‖b t k‖ ≤ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht k
    have hs := norm_torusHeatSymbol_le_one q hq (le_max_right t 0) k
    change ‖torusHeatSymbol q (max t 0) k - 1‖ ≤ 2
    refine (norm_sub_le _ _).trans ?_
    norm_num at hs ⊢
    linarith
  have ha : Summable (fun k => ‖L f k‖ ^ 2) := by
    have h := (lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (L f)).summable
    simpa only [ENNReal.toReal_ofNat, ← Real.rpow_two] using h
  have henergy := tendsto_tsum_sq_mul_of_dominated_filter (l := 𝓝[≥] 0)
    (fun k => L f k) b ha hb hbound
  have hnorm (t : ℝ) : (∑' k, ‖b t k * L f k‖ ^ 2) = ‖P t‖ ^ 2 := by
    have h := (lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (L (P t))).tsum_eq
    have hpoint (k : d → ℤ) : L (P t) k = b t k * L f k := by
      change UnitAddTorus.mFourierBasis.repr
        (unitAddTorusFourierMultiplier (torusHeatSymbol q (max t 0))
          (norm_torusHeatSymbol_le_one q hq (le_max_right _ _)) f - f) k = _
      simp only [map_sub, lp.coeFn_sub, Pi.sub_apply]
      rw [mFourierBasis_repr_unitAddTorusFourierMultiplier]
      change torusHeatSymbol q (max t 0) k * L f k - L f k =
        (torusHeatSymbol q (max t 0) k - 1) * L f k
      rw [← one_mul (L f k), sub_mul]
      simp
    simpa only [ENNReal.toReal_ofNat, ← Real.rpow_two, hpoint, L.norm_map] using h
  simp_rw [hnorm] at henergy
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp henergy
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  change Tendsto (fun t => ‖P t‖) (𝓝[≥] 0) (𝓝 0)
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

end Codimension
