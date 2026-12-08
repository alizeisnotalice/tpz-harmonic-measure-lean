module
public import Codimension.TorusHeatPolynomialWeight
public import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic

@[expose] public section
open Set Filter MeasureTheory
open scoped ENNReal Topology

noncomputable local instance torusHeatTimeHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusHeatTimeHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

/-- Brownian heat is differentiable as a continuous-map-valued function
at every strictly positive time, with the exact heat generator multiplier. -/
theorem hasDerivAt_unitTorusBrownianHeat_geometric_rep {d : Type*} [Fintype d]
    (t : ℝ) (ht : 0 < t)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    HasDerivAt (fun s => unitAddTorusHeatFourierRepresentative multiTorusFrequencySq (s/2) f)
      (∑' k : d → ℤ, ((-(multiTorusFrequencySq k : ℂ) / 2) *
        torusHeatSymbol multiTorusFrequencySq (t / 2) k *
          UnitAddTorus.mFourierBasis.repr f k) • UnitAddTorus.mFourier k) t := by
  let q := multiTorusFrequencySq (d := d)
  let c := UnitAddTorus.mFourierBasis.repr f
  let F (k : d → ℤ) (s : ℝ) := (torusHeatSymbol q (s/2) k * c k) • UnitAddTorus.mFourier k
  let D (k : d → ℤ) (s : ℝ) :=
    ((-(q k : ℂ) / 2) * torusHeatSymbol q (s/2) k * c k) • UnitAddTorus.mFourier k
  let u (k : d → ℤ) := (‖f‖/2) * (q k * Real.exp (-(t/4)*q k))
  have hu : Summable u := by
    have h := (summable_multiTorusGaussian_polynomial (d := d)
      (show 0 < t/4 by positivity) 1).mul_left (‖f‖/2)
    simpa only [pow_one,u,q] using h
  have hc (k : d → ℤ) : ‖c k‖ ≤ ‖f‖ := by
    exact (lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) c k).trans_eq
      (UnitAddTorus.mFourierBasis.repr.norm_map f)
  have hD (k : d → ℤ) (s : ℝ) : HasDerivAt (F k) (D k s) s :=
    hasDerivAt_unitAddTorusBrownianHeatFourierTerm q k (c k) s
  have hb (k : d → ℤ) (s : ℝ) (hs : s ∈ Ioi (t/2)) : ‖D k s‖ ≤ u k := by
    have hq : 0 ≤ q k := multiTorusFrequencySq_nonneg k
    have hs' : t/4 ≤ s/2 := by have := hs.out; linarith
    have he : Real.exp (-(s/2)*q k) ≤ Real.exp (-(t/4)*q k) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs') hq)
    simp only [D,u,norm_smul,UnitAddTorus.mFourier_norm,mul_one,norm_mul,norm_div,norm_neg,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq,Complex.norm_ofNat, torusHeatSymbol,
      abs_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ (q k/2 * Real.exp (-(t/4)*q k)) * ‖f‖ := by gcongr; exact hc k
      _ = _ := by ring
  have ht' : t ∈ Ioi (t/2) := by change t/2 < t; linarith
  have hseries : Summable (fun k => F k t) :=
    (hasSum_unitAddTorusBrownianHeat_geometric_continuousSeries t ht f).summable
  have hsrc := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi
    (convex_Ioi (t/2)).isPreconnected (fun k s _ => hD k s) hb ht' hseries ht'
  refine hsrc.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact (hasSum_unitAddTorusBrownianHeat_geometric_continuousSeries s hs f).tsum_eq.symm

noncomputable def torusBrownianTimeDerivative {d : Type*} [Fintype d]
    (t : ℝ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    C(UnitAddTorus d, ℂ) :=
  ∑' k : d → ℤ, ((-(multiTorusFrequencySq k : ℂ) / 2) *
    torusHeatSymbol multiTorusFrequencySq (t / 2) k *
      UnitAddTorus.mFourierBasis.repr f k) • UnitAddTorus.mFourier k

/-- A single finite bound for the actual time derivative, uniform on every
closed positive-time half-line. -/
theorem torusBrownianTimeDerivative_uniform_bound {d : Type*} [Fintype d]
    {a : ℝ} (ha : 0 < a) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ a, ‖torusBrownianTimeDerivative t f‖ ≤ B := by
  let q := multiTorusFrequencySq (d := d)
  let C (k : d → ℤ) := ‖f‖ / 2 * (q k * Real.exp (-(a/2)*q k))
  have hCs : Summable C := by
    have h := (summable_multiTorusGaussian_polynomial (d := d) (half_pos ha) 1).mul_left (‖f‖/2)
    simpa only [pow_one,C,q] using h
  refine ⟨∑' k, C k,tsum_nonneg (fun k => mul_nonneg (by positivity) (mul_nonneg (multiTorusFrequencySq_nonneg k) (Real.exp_nonneg _))),fun t ht => ?_⟩
  let F (k : d → ℤ) := ((-(q k : ℂ)/2)*torusHeatSymbol q (t/2) k *
    UnitAddTorus.mFourierBasis.repr f k) • UnitAddTorus.mFourier k
  have hn (k : d → ℤ) : ‖F k‖ ≤ C k := by
    have hq : 0 ≤ q k := multiTorusFrequencySq_nonneg k
    have hc := (lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0)
      (UnitAddTorus.mFourierBasis.repr f) k).trans_eq (UnitAddTorus.mFourierBasis.repr.norm_map f)
    have he : Real.exp (-(t/2)*q k) ≤ Real.exp (-(a/2)*q k) := by
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hq)
    simp only [F,C,norm_smul,UnitAddTorus.mFourier_norm,mul_one,norm_mul,norm_div,norm_neg,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq,Complex.norm_ofNat,torusHeatSymbol,
      abs_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ (q k/2 * Real.exp (-(a/2)*q k)) * ‖f‖ := by gcongr
      _ = _ := by ring
  have hsN := Summable.of_nonneg_of_le (fun k => norm_nonneg (F k)) hn hCs
  exact (norm_tsum_le_tsum_norm hsN).trans (hsN.tsum_le_tsum hn hCs)

end Codimension
