module
public import Codimension.SpectralRieszOperator
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set
open scoped ENNReal ComplexConjugate

noncomputable local instance torusPairingSpectrumHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusPairingSpectrumHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

theorem abs_torusRealFrequency_mul_le {d : Type*} [Fintype d] (k : d → ℤ) (i j : d) :
    |torusRealFrequency k i * torusRealFrequency k j| ≤ multiTorusFrequencySq k := by
  rw [abs_mul]
  nlinarith only [sq_torusRealFrequency_le k i,sq_torusRealFrequency_le k j,
    sq_nonneg (|torusRealFrequency k i|-|torusRealFrequency k j|),
    sq_abs (torusRealFrequency k i),sq_abs (torusRealFrequency k j)]

theorem summable_fourier_norm_mul {d : Type*} [Fintype d]
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    Summable (fun k => ‖UnitAddTorus.mFourierCoeff f k‖ * ‖UnitAddTorus.mFourierCoeff g k‖) := by
  have htwo : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    norm_num
    exact Real.HolderConjugate.two_two
  simpa only [UnitAddTorus.mFourierBasis_repr] using
    lp.summable_mul (p := 2) (q := 2) htwo
      (UnitAddTorus.mFourierBasis.repr f) (UnitAddTorus.mFourierBasis.repr g)

noncomputable def torusFourierPairingKernel {d : Type*} [Fintype d]
    (i j : d) (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (t : ℝ) : ℂ :=
  ∑' k : d → ℤ, (Real.exp (-t*multiTorusFrequencySq k):ℂ) *
    ((torusRealFrequency k i * torusRealFrequency k j : ℝ):ℂ) *
    (conj (UnitAddTorus.mFourierCoeff f k)*UnitAddTorus.mFourierCoeff g k)

/-- Every pair of differentiated heat factors produces exactly the
corresponding Riesz pairing after time integration, including frequency zero. -/
theorem integral_torusFourierPairingKernel {d : Type*} [Fintype d]
    (i j : d) (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    (∫ t : ℝ in Ioi 0, torusFourierPairingKernel i j f g t) =
      ∫ x, conj (f x) *
        (unitAddTorusFourierMultiplier (torusRieszSymbol i j)
          (norm_torusRieszSymbol_le_one i j) g) x := by
  let a (k : d → ℤ) := ((torusRealFrequency k i * torusRealFrequency k j : ℝ):ℂ) *
    (conj (UnitAddTorus.mFourierCoeff f k)*UnitAddTorus.mFourierCoeff g k)
  let b (k : d → ℤ) := ‖UnitAddTorus.mFourierCoeff f k‖ * ‖UnitAddTorus.mFourierCoeff g k‖
  have hb (k : d → ℤ) : 0 ≤ b k := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hbound (k : d → ℤ) : ‖a k‖ ≤ multiTorusFrequencySq k * b k := by
    simp only [a,b,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj]
    gcongr
    simpa only [abs_mul] using abs_torusRealFrequency_mul_le k i j
  have h := spectral_time_pairing_exchange _ a b multiTorusFrequencySq_nonneg hb
    (summable_fourier_norm_mul f g) hbound
  have hparse := (UnitAddTorus.hasSum_prod_mFourierCoeff f
    (unitAddTorusFourierMultiplier (torusRieszSymbol i j) (norm_torusRieszSymbol_le_one i j) g)).tsum_eq
  rw [← hparse]
  unfold torusFourierPairingKernel
  simp_rw [mul_assoc]
  rw [h]
  apply tsum_congr
  intro k
  have hc : UnitAddTorus.mFourierCoeff
      (unitAddTorusFourierMultiplier (torusRieszSymbol i j) (norm_torusRieszSymbol_le_one i j) g) k =
      torusRieszSymbol i j k * UnitAddTorus.mFourierCoeff g k := by
    simpa only [UnitAddTorus.mFourierBasis_repr] using
      mFourierBasis_repr_unitAddTorusFourierMultiplier (torusRieszSymbol i j)
        (norm_torusRieszSymbol_le_one i j) g k
  rw [hc]
  simp only [torusRieszSymbol,a,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv]
  ac_rfl

theorem integrableOn_torusFourierPairingKernel {d : Type*} [Fintype d]
    (i j : d) (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    IntegrableOn (torusFourierPairingKernel i j f g) (Ioi 0) := by
  let a (k : d → ℤ) := ((torusRealFrequency k i * torusRealFrequency k j : ℝ):ℂ) *
    (conj (UnitAddTorus.mFourierCoeff f k)*UnitAddTorus.mFourierCoeff g k)
  let b (k : d → ℤ) := ‖UnitAddTorus.mFourierCoeff f k‖ * ‖UnitAddTorus.mFourierCoeff g k‖
  have hb (k : d → ℤ) : 0 ≤ b k := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hbound (k : d → ℤ) : ‖a k‖ ≤ multiTorusFrequencySq k * b k := by
    simp only [a,b,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj]
    gcongr
    simpa only [abs_mul] using abs_torusRealFrequency_mul_le k i j
  have he : torusFourierPairingKernel i j f g =
      fun t => ∑' k, (Real.exp (-t*multiTorusFrequencySq k):ℂ) * a k := by
    funext t
    unfold torusFourierPairingKernel
    simp only [a,mul_assoc]
  rw [he]
  exact spectral_time_pairing_integrable _ a b multiTorusFrequencySq_nonneg hb
    (summable_fourier_norm_mul f g) hbound

end Codimension
