module
public import Codimension.TorusPairingSpectrum
public import Codimension.TorusHeatGradientFourier
public import Codimension.TorusActualDeBruijn
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set ContinuousLinearMap
open scoped ENNReal ComplexConjugate

noncomputable local instance torusPairingParsevalHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusPairingParsevalHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

theorem torusFourierPairingKernel_eq_gradient_pair {d : Type*} [Fintype d]
    {t : ℝ} (ht : 0 < t) (i j : d) (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    torusFourierPairingKernel i j f g t =
      ∫ x, conj (torusHeatGradientRep t f j x) * torusHeatGradientRep t g i x := by
  let A := torusHeatGradientRep t f j
  let B := torusHeatGradientRep t g i
  let a := ContinuousMap.toLp 2 volume ℂ A
  let b := ContinuousMap.toLp 2 volume ℂ B
  have ha : (a : UnitAddTorus d → ℂ) =ᵐ[volume] A := ContinuousMap.coeFn_toLp volume A
  have hb : (b : UnitAddTorus d → ℂ) =ᵐ[volume] B := ContinuousMap.coeFn_toLp volume B
  have h := (UnitAddTorus.hasSum_prod_mFourierCoeff a b).tsum_eq
  calc
    _ = ∑' k, conj (UnitAddTorus.mFourierCoeff a k) * UnitAddTorus.mFourierCoeff b k := by
      unfold torusFourierPairingKernel
      apply tsum_congr
      intro k
      change _ = conj (UnitAddTorus.mFourierCoeff
        (ContinuousMap.toLp 2 volume ℂ (torusHeatGradientRep t f j)) k) *
        UnitAddTorus.mFourierCoeff
          (ContinuousMap.toLp 2 volume ℂ (torusHeatGradientRep t g i)) k
      rw [mFourierCoeff_torusHeatGradientRep ht,mFourierCoeff_torusHeatGradientRep ht]
      simp only [torusHeatGradientCoeff,map_mul,Complex.conj_I,Complex.conj_ofReal,
        torusHeatSymbol,UnitAddTorus.mFourierBasis_repr,Complex.ofReal_mul]
      have hE : (Real.exp (-(t/2)*multiTorusFrequencySq k):ℂ) *
          (Real.exp (-(t/2)*multiTorusFrequencySq k):ℂ) =
          (Real.exp (-t*multiTorusFrequencySq k):ℂ) := by
        rw [← Complex.ofReal_mul,← Real.exp_add]
        congr 2
        ring
      rw [show (-Complex.I) * ↑(torusRealFrequency k j) *
          ((↑(Real.exp (-(t/2)*multiTorusFrequencySq k)) : ℂ) *
            conj (UnitAddTorus.mFourierCoeff f k)) *
          (Complex.I * ↑(torusRealFrequency k i) *
            ((↑(Real.exp (-(t/2)*multiTorusFrequencySq k)) : ℂ) *
              UnitAddTorus.mFourierCoeff g k)) =
          (-(Complex.I*Complex.I)) *
            ((Real.exp (-(t/2)*multiTorusFrequencySq k):ℂ) *
              (Real.exp (-(t/2)*multiTorusFrequencySq k):ℂ)) *
            ((torusRealFrequency k i : ℂ) * (torusRealFrequency k j : ℂ)) *
            (conj (UnitAddTorus.mFourierCoeff f k) * UnitAddTorus.mFourierCoeff g k) by ring,
        hE,← pow_two,Complex.I_sq,neg_neg,one_mul]
    _ = ∫ x, conj (a x) * b x := h
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ha,hb] with x h₁ h₂
      change conj (a x) * b x = conj (A x) * B x
      rw [h₁,h₂]

end Codimension
