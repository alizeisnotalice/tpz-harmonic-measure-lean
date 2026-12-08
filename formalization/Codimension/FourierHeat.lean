module

public import Codimension.SpectralDerivatives
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

@[expose] public section

/-!
  Frequencywise ingredients in the Fourier step of Lemma 4.3.  The actual
  torus Fourier expansion is kept separate.  These statements certify the
  two scalar operations performed on every nonzero frequency.
-/

open scoped BigOperators Real
open Set

namespace Codimension

noncomputable section

/-- The time integral of one nonzero heat mode. -/
theorem heat_mode_integral {q : ℝ} (hq : 0 < q) :
    (∫ t : ℝ in Ioi 0, Real.exp (-t * q)) = q⁻¹ := by
  have h := integral_exp_mul_Ioi (a := -q) (by linarith) 0
  have hfun : (fun t : ℝ => Real.exp (-t * q)) =
      (fun t : ℝ => Real.exp ((-q) * t)) := by
    funext t
    congr 1
    ring
  rw [hfun, h]
  simp

def frequencyNormSq (k : Fin 3 → ℝ) : ℝ := ∑ i, k i ^ 2

def rieszNumerator (k : Fin 3 → ℝ) (M : Mat3) : ℝ :=
  ∑ i, ∑ j, k i * k j * M i j

def frobeniusSq (M : Mat3) : ℝ := ∑ i, ∑ j, M i j ^ 2

def rieszMultiplier (k : Fin 3 → ℝ) (M : Mat3) : ℝ :=
  -rieszNumerator k M / frequencyNormSq k

/-- Cauchy--Schwarz for the rank-one Riesz symbol at one Fourier frequency. -/
theorem rieszNumerator_sq_le (k : Fin 3 → ℝ) (M : Mat3) :
    rieszNumerator k M ^ 2 ≤ frequencyNormSq k ^ 2 * frobeniusSq M := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun ij => k ij.1 * k ij.2) (fun ij => M ij.1 ij.2)
  have hkNorm :
      (∑ ij : Fin 3 × Fin 3, (k ij.1 * k ij.2) ^ 2) = frequencyNormSq k ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [frequencyNormSq, pow_two]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hMNorm : (∑ ij : Fin 3 × Fin 3, M ij.1 ij.2 ^ 2) = frobeniusSq M := by
    simp [frobeniusSq, Fintype.sum_prod_type]
  calc
    rieszNumerator k M ^ 2 = (∑ ij : Fin 3 × Fin 3, k ij.1 * k ij.2 * M ij.1 ij.2) ^ 2 := by
      simp [rieszNumerator, Fintype.sum_prod_type]
    _ ≤ (∑ ij : Fin 3 × Fin 3, (k ij.1 * k ij.2) ^ 2) *
        ∑ ij : Fin 3 × Fin 3, M ij.1 ij.2 ^ 2 := by
          simpa using h
    _ = frequencyNormSq k ^ 2 * frobeniusSq M := by rw [hkNorm, hMNorm]

/-- The matrix Riesz multiplier is a contraction in Frobenius norm at every
nonzero frequency. -/
theorem rieszMultiplier_sq_le_frobeniusSq (k : Fin 3 → ℝ) (M : Mat3)
    (hk : 0 < frequencyNormSq k) :
    rieszMultiplier k M ^ 2 ≤ frobeniusSq M := by
  have h := rieszNumerator_sq_le k M
  unfold rieszMultiplier
  have hk0 : frequencyNormSq k ≠ 0 := ne_of_gt hk
  field_simp [hk0]
  nlinarith

end

end Codimension
