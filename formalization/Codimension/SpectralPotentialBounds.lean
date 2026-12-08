module
public import Codimension.TorusHeatRealBounds
public import Codimension.TraceRotation
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

@[expose] public section
open Set
open scoped Matrix

namespace Codimension

theorem spectral_tracePotential_bounds_of_floor
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.PosDef) (htr : M.trace = 1)
    {c : ℝ} (hc : 0 < c)
    (hfloor : (M - c • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef) :
    3*c^2+c^3 ≤ tracePotential M ∧ tracePotential M ≤ 4 := by
  obtain ⟨U, ev, _, hU, hU', hd, hpos, ht⟩ := exists_orthogonal_diagonalization M hM htr
  have hDiag : matrixConjugate U M = diagonal ev := by
    rw [matrixConjugate,hd]
    ext i j
    simp [Matrix.diagonal_apply,diagonal]
  have hInv : tracePotential (matrixConjugate U M) = tracePotential M := by
    unfold tracePotential
    rw [show tr2 (matrixConjugate U M) = tr2 M from tracePair_matrixConjugate U M M hU,
      show tr3 (matrixConjugate U M) = tr3 M from traceTriple_matrixConjugate U M M M hU]
  have hEfloor : (Matrix.diagonal ev - c • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef := by
    have h := hfloor.mul_mul_conjTranspose_same U
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.mul_sub,Matrix.sub_mul,
      hd,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hU'] at h
  have hce (i : Fin 3) : c ≤ ev i := by
    have hh := hEfloor.diag_nonneg (i := i)
    simpa [Matrix.diagonal_apply, Matrix.one_apply,sub_nonneg] using hh
  have he1 (i : Fin 3) : ev i ≤ 1 := by
    rw [← ht]
    exact Finset.single_le_sum (fun j _ => (hpos j).le) (Finset.mem_univ i)
  have e01 : c*c ≤ ev 0*ev 1 := mul_le_mul (hce 0) (hce 1) hc.le (hpos 0).le
  have e02 : c*c ≤ ev 0*ev 2 := mul_le_mul (hce 0) (hce 2) hc.le (hpos 0).le
  have e12 : c*c ≤ ev 1*ev 2 := mul_le_mul (hce 1) (hce 2) hc.le (hpos 1).le
  have e012 : c*c*c ≤ ev 0*ev 1*ev 2 :=
    mul_le_mul e01 (hce 2) hc.le (mul_nonneg (hpos 0).le (hpos 1).le)
  rw [← hInv,hDiag,tracePotential_diagonal_eq_symmetric_sum ev ht]
  constructor
  · nlinarith only [e01,e02,e12,e012]
  · have b01 : ev 0*ev 1 ≤ 1 := by
      simpa using
        mul_le_mul (he1 0) (he1 1) (hpos 1).le (zero_le_one : 0 ≤ (1:ℝ))
    have b02 : ev 0*ev 2 ≤ 1 := by
      simpa using
        mul_le_mul (he1 0) (he1 2) (hpos 2).le (zero_le_one : 0 ≤ (1:ℝ))
    have b12 : ev 1*ev 2 ≤ 1 := by
      simpa using
        mul_le_mul (he1 1) (he1 2) (hpos 2).le (zero_le_one : 0 ≤ (1:ℝ))
    have b012 : ev 0*ev 1*ev 2 ≤ 1 := by
      simpa using
        mul_le_mul b01 (he1 2) (hpos 2).le (zero_le_one : 0 ≤ (1:ℝ))
    linarith only [b01,b02,b12,b012]

theorem spectral_bellmanPotential_bounds_of_floor
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.PosDef) (htr : M.trace = 1)
    {c γ : ℝ} (hc : 0 < c) (hγ : 0 ≤ γ)
    (hfloor : (M - c • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef) :
    bellmanPotential γ M ∈ Icc (-γ * Real.log 4) (-γ * Real.log (3*c^2+c^3)) := by
  obtain ⟨h₁,h₂⟩ := spectral_tracePotential_bounds_of_floor M hM htr hc hfloor
  have hp : 0 < 3*c^2+c^3 := by positivity
  exact ⟨mul_le_mul_of_nonpos_left (Real.log_le_log (hp.trans_le h₁) h₂) (neg_nonpos.mpr hγ),
    mul_le_mul_of_nonpos_left (Real.log_le_log hp h₁) (neg_nonpos.mpr hγ)⟩

end Codimension
