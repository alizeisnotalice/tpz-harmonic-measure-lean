module

public import Codimension.FisherAlgebra
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

@[expose] public section

/-!
The Hilbert-space part of the centered Cauchy--Schwarz step in Section 3 of
Tang--Peng--Zheng, *Heat Entropy, Green Curvature, and the Codimension of
Harmonic Measure*, Version 1.0 (2026-12-07), manuscript page 9.

The ambient real Hilbert space may be the `L²(Q; R^{n × n})` space used in the
paper.  This module keeps the probability-space and Gaussian facts outside the
algebraic lemma.  They enter only through the stated scalar coordinates and
centered squared-norm bounds.
-/

namespace Codimension

noncomputable section

theorem inner_le_sqrt_mul_of_self_le {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) {X Y : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hx : inner ℝ x x ≤ X) (hy : inner ℝ y y ≤ Y) :
    inner ℝ x y ≤ Real.sqrt (X * Y) := by
  have hxnorm : ‖x‖ ≤ Real.sqrt X := by
    apply (sq_le_sq₀ (norm_nonneg x) (Real.sqrt_nonneg X)).mp
    calc
      ‖x‖ ^ 2 = inner ℝ x x := (real_inner_self_eq_norm_sq x).symm
      _ ≤ X := hx
      _ = Real.sqrt X ^ 2 := (Real.sq_sqrt hX).symm
  have hynorm : ‖y‖ ≤ Real.sqrt Y := by
    apply (sq_le_sq₀ (norm_nonneg y) (Real.sqrt_nonneg Y)).mp
    calc
      ‖y‖ ^ 2 = inner ℝ y y := (real_inner_self_eq_norm_sq y).symm
      _ ≤ Y := hy
      _ = Real.sqrt Y ^ 2 := (Real.sq_sqrt hY).symm
  calc
    inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    _ ≤ Real.sqrt X * Real.sqrt Y :=
      mul_le_mul hxnorm hynorm (norm_nonneg y) (Real.sqrt_nonneg X)
    _ = Real.sqrt (X * Y) := (Real.sqrt_mul hX Y).symm

theorem centered_inner_decomposition {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u p a : E) (hu : ‖u‖ = 1) :
    inner ℝ p a = inner ℝ p u * inner ℝ a u +
      inner ℝ (p - inner ℝ p u • u) (a - inner ℝ a u • u) := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hu, one_pow, mul_one, sub_sub]
  rw [real_inner_comm u a]
  ring

/--
The centered pairing inequality before the scalar monotonicity estimate.  In
the application `u = Iₙ / √n`, so the two scalar coordinate identities make
the first summand exactly `c*d/n`.
-/
theorem centered_pairing_bound {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (n : ℕ) (hn : n ≠ 0) (u p a : E)
    (hu : ‖u‖ = 1) {c d q : ℝ}
    (hpc : inner ℝ p u = c / Real.sqrt n)
    (had : inner ℝ a u = d / Real.sqrt n)
    (hp : inner ℝ (p - inner ℝ p u • u) (p - inner ℝ p u • u) ≤ c - c ^ 2 / n)
    (ha : inner ℝ (a - inner ℝ a u • u) (a - inner ℝ a u • u) ≤ q - d ^ 2 / n)
    (hP : 0 ≤ c - c ^ 2 / n) (hA : 0 ≤ q - d ^ 2 / n) :
    inner ℝ p a ≤ c * d / n + Real.sqrt ((c - c ^ 2 / n) * (q - d ^ 2 / n)) := by
  let p0 : E := p - inner ℝ p u • u
  let a0 : E := a - inner ℝ a u • u
  have hcs : inner ℝ p0 a0 ≤
      Real.sqrt ((c - c ^ 2 / n) * (q - d ^ 2 / n)) :=
    inner_le_sqrt_mul_of_self_le p0 a0 hP hA (by simpa [p0] using hp) (by simpa [a0] using ha)
  have hsplit := centered_inner_decomposition u p a hu
  have hnsqrt : (Real.sqrt (n : ℝ)) ^ 2 = n :=
    Real.sq_sqrt (by exact_mod_cast Nat.zero_le n)
  have hspos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
  have hsne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt hspos
  have hscalar : (c / Real.sqrt n) * (d / Real.sqrt n) = c * d / n := by
    calc
      (c / Real.sqrt n) * (d / Real.sqrt n) = c * d / (Real.sqrt n) ^ 2 := by
        field_simp [hsne]
      _ = c * d / n := by rw [hnsqrt]
  calc
    inner ℝ p a = inner ℝ p u * inner ℝ a u + inner ℝ p0 a0 := by
      simpa [p0, a0] using hsplit
    _ = c * d / n + inner ℝ p0 a0 := by rw [hpc, had, hscalar]
    _ ≤ c * d / n + Real.sqrt ((c - c ^ 2 / n) * (q - d ^ 2 / n)) :=
      by linarith

/-- Compose the Hilbert-space Cauchy bound with a separately established scalar estimate. -/
theorem centered_pairing_of_scalar_bound {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (n : ℕ) (hn : n ≠ 0) (u p a : E)
    (hu : ‖u‖ = 1) {c d q B : ℝ}
    (hpc : inner ℝ p u = c / Real.sqrt n)
    (had : inner ℝ a u = d / Real.sqrt n)
    (hp : inner ℝ (p - inner ℝ p u • u) (p - inner ℝ p u • u) ≤ c - c ^ 2 / n)
    (ha : inner ℝ (a - inner ℝ a u • u) (a - inner ℝ a u • u) ≤ q - d ^ 2 / n)
    (hP : 0 ≤ c - c ^ 2 / n) (hA : 0 ≤ q - d ^ 2 / n)
    (hscalar : c * d / n + Real.sqrt ((c - c ^ 2 / n) * (q - d ^ 2 / n)) ≤ B) :
    inner ℝ p a ≤ B :=
  (centered_pairing_bound n hn u p a hu hpc had hp ha hP hA).trans hscalar

/--
The exact Section 3 algebraic conclusion.  The analytic heat-flow argument
supplies `d`, `q`, and the two centered energy hypotheses.  This theorem then
routes their pairing through `scalar_fisher_bound` into the fixed-source
coefficient of Equation (3.1).
-/
theorem centered_pairing_fisher_bound {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (n : Nat) (hn : 3 ≤ n) (u p a : E)
    (hu : ‖u‖ = 1) {c d q δ : ℝ}
    (hpc : inner ℝ p u = c / Real.sqrt n)
    (had : inner ℝ a u = d / Real.sqrt n)
    (hp : inner ℝ (p - inner ℝ p u • u) (p - inner ℝ p u • u) ≤ c - c ^ 2 / n)
    (ha : inner ℝ (a - inner ℝ a u • u) (a - inner ℝ a u • u) ≤ q - d ^ 2 / n)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hd0 : 0 ≤ d) (hdδ : d ≤ δ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hqd0 : 0 ≤ q - d ^ 2 / n) (hqd : q ≤ d) :
    inner ℝ p a ≤ fisherCoefficient n δ := by
  apply centered_pairing_of_scalar_bound n (by omega) u p a hu hpc had hp ha
    (by
      rw [show c - c ^ 2 / n = c * ((n : ℝ) - c) / n by field_simp]
      have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn
      have hnc : 0 ≤ (n : ℝ) - c := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        linarith
      exact div_nonneg (mul_nonneg hc0 hnc) hnpos.le)
    hqd0
  exact scalar_fisher_bound n hn hc0 hc1 hd0 hdδ hδ0 hδ1 hqd0 hqd

end

end Codimension
