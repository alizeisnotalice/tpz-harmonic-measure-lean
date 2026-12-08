module

public import Codimension.Threshold
import Mathlib.Tactic

@[expose] public section

/-!
The algebraic trace-centering identity used in Lemma 3.1 of
Tang--Peng--Zheng, *Heat Entropy, Green Curvature, and the Codimension of
Harmonic Measure*, Version 1.0 (2026-12-07), Section 3.

For a diagonal Hessian, `average` is its normalized trace and
`centeredEnergy` is the squared Hilbert--Schmidt norm of its trace-free part.
This file deliberately proves only the finite-dimensional algebraic component.
The Gaussian integration-by-parts and heat-flow analytic hypotheses of Lemma
3.1 are recorded separately in the project roadmap.
-/

namespace Codimension

open scoped BigOperators

noncomputable section

def average (n : Nat) (x : Fin n → ℝ) : ℝ :=
  (∑ i, x i) / n

def centeredEnergy (n : Nat) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (x i - average n x) ^ 2

theorem centeredEnergy_nonneg (n : Nat) (x : Fin n → ℝ) :
    0 ≤ centeredEnergy n x := by
  exact Finset.sum_nonneg fun i _ => sq_nonneg (x i - average n x)

theorem centeredEnergy_eq (n : Nat) (hn : n ≠ 0) (x : Fin n → ℝ) :
    centeredEnergy n x = (∑ i, (x i) ^ 2) - (∑ i, x i) ^ 2 / n := by
  let s : ℝ := ∑ i, x i
  let m : ℝ := average n x
  have hm : m = s / n := by rfl
  change (∑ i, (x i - m) ^ 2) = (∑ i, (x i) ^ 2) - s ^ 2 / n
  calc
    ∑ i, (x i - m) ^ 2 =
        (∑ i, (x i) ^ 2) - ∑ i, (2 * m * x i) + ∑ _i : Fin n, m ^ 2 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (∑ i, (x i) ^ 2) - 2 * m * s + n * m ^ 2 := by
      simp [s, Finset.mul_sum]
    _ = (∑ i, (x i) ^ 2) - s ^ 2 / n := by
      rw [hm]
      field_simp
      ring

theorem tracefree_energy_le_total (n : Nat) (x : Fin n → ℝ) :
    centeredEnergy n x ≤ ∑ i, (x i) ^ 2 := by
  by_cases hn : n = 0
  · subst n
    simp [centeredEnergy, average]
  · rw [centeredEnergy_eq n hn x]
    have hsq : 0 ≤ (∑ i, x i) ^ 2 / n := by
      positivity
    linarith

theorem centeredEnergy_zero_iff_constant (n : Nat) (x : Fin n → ℝ) :
    centeredEnergy n x = 0 ↔ ∀ i, x i = average n x := by
  constructor
  · intro h i
    have hzero : ∀ j ∈ Finset.univ, (x j - average n x) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sq_nonneg (x j - average n x))).mp (by
          simpa [centeredEnergy] using h)
    have hterm : (x i - average n x) ^ 2 = 0 := hzero i (Finset.mem_univ i)
    nlinarith
  · intro h
    simp [centeredEnergy, h]

/--
The scalar Cauchy--Schwarz reduction in the proof of Lemma 3.1.

Here `c` is the averaged trace of a rank-one-or-zero testing projector, and
`d` and `q` are respectively the averaged trace and squared Frobenius norm of
the normalized logarithmic Hessian.  The hypotheses are precisely the scalar
inequalities used after the heat-flow identities, before taking the limit.
-/
theorem scalar_fisher_bound (n : Nat) (hn : 3 ≤ n) {c d q δ : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hd0 : 0 ≤ d) (hdδ : d ≤ δ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hqd0 : 0 ≤ q - d ^ 2 / n) (hqd : q ≤ d) :
    c * d / n + Real.sqrt ((c - c ^ 2 / n) * (q - d ^ 2 / n)) ≤
      fisherCoefficient n δ := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hnminus : (0 : ℝ) ≤ n - 1 := by linarith
  have hleft : c * d / n ≤ δ / n := by
    apply (div_le_div_iff_of_pos_right hnpos).mpr
    calc
      c * d ≤ 1 * d := mul_le_mul_of_nonneg_right hc1 hd0
      _ ≤ δ := by simpa using hdδ
  have hcvar : 0 ≤ c - c ^ 2 / n := by
    rw [show c - c ^ 2 / n = c * ((n : ℝ) - c) / n by field_simp]
    have hnc : 0 ≤ (n : ℝ) - c := by linarith
    exact div_nonneg (mul_nonneg hc0 hnc) hnpos.le
  have hcvar_upper : c - c ^ 2 / n ≤ ((n : ℝ) - 1) / n := by
    have hfactor : 0 ≤ (c - 1) * (c - ((n : ℝ) - 1)) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have heq : ((n : ℝ) - 1) / n - (c - c ^ 2 / n) =
        (c - 1) * (c - ((n : ℝ) - 1)) / n := by
      field_simp
      ring
    have hdiff : 0 ≤ ((n : ℝ) - 1) / n - (c - c ^ 2 / n) := by
      rw [heq]
      exact div_nonneg hfactor hnpos.le
    linarith
  have hδvar : 0 ≤ δ - δ ^ 2 / n := by
    rw [show δ - δ ^ 2 / n = δ * ((n : ℝ) - δ) / n by field_simp]
    have hnδ : 0 ≤ (n : ℝ) - δ := by linarith
    exact div_nonneg (mul_nonneg hδ0 hnδ) hnpos.le
  have hqvar_upper : q - d ^ 2 / n ≤ δ - δ ^ 2 / n := by
    have hfirst : q - d ^ 2 / n ≤ d - d ^ 2 / n := by linarith
    have hfactor : 0 ≤ (δ - d) * (1 - (δ + d) / n) := by
      have hsecond : 0 ≤ 1 - (δ + d) / n := by
        have : δ + d ≤ 2 := by linarith
        have hratio : (δ + d) / n ≤ 1 := (div_le_iff₀ hnpos).mpr (by nlinarith)
        linarith
      exact mul_nonneg (sub_nonneg.mpr hdδ) hsecond
    have hsecond : d - d ^ 2 / n ≤ δ - δ ^ 2 / n := by
      have heq : (δ - δ ^ 2 / n) - (d - d ^ 2 / n) =
          (δ - d) * (1 - (δ + d) / n) := by
        field_simp
        ring
      have hdiff : 0 ≤ (δ - δ ^ 2 / n) - (d - d ^ 2 / n) := by
        rw [heq]
        exact hfactor
      linarith
    exact hfirst.trans hsecond
  have hupper_nonneg : 0 ≤ ((n : ℝ) - 1) / n := div_nonneg hnminus hnpos.le
  have hproduct :
      (c - c ^ 2 / n) * (q - d ^ 2 / n) ≤
        (((n : ℝ) - 1) / n) * (δ - δ ^ 2 / n) := by
    calc
      (c - c ^ 2 / n) * (q - d ^ 2 / n) ≤
          (((n : ℝ) - 1) / n) * (q - d ^ 2 / n) :=
        mul_le_mul_of_nonneg_right hcvar_upper hqd0
      _ ≤ (((n : ℝ) - 1) / n) * (δ - δ ^ 2 / n) :=
        mul_le_mul_of_nonneg_left hqvar_upper hupper_nonneg
  have hsqrt : Real.sqrt ((c - c ^ 2 / n) * (q - d ^ 2 / n)) ≤
        Real.sqrt ((((n : ℝ) - 1) / n) * (δ - δ ^ 2 / n)) :=
    Real.sqrt_le_sqrt hproduct
  have hrewrite : (((n : ℝ) - 1) / n) * (δ - δ ^ 2 / n) =
      ((n : ℝ) - 1) * (δ - δ ^ 2 / n) / n := by ring
  rw [hrewrite] at hsqrt
  unfold fisherCoefficient
  linarith

/-- Stability of the centered Fisher bound under the finite-slab errors
in the trace and energy estimates. -/
theorem scalar_fisher_bound_add_error (n : ℕ) (hn : 3 ≤ n) {c d q δ η : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hd₀ : 0 ≤ d) (hd : d ≤ δ+η)
    (hη : 0 ≤ η) (hδ₁ : δ+η ≤ 1) (hqd₀ : 0 ≤ q-d^2/n) (hqd : q ≤ d+η) :
    c*d/n + Real.sqrt ((c-c^2/n)*(q-d^2/n)) ≤
      fisherCoefficient n (δ+η) + Real.sqrt η := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hcvar : 0 ≤ c-c^2/n := by
    rw [show c-c^2/n = c*((n : ℝ)-c)/n by field_simp <;> ring]
    exact div_nonneg (mul_nonneg hc₀ (by linarith)) hn₀.le
  have hdvar : 0 ≤ d-d^2/n := by
    rw [show d-d^2/n = d*((n : ℝ)-d)/n by field_simp <;> ring]
    exact div_nonneg (mul_nonneg hd₀ (by linarith)) hn₀.le
  have htotal : (c-c^2/n)*(q-d^2/n) ≤ (c-c^2/n)*(d-d^2/n) + (c-c^2/n)*η := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hqd]) hcvar
  let a := (c-c^2/n)*(d-d^2/n)
  let b := (c-c^2/n)*η
  have ha : 0 ≤ a := mul_nonneg hcvar hdvar
  have hb : 0 ≤ b := mul_nonneg hcvar hη
  have hsqrt : Real.sqrt (a+b) ≤ Real.sqrt a + Real.sqrt b := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb,
      mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
  have hsqrtb : Real.sqrt b ≤ Real.sqrt η := by
    apply Real.sqrt_le_sqrt
    exact mul_le_of_le_one_left hη (by linarith only [hc₁, div_nonneg (sq_nonneg c) hn₀.le])
  have H := scalar_fisher_bound n hn hc₀ hc₁ hd₀ hd (hd₀.trans hd) hδ₁ hdvar le_rfl
  calc
    _ ≤ c*d/n + (Real.sqrt a + Real.sqrt b) := by
      have hroot := (Real.sqrt_le_sqrt htotal).trans hsqrt
      linarith only [hroot]
    _ ≤ _ := by
      rw [← add_assoc]
      exact add_le_add H hsqrtb

end

end Codimension
