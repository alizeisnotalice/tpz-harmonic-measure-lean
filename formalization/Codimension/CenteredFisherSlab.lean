module

public import Codimension.CenteredCauchy
public import Codimension.FisherAlgebra
import Mathlib.Tactic

@[expose] public section

/-! The finite-slab error estimate with its centered energy hypotheses
derived from uncentered Hilbert-space norms. The analytic identification
of these norms for the Gaussian slab is a separate step. -/

namespace Codimension

theorem centered_energy_le_of_uncentered {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (hn : n ≠ 0) (u x : E)
    (hu : ‖u‖ = 1) {m B : ℝ}
    (hm : inner ℝ x u = m / Real.sqrt n) (hB : inner ℝ x x ≤ B) :
    inner ℝ (x - inner ℝ x u • u) (x - inner ℝ x u • u) ≤ B - m ^ 2 / n := by
  have hsqrtpos : 0 < Real.sqrt (n : ℝ) := by
    exact Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hx : (m / Real.sqrt n) * (m / Real.sqrt n) = m ^ 2 / n := by
    calc
      (m / Real.sqrt n) * (m / Real.sqrt n) = m ^ 2 / (Real.sqrt (n : ℝ)) ^ 2 := by
        field_simp [hsqrtpos.ne']
        <;> ring
      _ = m ^ 2 / n := by rw [hsq]
  have hsplit := centered_inner_decomposition u x x hu
  rw [hm, hx] at hsplit
  rw [hm]
  linarith

theorem centered_pairing_fisher_bound_slab {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (n : ℕ) (hn : 3 ≤ n) (u P A : E) (hu : ‖u‖ = 1)
    {c d q δ η : ℝ}
    (hPcoord : inner ℝ P u = c / Real.sqrt n)
    (hAcoord : inner ℝ A u = d / Real.sqrt n)
    (hPnorm : inner ℝ P P ≤ c) (hAnorm : inner ℝ A A ≤ q)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hd₀ : 0 ≤ d) (hd : d ≤ δ + η)
    (hη : 0 ≤ η) (hδ₁ : δ + η ≤ 1) (hqd : q ≤ d + η) :
    inner ℝ P A ≤ fisherCoefficient n (δ + η) + Real.sqrt η := by
  have hn₀ : n ≠ 0 := by omega
  have hp := centered_energy_le_of_uncentered hn₀ u P hu hPcoord hPnorm
  have ha := centered_energy_le_of_uncentered hn₀ u A hu hAcoord hAnorm
  have hp0 : 0 ≤ c - c ^ 2 / n :=
    (real_inner_self_nonneg (x := P - inner ℝ P u • u)).trans hp
  have ha0 : 0 ≤ q - d ^ 2 / n :=
    (real_inner_self_nonneg (x := A - inner ℝ A u • u)).trans ha
  exact (centered_pairing_bound n hn₀ u P A hu hPcoord hAcoord hp ha hp0 ha0).trans
    (scalar_fisher_bound_add_error n hn hc₀ hc₁ hd₀ hd hη hδ₁ ha0 hqd)

end Codimension
