module

public import Codimension.BellmanTheorem
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

@[expose] public section

/-! The pointwise and spatially integrated form of (4.6). -/

open MeasureTheory Filter
open scoped BigOperators

namespace Codimension

noncomputable def eulerianPairing (G : Fin 3 → Mat3) (g : Fin 3 → ℝ) : ℝ :=
  ∑ j, g j * (∑ i, G i i j)

noncomputable def eulerianEnergy (M : Mat3) (G : Fin 3 → Mat3) (g : Fin 3 → ℝ) : ℝ :=
  (∑ i, deriv (deriv (fun t : ℝ => bellmanPotential gammaR (M + t • G i))) 0) +
    2 * ∑ i, g i * deriv (fun t : ℝ => bellmanPotential gammaR (M + t • G i)) 0

noncomputable def eulerianFisher (g : Fin 3 → ℝ) : ℝ := ∑ i, g i ^ 2

theorem eulerian_bellman_of_pointwise (M : Mat3) (G : Fin 3 → Mat3) (g : Fin 3 → ℝ)
    (hbellman : BellmanInequalityAt M G) :
    2 * alphaR * eulerianPairing G g - eulerianEnergy M G g ≤ eulerianFisher g := by
  let d (i : Fin 3) := deriv (fun t : ℝ => bellmanPotential gammaR (M + t • G i)) 0
  let b (j : Fin 3) := ∑ i, G i i j
  have hYoung :
      (∑ i, 2 * g i * (alphaR * b i - d i)) ≤
        (∑ i, g i ^ 2) + ∑ i, (alphaR * b i - d i) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => by nlinarith [sq_nonneg (g i - (alphaR * b i - d i))])
  have hdiff :
      (∑ i, 2 * g i * (alphaR * b i - d i)) =
        2 * alphaR * eulerianPairing G g - 2 * ∑ i, g i * d i := by
    unfold eulerianPairing
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [b]
    ring
  change (∑ i, (alphaR * b i - d i) ^ 2) ≤ _ at hbellman
  rw [hdiff] at hYoung
  unfold eulerianEnergy eulerianFisher
  change 2 * alphaR * eulerianPairing G g - (_ + 2 * ∑ i, g i * d i) ≤ _
  linarith

theorem eulerian_bellman_integrated {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (M : X → Matrix (Fin 3) (Fin 3) ℝ) (G : X → Fin 3 → Mat3) (g : X → Fin 3 → ℝ)
    (hM : ∀ᵐ x ∂μ, (M x).PosDef ∧ (M x).trace = 1 ∧
      (∀ i, diagonalPart (G x i) = 0) ∧ (∀ k i j, G x k i j = G x k j i))
    (hB : Integrable (fun x => eulerianPairing (G x) (g x)) μ)
    (hA : Integrable (fun x => eulerianEnergy (M x) (G x) (g x)) μ)
    (hI : Integrable (fun x => eulerianFisher (g x)) μ) :
    2 * alphaR * (∫ x, eulerianPairing (G x) (g x) ∂μ) -
      (∫ x, eulerianEnergy (M x) (G x) (g x) ∂μ) ≤ ∫ x, eulerianFisher (g x) ∂μ := by
  have hineq : ∀ᵐ x ∂μ,
      2 * alphaR * eulerianPairing (G x) (g x) - eulerianEnergy (M x) (G x) (g x) ≤
        eulerianFisher (g x) := by
    filter_upwards [hM] with x hx
    obtain ⟨hpos, htrace, hfree, hsymm⟩ := hx
    exact eulerian_bellman_of_pointwise (M x) (G x) (g x)
      (bellman_pointwise (M x) hpos htrace (G x) hfree hsymm)
  have hscaled := hB.const_mul (2 * alphaR)
  have h := integral_mono_ae (hscaled.sub hA) hI hineq
  change (∫ x, 2 * alphaR * eulerianPairing (G x) (g x) -
    eulerianEnergy (M x) (G x) (g x) ∂μ) ≤ _ at h
  rwa [integral_sub hscaled hA, integral_const_mul] at h

end Codimension
