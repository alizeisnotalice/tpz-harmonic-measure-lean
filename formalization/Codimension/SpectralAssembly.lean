module

public import Codimension.SpectralDiagonal
public import Codimension.SpectralDerivatives
import Mathlib.Tactic

@[expose] public section

/-! The three disjoint scalar blocks of the diagonal case of Lemma 4.2. -/

namespace Codimension

open scoped BigOperators

noncomputable def spectralBlockLinear (lam : Fin 3 → ℝ)
    (G : Fin 3 → Mat3) (j : Fin 3) : ℝ :=
  alphaR * (∑ i, G i i j) -
    gammaR * curvatureFirst lam (G j) / tracePotential (diagonal lam)

noncomputable def spectralBlockEnergy (lam : Fin 3 → ℝ)
    (G : Fin 3 → Mat3) (j : Fin 3) : ℝ :=
  let L := tracePotential (diagonal lam)
  (gammaR / L) * (∑ i, 2 * (1 - lam i) * G j i i ^ 2) +
    (gammaR / L ^ 2) * curvatureFirst lam (G j) ^ 2 +
    (2 * gammaR / L) *
      (∑ i, if i = j then 0 else (2 - lam i - lam j) * G i i j ^ 2)

noncomputable def spectralDiagonalEnergy (lam : Fin 3 → ℝ) (H : Mat3) : ℝ :=
  let L := tracePotential (diagonal lam)
  (-2) * gammaR * curvatureSecond lam H / L + gammaR * curvatureFirst lam H ^ 2 / L ^ 2

/-- Summing the used entries costs no more than the full Hessian energy. -/
theorem spectralBlockEnergy_sum_le (lam : Fin 3 → ℝ) (G : Fin 3 → Mat3)
    (hpos : ∀ i, 0 < lam i) (htrace : ∑ i, lam i = 1)
    (hsymm : ∀ k i j, G k i j = G k j i) :
    (∑ j, spectralBlockEnergy lam G j) ≤ ∑ i, spectralDiagonalEnergy lam (G i) := by
  let L := tracePotential (diagonal lam)
  have hL : 0 < L := by
    dsimp [L]
    rw [tracePotential_diagonal_eq_symmetric_sum lam htrace]
    have h₀ := hpos 0
    have h₁ := hpos 1
    have h₂ := hpos 2
    positivity
  have hsum : lam 0 + lam 1 + lam 2 = 1 := by simpa [Fin.sum_univ_three] using htrace
  have hw01 : 0 ≤ 2 - lam 0 - lam 1 := by linarith [hpos 2]
  have hw02 : 0 ≤ 2 - lam 0 - lam 2 := by linarith [hpos 1]
  have hw12 : 0 ≤ 2 - lam 1 - lam 2 := by linarith [hpos 0]
  let leftovers :=
    (2 - lam 1 - lam 2) * G 0 1 2 ^ 2 +
      (2 - lam 0 - lam 2) * G 1 0 2 ^ 2 + (2 - lam 0 - lam 1) * G 2 0 1 ^ 2
  have hleft : 0 ≤ (2 * gammaR / L) * leftovers := by
    have hγ : (0 : ℝ) < gammaR := by norm_num [gammaR]
    dsimp [leftovers]
    positivity
  have hexpand (H : Mat3) (hH : ∀ i j, H i j = H j i) :
      spectralDiagonalEnergy lam H =
        (gammaR / L) * (∑ i, 2 * (1 - lam i) * H i i ^ 2) +
        (gammaR / L ^ 2) * curvatureFirst lam H ^ 2 +
        (2 * gammaR / L) * ((2 - lam 0 - lam 1) * H 0 1 ^ 2 +
          (2 - lam 0 - lam 2) * H 0 2 ^ 2 + (2 - lam 1 - lam 2) * H 1 2 ^ 2) := by
    unfold spectralDiagonalEnergy
    change -2 * gammaR * curvatureSecond lam H / L + _ = _
    rw [show -2 * gammaR * curvatureSecond lam H / L =
      (gammaR / L) * (-2 * curvatureSecond lam H) by ring,
      curvatureSecond_eq_diagonal_weights lam H hH]
    ring
  have heq :
      (∑ j, spectralBlockEnergy lam G j) + (2 * gammaR / L) * leftovers =
        ∑ i, spectralDiagonalEnergy lam (G i) := by
    simp only [Fin.sum_univ_three, hexpand _ (hsymm _)]
    simp [spectralBlockEnergy, Fin.sum_univ_three, ← show L = tracePotential (diagonal lam) from rfl]
    rw [hsymm 1 1 0, hsymm 2 2 0, hsymm 2 2 1]
    dsimp [leftovers]
    ring
  linarith

/-- If the zero-index block inequality holds for every ordered triple, the
other two blocks follow by relabeling, and their sum bounds the diagonal case. -/
theorem spectral_diagonal_of_block_zero
    (hzero : ∀ (lam : Fin 3 → ℝ) (G : Fin 3 → Mat3),
      (∀ i, 0 < lam i) → (∑ i, lam i = 1) →
      (∀ i, diagonalPart (G i) = 0) →
      spectralBlockLinear lam G 0 ^ 2 ≤ spectralBlockEnergy lam G 0)
    (lam : Fin 3 → ℝ) (G : Fin 3 → Mat3)
    (hpos : ∀ i, 0 < lam i) (htrace : ∑ i, lam i = 1)
    (hfree : ∀ i, diagonalPart (G i) = 0)
    (hsymm : ∀ k i j, G k i j = G k j i) :
    (∑ j, spectralBlockLinear lam G j ^ 2) ≤ ∑ i, spectralDiagonalEnergy lam (G i) := by
  refine (Finset.sum_le_sum fun j _ => ?_).trans (spectralBlockEnergy_sum_le lam G hpos htrace hsymm)
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 j
  let lam' : Fin 3 → ℝ := fun i => lam (σ i)
  let G' : Fin 3 → Mat3 := fun i a b => G (σ i) (σ a) (σ b)
  have hσ : σ 0 = j := Equiv.swap_apply_left _ _
  have htrace' : ∑ i, lam' i = 1 := (Equiv.sum_comp σ lam).trans htrace
  have hfree' (i : Fin 3) : diagonalPart (G' i) = 0 :=
    (Equiv.sum_comp σ (fun k => G (σ i) k k)).trans (hfree (σ i))
  have hL : tracePotential (diagonal lam') = tracePotential (diagonal lam) := by
    rw [tracePotential_diagonal_eq_symmetric_sum lam' htrace',
      tracePotential_diagonal_eq_symmetric_sum lam htrace]
    fin_cases j <;> norm_num [lam', σ, Equiv.swap_apply_def] <;> ring
  have hA : curvatureFirst lam' (G' 0) = curvatureFirst lam (G j) := by
    unfold curvatureFirst
    change (∑ i, (2 * lam (σ i) - lam (σ i) ^ 2) * G (σ 0) (σ i) (σ i)) = _
    rw [hσ]
    exact Equiv.sum_comp σ (fun i => (2 * lam i - lam i ^ 2) * G j i i)
  have hlin : spectralBlockLinear lam' G' 0 = spectralBlockLinear lam G j := by
    unfold spectralBlockLinear
    rw [hL, hA]
    have hdiv : (∑ i, G' i i 0) = ∑ i, G i i j := by
      change (∑ i, G (σ i) (σ i) (σ 0)) = _
      rw [hσ]
      exact Equiv.sum_comp σ (fun i => G i i j)
    rw [hdiv]
  have hen : spectralBlockEnergy lam' G' 0 = spectralBlockEnergy lam G j := by
    unfold spectralBlockEnergy
    rw [hL, hA]
    have hdiag :
        (∑ i, 2 * (1 - lam' i) * G' 0 i i ^ 2) =
          ∑ i, 2 * (1 - lam i) * G j i i ^ 2 := by
      change (∑ i, 2 * (1 - lam (σ i)) * G (σ 0) (σ i) (σ i) ^ 2) = _
      rw [hσ]
      exact Equiv.sum_comp σ (fun i => 2 * (1 - lam i) * G j i i ^ 2)
    rw [hdiag]
    have heq (i : Fin 3) : (i = 0) ↔ (σ i = j) := by rw [← hσ, σ.apply_eq_iff_eq]
    have hoff : (∑ i, if i = 0 then 0 else (2 - lam' i - lam' 0) * G' i i 0 ^ 2) =
        ∑ i, if i = j then 0 else (2 - lam i - lam j) * G i i j ^ 2 := by
      simp only [lam', G', hσ, heq]
      exact Equiv.sum_comp σ (fun i => if i = j then 0 else (2 - lam i - lam j) * G i i j ^ 2)
    rw [hoff]
  simpa only [hlin, hen] using hzero lam' G' (fun i => hpos (σ i)) htrace' hfree'

end Codimension
