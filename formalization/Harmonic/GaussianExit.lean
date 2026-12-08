module

public import Harmonic.PathExit
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finiteness of first exit from a bounded coordinate strip

The marginal law of one Brownian coordinate suffices. At the times
$(j+1)^2$, rescaling to a standard normal turns survival in the strip
into membership of a decreasing sequence of sets with intersection $\{0\}$.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

@[expose] public section

namespace Harmonic

private def scale (j : ℕ) : ℝ≥0 := (j : ℝ≥0) + 1

private def shrinkingBand (R : ℝ) (j : ℕ) : Set ℝ :=
  {x | (scale j : ℝ) * |x| ≤ R}

private theorem gaussianReal_shift_scale (p : ℝ) (s : ℝ≥0) :
    (gaussianReal 0 1).map (fun z : ℝ ↦ p + (s : ℝ) * z) = gaussianReal p (s ^ 2) := by
  rw [show (fun z : ℝ ↦ p + (s : ℝ) * z) =
      (fun x : ℝ ↦ p + x) ∘ (fun z : ℝ ↦ (s : ℝ) * z) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  simp only [mul_zero, mul_one, zero_add]
  congr 1

private theorem iInf_gaussianReal_shrinkingBand {R : ℝ} (hR : 0 ≤ R) :
    (⨅ j, gaussianReal 0 1 (shrinkingBand R j)) = 0 := by
  have hAnti : Antitone (shrinkingBand R) := by
    intro i j hij x hx
    have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    have hs : (scale i : ℝ) ≤ (scale j : ℝ) := by
      simpa [scale] using add_le_add_right hij' (1 : ℝ)
    change (scale i : ℝ) * |x| ≤ R
    exact (mul_le_mul_of_nonneg_right hs (abs_nonneg x)).trans hx
  have hMeas (j : ℕ) : MeasurableSet (shrinkingBand R j) := by
    have hClosed : IsClosed (shrinkingBand R j) :=
      isClosed_le (by fun_prop) continuous_const
    exact hClosed.measurableSet
  have hInter : (⋂ j, shrinkingBand R j) = {0} := by
    ext x
    rw [mem_iInter, mem_singleton_iff]
    constructor
    · intro hx
      by_contra hne
      have habs : 0 < |x| := abs_pos.mpr hne
      obtain ⟨j, hj⟩ := exists_nat_gt (R / |x|)
      have hScale : R / |x| < (scale j : ℝ) := by
        dsimp [scale] at *
        push_cast
        linarith
      exact (not_lt_of_ge (hx j)) ((div_lt_iff₀ habs).mp hScale)
    · rintro rfl j
      simpa [shrinkingBand] using hR
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [← hAnti.measure_iInter (μ := gaussianReal 0 1)
    (fun j ↦ (hMeas j).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩, hInter]
  exact measure_singleton 0

/-- The paths exit almost surely when one coordinate has the Brownian Gaussian
marginals and is bounded on the domain. -/
theorem ae_finiteExit_of_gaussian_coordinate {E : Type*} [TopologicalSpace E]
    (law : Measure (Path E)) {domain : Set E} (coordinate : E → ℝ) (p : ℝ)
    {R : ℝ} (hR : 0 ≤ R) (hbounded : ∀ x ∈ domain, |coordinate x - p| ≤ R)
    (hGaussian : ∀ t : Time, HasLaw (fun path : Path E ↦ coordinate (path t))
      (gaussianReal p t) law) :
    ∀ᵐ path ∂law, exitTime domain path ≠ ⊤ := by
  let centeredBand : Set ℝ := {x | |x - p| ≤ R}
  have hMeas : MeasurableSet centeredBand :=
    (isClosed_le (by fun_prop : Continuous (fun x : ℝ ↦ |x - p|))
      continuous_const).measurableSet
  have hle (j : ℕ) :
      law {path | ¬ exitTime domain path ≠ ⊤} ≤ gaussianReal 0 1 (shrinkingBand R j) := by
    let t : Time := scale j ^ 2
    calc
      _ ≤ law {path | coordinate (path t) ∈ centeredBand} := by
        apply measure_mono
        intro path hp
        apply hbounded (path t)
        by_contra hExit
        exact hp ((exitTime_ne_top_iff domain path).mpr ⟨t, hExit⟩)
      _ = gaussianReal p t centeredBand := (hGaussian t).measure_eq hMeas
      _ = gaussianReal 0 1 (shrinkingBand R j) := by
        rw [show t = scale j ^ 2 from rfl, ← gaussianReal_shift_scale,
          Measure.map_apply (by fun_prop) hMeas]
        congr 1
        ext x
        change |p + (scale j : ℝ) * x - p| ≤ R ↔ (scale j : ℝ) * |x| ≤ R
        rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
  exact ae_iff.mpr (le_antisymm
    ((le_iInf hle).trans_eq (iInf_gaussianReal_shrinkingBand hR)) bot_le)

end Harmonic
