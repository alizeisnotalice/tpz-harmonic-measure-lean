module

public import Codimension.Repair
public import Codimension.GeometricReduction
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

@[expose] public section

/-! The increasing harmonic masses of a fixed retained compact. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Codimension

theorem harmonicMeasure_retained_mono_of_nested {n : ℕ}
    (old larger F : Set (Harmonic.Ambient n)) (p : Harmonic.Ambient n)
    (ho : IsOpen old) (hl : IsOpen larger) (hsub : old ⊆ larger)
    (hF : MeasurableSet F) (hout : F ⊆ largerᶜ) :
    Harmonic.harmonicMeasure old p F ≤ Harmonic.harmonicMeasure larger p F := by
  have h := harmonicMeasure_restrict_le_of_sameExitOn old larger F p ho hl hF (by
    intro path hfinite hmem
    have hclock := exitTime_eq_of_subset_and_exitPoint_outside hl hsub path hfinite (hout hmem)
    exact ⟨hclock ▸ hfinite, exitPoint_eq_of_subset_and_exitPoint_outside hl hsub path hfinite
      (hout hmem)⟩)
  simpa only [Measure.restrict_apply_self] using h F

theorem harmonicMeasure_apply_le_one {n : ℕ} (D S : Set (Harmonic.Ambient n))
    (p : Harmonic.Ambient n) (hD : IsOpen D) :
    Harmonic.harmonicMeasure D p S ≤ 1 := by
  calc
    _ ≤ Harmonic.harmonicMeasure D p univ := measure_mono (subset_univ S)
    _ ≤ 1 := by
      rw [Harmonic.harmonicMeasure_eq_firstExitLaw, Harmonic.firstExitLaw_univ hD]
      exact (measure_mono (subset_univ _)).trans_eq measure_univ

theorem retainedMass_tendsto_of_nested {n : ℕ} (D : ℕ → Set (Harmonic.Ambient n))
    (F : Set (Harmonic.Ambient n)) (p : Harmonic.Ambient n)
    (hopen : ∀ j, IsOpen (D j)) (hmono : Monotone D) (hF : MeasurableSet F)
    (hout : ∀ j, F ⊆ (D j)ᶜ) (hm₀ : 0 < (Harmonic.harmonicMeasure (D 0) p F).toReal) :
    ∃ L : ℝ, 0 < L ∧
      Tendsto (fun j => (Harmonic.harmonicMeasure (D j) p F).toReal) atTop (𝓝 L) := by
  let m (j : ℕ) := (Harmonic.harmonicMeasure (D j) p F).toReal
  have hle (j : ℕ) : Harmonic.harmonicMeasure (D j) p F ≤ 1 :=
    harmonicMeasure_apply_le_one (D j) F p (hopen j)
  have hfin (j : ℕ) : Harmonic.harmonicMeasure (D j) p F ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (hle j)
  have hmono' : Monotone m := by
    intro j k hjk
    exact ENNReal.toReal_mono (hfin k)
      (harmonicMeasure_retained_mono_of_nested (D j) (D k) F p (hopen j) (hopen k)
        (hmono hjk) hF (hout k))
  have hbdd : BddAbove (range m) := ⟨1, fun _ ⟨j, hj⟩ => hj ▸
    (by simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) (hle j))⟩
  exact ⟨⨆ j, m j, hm₀.trans_le (le_ciSup hbdd 0), tendsto_atTop_ciSup hmono' hbdd⟩

end Codimension
