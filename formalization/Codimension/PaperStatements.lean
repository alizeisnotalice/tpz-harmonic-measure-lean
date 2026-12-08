module

public import Codimension.Statements
import Mathlib.Tactic

@[expose] public section

/-! Independent, unbundled transcriptions for the statement audit. -/

open MeasureTheory Set
open scoped ENNReal

namespace Codimension.Paper

noncomputable def extremalDimension (n : ℕ) : ℝ :=
  (sSup { t : ℝ≥0∞ |
    ∃ (Ω : Set (Ambient n)) (p : Ambient n), IsOpen Ω ∧ IsConnected Ω ∧ p ∈ Ω ∧
      Harmonic.harmonicMeasure Ω p ≠ 0 ∧
      t = Harmonic.upperHausdorffDimension (Harmonic.harmonicMeasure Ω p) }).toReal

noncomputable def allDimensionalDeficit (n : ℕ) : ℝ :=
  (3 * (n : ℝ) + 1 - Real.sqrt (((n : ℝ) - 1) * (5 * n - 1))) /
    (2 * ((n : ℝ) + 3))

noncomputable def combined (n : ℕ) : ℝ :=
  max (allDimensionalDeficit n) (if n = 3 then 41 / 81 else 0)

def expected11 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    allDimensionalDeficit n ≤ (n : ℝ) - extremalDimension n ∧
    (3 - Real.sqrt 5) / 2 < allDimensionalDeficit n

def expected12 : Prop :=
  41 / 81 ≤ (3 : ℝ) - extremalDimension 3 ∧ extremalDimension 3 ≤ 202 / 81

def expected13 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (∀ (Ω : Set (Ambient n)) (p : Ambient n),
      IsOpen Ω → IsConnected Ω → p ∈ Ω → Harmonic.harmonicMeasure Ω p ≠ 0 →
      ∃ A : Set (Ambient n), MeasurableSet A ∧ Harmonic.harmonicMeasure Ω p Aᶜ = 0 ∧
        dimH A ≤ ENNReal.ofReal ((n : ℝ) - combined n)) ∧
    (n : ℝ) - combined n < (n : ℝ) - 1 / ((n : ℝ) - 1) ∧
    1 / ((n : ℝ) - 1) < (n : ℝ) - extremalDimension n ∧
    extremalDimension n < (n : ℝ) - 1 / ((n : ℝ) - 1)

theorem extremalDimension_eq (n : ℕ) : extremalDimension n = d n := by
  unfold extremalDimension d dimensionSup
  congr 1
  apply le_antisymm
  · apply sSup_le
    rintro t ⟨Ω, p, hopen, hconn, hp, hnonzero, rfl⟩
    exact le_iSup exitDimension ⟨Ω, p, hopen, hconn, hp, hnonzero⟩
  · apply iSup_le
    intro D
    exact le_sSup ⟨D.domain, D.pole, D.isOpen, D.isConnected, D.pole_mem, D.exit_ne_zero, rfl⟩

theorem theorem11_statement : Theorem11 ↔ expected11 := by
  simp only [Theorem11, expected11, extremalDimension_eq]
  rfl

theorem theorem12_statement : Theorem12 ↔ expected12 := by
  simp only [Theorem12, expected12, extremalDimension_eq]
  rfl

theorem corollary13_statement : Corollary13 ↔ expected13 := by
  simp only [Corollary13, expected13, extremalDimension_eq]
  constructor
  · intro h n hn
    obtain ⟨hC, hstrict, hb, hd⟩ := h n hn
    refine ⟨?_, hstrict, hb, hd⟩
    intro Ω p hopen hconn hp hnonzero
    exact hC ⟨Ω, p, hopen, hconn, hp, hnonzero⟩
  · intro h n hn
    obtain ⟨hC, hstrict, hb, hd⟩ := h n hn
    refine ⟨?_, hstrict, hb, hd⟩
    intro D
    exact hC D.domain D.pole D.isOpen D.isConnected D.pole_mem D.exit_ne_zero

end Codimension.Paper
