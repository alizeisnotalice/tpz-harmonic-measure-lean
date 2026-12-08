module

public import Codimension.Carrier
public import Codimension.Threshold
public import Harmonic.EuclideanWiener
import Mathlib.Tactic

@[expose] public section

/-! Lean statements of Theorems 1.1 and 1.2 and Corollary 1.3.
The two analytic bounds are still explicit premises of the assembly lemmas. -/

open MeasureTheory Set
open scoped ENNReal

namespace Codimension

abbrev Ambient := Harmonic.Ambient

noncomputable abbrev harmonicMeasure := @Harmonic.harmonicMeasure

theorem harmonicMeasure_apply_eq_finite_exit {n : ℕ} {Ω : Set (Ambient n)}
    (hΩ : IsOpen Ω) (p : Ambient n) {A : Set (Ambient n)} (hA : MeasurableSet A) :
    harmonicMeasure Ω p A = Harmonic.euclideanWiener n p
      {γ | Harmonic.exitPoint Ω γ ∈ A ∧ Harmonic.exitTime Ω γ ≠ ⊤} := by
  change Harmonic.harmonicMeasure Ω p A = _
  rw [Harmonic.harmonicMeasure_eq_firstExitLaw, Harmonic.firstExitLaw,
    Measure.map_apply (Harmonic.measurable_exitPoint hΩ) hA,
    Measure.restrict_apply (Harmonic.measurable_exitPoint hΩ hA)]
  rfl

/-- An admissible open connected domain, with an interior pole and a nonzero
finite-exit harmonic measure. -/
structure DomainPole (n : ℕ) where
  domain : Set (Ambient n)
  pole : Ambient n
  isOpen : IsOpen domain
  isConnected : IsConnected domain
  pole_mem : pole ∈ domain
  exit_ne_zero : harmonicMeasure domain pole ≠ 0

noncomputable def exitDimension (D : DomainPole n) : ℝ≥0∞ :=
  Harmonic.upperHausdorffDimension (harmonicMeasure D.domain D.pole)

/-- The supremum is taken in the extended nonnegative reals and is finite. -/
noncomputable def dimensionSup (n : ℕ) : ℝ≥0∞ := ⨆ D : DomainPole n, exitDimension D

noncomputable def d (n : ℕ) : ℝ := (dimensionSup n).toReal

noncomputable def b (n : ℕ) : ℝ := (n : ℝ) - d n

noncomputable def combinedDeficit (n : ℕ) : ℝ :=
  max (delta n) (if n = 3 then threeDeficit else 0)

/-- The paper's Theorem 1.1, including the strict uniform lower benchmark. -/
def Theorem11 : Prop := ∀ n : ℕ, 3 ≤ n → delta n ≤ b n ∧ goldenDeficit < delta n

/-- The paper's Theorem 1.2. The two inequalities are equivalent. -/
def Theorem12 : Prop := threeDeficit ≤ b 3 ∧ d 3 ≤ 202 / 81

/-- The paper's Corollary 1.3, including existence of the Borel carrier. -/
def Corollary13 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (∀ D : DomainPole n, ∃ A : Set (Ambient n), MeasurableSet A ∧
      harmonicMeasure D.domain D.pole Aᶜ = 0 ∧
      dimH A ≤ ENNReal.ofReal ((n : ℝ) - combinedDeficit n)) ∧
    (n : ℝ) - combinedDeficit n < (n : ℝ) - 1 / ((n : ℝ) - 1) ∧
    1 / ((n : ℝ) - 1) < b n ∧
    d n < (n : ℝ) - 1 / ((n : ℝ) - 1)

theorem exitDimension_le_ambient (D : DomainPole n) : exitDimension D ≤ n := by
  have h := Harmonic.upperHausdorffDimension_le_dimH
    (μ := harmonicMeasure D.domain D.pole) (s := univ) MeasurableSet.univ (by simp)
  simpa [exitDimension, Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin] using h

theorem dimensionSup_le_ambient (n : ℕ) : dimensionSup n ≤ n :=
  iSup_le exitDimension_le_ambient

theorem dimensionSup_ne_top (n : ℕ) : dimensionSup n ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (dimensionSup_le_ambient n)

theorem d_nonneg (n : ℕ) : 0 ≤ d n := ENNReal.toReal_nonneg

theorem d_le_of_exitDimension_le {n : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (hbound : ∀ D : DomainPole n, exitDimension D ≤ ENNReal.ofReal q) : d n ≤ q := by
  simpa [d, ENNReal.toReal_ofReal hq] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (show dimensionSup n ≤ ENNReal.ofReal q from
      iSup_le hbound)

theorem exitDimension_le_of_d_le {n : ℕ} {q : ℝ} (h : d n ≤ q) (D : DomainPole n) :
    exitDimension D ≤ ENNReal.ofReal q := by
  have hsup : dimensionSup n ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_toReal (dimensionSup_ne_top n)]
    exact ENNReal.ofReal_le_ofReal h
  exact (le_iSup exitDimension D).trans hsup

theorem theorem11_of_allDimensional_bound (h : ∀ n : ℕ, 3 ≤ n → delta n ≤ b n) :
    Theorem11 :=
  fun n hn => ⟨h n hn, goldenDeficit_lt_delta hn⟩

theorem theorem12_of_threeDimensional_bound (h : threeDeficit ≤ b 3) : Theorem12 := by
  refine ⟨h, ?_⟩
  norm_num [b, threeDeficit] at h
  linarith

theorem recip_lt_combinedDeficit {n : ℕ} (hn : 3 ≤ n) :
    1 / ((n : ℝ) - 1) < combinedDeficit n := by
  by_cases h : n = 3
  · subst n
    simp only [combinedDeficit, ite_true, Nat.cast_ofNat]
    exact (by norm_num [threeDeficit] : (1 : ℝ) / (3 - 1) < threeDeficit).trans_le
      (le_max_right _ _)
  · exact (inv_sub_one_lt_delta (show 4 ≤ n by omega)).trans_le (le_max_left _ _)

theorem corollary13_of_theorems (h11 : Theorem11) (h12 : Theorem12) : Corollary13 := by
  intro n hn
  have hcombined : combinedDeficit n ≤ b n := by
    by_cases h : n = 3
    · subst n
      simpa only [combinedDeficit, ite_true] using max_le (h11 3 hn).1 h12.1
    · have hdelta := (h11 n hn).1
      have hzero : 0 ≤ b n := (delta_pos hn).le.trans hdelta
      simpa [combinedDeficit, h] using max_le hdelta hzero
  have hstrict := recip_lt_combinedDeficit hn
  have hd : d n ≤ (n : ℝ) - combinedDeficit n := by
    unfold b at hcombined
    linarith
  refine ⟨?_, by linarith, hstrict.trans_le hcombined, by linarith⟩
  intro D
  obtain ⟨A, hA, hfull, hdim⟩ :=
    exists_full_carrier_dimH_eq (harmonicMeasure D.domain D.pole)
  exact ⟨A, hA, hfull, hdim.le.trans (exitDimension_le_of_d_le hd D)⟩

end Codimension
