module
public import Codimension.TorusEntropyMass
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set

namespace Codimension

/-- On a probability space regularization of a unit-mass density by a
constant keeps its mass and preserves its pointwise upper bound when ≥1. -/
theorem regularized_probability_density_bounds {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (ρ : X → ℝ) (hI : Integrable ρ ν)
    (hρ : ∀ x, 0 ≤ ρ x) (h₁ : (∫ x, ρ x ∂ν) = 1)
    {V ε : ℝ} (hV : 1 ≤ V) (hε : 0 < ε) (hε' : ε < 1)
    (hupper : ∀ x, ρ x ≤ V) :
    let f := fun x => (1-ε)*ρ x+ε
    Integrable f ν ∧ (∫ x, f x ∂ν) = 1 ∧ ∀ x, ε ≤ f x ∧ f x ≤ V := by
  dsimp only
  have hI' := (hI.const_mul (1-ε)).add (integrable_const ε)
  refine ⟨hI',?_,?_⟩
  · rw [integral_add (hI.const_mul (1-ε)) (integrable_const ε),
      integral_const_mul,h₁,integral_const]
    simp [Measure.real]
  · intro x
    constructor
    · linarith [mul_nonneg (sub_nonneg.mpr hε'.le) (hρ x)]
    · have h := mul_le_mul_of_nonneg_left (hupper x) (sub_nonneg.mpr hε'.le)
      nlinarith only [h,mul_nonneg hε.le (sub_nonneg.mpr hV)]

theorem integral_entropy_le_log_of_upper_mass_one {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (f : X → ℝ) (hI : Integrable f ν)
    (hEnt : Integrable (fun x => f x*Real.log (f x)) ν) (h₁ : (∫ x, f x ∂ν) = 1)
    {b : ℝ} (hf : ∀ x, 0 < f x ∧ f x ≤ b) :
    (∫ x, f x*Real.log (f x) ∂ν) ≤ Real.log b := by
  have h := integral_mono hEnt (hI.mul_const (Real.log b)) fun x =>
    mul_le_mul_of_nonneg_left (Real.log_le_log (hf x).1 (hf x).2) (hf x).1.le
  rw [integral_mul_const,h₁,one_mul] at h
  exact h

theorem integral_entropy_le_frostman_scale {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (f : X → ℝ) (hI : Integrable f ν)
    (hEnt : Integrable (fun x => f x*Real.log (f x)) ν) (h₁ : (∫ x, f x ∂ν) = 1)
    {D r δ : ℝ} (hD : 0 < D) (hr : 0 < r) (hf : ∀ x, 0 < f x ∧ f x ≤ D*r^(-δ)) :
    (∫ x, f x*Real.log (f x) ∂ν) ≤ δ*Real.log (1/r)+Real.log D := by
  have hh := integral_entropy_le_log_of_upper_mass_one ν f hI hEnt h₁ hf
  rw [Real.log_mul hD.ne' (Real.rpow_pos_of_pos hr _).ne',
    Real.log_rpow hr] at hh
  rw [one_div,Real.log_inv]
  linarith only [hh]

end Codimension
