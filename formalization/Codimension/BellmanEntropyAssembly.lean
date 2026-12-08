module
public import Codimension.TorusEntropySpatial
public import Codimension.TorusEntropyTimeDifferentiation
public import Codimension.BellmanCompositeChain
import Mathlib.Tactic

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology

namespace Codimension

/-- Differentiate the weighted entropy integral under uniform bounds on
both factors and their first time derivatives. -/
theorem weighted_entropy_integral_hasDerivAt {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (F P DF DP : ℝ → X → ℝ)
    {t B : ℝ} (hB : 0 ≤ B) {S : Set ℝ} (hS : S ∈ 𝓝 t)
    (hF : ∀ s ∈ S, Measurable (F s)) (hP : ∀ s ∈ S, Measurable (P s))
    (hDF : Measurable (DF t)) (hDP : Measurable (DP t))
    (hb : ∀ s ∈ S, ∀ x, ‖F s x‖ ≤ B ∧ ‖P s x‖ ≤ B ∧ ‖DF s x‖ ≤ B ∧ ‖DP s x‖ ≤ B)
    (hdf : ∀ s ∈ S, ∀ x, HasDerivAt (fun u => F u x) (DF s x) s)
    (hdp : ∀ s ∈ S, ∀ x, HasDerivAt (fun u => P u x) (DP s x) s) :
    HasDerivAt (fun s => ∫ x, F s x * P s x ∂ν)
      (∫ x, DF t x * P t x + F t x * DP t x ∂ν) t := by
  have ht := mem_of_mem_nhds hS
  have hSe : ∀ᶠ s in 𝓝 t, s ∈ S := hS
  have hmeas (s : ℝ) (hs : s ∈ S) :
      AEStronglyMeasurable (fun x => F s x * P s x) ν := ((hF s hs).mul (hP s hs)).aestronglyMeasurable
  have hI : Integrable (fun x => F t x * P t x) ν := by
    refine (integrable_const (B*B)).mono' (hmeas t ht) (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul (hb t ht x).1 (hb t ht x).2.1 (norm_nonneg _) hB
  have hm : AEStronglyMeasurable (fun x => DF t x * P t x + F t x * DP t x) ν :=
    ((hDF.mul (hP t ht)).add ((hF t ht).mul hDP)).aestronglyMeasurable
  have hd : ∀ᵐ x ∂ν, ∀ s ∈ S, ‖DF s x * P s x + F s x * DP s x‖ ≤ B*B+B*B := by
    refine ae_of_all _ fun x s hs => ?_
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hb s hs x
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul h₃ h₂ (norm_nonneg _) hB)
      (mul_le_mul h₁ h₄ (norm_nonneg _) hB)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hS
    (hSe.mono hmeas) hI hm hd (integrable_const _)
    (ae_of_all _ fun x s hs => (hdf s hs x).mul (hdp s hs x))).2

/-- Algebraic assembly for the second entropy identity after chain rule,
heat equation and periodic spatial integration by parts are supplied. -/
theorem weighted_entropy_derivative_eq_spatial_energy {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (F P DF DP LF LP Q G : X → ℝ)
    (hF : ∀ x, DF x = LF x / 2)
    (hP : ∀ x, DP x = (LP x-Q x) / 2)
    (hI : Integrable (fun x => P x*LF x+F x*LP x) ν)
    (hQ : Integrable (fun x => F x*Q x) ν) (hG : Integrable G ν)
    (hIBP : (∫ x, P x*LF x+F x*LP x ∂ν) = -2*(∫ x, G x ∂ν)) :
    -2 * (∫ x, DF x*P x+F x*DP x ∂ν) =
      ∫ x, F x*Q x+2*G x ∂ν := by
  have he (x : X) : DF x*P x+F x*DP x =
      (1/2:ℝ)*((P x*LF x+F x*LP x)-F x*Q x) := by rw [hF,hP]; ring
  simp_rw [he]
  rw [integral_const_mul,integral_sub hI hQ,hIBP,integral_add hQ (hG.const_mul 2),integral_const_mul]
  ring

end Codimension
