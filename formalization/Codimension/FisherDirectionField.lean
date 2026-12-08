module
public import Codimension.FisherMatrixField
public import Codimension.FisherIntegratedPairing
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace

namespace Codimension

theorem continuous_fisherRankOne {n : ℕ} : Continuous (@fisherRankOne n) := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi (fun ij =>
    ((PiLp.continuous_apply _ _ ij.1).comp (fisherBasis n).repr.continuous).mul
      ((PiLp.continuous_apply _ _ ij.2).comp (fisherBasis n).repr.continuous))

noncomputable def fisherDirectionField {n : ℕ} (E : Set (Ambient n))
    (e : Ambient n → Ambient n) (p : ℝ × Ambient n) : FisherMatrix n :=
  E.indicator (fun x => fisherRankOne (e x)) p.2

theorem measurable_fisherDirectionField {n : ℕ} {E : Set (Ambient n)} (hE : MeasurableSet E)
    {e : Ambient n → Ambient n} (he : Measurable (fun x : E => e x)) :
    Measurable (fisherDirectionField E e) := by
  obtain ⟨u,hu,hue⟩ := (MeasurableEmbedding.subtype_coe hE).exists_measurable_extend he
    (fun _ => ⟨0⟩)
  have hh := ((continuous_fisherRankOne.measurable.comp hu).indicator hE).comp (measurable_snd : Measurable (Prod.snd : ℝ × Ambient n → Ambient n))
  convert hh using 1
  funext p
  by_cases hp : p.2 ∈ E
  · have h := congrFun hue (⟨p.2,hp⟩ : E)
    simpa [fisherDirectionField,indicator_of_mem hp,Function.comp_apply] using congrArg fisherRankOne h.symm
  · simp [fisherDirectionField,indicator_of_notMem hp]

theorem fisherDirectionField_moments {n : ℕ} {Q : Measure (ℝ × Ambient n)}
    [IsProbabilityMeasure Q] {E : Set (Ambient n)} (hE : MeasurableSet E)
    {e : Ambient n → Ambient n} (he : Measurable (fun x : E => e x))
    (hunit : ∀ x ∈ E, ‖e x‖ = 1) :
    let P := fisherDirectionField E e
    let c := ∫ p : ℝ × Ambient n, (E.indicator (fun _ => (1:ℝ))) p.2 ∂Q
    MemLp P 2 Q ∧ 0 ≤ c ∧ c ≤ 1 ∧
      (∫ p, ‖P p‖^2 ∂Q) = c ∧
      (∫ p, ⟪P p,fisherIdentity n⟫_ℝ ∂Q) = c := by
  dsimp only
  let P := fisherDirectionField E e
  let G (p : ℝ × Ambient n) := E.indicator (fun _ => (1:ℝ)) p.2
  have h₀ (p : ℝ × Ambient n) : 0 ≤ G p := indicator_nonneg (fun _ _ => zero_le_one) _
  have h₁ (p : ℝ × Ambient n) : G p ≤ 1 := by
    by_cases hp : p.2 ∈ E <;> simp [G,hp]
  have heq₁ (p : ℝ × Ambient n) : ‖P p‖^2 = G p := by
    by_cases hp : p.2 ∈ E
    · simp [P,G,fisherDirectionField,indicator_of_mem hp,norm_fisherRankOne_sq,hunit _ hp]
    · simp [P,G,fisherDirectionField,indicator_of_notMem hp]
  have heq₂ (p : ℝ × Ambient n) : ⟪P p,fisherIdentity n⟫_ℝ = G p := by
    rw [real_inner_comm]
    by_cases hp : p.2 ∈ E
    · simp [P,G,fisherDirectionField,indicator_of_mem hp,inner_fisherIdentity_fisherRankOne,hunit _ hp]
    · simp [P,G,fisherDirectionField,indicator_of_notMem hp]
  have hm : Measurable G := (measurable_const.indicator hE).comp (measurable_snd : Measurable (Prod.snd : ℝ × Ambient n → Ambient n))
  have hI : Integrable G Q :=
    (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun p => by simpa [Real.norm_of_nonneg (h₀ p)] using h₁ p)
  have hP : MemLp P 2 Q := by
    rw [memLp_two_iff_integrable_sq_norm (measurable_fisherDirectionField hE he).aestronglyMeasurable]
    exact hI.congr (ae_of_all _ fun p => (heq₁ p).symm)
  refine ⟨hP,integral_nonneg h₀,?_,?_,?_⟩
  · simpa using integral_mono hI (integrable_const (1:ℝ)) h₁
  · exact integral_congr_ae (ae_of_all _ heq₁)
  · exact integral_congr_ae (ae_of_all _ heq₂)

end Codimension
