module

public import Codimension.CoreGeneratorLimit
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Harmonic Filter
open scoped ENNReal Topology Laplacian

namespace Codimension

/-- Bound the actual occupation integral of a localized generator using an
exit trace prescribed only on the event of exiting into a retained set.
The test may fail to have a boundary limit on the complementary event. -/
theorem killedGenerator_le_of_innerCore_exit_trace {n : ℕ} (hn : 0 < n)
    {D F : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDc : Dᶜ.Nonempty) (hF : MeasurableSet F) {p : Ambient n} (hp : p ∈ D)
    {f g : Ambient n → ℝ} (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f D)
    (hfm : Measurable f) (hΔ : EqOn (Δ f) g D)
    (hg : Measurable g) (hgi : Integrable g (killedOccupation D p))
    {b M L : ℝ} (hM : 0 ≤ M) (hupper : ∀ x, f x ≤ M) (hbound : ∀ x, ‖f x‖ ≤ L)
    (htrace : ∀ᵐ path : Path (Ambient n) ∂euclideanWiener n p,
      exitTime D path ≠ ⊤ → exitPoint D path ∈ F →
      Tendsto (fun j : ℕ => f (exitPoint (innerCore D j) path)) atTop (𝓝 b)) :
    (1/2 : ℝ) * (∫ x, g x ∂killedOccupation D p) + f p ≤
      (harmonicMeasure D p F).toReal * b + M := by
  let W := euclideanWiener n p
  let E := {path : Path (Ambient n) | exitPoint D path ∈ F}
  let h (j : ℕ) := fun path : Path (Ambient n) => f (exitPoint (innerCore D j) path)
  have hE : MeasurableSet E := (measurable_exitPoint hD) hF
  have hmeas (j : ℕ) : Measurable (h j) :=
    hfm.comp (measurable_exitPoint (innerCore_isOpen D j))
  have hint (j : ℕ) : Integrable (h j) W :=
    (integrable_const L).mono' (hmeas j).aestronglyMeasurable
      (Eventually.of_forall fun path => hbound (exitPoint (innerCore D j) path))
  have hleft := ((tendsto_innerCore_exitTest_sub_of_integrable_laplacian hn hD hDb hDc hp
    hf hΔ hg hgi).add (tendsto_const_nhds (x := f p)))
  simp only [sub_add_cancel] at hleft
  have hlo : Tendsto (fun j : ℕ => ∫ path, h j path ∂W) atTop
      (𝓝 ((1/2 : ℝ)*(∫ x, g x ∂killedOccupation D p) + f p)) := by
    apply hleft.congr'
    exact Eventually.of_forall fun j =>
      integral_harmonicMeasure_eq_exitPoint hn (innerCore_isOpen D j)
        (innerCore_isBounded hDb j) p hfm
  have hlim : Tendsto (fun j : ℕ => ∫ path in E, h j path ∂W) atTop
      (𝓝 (∫ _ in E, b ∂W)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => L)
    · exact fun j => (hmeas j).aestronglyMeasurable
    · exact integrable_const _
    · exact fun j => Eventually.of_forall fun path => hbound (exitPoint (innerCore D j) path)
    · filter_upwards [ae_restrict_of_ae (s := E) (euclideanWiener_ae_finiteExit hn p hDb),
        ae_restrict_mem hE, ae_restrict_of_ae (s := E) htrace] with path hpfin hpE hptrace
      exact hptrace hpfin hpE
  have hm : W E = harmonicMeasure D p F := by
    change W E = firstExitLaw D W F
    rw [firstExitLaw,
      Measure.restrict_eq_self_of_ae_mem (euclideanWiener_ae_finiteExit hn p hDb),
      Measure.map_apply (measurable_exitPoint hD) hF]
    rfl
  have hhi := hlim.add (tendsto_const_nhds (x := M))
  rw [setIntegral_const,measureReal_def,hm,smul_eq_mul] at hhi
  refine le_of_tendsto_of_tendsto hlo hhi (Eventually.of_forall fun j => ?_)
  change (∫ path, h j path ∂W) ≤ (∫ path in E, h j path ∂W) + M
  rw [← integral_add_compl hE (hint j)]
  apply add_le_add_right
  calc
    (∫ path in Eᶜ, h j path ∂W) ≤ ∫ _ in Eᶜ, M ∂W :=
      integral_mono ((hint j).restrict) (integrable_const M)
        (fun path => hupper (exitPoint (innerCore D j) path))
    _ ≤ M := by
      rw [setIntegral_const,measureReal_def,smul_eq_mul]
      apply mul_le_of_le_one_left hM
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num)
        (by simpa using (measure_mono (subset_univ Eᶜ) : W Eᶜ ≤ W univ))

end Codimension
