module

public import Codimension.WienerDensity
public import Codimension.NewtonIntegrability
import Mathlib.Tactic

@[expose] public section

/-! The free positive-time occupation kernel. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Codimension

/-- A positive real-time Wiener marginal is exactly the Gaussian heat density. -/
theorem euclideanWiener_eval_set_eq_gaussianHeatKernel {n : ℕ} (pole : Ambient n)
    {t : ℝ} (ht : 0 < t) (A : Set (Ambient n)) (hA : MeasurableSet A) :
    (Harmonic.euclideanWiener n pole).map (fun path => path t.toNNReal) A =
      ∫⁻ x in A, ENNReal.ofReal (gaussianHeatKernel n t (x - pole)) := by
  have ht0 : t.toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr ht)
  rw [(Harmonic.euclideanWiener_eval_hasLaw_gaussianHeatKernel pole ht0).map_eq,
    withDensity_apply _ hA]
  rw [Real.coe_toNNReal t ht.le]

/-- The two-variable heat density is Borel measurable, including at time zero. -/
theorem measurable_uncurry_gaussianHeatKernel {n : ℕ} (pole : Ambient n) :
    Measurable (Function.uncurry fun (t : ℝ) (x : Ambient n) =>
      ENNReal.ofReal (gaussianHeatKernel n t (x - pole))) := by
  unfold gaussianHeatKernel
  fun_prop

/-- Tonelli turns the exact one-time Wiener density into the free occupation kernel. -/
theorem free_occupation_kernel_set {n : ℕ} (hn : 3 ≤ n) (pole : Ambient n)
    (A : Set (Ambient n)) (hA : MeasurableSet A) :
    (∫⁻ t : ℝ in Ioi 0,
      (Harmonic.euclideanWiener n pole).map (fun path => path t.toNNReal) A) =
      ∫⁻ x in A, ENNReal.ofReal (2 * newtonKernel n (x - pole)) := by
  calc
    _ = ∫⁻ t : ℝ in Ioi 0, ∫⁻ x in A,
        ENNReal.ofReal (gaussianHeatKernel n t (x - pole)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact euclideanWiener_eval_set_eq_gaussianHeatKernel pole ht A hA
    _ = ∫⁻ x in A, ∫⁻ t : ℝ in Ioi 0,
        ENNReal.ofReal (gaussianHeatKernel n t (x - pole)) := by
      exact lintegral_lintegral_swap (measurable_uncurry_gaussianHeatKernel pole).aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      have hpole : ∀ᵐ x : Ambient n ∂volume, x ≠ pole := by
        have hn0 : 0 < n := by omega
        let : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
        have hvol : (volume : Measure (Ambient n)) {pole} = 0 := by
          let g : (Fin n → ℝ) → Ambient n := WithLp.toLp 2
          have hg : MeasurePreserving g := PiLp.volume_preserving_toLp (Fin n)
          rw [← hg.map_eq, Measure.map_apply hg.measurable (measurableSet_singleton _)]
          have hpre : g ⁻¹' {pole} = {pole.ofLp} := by
            ext q
            simp only [Set.mem_preimage, Set.mem_singleton_iff]
            constructor
            · intro hq
              have hq' := congrArg WithLp.ofLp hq
              simpa [g] using hq'
            · intro hq
              rw [hq]
          rw [hpre]
          exact measure_singleton pole.ofLp
        rw [ae_iff]
        rw [show {x : Ambient n | ¬ x ≠ pole} = {pole} by ext x; simp]
        exact hvol
      filter_upwards [ae_restrict_of_ae hpole] with x hx
      exact lintegral_gaussianHeatKernel_time_eq_ofReal_two_newton hn (sub_ne_zero.mpr hx)

end Codimension
