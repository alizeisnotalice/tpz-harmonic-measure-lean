module

public import Codimension.FreePotential
public import Codimension.OccupationSplit
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Tactic

@[expose] public section

/-! Newtonian representation of the Brownian occupation density. -/

open MeasureTheory ProbabilityTheory Set Harmonic
open scoped ENNReal NNReal

namespace Codimension

theorem measurable_newtonKernel (n : ℕ) : Measurable (newtonKernel n) := by
  unfold newtonKernel
  fun_prop

theorem newtonKernel_nonneg {n : ℕ} (hn : 3 ≤ n) (x : Ambient n) :
    0 ≤ newtonKernel n x := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hGamma := Real.Gamma_pos_of_pos (show 0 < (n : ℝ) / 2 by linarith)
  unfold newtonKernel unitSphereArea
  exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (mul_nonneg (by linarith) (by positivity))

private theorem measurable_uncurry_two_newton {n : ℕ} :
    Measurable (Function.uncurry fun (y x : Ambient n) =>
      ENNReal.ofReal (2 * newtonKernel n (x - y))) := by
  exact ((measurable_newtonKernel n).comp (measurable_snd.sub measurable_fst)
    |>.const_mul 2).ennreal_ofReal

/-- Free occupation integrated over a finite starting measure is the
spatial integral of the averaged Newtonian density. -/
theorem averaged_free_occupation_kernel_set {n : ℕ} (hn : 3 ≤ n)
    (σ : Measure (Ambient n)) [IsFiniteMeasure σ] {A : Set (Ambient n)}
    (hA : MeasurableSet A) :
    (∫⁻ s : ℝ in Ioi 0, ∫⁻ y,
      (euclideanWiener n y).map (fun path => path s.toNNReal) A ∂σ) =
      ∫⁻ x in A, ∫⁻ y, ENNReal.ofReal (2 * newtonKernel n (x - y)) ∂σ := by
  let K (s : ℝ) (y : Ambient n) :=
    ∫⁻ x in A, ENNReal.ofReal (gaussianHeatKernel n s (x - y))
  have hK : Measurable (Function.uncurry K) := by
    have h : Measurable (fun z : (ℝ × Ambient n) × Ambient n =>
        ENNReal.ofReal (gaussianHeatKernel n z.1.1 (z.2 - z.1.2))) := by
      unfold gaussianHeatKernel
      fun_prop
    exact h.lintegral_prod_right' (ν := volume.restrict A)
  have hpos (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) (y : Ambient n) :
      (euclideanWiener n y).map (fun path => path s.toNNReal) A = K s y :=
    euclideanWiener_eval_set_eq_gaussianHeatKernel y hs A hA
  calc
    _ = ∫⁻ s : ℝ in Ioi 0, ∫⁻ y, K s y ∂σ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact lintegral_congr (hpos s hs)
    _ = ∫⁻ y, (∫⁻ s : ℝ in Ioi 0, K s y) ∂σ :=
      lintegral_lintegral_swap hK.aemeasurable
    _ = ∫⁻ y, (∫⁻ x in A, ENNReal.ofReal (2 * newtonKernel n (x - y))) ∂σ := by
      apply lintegral_congr
      intro y
      rw [← free_occupation_kernel_set hn y A hA]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (hpos s hs y).symm
    _ = _ := lintegral_lintegral_swap measurable_uncurry_two_newton.aemeasurable

/-- The killed occupation density plus the Newtonian potential of the exit
measure equals the free potential. Both densities use twice the Newton
normalization, as required by the Brownian generator. -/
theorem rnDeriv_add_exit_newton_ae {n : ℕ} (hn : 3 ≤ n) (pole : Ambient n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D) :
    ∀ᵐ x ∂(volume : Measure (Ambient n)),
      (killedOccupation D pole).rnDeriv volume x +
        (∫⁻ y, ENNReal.ofReal (2 * newtonKernel n (x - y)) ∂harmonicMeasure D pole) =
      ENNReal.ofReal (2 * newtonKernel n (x - pole)) := by
  let ν : Measure (Ambient n) := volume
  let σ := harmonicMeasure D pole
  let G := (killedOccupation D pole).rnDeriv ν
  let U (x : Ambient n) := ∫⁻ y, ENNReal.ofReal (2 * newtonKernel n (x - y)) ∂σ
  let F (x : Ambient n) := ENNReal.ofReal (2 * newtonKernel n (x - pole))
  have hn0 : 0 < n := by omega
  let := killedOccupation_isFiniteMeasure hn0 pole hD hb
  let : IsProbabilityMeasure σ := harmonicMeasure_isProbabilityMeasure hn0 pole hD hb
  have hG : Measurable G := Measure.measurable_rnDeriv _ _
  have hU : Measurable U := measurable_uncurry_two_newton.lintegral_prod_left (μ := σ)
  have hF : Measurable F :=
    (((measurable_newtonKernel n).comp (measurable_id.sub measurable_const)).const_mul 2).ennreal_ofReal
  change ∀ᵐ x ∂ν, (G + U) x = F x
  apply (withDensity_eq_iff_of_sigmaFinite (hG.add hU).aemeasurable hF.aemeasurable).mp
  rw [withDensity_add_right G hU, Measure.withDensity_rnDeriv_eq _ _
    (killedOccupation_absolutelyContinuous pole hD)]
  ext A hA
  rw [add_apply, withDensity_apply _ hA, withDensity_apply _ hA]
  change killedOccupation D pole A + (∫⁻ x in A, U x ∂ν) = ∫⁻ x in A, F x ∂ν
  rw [← averaged_free_occupation_kernel_set hn σ hA, ← free_occupation_kernel_set hn pole A hA]
  exact killedOccupation_add_exit_free_occupation hn0 pole hD hb hA

/-- The Green density defined by killed occupation agrees Lebesgue almost
everywhere with the Newtonian pole term minus the potential of harmonic
measure. -/
theorem occupationGreenDensity_eq_newton_ae {n : ℕ} (hn : 3 ≤ n) (pole : Ambient n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D) :
    ∀ᵐ x ∂(volume : Measure (Ambient n)),
      occupationGreenDensity D pole x = newtonKernel n (x - pole) -
        newtonPotential (harmonicMeasure D pole) x := by
  filter_upwards [rnDeriv_add_exit_newton_ae hn pole hD hb] with x hx
  let G := (killedOccupation D pole).rnDeriv volume x
  let σ := harmonicMeasure D pole
  let U (y : Ambient n) := ENNReal.ofReal (2 * newtonKernel n (x - y))
  change G + (∫⁻ y, U y ∂σ) = _ at hx
  have hfinite : G + (∫⁻ y, U y ∂σ) < ∞ := hx ▸ ENNReal.ofReal_lt_top
  have hG : G ≠ ∞ := (lt_of_le_of_lt le_self_add hfinite).ne
  have hU : (∫⁻ y, U y ∂σ) < ∞ := lt_of_le_of_lt le_add_self hfinite
  have hK : Measurable U :=
    (((measurable_newtonKernel n).comp (measurable_const.sub measurable_id)).const_mul 2).ennreal_ofReal
  have hreal (y : Ambient n) : (U y).toReal = 2 * newtonKernel n (x - y) :=
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (newtonKernel_nonneg hn _))
  have hpot : (∫⁻ y, U y ∂σ).toReal = 2 * newtonPotential σ x := by
    rw [← integral_toReal hK.aemeasurable (ae_lt_top hK hU.ne)]
    simp_rw [hreal]
    rw [newtonPotential, integral_const_mul]
  have hh := congrArg ENNReal.toReal hx
  rw [ENNReal.toReal_add hG hU.ne, hpot, ENNReal.toReal_ofReal
    (mul_nonneg (by norm_num) (newtonKernel_nonneg hn _))] at hh
  change G.toReal / 2 = _
  linarith

end Codimension
