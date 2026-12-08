module

public import Codimension.RegularFrostmanCenter
public import Codimension.DomainHarmonicMean
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Filter Harmonic InnerProductSpace
open scoped ENNReal Topology

namespace Codimension

/-- Gaussian regularization converges to the actual Green representative
at any separated center with a centered Frostman bound. -/
theorem tendsto_gaussianSmooth_greenNewton_frostman {n : ℕ}
    (hn : 3 ≤ n) {D : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {p z : Ambient n} (hzp : z ≠ p)
    {s K r₀ : ℝ} (hs : (n : ℝ) - 2 < s) (hK : 0 ≤ K) (hr₀ : 0 < r₀)
    (hcenter : ∀ r : ℝ, 0 < r → r ≤ r₀ →
      harmonicMeasure D p (Metric.ball z r) ≤ ENNReal.ofReal (K * r ^ s)) :
    Tendsto (fun t : ℝ => ∫ x : Ambient n, gaussianHeatKernel n t (x-z) * greenNewton D p x)
      (𝓝[>] 0) (𝓝 (greenNewton D p z)) := by
  let μ := harmonicMeasure D p
  letI : IsProbabilityMeasure μ := harmonicMeasure_isProbabilityMeasure (by omega) p hD hDb
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hμ₀ : μ {z} = 0 := measure_singleton_eq_zero_of_centered_frostman μ z
    (by linarith) hr₀ hcenter
  have hμK : Integrable (fun y => newtonKernel n (z-y)) μ := by
    have h := integrable_centered_radial_power_of_frostman μ z
      (by linarith : 0 < (n : ℝ)-2) hs hK hr₀ hcenter
    simpa only [newtonKernel, norm_sub_rev z _, neg_sub] using
      h.div_const (((n : ℝ)-2)*unitSphereArea n)
  let σ := Measure.dirac p
  have hσ₀ : σ {z} = 0 := by simp [σ, hzp.symm]
  have hσK : Integrable (fun y => newtonKernel n (z-y)) σ :=
    integrable_dirac (by simp)
  have hdirac (x : Ambient n) : newtonPotential σ x = newtonKernel n (x-p) := by
    exact integral_dirac (fun y => newtonKernel n (x-y)) p
  have hlim := (tendsto_gaussianSmooth_newtonPotential hn σ z hσ₀ hσK).sub
    (tendsto_gaussianSmooth_newtonPotential hn μ z hμ₀ hμK)
  have hp₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have htarget : Tendsto (fun t : ℝ =>
      ∫ x : Ambient n, gaussianHeatKernel n t (x-z) * greenNewton D p x)
      (𝓝[>] 0) (𝓝 (greenNewton D p z)) := by
    rw [greenNewton, ← hdirac z]
    refine hlim.congr' (hp₀.mono fun t ht => ?_)
    have hiσ := (gaussianSmooth_newtonPotential_eq_heatTail hn σ z hσ₀ hσK ht).1
    have hiμ := (gaussianSmooth_newtonPotential_eq_heatTail hn μ z hμ₀ hμK ht).1
    change (∫ x, gaussianHeatKernel n t (x-z) * newtonPotential σ x) -
      (∫ x, gaussianHeatKernel n t (x-z) * newtonPotential μ x) = _
    rw [← integral_sub hiσ hiμ]
    congr 1
    funext x
    rw [greenNewton, hdirac x, mul_sub]
  exact htarget

theorem greenNewton_nonneg_of_centered_frostman {n : ℕ}
    (hn : 3 ≤ n) {D : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {p z : Ambient n} (hzp : z ≠ p)
    {s K r₀ : ℝ} (hs : (n : ℝ) - 2 < s) (hK : 0 ≤ K) (hr₀ : 0 < r₀)
    (hcenter : ∀ r : ℝ, 0 < r → r ≤ r₀ →
      harmonicMeasure D p (Metric.ball z r) ≤ ENNReal.ofReal (K * r ^ s)) :
    0 ≤ greenNewton D p z := by
  apply ge_of_tendsto (tendsto_gaussianSmooth_greenNewton_frostman hn hD hDb hzp hs hK hr₀ hcenter)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  exact integral_nonneg_of_ae ((greenNewton_nonneg_ae hn p hD hDb).mono
    (fun x hx => mul_nonneg (gaussianHeatKernel_pos ht (x-z)).le hx))

/-- Zero trace on a finite exterior source whose Newton potential is bounded
and continuous. Only an almost-everywhere centered bound on the exit
measure is required; no classification of irregular points intervenes. -/
theorem ae_greenNewton_eq_zero_of_exterior_source {n : ℕ}
    (hn : 3 ≤ n) {D E : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDc : Dᶜ.Nonempty) (hE : IsCompact E) (hED : E ⊆ Dᶜ)
    {p : Ambient n} (hp : p ∈ D) (ν : Measure (Ambient n)) [IsFiniteMeasure ν]
    (hν : ν Eᶜ = 0) (hνI : ∀ x, Integrable (fun y => newtonKernel n (x-y)) ν)
    (hc : Continuous (newtonPotential ν)) (M : ℝ) (hb : ∀ x, ‖newtonPotential ν x‖ ≤ M)
    {s : ℝ} (hs : (n : ℝ)-2 < s)
    (hcenter : ∀ᵐ z ∂ν, ∃ K r₀ : ℝ, 0 ≤ K ∧ 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      harmonicMeasure D p (Metric.ball z r) ≤ ENNReal.ofReal (K * r ^ s)) :
    greenNewton D p =ᵐ[ν] 0 := by
  let μ := harmonicMeasure D p
  letI : IsProbabilityMeasure μ := harmonicMeasure_isProbabilityMeasure (by omega) p hD hDb
  have hns : 0 < n := by omega
  have hharm : HarmonicOnNhd (newtonPotential ν) D :=
    (harmonicOnNhd_newtonPotential_off_compact ν hE hν).mono (fun _ hx hz => hED hz hx)
  have hsmooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (newtonPotential ν) D :=
    (contDiffOn_infty_newtonPotential_off_compact ν hE hν).mono (fun _ hx hz => hED hz hx)
  have hmean := integral_harmonicMeasure_eq_of_bounded_harmonic hns hD hDb hDc hp hc
    hsmooth hharm M hb
  let F := fun q : Ambient n × Ambient n => newtonKernel n (q.1-q.2)
  have hm : Measurable F := (measurable_newtonKernel n).comp (measurable_fst.sub measurable_snd)
  have hi : Integrable F (μ.prod ν) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall hνI, ?_⟩
    have he : (fun x => ∫ y, ‖F (x,y)‖ ∂ν) = newtonPotential ν := by
      funext x
      unfold newtonPotential
      apply integral_congr_ae
      exact Eventually.of_forall fun y => abs_of_nonneg (newtonKernel_nonneg hn (x-y))
    rw [he]
    exact (integrable_const M).mono' hc.measurable.aestronglyMeasurable
      (Eventually.of_forall hb)
  have hswap (x y : Ambient n) :
      newtonKernel n (x-y) = newtonKernel n (y-x) := by
    unfold newtonKernel
    rw [norm_sub_rev x y]
  have hνpotential : Integrable (newtonPotential μ) ν := by
    refine hi.integral_prod_right.congr ?_
    exact Eventually.of_forall fun y => integral_congr_ae (Eventually.of_forall fun x => hswap x y)
  have hbalance : (∫ y, newtonPotential μ y ∂ν) = newtonPotential ν p := by
    calc
      _ = ∫ z, F z ∂μ.prod ν := by
        rw [integral_prod_symm _ hi]
        apply integral_congr_ae
        exact Eventually.of_forall fun y => integral_congr_ae (Eventually.of_forall fun x => hswap y x)
      _ = ∫ x, newtonPotential ν x ∂μ := integral_prod _ hi
      _ = _ := hmean
  have hfree : Integrable (fun y => newtonKernel n (y-p)) ν :=
    (hνI p).congr (Eventually.of_forall fun y => hswap p y)
  have hGi : Integrable (greenNewton D p) ν := hfree.sub hνpotential
  have hG0 : (∫ y, greenNewton D p y ∂ν) = 0 := by
    unfold greenNewton
    rw [integral_sub hfree hνpotential, hbalance]
    unfold newtonPotential
    have hsym : (∫ y, newtonKernel n (y-p) ∂ν) = ∫ y, newtonKernel n (p-y) ∂ν := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => hswap y p
    rw [hsym, sub_self]
  have hnneg : ∀ᵐ z ∂ν, 0 ≤ greenNewton D p z := by
    filter_upwards [ae_iff.mpr hν, hcenter] with z hz hzc
    obtain ⟨K,r₀,hK,hr₀,hc⟩ := hzc
    exact greenNewton_nonneg_of_centered_frostman hn hD hDb
      (fun heq => hED hz (heq.symm ▸ hp)) hs hK hr₀ hc
  exact (integral_eq_zero_iff_of_nonneg_ae hnneg hGi).mp hG0

end Codimension
