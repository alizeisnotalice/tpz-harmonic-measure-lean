module

public import Codimension.CenteredNewtonSmoothing
public import Codimension.RegularGreenSmoothing
public import Codimension.CompactGreenDecay
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Filter Harmonic
open scoped ENNReal Topology

namespace Codimension

/-- The Newtonian representative vanishes at a regular Frostman center.
The symmetry hypothesis is explicitly inherited from the boundary limit. -/
theorem greenNewton_eq_zero_of_regular_frostman_of_symm {n : ℕ}
    (hn : 3 ≤ n) {D : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {p z : Ambient n} (hp : p ∈ D) (hz : z ∈ frontier D) (hreg : RegularExitAt D z)
    (hsymm : ∀ x ∈ D, x ≠ p → greenNewton D p x = greenNewton D x p)
    {s K r₀ : ℝ} (hs : (n : ℝ) - 2 < s) (hK : 0 ≤ K) (hr₀ : 0 < r₀)
    (hcenter : ∀ r : ℝ, 0 < r → r ≤ r₀ →
      harmonicMeasure D p (Metric.ball z r) ≤ ENNReal.ofReal (K * r ^ s)) :
    greenNewton D p z = 0 := by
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
  have hzp : z ≠ p := by
    intro he
    subst z
    exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hD) hz) hp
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
  exact tendsto_nhds_unique htarget
    (tendsto_gaussianSmooth_greenNewton_zero_of_regular_of_symm hn hD hDb hp hz hreg hsymm)

/-- Uniform power decay near a compact set of regular Frostman centers. -/
theorem exists_greenNewton_decay_infDist_of_regular_frostman_of_symm {n : ℕ}
    (hn : 3 ≤ n) {D E : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hE : IsCompact E) (hEn : E.Nonempty) {p : Ambient n} (hp : p ∈ D)
    (hfront : E ⊆ frontier D) (hregular : ∀ z ∈ E, RegularExitAt D z)
    (hsymm : ∀ x ∈ D, x ≠ p → greenNewton D p x = greenNewton D x p)
    {s K r₀ r : ℝ}
    (hs₀ : (n : ℝ)-1 < s) (hs₁ : s < n) (hK : 0 ≤ K) (hr₀ : 0 < r₀)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hrF : r ≤ r₀/4)
    (hsep : ∀ z ∈ E, 2*r ≤ ‖z-p‖)
    (hcenter : ∀ z ∈ E, ∀ t : ℝ, 0 < t → t ≤ r₀ →
      harmonicMeasure D p (Metric.ball z t) ≤ ENNReal.ofReal (K * t ^ s)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ᵐ x : Ambient n ∂volume, Metric.infDist x E < r →
        greenNewton D p x ≤ C * (Metric.infDist x E)^(s+2-(n : ℝ))) ∧
      ∀ x ∈ D, Metric.infDist x E < r →
        greenNewton D p x ≤ C * (Metric.infDist x E)^(s+2-(n : ℝ)) := by
  refine exists_greenNewton_decay_infDist_of_compact_center_zero hn hD hDb hE hEn hp
    hs₀ hs₁ hK hr₀ hr hr₁ hrF hsep hcenter fun z hz => ?_
  exact greenNewton_eq_zero_of_regular_frostman_of_symm hn hD hDb hp (hfront hz)
    (hregular z hz) hsymm (by linarith) hK hr₀ (hcenter z hz)

end Codimension
