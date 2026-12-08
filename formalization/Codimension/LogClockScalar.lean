module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section

/-! The deterministic limit in the logarithmic quadratic-clock argument
of Proposition 2.4. Stochastic existence and martingale sublinearity
are not asserted here. -/

namespace Codimension
open Filter
open scoped Topology

/-- At the height-hitting times, the logarithm identity and sublinear
martingale term force the clock divided by twice the logarithmic scale
to tend to one. A fixed additive normalization (including the factor of
two in the height threshold) is absorbed by `c`. -/
theorem tendsto_logClock_ratio {ι : Type*} {l : Filter ι}
    {Q M L : ι → ℝ} {c : ℝ}
    (hQ : Tendsto Q l atTop)
    (hM : Tendsto (fun i => M i / Q i) l (𝓝 0))
    (hidentity : ∀ᶠ i in l, -L i = c + M i - Q i / 2) :
    Tendsto (fun i => Q i / (2 * L i)) l (𝓝 1) := by
  have hQpos : ∀ᶠ i in l, 0 < Q i := hQ.eventually (eventually_gt_atTop 0)
  have hc0 : Tendsto (fun i => c / Q i) l (𝓝 0) := by
    have hinv : Tendsto (fun i => (Q i)⁻¹) l (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hQ
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hinv
  have hscale : Tendsto (fun i => (2 * L i) / Q i) l (𝓝 1) := by
    have hh : Tendsto (fun i => (1 : ℝ) - 2 * (c / Q i) - 2 * (M i / Q i))
        l (𝓝 1) := by
      simpa only [mul_zero, sub_zero] using
        (tendsto_const_nhds.sub (tendsto_const_nhds.mul hc0)).sub
          (tendsto_const_nhds.mul hM)
    apply hh.congr'
    filter_upwards [hQpos, hidentity] with i hi he
    field_simp [hi.ne'] <;> linarith
  simpa only [inv_div, inv_one] using hscale.inv₀ one_ne_zero

end Codimension
