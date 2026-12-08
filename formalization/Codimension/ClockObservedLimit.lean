module
public import Codimension.ClockSourceLimit
public import Codimension.MollifiedComparisonAlgebra
import Mathlib.Tactic

@[expose] public section
open Set Filter
open scoped Topology

namespace Codimension

theorem clock_observed_comparison_limit
    {E M N P Q : ℝ → ℝ} {a C m δ : ℝ}
    (hclock : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0, a-ε ≤ E t)
    (hsplit : ∀ᶠ t : ℝ in 𝓝[>] 0, E t ≤ M t+N t+P t+Q t)
    (hmain : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0, M t ≤ C*m+ε)
    (hnear : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0, N t ≤ δ+ε)
    (hpole : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0, P t ≤ ε)
    (hfar : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0, Q t ≤ ε) :
    a ≤ C*m+δ := by
  apply le_of_le_add_every_pos
  intro ε hε
  have hr : 0 < ε/5 := by positivity
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, a ≤ C*m+δ+ε := by
    filter_upwards [hclock _ hr,hsplit,hmain _ hr,hnear _ hr,hpole _ hr,hfar _ hr]
      with t h1 h2 h3 h4 h5 h6
    linarith
  exact hh.exists.choose_spec

theorem eventually_clock_constant_over_log_lt (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, K/Real.log (1/t) < ε := by
  have ht : Tendsto (fun t : ℝ => Real.log (1/t)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Function.comp_def] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hk : Tendsto (fun t : ℝ => K/Real.log (1/t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_const_nhds (x := K)).mul (tendsto_inv_atTop_zero.comp ht)
  exact hk.eventually (Iio_mem_nhds hε)

theorem tendsto_clock_log_separation_ratio {c α : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => Real.log (1/(c*t^α))/Real.log (1/t)) (𝓝[>] 0) (𝓝 α) := by
  have ht : Tendsto (fun t : ℝ => Real.log (1/t)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Function.comp_def] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hl : Tendsto (fun t : ℝ => Real.log c / Real.log (1/t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_const_nhds (x := Real.log c)).mul (tendsto_inv_atTop_zero.comp ht)
  have ha : Tendsto (fun t : ℝ => α - Real.log c / Real.log (1/t)) (𝓝[>] 0) (𝓝 α) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := α)).sub hl
  apply ha.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),tendsto_atTop.mp ht 1] with t htp hlog
  rw [clock_log_separation_power htp hc,sub_div,mul_div_assoc,
    div_self (ne_of_gt (zero_lt_one.trans_le hlog)),mul_one]

end Codimension
