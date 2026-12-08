module

public import Codimension.RadialHarmonicMean
import Mathlib.Tactic

@[expose] public section

open Set Filter
open scoped Topology

namespace Codimension

theorem exists_retained_exponent_gap {β β' : ℝ} (hβ : 1 < β) (hβ' : β < β') :
    ∃ γ : ℝ, 0 < γ ∧ 0 < (1+γ)/β' ∧ (1+γ)/β' < 1/β ∧
      (1+γ)/β' < 1 := by
  have hb : 0 < β := zero_lt_one.trans hβ
  have hb' : 0 < β' := hb.trans hβ'
  let γ := (β'/β-1)/2
  have hg : 0 < γ := by
    dsimp [γ]
    have : 1 < β'/β := (lt_div_iff₀ hb).mpr (by simpa using hβ')
    linarith
  have hα : (1+γ)/β' < 1/β := by
    rw [div_lt_div_iff₀ hb' hb]
    dsimp [γ]
    rw [show (1 + (β' / β - 1) / 2) * β = (β+β')/2 by field_simp; ring]
    linarith
  exact ⟨γ,hg,by positivity,hα,hα.trans (by rwa [div_lt_one hb])⟩

/-- The distance lower bound (2.11) on the retained sector. The outer
branch implements the trivial extension past the known decay radius. -/
theorem retained_distance_power_lower {C ρ β γ : ℝ}
    (hC : 0 ≤ C) (hρ : 0 < ρ) (hβ : 0 < β) (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {u d g : ℝ}, 0 < u → u ≤ 1 → 0 ≤ d →
      u^(1+γ) ≤ g → (d < ρ → g ≤ C*d^β) → c*u^((1+γ)/β) ≤ d := by
  let M := max 1 C
  let c := min ρ (1/(M^(1/β)))
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hMp : 0 < M^(1/β) := Real.rpow_pos_of_pos hM _
  have hc : 0 < c := lt_min hρ (one_div_pos.mpr hMp)
  refine ⟨c,hc,?_⟩
  intro u d g hu hu₁ hd hg hdec
  have hp : 0 < (1+γ)/β := by positivity
  by_cases hn : d < ρ
  · have hU : u^(1+γ) ≤ M*d^β := (hg.trans (hdec hn)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hd _))
    have hw := Real.rpow_le_rpow (Real.rpow_nonneg hu.le _) hU (by positivity : 0 ≤ 1/β)
    rw [Real.mul_rpow hM.le (Real.rpow_nonneg hd _),← Real.rpow_mul hu.le,
      ← Real.rpow_mul hd, show β*(1/β) = 1 by field_simp, Real.rpow_one] at hw
    have hq : u^((1+γ)/β) / M^(1/β) ≤ d := (div_le_iff₀ hMp).mpr (by
      rw [mul_comm d]; simpa only [div_eq_mul_inv,one_div,one_mul] using hw)
    calc
      _ ≤ (1/(M^(1/β)))*u^((1+γ)/β) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hu.le _)
      _ = u^((1+γ)/β)/M^(1/β) := by ring
      _ ≤ d := hq
  · have huPow : u^((1+γ)/β) ≤ 1 := Real.rpow_le_one hu.le hu₁ hp.le
    exact (mul_le_of_le_one_right hc.le huPow).trans ((min_le_left _ _).trans (le_of_not_gt hn))

/-- A mollification scale t² is eventually below every retained ball
radius at heights U>2t, when the radius bounds U^α below with α<1. -/
theorem eventually_mollifier_lt_retained_radius {c α : ℝ} (hc : 0 < c)
    (hα : 0 < α) (hα₁ : α < 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ u d : ℝ, 2*t < u → c*u^α ≤ d → t^2 < d := by
  have he : 0 < 2-α := by linarith
  have hlim : Tendsto (fun t : ℝ => t^(2-α)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t^(2-α)) (𝓝[>] 0) (𝓝 ((0:ℝ)^(2-α))) :=
      (Real.continuousAt_rpow_const 0 (2-α) (.inr he.le)).continuousWithinAt
    simpa only [Real.zero_rpow he.ne'] using h
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),
    hlim.eventually (Iio_mem_nhds hc)] with t ht ht' u d htu hd
  have ht₀ : 0 < t := ht
  have htu' : t ≤ u := by linarith
  have htPow : 0 < t^α := Real.rpow_pos_of_pos ht₀ _
  calc
    t^2 = t^(2-α)*t^α := by
      rw [← Real.rpow_add ht₀,sub_add_cancel,Real.rpow_two]
    _ < c*t^α := mul_lt_mul_of_pos_right ht' htPow
    _ ≤ c*u^α := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht₀.le htu' hα.le) hc.le
    _ ≤ d := hd

/-- The scalar sublevel inclusion driving (2.12). A strict gradient
exponent gap makes both terms negligible on sufficiently low heights. -/
theorem exists_height_gradient_sublevel {a α B b : ℝ} (ha : 0 < a)
    (ha₂ : a < 1/2) (hgap : α < 1-a) (hB : 0 ≤ B) (hb : 0 < b) :
    ∃ T : ℝ, 0 < T ∧ ∀ {u v : ℝ}, 0 < u → u < T → 0 ≤ v → v ≤ B*u^(1-α) →
      v^2+u < b^2*u^(2*a) := by
  let q := 2*(1-α)-2*a
  let q' := 1-2*a
  have hq : 0 < q := by dsimp [q]; linarith
  have hq' : 0 < q' := by dsimp [q']; linarith
  have hlim (s : ℝ) (hs : 0 < s) : Tendsto (fun u : ℝ => u^s) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,Real.zero_rpow hs.ne'] using Real.continuousAt_rpow_const 0 s (.inr hs.le)
  have h := ((hlim q hq).const_mul (B^2)).add (hlim q' hq')
  rw [mul_zero,zero_add] at h
  have hs := h.eventually (Iio_mem_nhds (sq_pos_of_pos hb))
  obtain ⟨T,hT,hTb⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨T,hT,?_⟩
  intro u v hu huT hv hvB
  have huBall : u ∈ Metric.ball (0:ℝ) T := by
    simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hu] using huT
  have hs' : B^2*u^q + u^q' < b^2 := hTb huBall
  have hp : 0 < u^(2*a) := Real.rpow_pos_of_pos hu _
  have hv2 : v^2 ≤ (B*u^(1-α))^2 := by nlinarith
  calc
    _ ≤ (B*u^(1-α))^2+u := add_le_add_left hv2 _
    _ = (B^2*u^q+u^q')*u^(2*a) := by
      have hs : (u^(1-α))^2 = u^(2*(1-α)) := by
        rw [← Real.rpow_two (u^(1-α)),← Real.rpow_mul hu.le]
        congr 1
        ring
      rw [mul_pow,hs,add_mul,mul_assoc,← Real.rpow_add hu,← Real.rpow_add hu]
      rw [show q+2*a = 2*(1-α) by dsimp [q]; ring,
        show q'+2*a = 1 by dsimp [q']; ring,Real.rpow_one]
    _ < _ := mul_lt_mul_of_pos_right hs' hp

end Codimension
