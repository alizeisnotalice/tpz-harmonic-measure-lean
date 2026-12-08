module

public import Codimension.RetainedInteriorBall
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory Filter Harmonic
open scoped Topology

namespace Codimension

/-- The actual mollified value and gradient agree on all sufficiently
small retained scales, and satisfy the strict directional-curvature
sublevel condition of (2.12). -/
theorem exists_clock_retained_low_height_jet {n : ℕ} (hn : 3 ≤ n)
    {U : Set (Ambient n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {p : Ambient n} (hp : p ∈ U) {c α a b : ℝ}
    (hc : 0 < c) (hα : 0 < α) (hα₁ : α < 1)
    (ha : 0 < a) (ha₂ : a < 1/2) (hgap : α < 1-a) (hb : 0 < b) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ (x : Ambient n) (d : ℝ),
        2*t < greenNewton U p x → greenNewton U p x < T →
        c*(greenNewton U p x)^α ≤ d → Metric.closedBall x d ⊆ U \ {p} →
        let V := clockMollifiedGreen U p (t^2)
        V x = greenNewton U p x ∧
        fderiv ℝ V x = fderiv ℝ (greenNewton U p) x ∧
        ‖fderiv ℝ V x‖^2 + V x < b^2*(V x)^(2*a) := by
  obtain ⟨C,hC,hG⟩ := greenNewton_interior_gradient_relative hn
  let A := 4*C/c
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨T,hT,hsmall⟩ := exists_height_gradient_sublevel ha ha₂ hgap hA hb
  refine ⟨T,hT,?_⟩
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),
    eventually_mollifier_lt_retained_radius hc hα hα₁] with t ht htR
  intro x d hx1 hx2 hd hxball
  let u := greenNewton U p x
  have ht₀ : 0 < t := ht
  have hu : 0 < u := (by positivity : 0 < 2*t).trans hx1
  have hd0 : 0 < d := (mul_pos hc (Real.rpow_pos_of_pos hu _)).trans_le hd
  have hR : 0 < d/4 := by positivity
  have hnR : 2*(d/4) < d := by linarith
  have hgrad := hG hU hUb hp hR hnR hxball
  have hscale : (C/(d/4))*u ≤ A*u^(1-α) := by
    have hnew : C/(d/4) ≤ C/(c*u^α/4) :=
      div_le_div_of_nonneg_left hC (by positivity) (by linarith)
    calc
      _ ≤ (C/(c*u^α/4))*u := mul_le_mul_of_nonneg_right hnew hu.le
      _ = A*(u / u^α) := by dsimp [A]; ring
      _ = _ := by
        have heq : u / u^α = u^(1-α) := by
          calc
            u/u^α = u^(1:ℝ)/u^α := by rw [Real.rpow_one]
            _ = u^(1-α) := (Real.rpow_sub hu _ _).symm
        rw [heq]
  have hsub := hsmall hu hx2 (norm_nonneg _) (hgrad.trans hscale)
  obtain ⟨hvalue,hderiv⟩ := clockMollifiedGreen_eq_fderiv hn hU hUb hp
    (sq_pos_of_pos ht₀) (htR u d hx1 hd) hxball
  refine ⟨hvalue,hderiv,?_⟩
  rw [hvalue,hderiv]
  exact hsub

end Codimension
